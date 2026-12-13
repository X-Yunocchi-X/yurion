#include "codegen.hpp"
#include "code_demand.hpp"

#include <llvm/IR/CFG.h>
#include <llvm/IR/IRBuilder.h>
#include <llvm/IR/Intrinsics.h>
#include <llvm/IR/NoFolder.h>
#include <llvm/IR/Verifier.h>
#include <llvm/Support/raw_ostream.h>

#include <algorithm>
#include <optional>
#include <unordered_map>

namespace yurion {
namespace {

using llvm::BasicBlock;
using llvm::Value;

BinaryOp compoundOp(AssignOp op) {
    switch (op) {
        case AssignOp::AddAssign: return BinaryOp::Add;
        case AssignOp::SubAssign: return BinaryOp::Sub;
        case AssignOp::MulAssign: return BinaryOp::Mul;
        case AssignOp::DivAssign: return BinaryOp::Div;
        case AssignOp::ModAssign: return BinaryOp::Mod;
        case AssignOp::BitAndAssign: return BinaryOp::BitAnd;
        case AssignOp::BitOrAssign: return BinaryOp::BitOr;
        case AssignOp::BitXorAssign: return BinaryOp::BitXor;
        case AssignOp::ShlAssign: return BinaryOp::Shl;
        case AssignOp::ShrAssign: return BinaryOp::Shr;
        case AssignOp::Assign: break;
    }
    throw CodegenDiagnostic{"expected compound assignment"};
}

class Generator {
    // A null value means absent. A null ready bit on a present value means
    // unconditional availability. Only partial joins need a dynamic bit.
    struct Available {
        Value* value = nullptr;
        Value* ready = nullptr;
        bool operator==(const Available&) const = default;
    };
    struct Memo {
        BasicBlock* start;
        llvm::Type* type;
        std::unordered_map<BasicBlock*, Available> values;
    };
    struct Instance {
        RegionId region;
        BasicBlock* start;
        Instance* caller = nullptr;
        const CodeCall* call = nullptr;
        std::unordered_map<ComputationId, Memo> cache;
        std::unordered_map<ComputationId, Value*> eager;
        BasicBlock* exit = nullptr;
        std::vector<std::pair<BasicBlock*, Value*>> returns;
    };
    struct Header {
        BasicBlock* entry;
        bool open = true;
        std::vector<Memo*> pending;
    };
    const CodeDemandGraph& graph;
    std::optional<RegionId> ordinary;
    std::unordered_map<SymbolId, Memo> deferred;
    std::unordered_map<BasicBlock*, Header> headers;
    std::size_t depth = 0;
    std::size_t expanded = 0;
    Instance* predicateOwner = nullptr;
    const SemaResult& sema;
    const FactAnalysisResult& facts;
    CodegenOptions options;
    llvm::Module& module;
    llvm::IRBuilder<llvm::NoFolder> ir;
    std::vector<llvm::Function*> functions;
    std::vector<Value*> bindings;
    std::unordered_map<const Stmt*, const VerificationObligation*> assertions;
    llvm::Function* function = nullptr;
    BasicBlock* panicBlock = nullptr;

public:
    Generator(const SemaResult& s, const FactAnalysisResult& f, CodegenOptions opts,
              llvm::Module& m, const CodeDemandGraph& g)
        : graph(g), sema(s), facts(f), options(opts), module(m), ir(m.getContext()),
          bindings(s.symbols.size()) {}

    void run(const Program& program) {
        for (const auto& ob : facts.obligations) {
            if (ob.status == ObligationStatus::Failed)
                throw CodegenDiagnostic{"failed verification obligation", ob.offset};
            if (ob.kind == ObligationKind::AssertCheck) assertions.emplace(ob.stmt, &ob);
        }
        for (const auto& info : sema.functions) {
            if (info.isCode) {
                functions.push_back(nullptr);
                continue;
            }
            std::vector<llvm::Type*> params;
            for (Type t : info.paramTypes) params.push_back(type(t));
            auto* signature = llvm::FunctionType::get(type(info.returnType), params, false);
            auto linkage = info.isExported ? llvm::Function::ExternalLinkage
                                           : llvm::Function::InternalLinkage;
            functions.push_back(llvm::Function::Create(signature, linkage,
                                                       llvm::StringRef(info.name), module));
        }
        std::string errors;
        llvm::raw_string_ostream log(errors);
        for (const auto& fn : program.functions) {
            if (fn.isCode) continue;
            const auto index = sema.functionIndices.at(&fn);
            ordinary.reset();
            if (graph.functions.contains(index)) ordinary = graph.functions.at(index).region;
            deferred.clear();
            headers.clear();
            expanded = 0;
            function = functions.at(index);
            panicBlock = nullptr;
            ir.SetInsertPoint(block("entry"));
            for (auto& arg : function->args()) {
                const auto id = sema.functions[index].paramSymbols.at(arg.getArgNo());
                bindings[id] = &arg;
                arg.setName(llvm::StringRef(sema.symbols[id].name));
            }
            statement(*fn.body);
            if (live()) {
                if (!function->getReturnType()->isVoidTy())
                    throw CodegenDiagnostic{"missing return in generated function", fn.offset};
                ir.CreateRetVoid();
            }
            if (llvm::verifyFunction(*function, &log)) throw CodegenDiagnostic{errors, fn.offset};
        }
        if (llvm::verifyModule(module, &log)) throw CodegenDiagnostic{errors};
    }

private:
    llvm::Type* type(Type t) {
        switch (t) {
            case Type::I32: return ir.getInt32Ty();
            case Type::Bool: return ir.getInt1Ty();
            case Type::Void: return ir.getVoidTy();
            default: throw CodegenDiagnostic{"invalid semantic type"};
        }
    }

    BasicBlock* block(const char* name) {
        return BasicBlock::Create(module.getContext(), name, function);
    }

    bool live() const { return ir.GetInsertBlock() != nullptr; }

    void jump(BasicBlock* to) {
        if (live()) ir.CreateBr(to);
        ir.ClearInsertionPoint();
    }

    BasicBlock* panic() {
        if (!panicBlock) {
            llvm::IRBuilderBase::InsertPointGuard save(ir);
            panicBlock = block("panic");
            ir.SetInsertPoint(panicBlock);
            ir.CreateIntrinsic(llvm::Intrinsic::trap, {});
            ir.CreateUnreachable();
        }
        return panicBlock;
    }

    void guard(Value* valid) {
        auto* next = block("checked");
        ir.CreateCondBr(valid, next, panic());
        ir.SetInsertPoint(next);
    }

    Value* read(SymbolId id) {
        const auto& sym = sema.symbols[id];
        return sym.bindingKind == BindingKind::Var
            ? ir.CreateLoad(type(sym.baseType), bindings[id]) : bindings[id];
    }

    void declare(const VarDeclStmt& stmt) {
        const auto id = sema.varDeclSymbols.at(&stmt);
        const auto& sym = sema.symbols[id];
        if (stmt.isCode) {
            deferred.emplace(id, Memo{ir.GetInsertBlock(), type(sym.baseType)});
            return;
        }
        if (stmt.kind == VarDeclKind::Const) {
            bindings[id] = sym.constBoolValue ? ir.getInt1(*sym.constBoolValue)
                                              : ir.getInt32(sym.constIntValue.value());
            return;
        }
        auto* initial = expression(*stmt.initializer);
        if (!live()) return;
        if (stmt.kind == VarDeclKind::Let) {
            bindings[id] = initial;
            return;
        }
        auto& entry = function->getEntryBlock();
        llvm::IRBuilder<> alloc(&entry, entry.begin());
        bindings[id] = alloc.CreateAlloca(type(sym.baseType), nullptr, llvm::StringRef(sym.name));
        ir.CreateStore(initial, bindings[id]);
    }

    void branch(const IfStmt& stmt) {
        auto* condition = expression(*stmt.condition);
        if (!live()) return;
        auto* yes = block("then");
        auto* no = block("else");
        auto* merge = block("merge");
        ir.CreateCondBr(condition, yes, no);
        ir.SetInsertPoint(yes);
        statement(*stmt.thenBranch);
        jump(merge);
        ir.SetInsertPoint(no);
        if (stmt.elseBranch) statement(*stmt.elseBranch);
        jump(merge);
        if (merge->use_empty()) merge->eraseFromParent();
        else ir.SetInsertPoint(merge);
    }

    void rangeLoop(const ForInStmt& stmt) {
        const auto& range = static_cast<const RangeExpr&>(*stmt.iterable);
        auto* start = expression(*range.start);
        if (!live()) return;
        auto* end = expression(*range.end);
        if (!live()) return;
        auto* entry = ir.GetInsertBlock();
        auto* head = block("range");
        auto* body = block("body");
        auto* exit = block("exit");
        headers.emplace(head, Header{entry});
        jump(head);
        ir.SetInsertPoint(head);
        auto* i = ir.CreatePHI(ir.getInt32Ty(), 2, "index");
        i->addIncoming(start, entry);
        bindings[sema.loopVarSymbols.at(&stmt)] = i;
        auto* more = range.isInclusive ? ir.CreateICmpSLE(i, end) : ir.CreateICmpSLT(i, end);
        ir.CreateCondBr(more, body, exit);
        ir.SetInsertPoint(body);
        statement(*stmt.body);
        if (live()) {
            if (range.isInclusive) {
                auto* step = block("step");
                ir.CreateCondBr(ir.CreateICmpEQ(i, end), exit, step);
                ir.SetInsertPoint(step);
            }
            i->addIncoming(ir.CreateAdd(i, ir.getInt32(1)), ir.GetInsertBlock());
            jump(head);
        }
        seal(head);
        ir.SetInsertPoint(exit);
    }

    static bool simpleProof(FactOriginMask origins) {
        constexpr auto allowed = FactOrigin::Type | FactOrigin::Constant | FactOrigin::Derived |
                                 FactOrigin::Branch | FactOrigin::Requires;
        return origins != FactOrigin::None && (origins & ~allowed) == 0;
    }

    SafetyResult safety(const Expr& expr) const {
        if (ordinary) return SafetyResult::Unknown;
        const auto proof = facts.exprSafety.find(&expr);
        const auto origins = facts.exprOrigins.find(&expr);
        if (proof == facts.exprSafety.end() || origins == facts.exprOrigins.end() ||
            !simpleProof(origins->second)) return SafetyResult::Unknown;
        return proof->second;
    }

    SafetyResult safety(const Stmt& stmt) const {
        if (ordinary) return SafetyResult::Unknown;
        // Statement records are committed at the write, after evaluating the RHS.
        // Every runtime obligation remains on its original path before that write.
        auto proof = facts.stmtSafety.find(&stmt);
        auto reached = facts.stmtReachable.find(&stmt);
        if (proof == facts.stmtSafety.end() || reached == facts.stmtReachable.end() ||
            !reached->second) return SafetyResult::Unknown;
        return proof->second;
    }

    void contract(const ContractStmt& stmt) {
        if (stmt.kind == ContractStmtKind::Prove) return;
        if (stmt.kind == ContractStmtKind::Trustme && !options.checkTrust) return;
        if (!ordinary && stmt.kind == ContractStmtKind::Assert) {
            auto it = assertions.find(&stmt);
            if (it != assertions.end() && it->second->predicate == stmt.predicate.get()) {
                const auto& ob = *it->second;
                if (ob.status == ObligationStatus::Proven && simpleProof(ob.dependencyOrigins))
                    return;
                if (ob.status == ObligationStatus::AlwaysFails) {
                    jump(panic());
                    return;
                }
            }
        }
        // Evaluate from the current bindings, never the refined post-contract state.
        guard(expression(*stmt.predicate, true));
    }

    void statement(const Stmt& stmt) {
        if (auto* seq = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& child : seq->statements) {
                if (!live()) break;
                statement(*child);
            }
        } else if (auto* decl = dynamic_cast<const VarDeclStmt*>(&stmt)) {
            declare(*decl);
        } else if (auto* assignment = dynamic_cast<const AssignStmt*>(&stmt)) {
            const auto id = sema.assignTargets.at(assignment);
            auto* value = expression(*assignment->value);
            if (live() && assignment->op != AssignOp::Assign)
                value = binary(compoundOp(assignment->op), read(id), value, safety(stmt));
            if (live()) ir.CreateStore(value, bindings[id]);
        } else if (auto* step = dynamic_cast<const IncDecStmt*>(&stmt)) {
            const auto id = sema.incDecTargets.at(step);
            auto op = step->op == IncDecOp::PostInc ? BinaryOp::Add : BinaryOp::Sub;
            auto* value = checked(op, read(id), ir.getInt32(1), safety(stmt));
            if (live()) ir.CreateStore(value, bindings[id]);
        } else if (auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            if (ret->value) {
                auto* value = expression(*ret->value);
                if (live()) ir.CreateRet(value);
            } else {
                ir.CreateRetVoid();
            }
            ir.ClearInsertionPoint();
        } else if (auto* call = dynamic_cast<const CallStmt*>(&stmt)) {
            expression(*call->call);
        } else if (auto* clause = dynamic_cast<const ContractStmt*>(&stmt)) {
            contract(*clause);
        } else if (auto* cond = dynamic_cast<const IfStmt*>(&stmt)) {
            branch(*cond);
        } else if (auto* range = dynamic_cast<const ForInStmt*>(&stmt)) {
            rangeLoop(*range);
        } else if (auto* loop = dynamic_cast<const ForCondStmt*>(&stmt)) {
            auto* head = block("condition");
            headers.emplace(head, Header{ir.GetInsertBlock()});
            jump(head);
            ir.SetInsertPoint(head);
            auto* test = expression(*loop->condition);
            if (!live()) return;
            auto* body = block("body");
            auto* exit = block("exit");
            ir.CreateCondBr(test, body, exit);
            ir.SetInsertPoint(body);
            statement(*loop->body);
            jump(head);
            seal(head);
            ir.SetInsertPoint(exit);
        } else if (auto* forever = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            auto* body = block("forever");
            headers.emplace(body, Header{ir.GetInsertBlock()});
            jump(body);
            ir.SetInsertPoint(body);
            statement(*forever->body);
            jump(body);
            seal(body);
        } else {
            throw CodegenDiagnostic{"unsupported statement", stmt.offset};
        }
    }

    Value* checked(BinaryOp op, Value* a, Value* b, SafetyResult proof) {
        if (proof == SafetyResult::ProvenFailure) {
            jump(panic());
            return nullptr;
        }
        if (proof == SafetyResult::ProvenSafe) {
            if (op == BinaryOp::Add) return ir.CreateNSWAdd(a, b);
            if (op == BinaryOp::Sub) return ir.CreateNSWSub(a, b);
            return ir.CreateNSWMul(a, b);
        }
        const auto id = op == BinaryOp::Add ? llvm::Intrinsic::sadd_with_overflow
                      : op == BinaryOp::Sub ? llvm::Intrinsic::ssub_with_overflow
                                            : llvm::Intrinsic::smul_with_overflow;
        auto* pair = ir.CreateIntrinsic(id, {ir.getInt32Ty()}, {a, b});
        guard(ir.CreateNot(ir.CreateExtractValue(pair, 1)));
        return ir.CreateExtractValue(pair, 0);
    }

    Value* divide(Value* a, Value* b, bool remainder) {
        guard(ir.CreateICmpNE(b, ir.getInt32(0)));
        auto* exceptional = ir.CreateAnd(ir.CreateICmpEQ(a, ir.getInt32(0x80000000u)),
                                         ir.CreateICmpEQ(b, ir.getInt32(0xffffffffu)));
        if (!remainder) {
            guard(ir.CreateNot(exceptional));
            return ir.CreateSDiv(a, b);
        }
        // INT_MIN % 1 is zero and never executes the undefined srem INT_MIN, -1.
        auto* divisor = ir.CreateSelect(exceptional, ir.getInt32(1), b);
        return ir.CreateSRem(a, divisor);
    }

    Value* binary(BinaryOp op, Value* a, Value* b, SafetyResult proof) {
        switch (op) {
            case BinaryOp::Add:
            case BinaryOp::Sub:
            case BinaryOp::Mul: return checked(op, a, b, proof);
            case BinaryOp::Div:
            case BinaryOp::Mod: return divide(a, b, op == BinaryOp::Mod);
            case BinaryOp::BitAnd: return ir.CreateAnd(a, b);
            case BinaryOp::BitOr: return ir.CreateOr(a, b);
            case BinaryOp::BitXor: return ir.CreateXor(a, b);
            case BinaryOp::Shl:
            case BinaryOp::Shr:
                guard(ir.CreateICmpULT(b, ir.getInt32(32)));
                return op == BinaryOp::Shl ? ir.CreateShl(a, b) : ir.CreateAShr(a, b);
            case BinaryOp::Lt: return ir.CreateICmpSLT(a, b);
            case BinaryOp::Le: return ir.CreateICmpSLE(a, b);
            case BinaryOp::Gt: return ir.CreateICmpSGT(a, b);
            case BinaryOp::Ge: return ir.CreateICmpSGE(a, b);
            case BinaryOp::Eq: return ir.CreateICmpEQ(a, b);
            case BinaryOp::Ne: return ir.CreateICmpNE(a, b);
            default: throw CodegenDiagnostic{"unexpected binary operator"};
        }
    }

    static unsigned width(Value* value) { return value->getType()->getIntegerBitWidth(); }

    Value* extend(Value* value, unsigned bits, std::size_t offset) {
        if (bits > MathInt::kMaxBitWidth)
            throw CodegenDiagnostic{"runtime predicate exceeds 512-bit implementation budget",
                                    offset};
        return ir.CreateSExt(value, ir.getIntNTy(bits));
    }

    Value* math(BinaryOp op, Value* a, Value* b, std::size_t offset) {
        unsigned bits = std::max(width(a), width(b));
        if (op == BinaryOp::Add || op == BinaryOp::Sub) ++bits;
        if (op == BinaryOp::Mul) bits = width(a) + width(b);
        a = extend(a, bits, offset);
        b = extend(b, bits, offset);
        switch (op) {
            case BinaryOp::Add: return ir.CreateAdd(a, b);
            case BinaryOp::Sub: return ir.CreateSub(a, b);
            case BinaryOp::Mul: return ir.CreateMul(a, b);
            case BinaryOp::Lt:
            case BinaryOp::Le:
            case BinaryOp::Gt:
            case BinaryOp::Ge:
            case BinaryOp::Eq:
            case BinaryOp::Ne: return binary(op, a, b, SafetyResult::Unknown);
            default: throw CodegenDiagnostic{"unsupported mathematical operator", offset};
        }
    }

    template <typename EmitRight>
    Value* shortCircuit(Value* left, bool isOr, EmitRight emitRight) {
        auto* from = ir.GetInsertBlock();
        auto* rhs = block("rhs");
        auto* merge = block("logical");
        ir.CreateCondBr(left, isOr ? merge : rhs, isOr ? rhs : merge);
        ir.SetInsertPoint(rhs);
        auto* right = emitRight();
        auto* tail = ir.GetInsertBlock();
        jump(merge);
        ir.SetInsertPoint(merge);
        if (!tail) return ir.getInt1(isOr);
        auto* result = ir.CreatePHI(ir.getInt1Ty(), 2);
        result->addIncoming(ir.getInt1(isOr), from);
        result->addIncoming(right, tail);
        return result;
    }

    Value* chain(const ChainedComparisonExpr& expr, bool exact, Value* left, std::size_t i) {
        auto* right = expression(*expr.operands[i + 1], exact);
        if (!live()) return nullptr;
        auto* test = exact ? math(expr.ops[i], left, right, expr.offset)
                           : binary(expr.ops[i], left, right, SafetyResult::Unknown);
        if (i + 1 == expr.ops.size()) return test;
        return shortCircuit(test, false, [&] { return chain(expr, exact, right, i + 1); });
    }

    Value* interval(const RangeExpr& range, Value* value, bool exact, bool clamp) {
        auto* lo = expression(*range.start, exact);
        if (!live()) return nullptr;
        auto* hi = expression(*range.end, exact);
        if (!live()) return nullptr;
        return intervalValues(range, value, lo, hi, exact, clamp);
    }

    Value* intervalValues(const RangeExpr& range, Value* value, Value* lo, Value* hi,
                          bool exact, bool clamp) {
        if (exact) {
            const unsigned extra = clamp && !range.isInclusive ? 1 : 0;
            unsigned bits = std::max({width(value), width(lo), width(hi) + extra});
            value = extend(value, bits, range.offset);
            lo = extend(lo, bits, range.offset);
            hi = extend(hi, bits, range.offset);
        }
        if (!clamp) {
            auto* upper = range.isInclusive ? ir.CreateICmpSLE(value, hi)
                                            : ir.CreateICmpSLT(value, hi);
            return ir.CreateAnd(ir.CreateICmpSGE(value, lo), upper);
        }
        // Fact analysis requires a nonempty, statically bounded interval.
        if (!range.isInclusive) hi = ir.CreateSub(hi, ir.getIntN(width(hi), 1));
        auto* lower = ir.CreateSelect(ir.CreateICmpSLT(value, lo), lo, value);
        return ir.CreateSelect(ir.CreateICmpSGT(lower, hi), hi, lower);
    }

    Value* literal(const IntegerExpr& expr, bool exact, bool negative = false) {
        auto number = MathInt::fromDecimalString(expr.rawText);
        if (number && negative) number = MathInt::tryNeg(*number);
        if (!number) throw CodegenDiagnostic{"integer exceeds implementation budget", expr.offset};
        unsigned bits = exact ? std::max(2u, number->significantBits()) : 32;
        return ir.getInt(number->rawAPInt().sextOrTrunc(bits));
    }

    // SSA availability is queried only when a value is requested again. Missing
    // paths contribute a dummy value guarded by a false incoming ready bit.
    void incoming(Available pair, BasicBlock* pred, Available source) {
        auto* value = llvm::cast<llvm::PHINode>(pair.value);
        value->addIncoming(source.value ? source.value : llvm::Constant::getNullValue(value->getType()), pred);
        if (pair.ready)
            llvm::cast<llvm::PHINode>(pair.ready)->addIncoming(
                source.ready ? source.ready : ir.getInt1(source.value != nullptr), pred);
    }

    Available phis(Memo& memo, BasicBlock* at, bool partial) {
        llvm::IRBuilder<> insert(at, at->begin());
        auto* value = insert.CreatePHI(memo.type, 2, "code.value");
        return {value, partial ? insert.CreatePHI(ir.getInt1Ty(), 2, "code.ready") : nullptr};
    }

    Available lookup(Memo& memo, BasicBlock* at) {
        // Predecessors are final except for ordinary loop headers. Walk the
        // acyclic part iteratively, stopping at the dynamic creation boundary.
        std::vector<BasicBlock*> work{at};
        auto& known = memo.values;
        while (!work.empty()) {
            auto* bb = work.back();
            if (known.contains(bb)) {
                work.pop_back();
                continue;
            }
            if (bb == memo.start) {
                known[bb] = {};
                continue;
            }
            if (auto h = headers.find(bb); h != headers.end()) {
                auto& header = h->second;
                if (!known.contains(header.entry)) {
                    work.push_back(header.entry);
                    continue;
                }
                auto initial = known.at(header.entry);
                if (!header.open || (initial.value && !initial.ready)) {
                    known[bb] = initial;
                } else {
                    // Only a code let created outside this ordinary loop can
                    // reach its open header. Complete the backedge at seal().
                    auto pair = phis(memo, bb, true);
                    incoming(pair, header.entry, initial);
                    known[bb] = pair;
                    header.pending.push_back(&memo);
                }
                continue;
            }
            bool missing = false;
            for (auto* pred : llvm::predecessors(bb)) {
                if (!known.contains(pred)) {
                    work.push_back(pred);
                    missing = true;
                    break;
                }
            }
            if (missing) continue;
            Available first;
            bool any = false, different = false, partial = false;
            for (auto* pred : llvm::predecessors(bb)) {
                auto v = known.at(pred);
                if (!any) first = v;
                any = true;
                different |= first != v;
                partial |= !v.value || v.ready;
            }
            if (different) {
                first = phis(memo, bb, partial);
                for (auto* pred : llvm::predecessors(bb)) incoming(first, pred, known.at(pred));
            }
            known[bb] = first;
        }
        return known.at(at);
    }

    void seal(BasicBlock* head) {
        auto& header = headers.at(head);
        header.open = false;
        for (auto* memo : header.pending) {
            auto pair = memo->values.at(head);
            for (auto* pred : llvm::predecessors(head))
                if (pred != header.entry) incoming(pair, pred, lookup(*memo, pred));
        }
    }

    template<class Emit>
    Value* reuse(Memo& memo, Emit emit, bool persistent = false) {
        auto* from = ir.GetInsertBlock();
        Available prior;
        if (!memo.values.empty() || persistent) prior = lookup(memo, from);
        if (prior.value && !prior.ready) return prior.value;
        BasicBlock* join = nullptr;
        if (prior.ready) {
            auto* fresh = block("code.compute");
            join = block("code.reuse");
            ir.CreateCondBr(prior.ready, join, fresh);
            ir.SetInsertPoint(fresh);
        }
        auto* value = emit();
        if (join) {
            auto* tail = ir.GetInsertBlock();
            jump(join);
            ir.SetInsertPoint(join);
            auto* phi = ir.CreatePHI(memo.type, 2);
            phi->addIncoming(prior.value, from);
            phi->addIncoming(value, tail);
            value = phi;
        }
        memo.values[ir.GetInsertBlock()] = {value};
        return value;
    }

    void account(std::size_t offset) {
        if (++expanded > 100000)
            throw CodegenDiagnostic{"Code expansion exceeds 100000 nodes", offset};
    }

    Value* request(Instance& frame, ComputationId id) {
        const auto& n = graph.nodes.at(id);
        if (frame.region != n.region) {
            if (!frame.caller) throw CodegenDiagnostic{"missing Code capture"};
            return request(*frame.caller, id);
        }
        if (frame.region == ordinary) {
            if (auto it = frame.eager.find(id); it != frame.eager.end()) return it->second;
            if (n.symbol) {
                auto it = deferred.find(*n.symbol);
                if (it == deferred.end()) return read(*n.symbol);
                return reuse(it->second, [&] {
                    account(n.stmt->offset);
                    return expand(frame, n.inputs.front());
                }, true);
            }
        }
        if (n.kind == ComputationKind::Parameter)
            return request(*frame.caller, frame.call->actualForParameter.at(id));
        if (n.kind == ComputationKind::Binding) return request(frame, n.inputs.front());
        auto& memo = frame.cache.try_emplace(id, Memo{frame.start, type(n.type)}).first->second;
        return reuse(memo, [&] {
            account(n.expr ? n.expr->offset : n.stmt ? n.stmt->offset : 0);
            return compute(frame, id);
        });
    }

    Value* compute(Instance& frame, ComputationId id) {
        const auto& n = graph.nodes[id];
        auto input = [&](std::size_t i) { return request(frame, n.inputs.at(i)); };
        constexpr auto dynamic = SafetyResult::Unknown;
        using K = ComputationKind;
        switch (n.kind) {
            case K::Constant:
                if (n.symbol) {
                    const auto& s = sema.symbols.at(*n.symbol);
                    return s.constBoolValue ? ir.getInt1(*s.constBoolValue)
                                            : ir.getInt32(s.constIntValue.value());
                }
                if (auto* num = dynamic_cast<const IntegerExpr*>(n.expr)) return literal(*num, false);
                return ir.getInt1(static_cast<const BoolExpr*>(n.expr)->value);
            case K::Unary: {
                if (auto* step = dynamic_cast<const IncDecStmt*>(n.stmt))
                    return checked(step->op == IncDecOp::PostInc ? BinaryOp::Add : BinaryOp::Sub,
                                   input(0), ir.getInt32(1), dynamic);
                const auto& u = static_cast<const UnaryExpr&>(*n.expr);
                if (u.op == UnaryOp::Minus)
                    if (auto* num = dynamic_cast<const IntegerExpr*>(u.operand.get()))
                        return literal(*num, false, true);
                auto* x = input(0);
                if (u.op == UnaryOp::Plus) return x;
                if (u.op == UnaryOp::Minus) return checked(BinaryOp::Sub, ir.getInt32(0), x, dynamic);
                return ir.CreateNot(x);
            }
            case K::Binary:
            case K::Comparison: {
                auto op = n.comparison ? *n.comparison :
                    n.stmt ? compoundOp(static_cast<const AssignStmt*>(n.stmt)->op)
                           : static_cast<const BinaryExpr*>(n.expr)->op;
                auto* left = input(0);
                auto* right = input(1);
                return binary(op, left, right, dynamic);
            }
            case K::LogicalAnd:
            case K::LogicalOr:
                return shortCircuit(input(0), n.kind == K::LogicalOr,
                    [&] { return request(frame, n.alternatives.front().value); });
            case K::In:
            case K::Clamp: {
                bool clamp = n.kind == K::Clamp;
                const auto* range = clamp ? static_cast<const CallExpr*>(n.expr)->args[1].get()
                                          : static_cast<const InExpr*>(n.expr)->domain.get();
                auto* value = input(0);
                auto* lo = input(1);
                auto* hi = input(2);
                return intervalValues(static_cast<const RangeExpr&>(*range), value, lo, hi, false, clamp);
            }
            case K::Merge: {
                auto* test = request(frame, *n.selector);
                auto* yes = block("code.true");
                auto* no = block("code.false");
                auto* join = block("code.merge");
                ir.CreateCondBr(test, yes, no);
                auto* result = llvm::PHINode::Create(type(n.type), 2, "version", join);
                auto arm = [&](BasicBlock* start, const ConditionalInput& edge) {
                    ir.SetInsertPoint(start);
                    auto* value = request(frame, edge.value);
                    result->addIncoming(value, ir.GetInsertBlock());
                    jump(join);
                };
                arm(yes, n.alternatives.at(0));
                arm(no, n.alternatives.at(1));
                ir.SetInsertPoint(join);
                return result;
            }
            case K::CodeBlock:
            case K::Call: return expand(frame, id);
            default: throw CodegenDiagnostic{"unsupported demanded Code computation",
                                              n.stmt ? n.stmt->offset : 0};
        }
    }

    void flow(Instance& frame, ControlId id) {
        const auto& control = graph.controls[id];
        for (const auto& step : control.steps) {
            if (!step.requiredOnReach) continue;
            switch (step.kind) {
                case StepKind::Check: {
                    const auto& ob = graph.obligations.at(step.index);
                    account(ob.predicate->offset);
                    auto* saved = predicateOwner;
                    predicateOwner = &frame;
                    // Exact predicate arithmetic; names request checked versions.
                    auto* valid = expression(*ob.predicate, true);
                    predicateOwner = saved;
                    guard(valid);
                    break;
                }
                case StepKind::Return: {
                    const auto& path = graph.regions[frame.region].returns.at(step.index);
                    account(path.statement->offset);
                    auto* result = request(frame, *path.value);
                    frame.returns.emplace_back(ir.GetInsertBlock(), result);
                    jump(frame.exit);
                    return;
                }
                case StepKind::Branch: {
                    auto* test = request(frame, *graph.controls[step.index].condition);
                    auto* yes = block("code.then");
                    auto* no = block("code.else");
                    auto* join = block("code.next");
                    ir.CreateCondBr(test, yes, no);
                    ir.SetInsertPoint(yes);
                    flow(frame, step.index);
                    jump(join);
                    ir.SetInsertPoint(no);
                    flow(frame, *step.alternative);
                    jump(join);
                    if (join->use_empty()) {
                        join->eraseFromParent();
                        return;
                    }
                    ir.SetInsertPoint(join);
                    break;
                }
                case StepKind::Loop:
                    throw CodegenDiagnostic{"unsupported demanded Code loop",
                                            graph.loops[step.index].statement->offset};
                case StepKind::Eager:
                    throw CodegenDiagnostic{"unexpected ordinary step inside Code"};
            }
        }
        if (control.next) flow(frame, *control.next);
    }

    Value* expand(Instance& caller, ComputationId id) {
        const auto& n = graph.nodes[id];
        if (++depth > 128)
            throw CodegenDiagnostic{"Code expansion exceeds 128 levels", n.expr->offset};
        const auto* call = n.nestedRegion ? nullptr : &graph.calls.at(id);
        auto target = call ? graph.functions.at(call->calleeIndex).region : *n.nestedRegion;
        const auto& region = graph.regions[target];
        Instance frame{target, ir.GetInsertBlock(), &caller, call};
        Value* result = nullptr;
        if (region.kind == RegionKind::DeferredInitializer) {
            result = request(frame, *region.result);
        } else {
            frame.exit = block("code.return");
            flow(frame, region.entry);
            if (live() || frame.returns.empty())
                throw CodegenDiagnostic{"missing Code return", n.expr->offset};
            ir.SetInsertPoint(frame.exit);
            if (frame.returns.size() == 1) {
                result = frame.returns.front().second;
            } else {
                auto* phi = ir.CreatePHI(type(n.type), static_cast<unsigned>(frame.returns.size()));
                for (auto [tail, value] : frame.returns) phi->addIncoming(value, tail);
                result = phi;
            }
        }
        --depth;
        return result;
    }

    Value* expression(const Expr& expr, bool exact = false) {
        if (exact && predicateOwner && dynamic_cast<const NameExpr*>(&expr))
            return request(*predicateOwner, graph.expressions.at(&expr));
        if (ordinary && sema.materializedExprs.contains(&expr)) {
            Instance root{*ordinary, ir.GetInsertBlock()};
            auto id = graph.expressions.at(&expr);
            if (graph.calls.contains(id)) {
                for (auto input : graph.calls.at(id).eagerInputs) {
                    const auto& n = graph.nodes[input];
                    auto* value = n.symbol ? read(*n.symbol) : expression(*n.expr);
                    if (!live()) return nullptr;
                    root.eager[input] = value;
                }
            }
            root.start = ir.GetInsertBlock();
            return request(root, id);
        }
        if (auto* n = dynamic_cast<const IntegerExpr*>(&expr)) return literal(*n, exact);
        if (auto* b = dynamic_cast<const BoolExpr*>(&expr)) return ir.getInt1(b->value);
        if (auto* name = dynamic_cast<const NameExpr*>(&expr))
            return read(sema.nameBindings.at(name));
        if (auto* u = dynamic_cast<const UnaryExpr*>(&expr)) {
            if (u->op == UnaryOp::Minus) {
                if (auto* n = dynamic_cast<const IntegerExpr*>(u->operand.get()))
                    return literal(*n, exact, true);
            }
            auto* value = expression(*u->operand, exact);
            if (!live()) return nullptr;
            if (u->op == UnaryOp::Plus) return value;
            if (u->op == UnaryOp::Minus) {
                if (exact) return ir.CreateNeg(extend(value, width(value) + 1, expr.offset));
                return checked(BinaryOp::Sub, ir.getInt32(0), value, safety(expr));
            }
            if (exact && u->op == UnaryOp::BitNot)
                throw CodegenDiagnostic{"unsupported mathematical operator", expr.offset};
            return ir.CreateNot(value);
        }
        if (auto* bin = dynamic_cast<const BinaryExpr*>(&expr)) {
            auto* a = expression(*bin->left, exact);
            if (!live()) return nullptr;
            if (bin->op == BinaryOp::LogicalAnd || bin->op == BinaryOp::LogicalOr)
                return shortCircuit(a, bin->op == BinaryOp::LogicalOr,
                                    [&] { return expression(*bin->right, exact); });
            auto* b = expression(*bin->right, exact);
            if (!live()) return nullptr;
            return exact ? math(bin->op, a, b, expr.offset) : binary(bin->op, a, b, safety(expr));
        }
        if (auto* cmp = dynamic_cast<const ChainedComparisonExpr*>(&expr)) {
            auto* a = expression(*cmp->operands.front(), exact);
            return live() ? chain(*cmp, exact, a, 0) : nullptr;
        }
        if (auto* in = dynamic_cast<const InExpr*>(&expr)) {
            auto* x = expression(*in->value, exact);
            return live() ? interval(static_cast<const RangeExpr&>(*in->domain), x, exact, false)
                          : nullptr;
        }
        if (auto* call = dynamic_cast<const CallExpr*>(&expr)) {
            if (sema.builtinClamps.contains(call)) {
                auto* x = expression(*call->args.front(), exact);
                return live() ? interval(static_cast<const RangeExpr&>(*call->args[1]), x,
                                         exact, true) : nullptr;
            }
            if (exact) throw CodegenDiagnostic{"unsupported contract call", expr.offset};
            std::vector<Value*> args;
            for (const auto& arg : call->args) {
                args.push_back(expression(*arg));
                if (!live()) return nullptr;
            }
            return ir.CreateCall(functions.at(sema.callTargets.at(call)), args);
        }
        throw CodegenDiagnostic{"unsupported expression", expr.offset};
    }
};

}  // namespace

CodegenResult generateIR(const ParseResult& parsed, const SemaResult& sema,
                         const FactAnalysisResult& facts, llvm::LLVMContext& context,
                         CodegenOptions options) {
    CodegenResult result;
    try {
        if (!parsed.ok()) throw CodegenDiagnostic{parsed.error->message, parsed.error->offset};
        if (!sema.ok())
            throw CodegenDiagnostic{sema.errors.front().message, sema.errors.front().offset};
        for (const auto& diag : facts.diagnostics) {
            if (diag.kind == FactDiagnosticKind::Error)
                throw CodegenDiagnostic{diag.message, diag.offset};
        }
        auto demand = analyzeCodeDemand(parsed, sema, facts, {options.checkTrust});
        if (demand.status != CodeDemandStatus::Complete || !demand.graph)
            throw CodegenDiagnostic{demand.diagnostic, demand.offset};
        if (!demand.graph->functions.empty() && demand.verification != CodeVerification::Verified)
            throw CodegenDiagnostic{"incomplete static verification of Code"};
        if (demand.lowering != CodeLowering::Supported)
            throw CodegenDiagnostic{demand.diagnostic, demand.offset};
        auto module = std::make_unique<llvm::Module>("yurion", context);
        Generator(sema, facts, options, *module, *demand.graph).run(parsed.program);
        result.module = std::move(module);
    } catch (const CodegenDiagnostic& diagnostic) {
        result.diagnostics.push_back(diagnostic);
    }
    return result;
}

}  // namespace yurion
