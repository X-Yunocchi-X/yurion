#include "codegen.hpp"
#include "code_demand.hpp"
#include "diagnostics.hpp"

#include <llvm/IR/CFG.h>
#include <llvm/IR/Constants.h>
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

enum class PanicKind {
    IntegerOverflow,
    DivisionByZero,
    RemainderByZero,
    InvalidShift,
    AssertionFailed,
    TrustCheckFailed,
    InvalidI32Input,
};

const char* panicReasonText(PanicKind kind) {
    switch (kind) {
        case PanicKind::IntegerOverflow: return "integer overflow";
        case PanicKind::DivisionByZero: return "division by zero";
        case PanicKind::RemainderByZero: return "remainder by zero";
        case PanicKind::InvalidShift: return "invalid shift amount";
        case PanicKind::AssertionFailed: return "assertion failed";
        case PanicKind::TrustCheckFailed: return "trustme check failed";
        case PanicKind::InvalidI32Input: return "invalid i32 input";
    }
    return "runtime panic";
}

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
        std::optional<LoopId> iteration;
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
    llvm::Function* crtIobFuncFn = nullptr;
    llvm::Function* crtFputsFn = nullptr;
    llvm::Function* crtFputcFn = nullptr;
    llvm::Function* crtFgetcFn = nullptr;
    llvm::Function* crtFflushFn = nullptr;
    llvm::Function* crtExitFn = nullptr;
    llvm::Function* panicHelperFn = nullptr;
    llvm::Function* printBoolHelperFn = nullptr;
    llvm::Function* printI32HelperFn = nullptr;
    llvm::Function* readI32HelperFn = nullptr;
    std::unordered_map<std::string, llvm::GlobalVariable*> stringLiterals;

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
            std::string irName(info.name);
            if (!info.isExported &&
                (irName == "__acrt_iob_func" || irName == "fputs" || irName == "fputc" ||
                 irName == "fgetc" || irName == "fflush" || irName == "_exit")) {
                irName = "__yurion.user." + irName;
            }
            functions.push_back(llvm::Function::Create(signature, linkage,
                                                       llvm::StringRef(irName), module));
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

    llvm::PointerType* ptrTy() { return llvm::PointerType::getUnqual(module.getContext()); }

    llvm::Value* stringLiteralPtr(const std::string& text, const char* namePrefix = "__yurion.str") {
        auto it = stringLiterals.find(text);
        if (it != stringLiterals.end()) return it->second;
        auto* init = llvm::ConstantDataArray::getString(module.getContext(), text, true);
        auto* gv = new llvm::GlobalVariable(
            module, init->getType(), true, llvm::GlobalValue::PrivateLinkage, init, namePrefix);
        gv->setUnnamedAddr(llvm::GlobalValue::UnnamedAddr::Global);
        gv->setAlignment(llvm::Align(1));
        stringLiterals.emplace(text, gv);
        return gv;
    }

    llvm::Value* panicMessagePtr(PanicKind kind, std::size_t offset) {
        std::string msg = "panic: ";
        msg += panicReasonText(kind);
        msg += " at ";
        msg += formatLocationString(options.sourceName, options.sourceText, offset);
        msg += '\n';
        return stringLiteralPtr(msg, "__yurion.panic.msg");
    }

    llvm::Function* crtIobFunc() {
        if (!crtIobFuncFn) {
            auto* sig = llvm::FunctionType::get(ptrTy(), {ir.getInt32Ty()}, false);
            crtIobFuncFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "__acrt_iob_func", module);
        }
        return crtIobFuncFn;
    }

    llvm::Function* crtFputs() {
        if (!crtFputsFn) {
            auto* sig = llvm::FunctionType::get(ir.getInt32Ty(), {ptrTy(), ptrTy()}, false);
            crtFputsFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "fputs", module);
        }
        return crtFputsFn;
    }

    llvm::Function* crtFputc() {
        if (!crtFputcFn) {
            auto* sig = llvm::FunctionType::get(ir.getInt32Ty(), {ir.getInt32Ty(), ptrTy()}, false);
            crtFputcFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "fputc", module);
        }
        return crtFputcFn;
    }

    llvm::Function* crtFgetc() {
        if (!crtFgetcFn) {
            auto* sig = llvm::FunctionType::get(ir.getInt32Ty(), {ptrTy()}, false);
            crtFgetcFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "fgetc", module);
        }
        return crtFgetcFn;
    }

    llvm::Function* crtFflush() {
        if (!crtFflushFn) {
            auto* sig = llvm::FunctionType::get(ir.getInt32Ty(), {ptrTy()}, false);
            crtFflushFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "fflush", module);
        }
        return crtFflushFn;
    }

    llvm::Function* crtExit() {
        if (!crtExitFn) {
            auto* sig = llvm::FunctionType::get(ir.getVoidTy(), {ir.getInt32Ty()}, false);
            crtExitFn = llvm::Function::Create(
                sig, llvm::Function::ExternalLinkage, "_exit", module);
            crtExitFn->addFnAttr(llvm::Attribute::NoReturn);
        }
        return crtExitFn;
    }

    llvm::Function* panicHelper() {
        if (panicHelperFn) return panicHelperFn;
        auto* sig = llvm::FunctionType::get(ir.getVoidTy(), {ptrTy()}, false);
        panicHelperFn = llvm::Function::Create(
            sig, llvm::Function::InternalLinkage, "__yurion.panic", module);
        panicHelperFn->addFnAttr(llvm::Attribute::NoReturn);
        panicHelperFn->addFnAttr(llvm::Attribute::Cold);

        llvm::IRBuilderBase::InsertPointGuard save(ir);
        auto* entry = BasicBlock::Create(module.getContext(), "entry", panicHelperFn);
        ir.SetInsertPoint(entry);
        // Flush stdout before writing stderr and calling _exit(101) so prior
        // buffered output is never lost.
        auto* stdoutStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(1)});
        ir.CreateCall(crtFflush(), {stdoutStream});
        auto* stderrStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(2)});
        ir.CreateCall(crtFputs(), {panicHelperFn->getArg(0), stderrStream});
        ir.CreateCall(crtFflush(), {stderrStream});
        ir.CreateCall(crtExit(), {ir.getInt32(101)});
        ir.CreateUnreachable();
        return panicHelperFn;
    }

    llvm::Function* printBoolHelper() {
        if (printBoolHelperFn) return printBoolHelperFn;
        auto* sig = llvm::FunctionType::get(ir.getVoidTy(), {ir.getInt1Ty(), ir.getInt1Ty()}, false);
        printBoolHelperFn = llvm::Function::Create(
            sig, llvm::Function::InternalLinkage, "__yurion.print.bool", module);

        llvm::IRBuilderBase::InsertPointGuard save(ir);
        auto* entry = BasicBlock::Create(module.getContext(), "entry", printBoolHelperFn);
        auto* emitNl = BasicBlock::Create(module.getContext(), "newline", printBoolHelperFn);
        auto* done = BasicBlock::Create(module.getContext(), "done", printBoolHelperFn);

        ir.SetInsertPoint(entry);
        auto* stdoutStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(1)});
        auto* trueStr = stringLiteralPtr("true", "__yurion.str.true");
        auto* falseStr = stringLiteralPtr("false", "__yurion.str.false");
        auto* chosen = ir.CreateSelect(printBoolHelperFn->getArg(0), trueStr, falseStr);
        ir.CreateCall(crtFputs(), {chosen, stdoutStream});
        ir.CreateCondBr(printBoolHelperFn->getArg(1), emitNl, done);

        ir.SetInsertPoint(emitNl);
        ir.CreateCall(crtFputc(), {ir.getInt32('\n'), stdoutStream});
        ir.CreateBr(done);

        ir.SetInsertPoint(done);
        ir.CreateRetVoid();
        return printBoolHelperFn;
    }

    llvm::Function* printI32Helper() {
        if (printI32HelperFn) return printI32HelperFn;
        auto* sig = llvm::FunctionType::get(ir.getVoidTy(), {ir.getInt32Ty(), ir.getInt1Ty()}, false);
        printI32HelperFn = llvm::Function::Create(
            sig, llvm::Function::InternalLinkage, "__yurion.print.i32", module);

        llvm::IRBuilderBase::InsertPointGuard save(ir);
        auto& ctx = module.getContext();
        auto* entry = BasicBlock::Create(ctx, "entry", printI32HelperFn);
        auto* loop = BasicBlock::Create(ctx, "digits", printI32HelperFn);
        auto* negSign = BasicBlock::Create(ctx, "sign", printI32HelperFn);
        auto* writeOut = BasicBlock::Create(ctx, "write", printI32HelperFn);
        auto* emitNl = BasicBlock::Create(ctx, "newline", printI32HelperFn);
        auto* done = BasicBlock::Create(ctx, "done", printI32HelperFn);

        auto* bufTy = llvm::ArrayType::get(ir.getInt8Ty(), 16);
        ir.SetInsertPoint(entry);
        auto* buf = ir.CreateAlloca(bufTy, nullptr, "buf");
        // Write NUL terminator at buf[15].
        auto* nulPtr = ir.CreateInBoundsGEP(bufTy, buf, {ir.getInt32(0), ir.getInt32(15)});
        ir.CreateStore(ir.getInt8(0), nulPtr);

        auto* val32 = printI32HelperFn->getArg(0);
        auto* isNeg = ir.CreateICmpSLT(val32, ir.getInt32(0));
        auto* val64 = ir.CreateSExt(val32, ir.getInt64Ty());
        auto* magInit = ir.CreateSelect(isNeg, ir.CreateSub(ir.getInt64(0), val64), val64);
        ir.CreateBr(loop);

        ir.SetInsertPoint(loop);
        auto* posPhi = ir.CreatePHI(ir.getInt32Ty(), 2, "pos");
        auto* magPhi = ir.CreatePHI(ir.getInt64Ty(), 2, "mag");
        posPhi->addIncoming(ir.getInt32(15), entry);
        magPhi->addIncoming(magInit, entry);
        auto* nextPos = ir.CreateSub(posPhi, ir.getInt32(1));
        auto* rem = ir.CreateURem(magPhi, ir.getInt64(10));
        auto* quot = ir.CreateUDiv(magPhi, ir.getInt64(10));
        auto* ch = ir.CreateAdd(ir.CreateTrunc(rem, ir.getInt8Ty()), ir.getInt8('0'));
        auto* dst = ir.CreateInBoundsGEP(bufTy, buf, {ir.getInt32(0), nextPos});
        ir.CreateStore(ch, dst);
        posPhi->addIncoming(nextPos, loop);
        magPhi->addIncoming(quot, loop);
        auto* more = ir.CreateICmpNE(quot, ir.getInt64(0));
        ir.CreateCondBr(more, loop, negSign);

        ir.SetInsertPoint(negSign);
        auto* signPos = ir.CreateSub(nextPos, ir.getInt32(1));
        auto* signDst = ir.CreateInBoundsGEP(bufTy, buf, {ir.getInt32(0), signPos});
        auto* startPos = ir.CreateSelect(isNeg, signPos, nextPos);
        auto* writeSign = BasicBlock::Create(ctx, "write.sign", printI32HelperFn);
        ir.CreateCondBr(isNeg, writeSign, writeOut);

        ir.SetInsertPoint(writeSign);
        ir.CreateStore(ir.getInt8('-'), signDst);
        ir.CreateBr(writeOut);

        ir.SetInsertPoint(writeOut);
        auto* startPtr = ir.CreateInBoundsGEP(bufTy, buf, {ir.getInt32(0), startPos});
        auto* stdoutStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(1)});
        ir.CreateCall(crtFputs(), {startPtr, stdoutStream});
        ir.CreateCondBr(printI32HelperFn->getArg(1), emitNl, done);

        ir.SetInsertPoint(emitNl);
        ir.CreateCall(crtFputc(), {ir.getInt32('\n'), stdoutStream});
        ir.CreateBr(done);

        ir.SetInsertPoint(done);
        ir.CreateRetVoid();
        return printI32HelperFn;
    }

    Value* isAsciiWhitespace(Value* ch) {
        auto* isSpace = ir.CreateICmpEQ(ch, ir.getInt32(' '));
        auto* isTab = ir.CreateICmpEQ(ch, ir.getInt32('\t'));
        auto* isLf = ir.CreateICmpEQ(ch, ir.getInt32('\n'));
        auto* isCr = ir.CreateICmpEQ(ch, ir.getInt32('\r'));
        auto* isVt = ir.CreateICmpEQ(ch, ir.getInt32('\v'));
        auto* isFf = ir.CreateICmpEQ(ch, ir.getInt32('\f'));
        return ir.CreateOr(ir.CreateOr(ir.CreateOr(isSpace, isTab), ir.CreateOr(isLf, isCr)),
                           ir.CreateOr(isVt, isFf));
    }

    llvm::Function* readI32Helper() {
        if (readI32HelperFn) return readI32HelperFn;
        auto* sig = llvm::FunctionType::get(ir.getInt32Ty(), {ptrTy()}, false);
        readI32HelperFn = llvm::Function::Create(
            sig, llvm::Function::InternalLinkage, "__yurion.read.i32", module);

        llvm::IRBuilderBase::InsertPointGuard save(ir);
        auto& ctx = module.getContext();
        auto* entry = BasicBlock::Create(ctx, "entry", readI32HelperFn);
        auto* skipWs = BasicBlock::Create(ctx, "skip.ws", readI32HelperFn);
        auto* checkSign = BasicBlock::Create(ctx, "check.sign", readI32HelperFn);
        auto* afterSign = BasicBlock::Create(ctx, "after.sign", readI32HelperFn);
        auto* firstDigit = BasicBlock::Create(ctx, "first.digit", readI32HelperFn);
        auto* digitLoop = BasicBlock::Create(ctx, "digit.loop", readI32HelperFn);
        auto* digitStep = BasicBlock::Create(ctx, "digit.step", readI32HelperFn);
        auto* checkEnd = BasicBlock::Create(ctx, "check.end", readI32HelperFn);
        auto* finish = BasicBlock::Create(ctx, "finish", readI32HelperFn);
        auto* fail = BasicBlock::Create(ctx, "fail", readI32HelperFn);

        // Flush stdout before reading stdin so interactive prompts are visible.
        ir.SetInsertPoint(entry);
        auto* stdoutStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(1)});
        ir.CreateCall(crtFflush(), {stdoutStream});
        auto* stdinStream = ir.CreateCall(crtIobFunc(), {ir.getInt32(0)});
        ir.CreateBr(skipWs);

        ir.SetInsertPoint(skipWs);
        auto* wsCh = ir.CreateCall(crtFgetc(), {stdinStream});
        ir.CreateCondBr(isAsciiWhitespace(wsCh), skipWs, checkSign);

        ir.SetInsertPoint(checkSign);
        auto* isEofFirst = ir.CreateICmpEQ(wsCh, ir.getInt32(-1));
        auto* notEofFirst = BasicBlock::Create(ctx, "not.eof", readI32HelperFn);
        ir.CreateCondBr(isEofFirst, fail, notEofFirst);

        ir.SetInsertPoint(notEofFirst);
        auto* isMinus = ir.CreateICmpEQ(wsCh, ir.getInt32('-'));
        auto* isPlus = ir.CreateICmpEQ(wsCh, ir.getInt32('+'));
        auto* hasSign = ir.CreateOr(isMinus, isPlus);
        ir.CreateCondBr(hasSign, afterSign, firstDigit);

        ir.SetInsertPoint(afterSign);
        auto* postSignCh = ir.CreateCall(crtFgetc(), {stdinStream});
        ir.CreateBr(firstDigit);

        ir.SetInsertPoint(firstDigit);
        auto* firstCh = ir.CreatePHI(ir.getInt32Ty(), 2, "first.ch");
        firstCh->addIncoming(wsCh, notEofFirst);
        firstCh->addIncoming(postSignCh, afterSign);
        auto* negFlag = ir.CreatePHI(ir.getInt1Ty(), 2, "is.neg");
        negFlag->addIncoming(ir.getInt1(false), notEofFirst);
        negFlag->addIncoming(isMinus, afterSign);

        auto* firstDiff = ir.CreateSub(firstCh, ir.getInt32('0'));
        auto* firstIsDigit = ir.CreateICmpULT(firstDiff, ir.getInt32(10));
        auto* limit = ir.CreateSelect(negFlag, ir.getInt64(2147483648ULL), ir.getInt64(2147483647ULL));
        auto* initAcc = ir.CreateZExt(firstDiff, ir.getInt64Ty());
        ir.CreateCondBr(firstIsDigit, digitLoop, fail);

        ir.SetInsertPoint(digitLoop);
        auto* accPhi = ir.CreatePHI(ir.getInt64Ty(), 2, "acc");
        accPhi->addIncoming(initAcc, firstDigit);
        auto* nextCh = ir.CreateCall(crtFgetc(), {stdinStream});
        auto* diff = ir.CreateSub(nextCh, ir.getInt32('0'));
        auto* isDigit = ir.CreateICmpULT(diff, ir.getInt32(10));
        ir.CreateCondBr(isDigit, digitStep, checkEnd);

        ir.SetInsertPoint(digitStep);
        // acc <= 2147483648, so acc * 10 + 9 <= 21474836489 << INT64_MAX (no i64 overflow).
        auto* nextAcc = ir.CreateAdd(ir.CreateMul(accPhi, ir.getInt64(10)),
                                     ir.CreateZExt(diff, ir.getInt64Ty()));
        auto* inRange = ir.CreateICmpULE(nextAcc, limit);
        accPhi->addIncoming(nextAcc, digitStep);
        ir.CreateCondBr(inRange, digitLoop, fail);

        ir.SetInsertPoint(checkEnd);
        auto* endOk = ir.CreateOr(ir.CreateICmpEQ(nextCh, ir.getInt32(-1)),
                                  isAsciiWhitespace(nextCh));
        ir.CreateCondBr(endOk, finish, fail);

        ir.SetInsertPoint(finish);
        auto* signed64 = ir.CreateSelect(negFlag, ir.CreateSub(ir.getInt64(0), accPhi), accPhi);
        ir.CreateRet(ir.CreateTrunc(signed64, ir.getInt32Ty()));

        ir.SetInsertPoint(fail);
        if (options.panicMode == PanicMode::Trap) {
            ir.CreateIntrinsic(llvm::Intrinsic::trap, {});
            ir.CreateUnreachable();
        } else {
            ir.CreateCall(panicHelper(), {readI32HelperFn->getArg(0)});
            ir.CreateUnreachable();
        }
        return readI32HelperFn;
    }

    BasicBlock* panic(PanicKind kind, std::size_t offset) {
        if (options.panicMode == PanicMode::Trap) {
            if (!panicBlock) {
                llvm::IRBuilderBase::InsertPointGuard save(ir);
                panicBlock = block("panic");
                ir.SetInsertPoint(panicBlock);
                ir.CreateIntrinsic(llvm::Intrinsic::trap, {});
                ir.CreateUnreachable();
            }
            return panicBlock;
        }
        llvm::IRBuilderBase::InsertPointGuard save(ir);
        auto* cold = block("panic");
        ir.SetInsertPoint(cold);
        ir.CreateCall(panicHelper(), {panicMessagePtr(kind, offset)});
        ir.CreateUnreachable();
        return cold;
    }

    void guard(Value* valid, PanicKind kind, std::size_t offset) {
        if (!live()) return;
        auto* next = block("checked");
        ir.CreateCondBr(valid, next, panic(kind, offset));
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
        const PanicKind kind = (stmt.kind == ContractStmtKind::Trustme)
                                   ? PanicKind::TrustCheckFailed
                                   : PanicKind::AssertionFailed;
        if (!ordinary && stmt.kind == ContractStmtKind::Assert) {
            auto it = assertions.find(&stmt);
            if (it != assertions.end() && it->second->predicate == stmt.predicate.get()) {
                const auto& ob = *it->second;
                if (ob.status == ObligationStatus::Proven && simpleProof(ob.dependencyOrigins))
                    return;
                if (ob.status == ObligationStatus::AlwaysFails) {
                    jump(panic(kind, stmt.offset));
                    return;
                }
            }
        }
        // Evaluate from the current bindings, never the refined post-contract state.
        guard(expression(*stmt.predicate, true), kind, stmt.offset);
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
                value = binary(compoundOp(assignment->op), read(id), value, safety(stmt), stmt.offset);
            if (live()) ir.CreateStore(value, bindings[id]);
        } else if (auto* step = dynamic_cast<const IncDecStmt*>(&stmt)) {
            const auto id = sema.incDecTargets.at(step);
            auto op = step->op == IncDecOp::PostInc ? BinaryOp::Add : BinaryOp::Sub;
            auto* value = checked(op, read(id), ir.getInt32(1), safety(stmt), stmt.offset);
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
            if (!live()) {
                seal(head);
                return;
            }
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

    Value* checked(BinaryOp op, Value* a, Value* b, SafetyResult proof, std::size_t offset) {
        if (proof == SafetyResult::ProvenFailure) {
            jump(panic(PanicKind::IntegerOverflow, offset));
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
        guard(ir.CreateNot(ir.CreateExtractValue(pair, 1)), PanicKind::IntegerOverflow, offset);
        return ir.CreateExtractValue(pair, 0);
    }

    Value* divide(Value* a, Value* b, bool remainder, std::size_t offset) {
        guard(ir.CreateICmpNE(b, ir.getInt32(0)),
              remainder ? PanicKind::RemainderByZero : PanicKind::DivisionByZero, offset);
        auto* exceptional = ir.CreateAnd(ir.CreateICmpEQ(a, ir.getInt32(0x80000000u)),
                                         ir.CreateICmpEQ(b, ir.getInt32(0xffffffffu)));
        if (!remainder) {
            guard(ir.CreateNot(exceptional), PanicKind::IntegerOverflow, offset);
            return ir.CreateSDiv(a, b);
        }
        // INT_MIN % 1 is zero and never executes the undefined srem INT_MIN, -1.
        auto* divisor = ir.CreateSelect(exceptional, ir.getInt32(1), b);
        return ir.CreateSRem(a, divisor);
    }

    Value* binary(BinaryOp op, Value* a, Value* b, SafetyResult proof, std::size_t offset) {
        switch (op) {
            case BinaryOp::Add:
            case BinaryOp::Sub:
            case BinaryOp::Mul: return checked(op, a, b, proof, offset);
            case BinaryOp::Div:
            case BinaryOp::Mod: return divide(a, b, op == BinaryOp::Mod, offset);
            case BinaryOp::BitAnd: return ir.CreateAnd(a, b);
            case BinaryOp::BitOr: return ir.CreateOr(a, b);
            case BinaryOp::BitXor: return ir.CreateXor(a, b);
            case BinaryOp::Shl:
            case BinaryOp::Shr:
                guard(ir.CreateICmpULT(b, ir.getInt32(32)), PanicKind::InvalidShift, offset);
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
            case BinaryOp::Ne: return binary(op, a, b, SafetyResult::Unknown, offset);
            default: throw CodegenDiagnostic{"unsupported mathematical operator", offset};
        }
    }

    template <typename EmitRight>
    Value* shortCircuit(Value* left, bool isOr, EmitRight emitRight) {
        if (!live()) return nullptr;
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
                           : binary(expr.ops[i], left, right, SafetyResult::Unknown, expr.offset);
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
        // Predecessors are final except for open loop headers. Walk the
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
                    // A value created outside the loop may first be
                    // demanded inside it. Complete its backedge at seal().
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
        if (!live() && !join) return nullptr;
        if (join) {
            auto* tail = ir.GetInsertBlock();
            jump(join);
            ir.SetInsertPoint(join);
            if (tail) {
                auto* phi = ir.CreatePHI(memo.type, 2);
                phi->addIncoming(prior.value, from);
                phi->addIncoming(value, tail);
                value = phi;
            } else value = prior.value;
        }
        memo.values[ir.GetInsertBlock()] = {value};
        return value;
    }

    void account(std::size_t offset) {
        if (++expanded > 100000)
            throw CodegenDiagnostic{"Code expansion exceeds 100000 nodes", offset};
    }

    Value* request(Instance& frame, ComputationId id, bool persistent = false) {
        if (!live()) return nullptr;
        const auto& n = graph.nodes.at(id);
        if (auto it = frame.eager.find(id); it != frame.eager.end()) return it->second;
        if (frame.iteration && frame.region == n.region) {
            auto c = std::optional<ControlId>{n.control};
            while (c && !graph.controls[*c].loop) c = graph.controls[*c].parent;
            if (!c || graph.controls[*c].loop != frame.iteration)
                return request(*frame.caller, id, true);
        }
        if (frame.region != n.region) {
            if (!frame.caller) throw CodegenDiagnostic{"missing Code capture"};
            return request(*frame.caller, id, persistent || frame.iteration.has_value());
        }
        if (frame.region == ordinary) {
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
            return request(*frame.caller, frame.call->actualForParameter.at(id), persistent);
        if (n.kind == ComputationKind::Binding) return request(frame, n.inputs.front(), persistent);
        if (n.kind == ComputationKind::Constant) {
            account(n.expr ? n.expr->offset : 0);
            return compute(frame, id);
        }
        if (n.kind == ComputationKind::LoopExit) {
            const auto& l = graph.loops[*n.loop];
            // An invariant condition can only exit before the first update.
            if (l.condition && l.plan.schedule == LoopSchedule::Control && !l.plan.testHeader)
                return request(frame, n.alternatives.front().value, persistent);
            throw CodegenDiagnostic{"unavailable Code loop output", l.statement->offset};
        }
        if (n.kind == ComputationKind::LoopHeader && n.alternatives.size() == 1)
            return request(frame, n.alternatives.front().value);
        auto& memo = frame.cache.try_emplace(id, Memo{frame.start, type(n.type)}).first->second;
        return reuse(memo, [&] {
            account(n.expr ? n.expr->offset : n.stmt ? n.stmt->offset : 0);
            return compute(frame, id);
        }, persistent);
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
                if (auto* step = dynamic_cast<const IncDecStmt*>(n.stmt)) {
                    auto* old = input(0);
                    if (!live()) return nullptr;
                    return checked(step->op == IncDecOp::PostInc ? BinaryOp::Add : BinaryOp::Sub,
                                   old, ir.getInt32(1), dynamic, step->offset);
                }
                const auto& u = static_cast<const UnaryExpr&>(*n.expr);
                if (u.op == UnaryOp::Minus)
                    if (auto* num = dynamic_cast<const IntegerExpr*>(u.operand.get()))
                        return literal(*num, false, true);
                auto* x = input(0);
                if (!live()) return nullptr;
                if (u.op == UnaryOp::Plus) return x;
                if (u.op == UnaryOp::Minus)
                    return checked(BinaryOp::Sub, ir.getInt32(0), x, dynamic, u.offset);
                return ir.CreateNot(x);
            }
            case K::Binary:
            case K::Comparison: {
                auto op = n.comparison ? *n.comparison :
                    n.stmt ? compoundOp(static_cast<const AssignStmt*>(n.stmt)->op)
                           : static_cast<const BinaryExpr*>(n.expr)->op;
                const std::size_t off = n.stmt ? n.stmt->offset : (n.expr ? n.expr->offset : 0);
                auto* left = input(0);
                auto* right = input(1);
                if (!live()) return nullptr;
                return binary(op, left, right, dynamic, off);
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
                if (!live()) return nullptr;
                return intervalValues(static_cast<const RangeExpr&>(*range), value, lo, hi, false, clamp);
            }
            case K::Merge: {
                auto* test = request(frame, *n.selector);
                if (!live()) return nullptr;
                return selectVersion(test,
                    [&] { return request(frame, n.alternatives.at(0).value); },
                    [&] { return request(frame, n.alternatives.at(1).value); });
            }
            case K::CodeBlock:
            case K::Call: return expand(frame, id);
            default: throw CodegenDiagnostic{"unsupported demanded Code computation",
                                              n.stmt ? n.stmt->offset : 0};
        }
    }

    // The iteration frame owns only values created in this dynamic iteration.
    // Captures live in the enclosing frame, including across open backedges.
    Value* iterate(Instance& parent, LoopId id, Value* begin, Value* limit,
                   const LoopCarriedValue* carried, Value* seed) {
        const auto& l = graph.loops[id];
        auto* entry = ir.GetInsertBlock();
        auto* head = block("code.head");
        headers.emplace(head, Header{entry});
        jump(head);
        ir.SetInsertPoint(head);
        Instance iter{parent.region, head, &parent};
        iter.iteration = id;
        llvm::PHINode* index = nullptr;
        llvm::PHINode* state = nullptr;
        if (begin) {
            index = ir.CreatePHI(ir.getInt64Ty(), 2, "index");
            index->addIncoming(begin, entry);
        }
        if (carried) {
            state = ir.CreatePHI(seed->getType(), 2, "carried");
            state->addIncoming(seed, entry);
            iter.eager[carried->header] = state;
        }
        BasicBlock* exit = nullptr;
        if (l.kind != LoopKind::Infinite) {
            auto* test = index ? ir.CreateICmpSLT(index, limit) : request(iter, *l.condition);
            if (!live()) {
                seal(head);
                return nullptr;
            }
            auto* body = block("code.body");
            exit = block("code.exit");
            ir.CreateCondBr(test, body, exit);
            ir.SetInsertPoint(body);
        }
        if (index && graph.demanded.nodes[*l.index])
            iter.eager[*l.index] = ir.CreateTrunc(index, ir.getInt32Ty());
        flow(iter, l.body);
        if (live() && carried) {
            auto update = l.plan.schedule == LoopSchedule::Fold ? *l.plan.update : *carried->backedge;
            auto* next = request(iter, update);
            if (live()) state->addIncoming(next, ir.GetInsertBlock());
        }
        if (live() && index)
            index->addIncoming(ir.CreateAdd(index, ir.getInt64(1)), ir.GetInsertBlock());
        jump(head);
        seal(head);
        if (exit) ir.SetInsertPoint(exit);
        return state;
    }

    // Split only where the selected version changes. Terminating arms
    // contribute no incoming edge to the result.
    template<class Yes, class No>
    Value* selectVersion(Value* test, Yes yes, No no) {
        auto* take = block("version.take");
        auto* skip = block("version.skip");
        auto* done = block("version.done");
        ir.CreateCondBr(test, take, skip);
        ir.SetInsertPoint(take);
        auto* a = yes();
        auto* left = ir.GetInsertBlock();
        jump(done);
        ir.SetInsertPoint(skip);
        auto* b = no();
        auto* right = ir.GetInsertBlock();
        jump(done);
        if (!left && !right) {
            done->eraseFromParent();
            return nullptr;
        }
        ir.SetInsertPoint(done);
        if (!left) return b;
        if (!right) return a;
        auto* result = ir.CreatePHI(a->getType(), 2, "selected");
        result->addIncoming(a, left);
        result->addIncoming(b, right);
        return result;
    }

    Value* history(Instance& frame, LoopId id, Value* begin, Value* limit, std::size_t distance) {
        const auto& l = graph.loops[id];
        const auto& p = l.plan;
        const auto& c = l.carried[p.history[distance]];
        account(l.statement->offset);
        if (distance + 1 < p.history.size() || p.schedule == LoopSchedule::Select) {
            return selectVersion(ir.CreateICmpSLT(begin, limit), [&]() -> Value* {
                auto* last = ir.CreateSub(limit, ir.getInt64(1));
                if (distance + 1 < p.history.size())
                    return history(frame, id, begin, last, distance + 1);
                Instance iter{frame.region, ir.GetInsertBlock(), &frame};
                iter.iteration = id;
                if (graph.demanded.nodes[*l.index])
                    iter.eager[*l.index] = ir.CreateTrunc(last, ir.getInt32Ty());
                return request(iter, *p.update);
            }, [&] { return request(frame, c.entry); });
        }
        Value* seed = nullptr;
        if (p.resetIndex) {
            Instance reset{frame.region, ir.GetInsertBlock(), &frame};
            reset.iteration = id;
            auto* k = request(reset, *p.resetIndex);
            reset.eager[*l.index] = k;
            auto* wide = ir.CreateSExt(k, ir.getInt64Ty());
            auto* hit = ir.CreateAnd(ir.CreateICmpSLE(begin, wide), ir.CreateICmpSLT(wide, limit));
            begin = ir.CreateSelect(hit, ir.CreateAdd(wide, ir.getInt64(1)), begin);
            seed = selectVersion(hit, [&] { return request(reset, *p.resetValue); },
                                      [&] { return request(frame, c.entry); });
        } else seed = request(frame, c.entry);
        return live() ? iterate(frame, id, begin, limit, &c, seed) : nullptr;
    }

    void codeLoop(Instance& frame, LoopId id) {
        const auto& l = graph.loops[id];
        const auto& p = l.plan;
        account(l.statement->offset);
        if (p.schedule == LoopSchedule::Skip)
            throw CodegenDiagnostic{"missing Code loop plan", l.statement->offset};
        Value* begin = nullptr;
        Value* limit = nullptr;
        if (l.index) {
            auto* lo = request(frame, *l.start);
            auto* hi = request(frame, *l.end);
            if (!live()) return;
            begin = ir.CreateSExt(lo, ir.getInt64Ty());
            limit = ir.CreateSExt(hi, ir.getInt64Ty());
            if (l.kind == LoopKind::Inclusive) limit = ir.CreateAdd(limit, ir.getInt64(1));
        }
        if (p.schedule != LoopSchedule::Control) {
            auto* value = history(frame, id, begin, limit, 0);
            if (live()) frame.eager[l.carried[p.history.front()].output] = value;
            return;
        }
        const LoopCarriedValue* carried = nullptr;
        for (const auto& c : l.carried)
            if (c.header == p.testHeader) carried = &c;
        auto* seed = carried ? request(frame, carried->entry) : nullptr;
        if (!live()) return;
        auto* final = iterate(frame, id, begin, limit, carried, seed);
        if (live() && carried) frame.eager[carried->output] = final;
    }

    void flow(Instance& frame, ControlId id) {
        const auto& control = graph.controls[id];
        for (const auto& step : control.steps) {
            if (!step.requiredOnReach && (step.kind != StepKind::Loop ||
                graph.loops[step.index].plan.schedule == LoopSchedule::Skip)) continue;
            switch (step.kind) {
                case StepKind::Check: {
                    const auto& ob = graph.obligations.at(step.index);
                    const std::size_t off = ob.statement ? ob.statement->offset : ob.predicate->offset;
                    const PanicKind kind = (ob.kind == ObligationKind::TrustmeCheck)
                                               ? PanicKind::TrustCheckFailed
                                               : PanicKind::AssertionFailed;
                    account(ob.predicate->offset);
                    auto* saved = predicateOwner;
                    predicateOwner = &frame;
                    // Exact predicate arithmetic; names request checked versions.
                    auto* valid = expression(*ob.predicate, true);
                    predicateOwner = saved;
                    guard(valid, kind, off);
                    break;
                }
                case StepKind::Return: {
                    const auto& path = graph.regions[frame.region].returns.at(step.index);
                    account(path.statement->offset);
                    auto* result = request(frame, *path.value);
                    if (!live()) return;
                    auto* owner = &frame;
                    while (owner->iteration) owner = owner->caller;
                    owner->returns.emplace_back(ir.GetInsertBlock(), result);
                    jump(owner->exit);
                    return;
                }
                case StepKind::Branch: {
                    auto* test = request(frame, *graph.controls[step.index].condition);
                    if (!live()) return;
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
                    codeLoop(frame, step.index);
                    break;
                case StepKind::Eager:
                    throw CodegenDiagnostic{"unexpected ordinary step inside Code"};
            }
            if (!live()) return;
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
            if (frame.returns.empty() && !live()) {
                frame.exit->eraseFromParent();
                --depth;
                return nullptr;
            }
            if (live())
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
                return checked(BinaryOp::Sub, ir.getInt32(0), value, safety(expr), expr.offset);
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
            return exact ? math(bin->op, a, b, expr.offset)
                         : binary(bin->op, a, b, safety(expr), expr.offset);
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
            if (const auto ioIt = sema.builtinIos.find(call); ioIt != sema.builtinIos.end()) {
                if (exact) throw CodegenDiagnostic{"unsupported IO call in contract", expr.offset};
                switch (ioIt->second) {
                    case BuiltinIoKind::PrintI32:
                    case BuiltinIoKind::PrintlnI32: {
                        auto* v = expression(*call->args.front());
                        if (!live()) return nullptr;
                        return ir.CreateCall(
                            printI32Helper(),
                            {v, ir.getInt1(ioIt->second == BuiltinIoKind::PrintlnI32)});
                    }
                    case BuiltinIoKind::PrintBool:
                    case BuiltinIoKind::PrintlnBool: {
                        auto* v = expression(*call->args.front());
                        if (!live()) return nullptr;
                        return ir.CreateCall(
                            printBoolHelper(),
                            {v, ir.getInt1(ioIt->second == BuiltinIoKind::PrintlnBool)});
                    }
                    case BuiltinIoKind::ReadI32: {
                        Value* msg = (options.panicMode == PanicMode::Report)
                                         ? panicMessagePtr(PanicKind::InvalidI32Input, call->offset)
                                         : llvm::ConstantPointerNull::get(ptrTy());
                        return ir.CreateCall(readI32Helper(), {msg});
                    }
                }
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
                         CodegenOptions options, const CodeDemandResult* precomputedDemand) {
    CodegenResult result;
    try {
        if (!parsed.ok()) throw CodegenDiagnostic{parsed.error->message, parsed.error->offset};
        if (!sema.ok())
            throw CodegenDiagnostic{sema.errors.front().message, sema.errors.front().offset};
        for (const auto& diag : facts.diagnostics) {
            if (diag.kind == FactDiagnosticKind::Error)
                throw CodegenDiagnostic{diag.message, diag.offset};
        }
        std::optional<CodeDemandResult> ownedDemand;
        const CodeDemandResult* demandPtr = nullptr;
        if (precomputedDemand && precomputedDemand->graph &&
            precomputedDemand->graph->checkTrust == options.checkTrust) {
            demandPtr = precomputedDemand;
        } else {
            ownedDemand = analyzeCodeDemand(parsed, sema, facts, {options.checkTrust});
            demandPtr = &*ownedDemand;
        }
        const CodeDemandResult& demand = *demandPtr;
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
