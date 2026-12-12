#include "sema.hpp"

#include <cstddef>
#include <cstdint>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace yurion {

namespace {

constexpr std::uint64_t kMaxI32Magnitude = 2147483647ULL;
constexpr std::uint64_t kMinI32Magnitude = 2147483648ULL;

enum class BindingKind {
    Let,
    Var,
    Const,
    Param,
    LoopVar,
};

struct Symbol {
    Type type = Type::Error;
    BindingKind kind = BindingKind::Let;
};

struct FunctionSignature {
    std::vector<Type> paramTypes;
    Type returnType = Type::Error;
};

bool isPlannedUnsupportedType(std::string_view name) {
    return name == "i8" || name == "i16" || name == "i64" ||
           name == "u8" || name == "u16" || name == "u32" || name == "u64" ||
           name == "isize" || name == "usize" ||
           name == "f32" || name == "f64";
}

bool parseDecimalMagnitude(std::string_view raw, std::uint64_t limit, std::uint64_t& out) {
    std::uint64_t value = 0;
    for (const char ch : raw) {
        if (ch < '0' || ch > '9') {
            return false;
        }
        const std::uint64_t digit = static_cast<std::uint64_t>(ch - '0');
        if (value > (limit - digit) / 10ULL) {
            return false;
        }
        value = value * 10ULL + digit;
    }
    out = value;
    return true;
}

class SemanticAnalyzer {
public:
    SemaResult run(const Program& program) {
        collectFunctionSignatures(program);
        for (const FunctionDecl& fn : program.functions) {
            analyzeFunctionBody(fn);
        }
        return std::move(result_);
    }

private:
    void addError(std::string message, std::size_t offset) {
        result_.errors.push_back(SemaError{std::move(message), offset});
    }

    Type resolveType(std::string_view name, std::size_t offset) {
        if (name == "i32") return Type::I32;
        if (name == "bool") return Type::Bool;
        if (name == "void") return Type::Void;
        if (isPlannedUnsupportedType(name)) {
            addError("type '" + std::string(name) + "' is not supported yet", offset);
            return Type::Error;
        }
        addError("unknown type '" + std::string(name) + "'", offset);
        return Type::Error;
    }

    void pushScope() {
        scopes_.emplace_back();
    }

    void popScope() {
        scopes_.pop_back();
    }

    const Symbol* lookupSymbol(std::string_view name) const {
        for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
            const auto found = it->find(name);
            if (found != it->end()) {
                return &found->second;
            }
        }
        return nullptr;
    }

    bool declareInCurrentScope(std::string_view name, Symbol sym, std::size_t offset) {
        auto& current = scopes_.back();
        if (current.find(name) != current.end()) {
            addError("duplicate declaration of '" + std::string(name) + "' in the same scope", offset);
            return false;
        }
        current.emplace(name, sym);
        return true;
    }

    void collectFunctionSignatures(const Program& program) {
        for (const FunctionDecl& fn : program.functions) {
            const Type retType = resolveType(fn.returnTypeName, fn.returnTypeOffset);

            std::vector<Type> paramTypes;
            paramTypes.reserve(fn.params.size());
            std::unordered_map<std::string_view, std::size_t> seenParams;

            for (const Parameter& param : fn.params) {
                if (!seenParams.emplace(param.name, param.offset).second) {
                    addError("duplicate parameter name '" + std::string(param.name) + "'", param.offset);
                }

                Type pType = resolveType(param.typeName, param.typeOffset);
                if (pType == Type::Void) {
                    addError("parameter '" + std::string(param.name) + "' cannot have type 'void'",
                             param.typeOffset);
                    pType = Type::Error;
                }
                paramTypes.push_back(pType);
            }

            if (functions_.find(fn.name) != functions_.end()) {
                addError("duplicate function declaration '" + std::string(fn.name) + "'", fn.offset);
                continue;
            }

            functions_.emplace(fn.name, FunctionSignature{std::move(paramTypes), retType});
        }
    }

    void analyzeFunctionBody(const FunctionDecl& fn) {
        const auto sigIt = functions_.find(fn.name);
        currentReturnType_ =
            sigIt != functions_.end() ? sigIt->second.returnType : Type::Error;

        // Function parameters and the outermost function body share a single scope.
        pushScope();

        for (std::size_t i = 0; i < fn.params.size(); ++i) {
            const Parameter& param = fn.params[i];
            const Type pType = (sigIt != functions_.end() && i < sigIt->second.paramTypes.size())
                                   ? sigIt->second.paramTypes[i]
                                   : Type::Error;
            auto& topScope = scopes_.back();
            if (topScope.find(param.name) == topScope.end()) {
                topScope.emplace(param.name, Symbol{pType, BindingKind::Param});
            }
        }

        if (fn.body) {
            for (const auto& stmt : fn.body->statements) {
                analyzeStmt(*stmt);
            }

            if (currentReturnType_ != Type::Void && currentReturnType_ != Type::Error) {
                if (!guaranteedReturns(*fn.body)) {
                    addError("non-void function '" + std::string(fn.name) +
                                 "' does not return a value on all control paths",
                             fn.offset);
                }
            }
        }

        popScope();
    }

    void analyzeBlockInNewScope(const BlockStmt& block) {
        pushScope();
        for (const auto& stmt : block.statements) {
            analyzeStmt(*stmt);
        }
        popScope();
    }

    void analyzeStmt(const Stmt& stmt) {
        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            analyzeBlockInNewScope(*block);
            return;
        }
        if (const auto* varDecl = dynamic_cast<const VarDeclStmt*>(&stmt)) {
            analyzeVarDecl(*varDecl);
            return;
        }
        if (const auto* assign = dynamic_cast<const AssignStmt*>(&stmt)) {
            analyzeAssign(*assign);
            return;
        }
        if (const auto* incDec = dynamic_cast<const IncDecStmt*>(&stmt)) {
            analyzeIncDec(*incDec);
            return;
        }
        if (const auto* ret = dynamic_cast<const ReturnStmt*>(&stmt)) {
            analyzeReturn(*ret);
            return;
        }
        if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            analyzeIf(*ifStmt);
            return;
        }
        if (const auto* forCond = dynamic_cast<const ForCondStmt*>(&stmt)) {
            analyzeForCond(*forCond);
            return;
        }
        if (const auto* forIn = dynamic_cast<const ForInStmt*>(&stmt)) {
            analyzeForIn(*forIn);
            return;
        }
        if (const auto* forInf = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            analyzeBlockInNewScope(*forInf->body);
            return;
        }
        if (const auto* callStmt = dynamic_cast<const CallStmt*>(&stmt)) {
            (void)analyzeCallExpr(*callStmt->call);
            return;
        }
    }

    void analyzeVarDecl(const VarDeclStmt& decl) {
        // Analyze initializer BEFORE declaring `decl.name` in the current scope so
        // `let x = x;` resolves to an outer binding (or errors if none exists).
        Type initType = Type::Error;
        if (decl.kind == VarDeclKind::Const) {
            initType = analyzeConstInitializer(*decl.initializer);
        } else {
            initType = analyzeExpr(*decl.initializer);
        }

        Type declaredType = Type::Error;
        if (!decl.typeName.empty()) {
            declaredType = resolveType(decl.typeName, decl.typeOffset);
            if (declaredType == Type::Void) {
                addError("variable '" + std::string(decl.name) + "' cannot have type 'void'",
                         decl.typeOffset);
                declaredType = Type::Error;
            }
        }

        Type finalType = Type::Error;
        if (!decl.typeName.empty()) {
            finalType = declaredType;
            if (declaredType != Type::Error && initType != Type::Error && declaredType != initType) {
                addError("type mismatch in initialization of '" + std::string(decl.name) +
                             "': expected '" + std::string(typeName(declaredType)) +
                             "', got '" + std::string(typeName(initType)) + "'",
                         decl.initializer->offset);
            }
        } else {
            if (initType == Type::Void) {
                addError("cannot infer type of '" + std::string(decl.name) +
                             "' from 'void' expression",
                         decl.initializer->offset);
            } else {
                finalType = initType;
            }
        }

        BindingKind bindKind = BindingKind::Let;
        if (decl.kind == VarDeclKind::Var) {
            bindKind = BindingKind::Var;
        } else if (decl.kind == VarDeclKind::Const) {
            bindKind = BindingKind::Const;
        }

        declareInCurrentScope(decl.name, Symbol{finalType, bindKind}, decl.offset);
    }

    Type analyzeConstInitializer(const Expr& expr) {
        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            return analyzeIntegerLiteral(*intExpr, false);
        }
        if (const auto* boolExpr = dynamic_cast<const BoolExpr*>(&expr)) {
            (void)boolExpr;
            return Type::Bool;
        }
        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&expr)) {
            if (unary->op == UnaryOp::Minus) {
                if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(unary->operand.get())) {
                    return analyzeIntegerLiteral(*intExpr, true);
                }
            }
            addError("compile-time constant expression evaluation is not supported yet", expr.offset);
            return Type::Error;
        }
        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            const Symbol* sym = lookupSymbol(nameExpr->name);
            if (!sym) {
                addError("use of undeclared identifier '" + std::string(nameExpr->name) + "'",
                         nameExpr->offset);
                return Type::Error;
            }
            if (sym->kind != BindingKind::Const) {
                addError("const initializer cannot reference non-const binding '" +
                             std::string(nameExpr->name) + "'",
                         nameExpr->offset);
                return Type::Error;
            }
            return sym->type;
        }
        if (dynamic_cast<const BinaryExpr*>(&expr) != nullptr) {
            addError("compile-time constant expression evaluation is not supported yet", expr.offset);
            return Type::Error;
        }
        addError("const initializer must be a compile-time constant", expr.offset);
        return Type::Error;
    }

    void analyzeAssign(const AssignStmt& stmt) {
        const Symbol* sym = lookupSymbol(stmt.target);
        const Type rhsType = analyzeExpr(*stmt.value);

        if (!sym) {
            addError("assignment to undeclared identifier '" + std::string(stmt.target) + "'",
                     stmt.offset);
            return;
        }

        if (sym->kind != BindingKind::Var) {
            switch (sym->kind) {
                case BindingKind::Let:
                    addError("cannot assign to immutable 'let' binding '" +
                                 std::string(stmt.target) + "'",
                             stmt.offset);
                    break;
                case BindingKind::Const:
                    addError("cannot assign to 'const' binding '" + std::string(stmt.target) + "'",
                             stmt.offset);
                    break;
                case BindingKind::Param:
                    addError("cannot assign to function parameter '" +
                                 std::string(stmt.target) + "'",
                             stmt.offset);
                    break;
                case BindingKind::LoopVar:
                    addError("cannot assign to loop variable '" + std::string(stmt.target) + "'",
                             stmt.offset);
                    break;
                case BindingKind::Var:
                    break;
            }
            return;
        }

        if (sym->type == Type::Error || rhsType == Type::Error) {
            return;
        }

        if (stmt.op == AssignOp::Assign) {
            if (sym->type != rhsType) {
                addError("type mismatch in assignment to '" + std::string(stmt.target) +
                             "': expected '" + std::string(typeName(sym->type)) +
                             "', got '" + std::string(typeName(rhsType)) + "'",
                         stmt.offset);
            }
            return;
        }

        // All compound assignments (+=, -=, *=, /=, %=, &=, |=, ^=, <<=, >>=) require i32.
        if (sym->type != Type::I32 || rhsType != Type::I32) {
            addError("compound assignment requires 'i32' operands", stmt.offset);
        }
    }

    void analyzeIncDec(const IncDecStmt& stmt) {
        const Symbol* sym = lookupSymbol(stmt.target);
        if (!sym) {
            addError("increment/decrement of undeclared identifier '" +
                         std::string(stmt.target) + "'",
                     stmt.offset);
            return;
        }
        if (sym->kind != BindingKind::Var) {
            addError("cannot modify immutable binding '" + std::string(stmt.target) +
                         "' with ++/--",
                     stmt.offset);
            return;
        }
        if (sym->type != Type::Error && sym->type != Type::I32) {
            addError("++/-- requires mutable 'i32' variable, got '" +
                         std::string(typeName(sym->type)) + "'",
                     stmt.offset);
        }
    }

    void analyzeReturn(const ReturnStmt& stmt) {
        if (currentReturnType_ == Type::Void) {
            if (stmt.value) {
                (void)analyzeExpr(*stmt.value);
                addError("void function cannot return a value", stmt.value->offset);
            }
            return;
        }

        if (!stmt.value) {
            if (currentReturnType_ != Type::Error) {
                addError("non-void function must return a value of type '" +
                             std::string(typeName(currentReturnType_)) + "'",
                         stmt.offset);
            }
            return;
        }

        const Type valType = analyzeExpr(*stmt.value);
        if (currentReturnType_ != Type::Error && valType != Type::Error &&
            valType != currentReturnType_) {
            addError("return type mismatch: expected '" +
                         std::string(typeName(currentReturnType_)) +
                         "', got '" + std::string(typeName(valType)) + "'",
                     stmt.value->offset);
        }
    }

    void analyzeIf(const IfStmt& stmt) {
        const Type condType = analyzeExpr(*stmt.condition);
        if (condType != Type::Error && condType != Type::Bool) {
            addError("if condition must have type 'bool', got '" +
                         std::string(typeName(condType)) + "'",
                     stmt.condition->offset);
        }

        analyzeBlockInNewScope(*stmt.thenBranch);

        if (stmt.elseBranch) {
            analyzeStmt(*stmt.elseBranch);
        }
    }

    void analyzeForCond(const ForCondStmt& stmt) {
        const Type condType = analyzeExpr(*stmt.condition);
        if (condType != Type::Error && condType != Type::Bool) {
            addError("for condition must have type 'bool', got '" +
                         std::string(typeName(condType)) + "'",
                     stmt.condition->offset);
        }
        analyzeBlockInNewScope(*stmt.body);
    }

    void analyzeForIn(const ForInStmt& stmt) {
        // Evaluate iterable in the enclosing scope before introducing the loop variable.
        if (const auto* range = dynamic_cast<const RangeExpr*>(stmt.iterable.get())) {
            const Type startType = analyzeExpr(*range->start);
            const Type endType = analyzeExpr(*range->end);
            if (startType != Type::Error && startType != Type::I32) {
                addError("range start must have type 'i32', got '" +
                             std::string(typeName(startType)) + "'",
                         range->start->offset);
            }
            if (endType != Type::Error && endType != Type::I32) {
                addError("range end must have type 'i32', got '" +
                             std::string(typeName(endType)) + "'",
                         range->end->offset);
            }
        } else {
            addError("non-range iterable in for-in loop is not supported yet",
                     stmt.iterable->offset);
        }

        pushScope();
        declareInCurrentScope(stmt.varName, Symbol{Type::I32, BindingKind::LoopVar}, stmt.varOffset);
        for (const auto& bodyStmt : stmt.body->statements) {
            analyzeStmt(*bodyStmt);
        }
        popScope();
    }

    Type analyzeIntegerLiteral(const IntegerExpr& expr, bool isNegated) {
        std::uint64_t magnitude = 0;
        const std::uint64_t limit = isNegated ? kMinI32Magnitude : kMaxI32Magnitude;
        if (!parseDecimalMagnitude(expr.rawText, limit, magnitude)) {
            addError("integer literal out of i32 range", expr.offset);
            return Type::Error;
        }
        return Type::I32;
    }

    Type analyzeExpr(const Expr& expr) {
        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            return analyzeIntegerLiteral(*intExpr, false);
        }
        if (dynamic_cast<const BoolExpr*>(&expr) != nullptr) {
            return Type::Bool;
        }
        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            const Symbol* sym = lookupSymbol(nameExpr->name);
            if (!sym) {
                addError("use of undeclared identifier '" + std::string(nameExpr->name) + "'",
                         nameExpr->offset);
                return Type::Error;
            }
            return sym->type;
        }
        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&expr)) {
            return analyzeUnaryExpr(*unary);
        }
        if (const auto* binary = dynamic_cast<const BinaryExpr*>(&expr)) {
            return analyzeBinaryExpr(*binary);
        }
        if (const auto* call = dynamic_cast<const CallExpr*>(&expr)) {
            return analyzeCallExpr(*call);
        }
        addError("unsupported expression", expr.offset);
        return Type::Error;
    }

    Type analyzeUnaryExpr(const UnaryExpr& expr) {
        if (expr.op == UnaryOp::Minus) {
            if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(expr.operand.get())) {
                return analyzeIntegerLiteral(*intExpr, true);
            }
        }

        const Type operandType = analyzeExpr(*expr.operand);
        if (operandType == Type::Error) {
            return Type::Error;
        }

        switch (expr.op) {
            case UnaryOp::Plus:
            case UnaryOp::Minus:
            case UnaryOp::BitNot:
                if (operandType != Type::I32) {
                    addError("unary arithmetic/bitwise operator requires 'i32', got '" +
                                 std::string(typeName(operandType)) + "'",
                             expr.offset);
                    return Type::Error;
                }
                return Type::I32;

            case UnaryOp::LogicalNot:
                if (operandType != Type::Bool) {
                    addError("logical '!' requires 'bool', got '" +
                                 std::string(typeName(operandType)) + "'",
                             expr.offset);
                    return Type::Error;
                }
                return Type::Bool;
        }
        return Type::Error;
    }

    Type analyzeBinaryExpr(const BinaryExpr& expr) {
        const Type lhs = analyzeExpr(*expr.left);
        const Type rhs = analyzeExpr(*expr.right);
        if (lhs == Type::Error || rhs == Type::Error) {
            return Type::Error;
        }

        switch (expr.op) {
            case BinaryOp::Mul:
            case BinaryOp::Div:
            case BinaryOp::Mod:
            case BinaryOp::Add:
            case BinaryOp::Sub:
            case BinaryOp::Shl:
            case BinaryOp::Shr:
            case BinaryOp::BitAnd:
            case BinaryOp::BitXor:
            case BinaryOp::BitOr:
                if (lhs != Type::I32 || rhs != Type::I32) {
                    addError("arithmetic/bitwise binary operator requires 'i32' operands", expr.offset);
                    return Type::Error;
                }
                return Type::I32;

            case BinaryOp::Lt:
            case BinaryOp::Le:
            case BinaryOp::Gt:
            case BinaryOp::Ge:
                if (lhs != Type::I32 || rhs != Type::I32) {
                    addError("relational comparison requires 'i32' operands", expr.offset);
                    return Type::Error;
                }
                return Type::Bool;

            case BinaryOp::Eq:
            case BinaryOp::Ne:
                if (lhs == Type::Void || rhs == Type::Void || lhs != rhs) {
                    addError("equality comparison requires matching 'i32' or 'bool' operands",
                             expr.offset);
                    return Type::Error;
                }
                return Type::Bool;

            case BinaryOp::LogicalAnd:
            case BinaryOp::LogicalOr:
                if (lhs != Type::Bool || rhs != Type::Bool) {
                    addError("logical operator requires 'bool' operands", expr.offset);
                    return Type::Error;
                }
                return Type::Bool;
        }
        return Type::Error;
    }

    Type analyzeCallExpr(const CallExpr& call) {
        const auto it = functions_.find(call.callee);
        if (it == functions_.end()) {
            addError("call to undeclared function '" + std::string(call.callee) + "'", call.offset);
            for (const auto& arg : call.args) {
                (void)analyzeExpr(*arg);
            }
            return Type::Error;
        }

        const FunctionSignature& sig = it->second;
        if (call.args.size() != sig.paramTypes.size()) {
            addError("function '" + std::string(call.callee) + "' expects " +
                         std::to_string(sig.paramTypes.size()) + " argument(s), got " +
                         std::to_string(call.args.size()),
                     call.offset);
        }

        const std::size_t count =
            call.args.size() < sig.paramTypes.size() ? call.args.size() : sig.paramTypes.size();
        for (std::size_t i = 0; i < call.args.size(); ++i) {
            const Type argType = analyzeExpr(*call.args[i]);
            if (i < count && argType != Type::Error && sig.paramTypes[i] != Type::Error &&
                argType != sig.paramTypes[i]) {
                addError("argument " + std::to_string(i + 1) + " of '" + std::string(call.callee) +
                             "' expects '" + std::string(typeName(sig.paramTypes[i])) +
                             "', got '" + std::string(typeName(argType)) + "'",
                         call.args[i]->offset);
            }
        }

        return sig.returnType;
    }

    bool guaranteedReturns(const Stmt& stmt) const {
        if (dynamic_cast<const ReturnStmt*>(&stmt) != nullptr) {
            return true;
        }
        if (const auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& child : block->statements) {
                if (guaranteedReturns(*child)) {
                    return true;
                }
            }
            return false;
        }
        if (const auto* ifStmt = dynamic_cast<const IfStmt*>(&stmt)) {
            return ifStmt->elseBranch != nullptr &&
                   guaranteedReturns(*ifStmt->thenBranch) &&
                   guaranteedReturns(*ifStmt->elseBranch);
        }
        if (dynamic_cast<const ForInfiniteStmt*>(&stmt) != nullptr) {
            // Without break/exit in this phase, an infinite loop never falls through.
            return true;
        }
        return false;
    }

    std::unordered_map<std::string_view, FunctionSignature> functions_;
    std::vector<std::unordered_map<std::string_view, Symbol>> scopes_;
    Type currentReturnType_ = Type::Error;
    SemaResult result_;
};

}  // namespace

SemaResult analyze(const ParseResult& parseResult) {
    if (!parseResult.ok()) {
        SemaResult result;
        result.errors.push_back(SemaError{
            "cannot analyze: input contains syntax errors",
            parseResult.error->offset,
        });
        return result;
    }

    SemanticAnalyzer analyzer;
    return analyzer.run(parseResult.program);
}

std::string_view typeName(Type type) {
    switch (type) {
        case Type::I32: return "i32";
        case Type::Bool: return "bool";
        case Type::Void: return "void";
        case Type::Error: return "<error>";
    }
    return "<unknown>";
}

}  // namespace yurion
