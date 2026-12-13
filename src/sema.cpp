#include "sema.hpp"

#include <cstddef>
#include <cstdint>
#include <limits>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <utility>
#include <vector>

namespace yurion {

namespace {

constexpr std::uint64_t kMaxI32Magnitude = 2147483647ULL;
constexpr std::uint64_t kMinI32Magnitude = 2147483648ULL;

struct ReturnFrame {
    bool isCodeBlock = false;
    Type expectedReturnType = Type::Error;
    bool hasInferredType = false;
    std::size_t offset = 0;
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

std::int32_t magnitudeToI32(std::uint64_t magnitude, bool isNegated) {
    if (!isNegated) {
        return static_cast<std::int32_t>(magnitude);
    }
    if (magnitude == kMinI32Magnitude) {
        return std::numeric_limits<std::int32_t>::min();
    }
    return -static_cast<std::int32_t>(magnitude);
}

class SemanticAnalyzer {
public:
    SemaResult run(const Program& program) {
        collectFunctionSignatures(program);
        for (const FunctionDecl& fn : program.functions) {
            analyzeFunctionBody(fn);
        }
        checkCodeFunctionRecursion(program);
        return std::move(result_);
    }

private:
    void addError(std::string message, std::size_t offset) {
        result_.errors.push_back(SemaError{std::move(message), offset});
    }

    EvalContext currentContext() const {
        return contextStack_.empty() ? EvalContext::Normal : contextStack_.back();
    }

    bool inCodeContext() const {
        return currentContext() == EvalContext::Code;
    }

    std::size_t currentScopeDepth() const {
        return scopes_.size();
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

    std::optional<SymbolId> lookupSymbolId(std::string_view name) const {
        for (auto it = scopes_.rbegin(); it != scopes_.rend(); ++it) {
            const auto found = it->find(name);
            if (found != it->end()) {
                return found->second;
            }
        }
        return std::nullopt;
    }

    SymbolId createSymbol(std::string_view name,
                          Type baseType,
                          ValueKind valueKind,
                          BindingKind bindingKind,
                          std::optional<std::int32_t> constInt = std::nullopt,
                          std::optional<bool> constBool = std::nullopt) {
        const SymbolId id = result_.symbols.size();
        result_.symbols.push_back(SymbolInfo{
            id,
            name,
            baseType,
            valueKind,
            bindingKind,
            currentScopeDepth(),
            constInt,
            constBool,
        });
        return id;
    }

    std::optional<SymbolId> declareInCurrentScope(std::string_view name,
                                                  Type baseType,
                                                  ValueKind valueKind,
                                                  BindingKind bindingKind,
                                                  std::size_t offset,
                                                  std::optional<std::int32_t> constInt = std::nullopt,
                                                  std::optional<bool> constBool = std::nullopt) {
        auto& current = scopes_.back();
        if (current.find(name) != current.end()) {
            addError("duplicate declaration of '" + std::string(name) + "' in the same scope", offset);
            return std::nullopt;
        }
        const SymbolId id =
            createSymbol(name, baseType, valueKind, bindingKind, constInt, constBool);
        current.emplace(name, id);
        return id;
    }

    void markMaterializedIfCode(const Expr& expr, ExprType type) {
        if (inStaticProveDepth_ > 0) {
            return;
        }
        if (!inCodeContext() && type.kind == ValueKind::Code) {
            result_.materializedExprs.insert(&expr);
        }
    }

    ExprType recordExpr(const Expr& expr, ExprType type) {
        result_.exprTypes[&expr] = type;
        result_.exprContexts[&expr] = currentContext();
        return type;
    }

    void collectFunctionSignatures(const Program& program) {
        for (const FunctionDecl& fn : program.functions) {
            if (fn.isExported && fn.isCode) {
                addError("cannot directly export 'code' function '" + std::string(fn.name) +
                             "'; expose it through a normal 'export func'",
                         fn.offset);
            }

            Type retType = resolveType(fn.returnTypeName, fn.returnTypeOffset);
            if (fn.isCode && retType == Type::Void) {
                addError("'code' function '" + std::string(fn.name) +
                             "' cannot return 'void'; Code<void> is not supported",
                         fn.returnTypeOffset);
                retType = Type::Error;
            }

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

            if (fn.name == "clamp" || fn.name == "print" ||
                fn.name == "println" || fn.name == "read_i32") {
                addError("cannot redefine built-in function '" + std::string(fn.name) + "'",
                         fn.offset);
                continue;
            }

            if (functionNameToIndex_.find(fn.name) != functionNameToIndex_.end()) {
                addError("duplicate function declaration '" + std::string(fn.name) + "'", fn.offset);
                continue;
            }

            const std::size_t fnIndex = result_.functions.size();
            functionNameToIndex_.emplace(fn.name, fnIndex);
            result_.functionIndices[&fn] = fnIndex;
            result_.functions.push_back(FunctionInfo{
                fnIndex,
                fn.name,
                fn.isExported,
                fn.isCode,
                std::move(paramTypes),
                {},
                retType,
            });
            codeCallGraph_.emplace_back();
        }
    }

    void analyzeFunctionBody(const FunctionDecl& fn) {
        const auto idxIt = result_.functionIndices.find(&fn);
        const bool hasSig = (idxIt != result_.functionIndices.end());
        const std::size_t fnIndex = hasSig ? idxIt->second : 0;
        const Type retType = hasSig ? result_.functions[fnIndex].returnType : Type::Error;

        currentFunctionIndex_ = hasSig ? std::optional<std::size_t>(fnIndex) : std::nullopt;
        currentFunctionIsCode_ = fn.isCode;

        contextStack_.push_back(fn.isCode ? EvalContext::Code : EvalContext::Normal);
        returnFrames_.push_back(ReturnFrame{false, retType, true, fn.offset});

        // Function parameters and the outermost function body share a single scope.
        pushScope();
        if (fn.isCode) {
            codeBaseScopeDepths_.push_back(currentScopeDepth());
        }

        for (std::size_t i = 0; i < fn.params.size(); ++i) {
            const Parameter& param = fn.params[i];
            const Type pType = (hasSig && i < result_.functions[fnIndex].paramTypes.size())
                                   ? result_.functions[fnIndex].paramTypes[i]
                                   : Type::Error;
            auto& topScope = scopes_.back();
            if (topScope.find(param.name) == topScope.end()) {
                const SymbolId symId =
                    createSymbol(param.name, pType, ValueKind::Value, BindingKind::Param);
                topScope.emplace(param.name, symId);
                if (hasSig) {
                    result_.functions[fnIndex].paramSymbols.push_back(symId);
                }
            }
        }

        analyzeFunctionContracts(fn, retType);

        if (fn.body) {
            for (const auto& stmt : fn.body->statements) {
                analyzeStmt(*stmt);
            }

            if (retType != Type::Void && retType != Type::Error) {
                if (!guaranteedReturns(*fn.body)) {
                    addError("non-void function '" + std::string(fn.name) +
                                 "' does not return a value on all control paths",
                             fn.offset);
                }
            }
        }

        if (fn.isCode) {
            codeBaseScopeDepths_.pop_back();
        }
        popScope();
        returnFrames_.pop_back();
        contextStack_.pop_back();
        currentFunctionIndex_ = std::nullopt;
        currentFunctionIsCode_ = false;
    }

    void analyzeFunctionContracts(const FunctionDecl& fn, Type retType) {
        if (fn.contracts.empty()) {
            return;
        }

        std::optional<SymbolId> ensuresResultSym;
        bool reportedResultConflict = false;

        for (const ContractClause& clause : fn.contracts) {
            if (clause.kind == ContractClauseKind::Requires) {
                if (fn.isExported) {
                    addError("'export' function '" + std::string(fn.name) +
                                 "' cannot declare 'requires'; establish external preconditions via "
                                 "'assert', 'trustme', 'clamp', or control flow",
                             clause.offset);
                }
                ++inContractPredicateDepth_;
                const ExprType predType = analyzeExpr(*clause.predicate);
                --inContractPredicateDepth_;
                markMaterializedIfCode(*clause.predicate, predType);
                if (predType.base != Type::Error && predType.base != Type::Bool) {
                    addError("'requires' predicate must have type 'bool', got '" +
                                 std::string(typeName(predType.base)) + "'",
                             clause.predicate->offset);
                }
                continue;
            }

            // ContractClauseKind::Ensures
            bool pushedResultScope = false;
            if (retType != Type::Void && retType != Type::Error) {
                if (scopes_.back().find("result") != scopes_.back().end()) {
                    if (!reportedResultConflict) {
                        addError("parameter named 'result' conflicts with return value 'result' in 'ensures'",
                                 clause.offset);
                        reportedResultConflict = true;
                    }
                } else {
                    if (!ensuresResultSym.has_value()) {
                        ensuresResultSym = createSymbol(
                            "result",
                            retType,
                            fn.isCode ? ValueKind::Code : ValueKind::Value,
                            BindingKind::ReturnResult);
                        result_.ensuresResultSymbols[&fn] = *ensuresResultSym;
                    }
                    pushScope();
                    scopes_.back().emplace("result", *ensuresResultSym);
                    pushedResultScope = true;
                }
            }

            ++inContractPredicateDepth_;
            const ExprType predType = analyzeExpr(*clause.predicate);
            --inContractPredicateDepth_;
            markMaterializedIfCode(*clause.predicate, predType);
            if (predType.base != Type::Error && predType.base != Type::Bool) {
                addError("'ensures' predicate must have type 'bool', got '" +
                             std::string(typeName(predType.base)) + "'",
                         clause.predicate->offset);
            }

            if (pushedResultScope) {
                popScope();
            }
        }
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
            const ExprType callType = analyzeCallExpr(*callStmt->call);
            markMaterializedIfCode(*callStmt->call, callType);
            return;
        }
        if (const auto* contractStmt = dynamic_cast<const ContractStmt*>(&stmt)) {
            analyzeContractStmt(*contractStmt);
            return;
        }
    }

    void analyzeContractStmt(const ContractStmt& stmt) {
        const bool isStaticProve = (stmt.kind == ContractStmtKind::Prove);
        ++inContractPredicateDepth_;
        if (isStaticProve) {
            ++inStaticProveDepth_;
        }
        const ExprType predType = analyzeExpr(*stmt.predicate);
        if (isStaticProve) {
            --inStaticProveDepth_;
        }
        --inContractPredicateDepth_;
        if (!isStaticProve) {
            markMaterializedIfCode(*stmt.predicate, predType);
        }
        if (predType.base != Type::Error && predType.base != Type::Bool) {
            const char* kw = "prove";
            if (stmt.kind == ContractStmtKind::Assert) {
                kw = "assert";
            } else if (stmt.kind == ContractStmtKind::Trustme) {
                kw = "trustme";
            }
            addError("'" + std::string(kw) + "' predicate must have type 'bool', got '" +
                         std::string(typeName(predType.base)) + "'",
                     stmt.predicate->offset);
        }
    }

    void analyzeVarDecl(const VarDeclStmt& decl) {
        // Analyze initializer BEFORE declaring `decl.name` in the current scope so
        // `let x = x;` resolves to an outer binding (or errors if none exists).
        ExprType initType{Type::Error, ValueKind::Value};
        std::optional<std::int32_t> constInt;
        std::optional<bool> constBool;

        if (decl.kind == VarDeclKind::Const) {
            const Type cType = analyzeConstInitializer(*decl.initializer, constInt, constBool);
            initType = ExprType{cType, ValueKind::Value};
        } else if (decl.isCode) {
            contextStack_.push_back(EvalContext::Code);
            // Temporary capture boundary for `code let` initializer in an outer scope.
            const bool pushedCaptureFence =
                codeBaseScopeDepths_.empty() || codeBaseScopeDepths_.back() < currentScopeDepth();
            if (pushedCaptureFence) {
                codeBaseScopeDepths_.push_back(currentScopeDepth() + 1);
            }
            initType = analyzeExpr(*decl.initializer);
            if (pushedCaptureFence) {
                codeBaseScopeDepths_.pop_back();
            }
            contextStack_.pop_back();
        } else {
            initType = analyzeExpr(*decl.initializer);
            markMaterializedIfCode(*decl.initializer, initType);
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

        Type finalBaseType = Type::Error;
        if (!decl.typeName.empty()) {
            finalBaseType = declaredType;
            if (declaredType != Type::Error && initType.base != Type::Error &&
                declaredType != initType.base) {
                addError("type mismatch in initialization of '" + std::string(decl.name) +
                             "': expected '" + std::string(typeName(declaredType)) +
                             "', got '" + std::string(typeName(initType.base)) + "'",
                         decl.initializer->offset);
            }
        } else {
            if (initType.base == Type::Void) {
                addError("cannot infer type of '" + std::string(decl.name) +
                             "' from 'void' expression",
                         decl.initializer->offset);
            } else {
                finalBaseType = initType.base;
            }
        }

        BindingKind bindKind = BindingKind::Let;
        if (decl.kind == VarDeclKind::Var) {
            bindKind = BindingKind::Var;
        } else if (decl.kind == VarDeclKind::Const) {
            bindKind = BindingKind::Const;
        }

        // `code let` and ordinary `let` inside a Code context produce Code bindings.
        // Local `var` and `const` retain concrete value semantics.
        ValueKind bindValueKind = ValueKind::Value;
        if (decl.isCode || (bindKind == BindingKind::Let && inCodeContext())) {
            bindValueKind = ValueKind::Code;
        }

        const auto symId = declareInCurrentScope(
            decl.name, finalBaseType, bindValueKind, bindKind, decl.offset, constInt, constBool);
        if (symId.has_value()) {
            result_.varDeclSymbols[&decl] = *symId;
        }
    }

    Type analyzeConstInitializer(const Expr& expr,
                                 std::optional<std::int32_t>& outInt,
                                 std::optional<bool>& outBool) {
        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            const Type t = analyzeIntegerLiteral(*intExpr, false, &outInt);
            recordExpr(expr, ExprType{t, ValueKind::Value});
            return t;
        }
        if (const auto* boolExpr = dynamic_cast<const BoolExpr*>(&expr)) {
            outBool = boolExpr->value;
            recordExpr(expr, ExprType{Type::Bool, ValueKind::Value});
            return Type::Bool;
        }
        if (const auto* unary = dynamic_cast<const UnaryExpr*>(&expr)) {
            if (unary->op == UnaryOp::Minus) {
                if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(unary->operand.get())) {
                    const Type t = analyzeIntegerLiteral(*intExpr, true, &outInt);
                    recordExpr(*intExpr, ExprType{t, ValueKind::Value});
                    recordExpr(expr, ExprType{t, ValueKind::Value});
                    return t;
                }
            }
            addError("compile-time constant expression evaluation is not supported yet", expr.offset);
            recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
            return Type::Error;
        }
        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            const auto symId = lookupSymbolId(nameExpr->name);
            if (!symId.has_value()) {
                addError("use of undeclared identifier '" + std::string(nameExpr->name) + "'",
                         nameExpr->offset);
                recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
                return Type::Error;
            }
            result_.nameBindings[nameExpr] = *symId;
            const SymbolInfo& sym = result_.symbols[*symId];
            if (sym.bindingKind != BindingKind::Const) {
                addError("const initializer cannot reference non-const binding '" +
                             std::string(nameExpr->name) + "'",
                         nameExpr->offset);
                recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
                return Type::Error;
            }
            outInt = sym.constIntValue;
            outBool = sym.constBoolValue;
            recordExpr(expr, ExprType{sym.baseType, ValueKind::Value});
            return sym.baseType;
        }
        if (dynamic_cast<const BinaryExpr*>(&expr) != nullptr) {
            addError("compile-time constant expression evaluation is not supported yet", expr.offset);
            recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
            return Type::Error;
        }
        addError("const initializer must be a compile-time constant", expr.offset);
        recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
        return Type::Error;
    }

    void analyzeAssign(const AssignStmt& stmt) {
        const auto symId = lookupSymbolId(stmt.target);
        const ExprType rhsType = analyzeExpr(*stmt.value);
        markMaterializedIfCode(*stmt.value, rhsType);

        if (!symId.has_value()) {
            addError("assignment to undeclared identifier '" + std::string(stmt.target) + "'",
                     stmt.offset);
            return;
        }

        result_.assignTargets[&stmt] = *symId;
        const SymbolInfo& sym = result_.symbols[*symId];

        if (inCodeContext() && !codeBaseScopeDepths_.empty() &&
            sym.scopeDepth < codeBaseScopeDepths_.back()) {
            addError("modifying outer variable '" + std::string(stmt.target) +
                         "' inside a 'code' context is not supported",
                     stmt.offset);
            return;
        }

        if (sym.bindingKind != BindingKind::Var) {
            switch (sym.bindingKind) {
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
                case BindingKind::ReturnResult:
                    addError("cannot assign to 'result'", stmt.offset);
                    break;
                case BindingKind::Var:
                    break;
            }
            return;
        }

        if (sym.baseType == Type::Error || rhsType.base == Type::Error) {
            return;
        }

        if (stmt.op == AssignOp::Assign) {
            if (sym.baseType != rhsType.base) {
                addError("type mismatch in assignment to '" + std::string(stmt.target) +
                             "': expected '" + std::string(typeName(sym.baseType)) +
                             "', got '" + std::string(typeName(rhsType.base)) + "'",
                         stmt.offset);
            }
            return;
        }

        if (sym.baseType != Type::I32 || rhsType.base != Type::I32) {
            addError("compound assignment requires 'i32' operands", stmt.offset);
        }
    }

    void analyzeIncDec(const IncDecStmt& stmt) {
        const auto symId = lookupSymbolId(stmt.target);
        if (!symId.has_value()) {
            addError("increment/decrement of undeclared identifier '" +
                         std::string(stmt.target) + "'",
                     stmt.offset);
            return;
        }

        result_.incDecTargets[&stmt] = *symId;
        const SymbolInfo& sym = result_.symbols[*symId];

        if (inCodeContext() && !codeBaseScopeDepths_.empty() &&
            sym.scopeDepth < codeBaseScopeDepths_.back()) {
            addError("modifying outer variable '" + std::string(stmt.target) +
                         "' inside a 'code' context is not supported",
                     stmt.offset);
            return;
        }

        if (sym.bindingKind != BindingKind::Var) {
            addError("cannot modify immutable binding '" + std::string(stmt.target) +
                         "' with ++/--",
                     stmt.offset);
            return;
        }
        if (sym.baseType != Type::Error && sym.baseType != Type::I32) {
            addError("++/-- requires mutable 'i32' variable, got '" +
                         std::string(typeName(sym.baseType)) + "'",
                     stmt.offset);
        }
    }

    void analyzeReturn(const ReturnStmt& stmt) {
        const std::size_t frameIndex = returnFrames_.size() - 1;
        const bool isCodeBlock = returnFrames_[frameIndex].isCodeBlock;

        if (isCodeBlock) {
            if (!stmt.value) {
                addError("'code' block cannot have empty return; Code<void> is not supported",
                         stmt.offset);
                return;
            }
            const ExprType valType = analyzeExpr(*stmt.value);
            if (valType.base == Type::Void) {
                addError("'code' block cannot return 'void'; Code<void> is not supported",
                         stmt.value->offset);
                return;
            }
            if (valType.base == Type::Error) {
                return;
            }
            // Re-acquire frame after `analyzeExpr`: nested Code blocks can push onto
            // `returnFrames_` and reallocate its storage.
            ReturnFrame& frame = returnFrames_[frameIndex];
            if (!frame.hasInferredType) {
                frame.expectedReturnType = valType.base;
                frame.hasInferredType = true;
            } else if (frame.expectedReturnType != valType.base) {
                addError("inconsistent return type in 'code' block: expected '" +
                             std::string(typeName(frame.expectedReturnType)) +
                             "', got '" + std::string(typeName(valType.base)) + "'",
                         stmt.value->offset);
            }
            return;
        }

        // Function return boundary.
        const Type expected = returnFrames_[frameIndex].expectedReturnType;
        if (expected == Type::Void) {
            if (stmt.value) {
                (void)analyzeExpr(*stmt.value);
                addError("void function cannot return a value", stmt.value->offset);
            }
            return;
        }

        if (!stmt.value) {
            if (expected != Type::Error) {
                addError("non-void function must return a value of type '" +
                             std::string(typeName(expected)) + "'",
                         stmt.offset);
            }
            return;
        }

        const ExprType valType = analyzeExpr(*stmt.value);
        markMaterializedIfCode(*stmt.value, valType);

        if (expected != Type::Error && valType.base != Type::Error && valType.base != expected) {
            addError("return type mismatch: expected '" + std::string(typeName(expected)) +
                         "', got '" + std::string(typeName(valType.base)) + "'",
                     stmt.value->offset);
        }
    }

    void analyzeIf(const IfStmt& stmt) {
        const ExprType condType = analyzeExpr(*stmt.condition);
        markMaterializedIfCode(*stmt.condition, condType);
        if (condType.base != Type::Error && condType.base != Type::Bool) {
            addError("if condition must have type 'bool', got '" +
                         std::string(typeName(condType.base)) + "'",
                     stmt.condition->offset);
        }

        analyzeBlockInNewScope(*stmt.thenBranch);

        if (stmt.elseBranch) {
            analyzeStmt(*stmt.elseBranch);
        }
    }

    void analyzeForCond(const ForCondStmt& stmt) {
        const ExprType condType = analyzeExpr(*stmt.condition);
        markMaterializedIfCode(*stmt.condition, condType);
        if (condType.base != Type::Error && condType.base != Type::Bool) {
            addError("for condition must have type 'bool', got '" +
                         std::string(typeName(condType.base)) + "'",
                     stmt.condition->offset);
        }
        analyzeBlockInNewScope(*stmt.body);
    }

    void analyzeForIn(const ForInStmt& stmt) {
        if (const auto* range = dynamic_cast<const RangeExpr*>(stmt.iterable.get())) {
            const ExprType startType = analyzeExpr(*range->start);
            const ExprType endType = analyzeExpr(*range->end);
            markMaterializedIfCode(*range->start, startType);
            markMaterializedIfCode(*range->end, endType);
            if (startType.base != Type::Error && startType.base != Type::I32) {
                addError("range start must have type 'i32', got '" +
                             std::string(typeName(startType.base)) + "'",
                         range->start->offset);
            }
            if (endType.base != Type::Error && endType.base != Type::I32) {
                addError("range end must have type 'i32', got '" +
                             std::string(typeName(endType.base)) + "'",
                         range->end->offset);
            }
        } else {
            addError("non-range iterable in for-in loop is not supported yet",
                     stmt.iterable->offset);
        }

        pushScope();
        const auto loopSym = declareInCurrentScope(
            stmt.varName, Type::I32, ValueKind::Value, BindingKind::LoopVar, stmt.varOffset);
        if (loopSym.has_value()) {
            result_.loopVarSymbols[&stmt] = *loopSym;
        }
        for (const auto& bodyStmt : stmt.body->statements) {
            analyzeStmt(*bodyStmt);
        }
        popScope();
    }

    Type analyzeIntegerLiteral(const IntegerExpr& expr,
                               bool isNegated,
                               std::optional<std::int32_t>* outValue = nullptr) {
        if (inContractPredicateDepth_ > 0 && outValue == nullptr) {
            return Type::I32;
        }
        std::uint64_t magnitude = 0;
        const std::uint64_t limit = isNegated ? kMinI32Magnitude : kMaxI32Magnitude;
        if (!parseDecimalMagnitude(expr.rawText, limit, magnitude)) {
            addError("integer literal out of i32 range", expr.offset);
            return Type::Error;
        }
        if (outValue) {
            *outValue = magnitudeToI32(magnitude, isNegated);
        }
        return Type::I32;
    }

    ExprType analyzeExpr(const Expr& expr) {
        if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(&expr)) {
            const Type t = analyzeIntegerLiteral(*intExpr, false);
            return recordExpr(expr, ExprType{t, inCodeContext() ? ValueKind::Code : ValueKind::Value});
        }
        if (dynamic_cast<const BoolExpr*>(&expr) != nullptr) {
            return recordExpr(
                expr, ExprType{Type::Bool, inCodeContext() ? ValueKind::Code : ValueKind::Value});
        }
        if (const auto* nameExpr = dynamic_cast<const NameExpr*>(&expr)) {
            return analyzeNameExpr(*nameExpr);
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
        if (const auto* codeBlock = dynamic_cast<const CodeBlockExpr*>(&expr)) {
            return analyzeCodeBlockExpr(*codeBlock);
        }
        if (const auto* inExpr = dynamic_cast<const InExpr*>(&expr)) {
            return analyzeInExpr(*inExpr);
        }
        if (const auto* chainExpr = dynamic_cast<const ChainedComparisonExpr*>(&expr)) {
            return analyzeChainedComparisonExpr(*chainExpr);
        }
        addError("unsupported expression", expr.offset);
        return recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
    }

    ExprType analyzeInExpr(const InExpr& expr) {
        const ValueKind outKind = inCodeContext() ? ValueKind::Code : ValueKind::Value;
        const ExprType valType = analyzeExpr(*expr.value);
        markMaterializedIfCode(*expr.value, valType);

        if (const auto* range = dynamic_cast<const RangeExpr*>(expr.domain.get())) {
            const ExprType startType = analyzeExpr(*range->start);
            const ExprType endType = analyzeExpr(*range->end);
            markMaterializedIfCode(*range->start, startType);
            markMaterializedIfCode(*range->end, endType);

            bool hasTypeErr = (valType.base == Type::Error || startType.base == Type::Error ||
                               endType.base == Type::Error);
            if (valType.base != Type::Error && valType.base != Type::I32) {
                addError("'in' range check requires 'i32' value, got '" +
                             std::string(typeName(valType.base)) + "'",
                         expr.value->offset);
                hasTypeErr = true;
            }
            if (startType.base != Type::Error && startType.base != Type::I32) {
                addError("range start must have type 'i32', got '" +
                             std::string(typeName(startType.base)) + "'",
                         range->start->offset);
                hasTypeErr = true;
            }
            if (endType.base != Type::Error && endType.base != Type::I32) {
                addError("range end must have type 'i32', got '" +
                             std::string(typeName(endType.base)) + "'",
                         range->end->offset);
                hasTypeErr = true;
            }
            return recordExpr(expr, ExprType{hasTypeErr ? Type::Error : Type::Bool, outKind});
        }

        addError("non-range 'in' membership check is not supported yet", expr.domain->offset);
        return recordExpr(expr, ExprType{Type::Error, outKind});
    }

    ExprType analyzeChainedComparisonExpr(const ChainedComparisonExpr& expr) {
        const ValueKind outKind = inCodeContext() ? ValueKind::Code : ValueKind::Value;
        bool hasTypeErr = false;

        for (const auto& operand : expr.operands) {
            const ExprType opType = analyzeExpr(*operand);
            markMaterializedIfCode(*operand, opType);
            if (opType.base == Type::Error) {
                hasTypeErr = true;
            } else if (opType.base != Type::I32) {
                addError("chained relational comparison requires 'i32' operands, got '" +
                             std::string(typeName(opType.base)) + "'",
                         operand->offset);
                hasTypeErr = true;
            }
        }

        return recordExpr(expr, ExprType{hasTypeErr ? Type::Error : Type::Bool, outKind});
    }

    ExprType analyzeNameExpr(const NameExpr& expr) {
        const auto symId = lookupSymbolId(expr.name);
        if (!symId.has_value()) {
            addError("use of undeclared identifier '" + std::string(expr.name) + "'", expr.offset);
            return recordExpr(expr, ExprType{Type::Error, ValueKind::Value});
        }

        result_.nameBindings[&expr] = *symId;
        const SymbolInfo& sym = result_.symbols[*symId];

        // Temporary prototype capture boundary: forbid capturing outer mutable `var` in Code.
        if (inCodeContext() && !codeBaseScopeDepths_.empty() &&
            sym.scopeDepth < codeBaseScopeDepths_.back()) {
            if (sym.bindingKind == BindingKind::Var) {
                addError("capturing outer mutable variable '" + std::string(expr.name) +
                             "' in a 'code' context is not supported yet",
                         expr.offset);
                return recordExpr(expr, ExprType{Type::Error, ValueKind::Code});
            }
        }

        const ValueKind resultKind =
            inCodeContext() ? ValueKind::Code : sym.valueKind;
        return recordExpr(expr, ExprType{sym.baseType, resultKind});
    }

    ExprType analyzeCodeBlockExpr(const CodeBlockExpr& expr) {
        const EvalContext outerContext = currentContext();

        contextStack_.push_back(EvalContext::Code);
        returnFrames_.push_back(ReturnFrame{true, Type::Error, false, expr.offset});
        pushScope();
        codeBaseScopeDepths_.push_back(currentScopeDepth());

        for (const auto& stmt : expr.body->statements) {
            analyzeStmt(*stmt);
        }

        const ReturnFrame frame = returnFrames_.back();
        const bool returnsAllPaths = guaranteedReturns(*expr.body);

        codeBaseScopeDepths_.pop_back();
        popScope();
        returnFrames_.pop_back();
        contextStack_.pop_back();

        Type resultBase = Type::Error;
        if (!returnsAllPaths) {
            addError("'code' block does not return a value on all control paths", expr.offset);
        }
        if (!frame.hasInferredType) {
            if (returnsAllPaths) {
                addError("cannot infer result type of 'code' block without a return statement",
                         expr.offset);
            }
        } else {
            resultBase = frame.expectedReturnType;
            result_.codeBlockReturnTypes[&expr] = resultBase;
        }

        // Record the CodeBlockExpr itself in the enclosing context, with ValueKind::Code.
        result_.exprTypes[&expr] = ExprType{resultBase, ValueKind::Code};
        result_.exprContexts[&expr] = outerContext;
        return ExprType{resultBase, ValueKind::Code};
    }

    ExprType analyzeUnaryExpr(const UnaryExpr& expr) {
        const ValueKind outKind = inCodeContext() ? ValueKind::Code : ValueKind::Value;

        if (expr.op == UnaryOp::Minus) {
            if (const auto* intExpr = dynamic_cast<const IntegerExpr*>(expr.operand.get())) {
                const Type t = analyzeIntegerLiteral(*intExpr, true);
                recordExpr(*intExpr, ExprType{t, outKind});
                return recordExpr(expr, ExprType{t, outKind});
            }
        }

        const ExprType operandType = analyzeExpr(*expr.operand);
        markMaterializedIfCode(*expr.operand, operandType);
        if (operandType.base == Type::Error) {
            return recordExpr(expr, ExprType{Type::Error, outKind});
        }

        switch (expr.op) {
            case UnaryOp::Plus:
            case UnaryOp::Minus:
            case UnaryOp::BitNot:
                if (operandType.base != Type::I32) {
                    addError("unary arithmetic/bitwise operator requires 'i32', got '" +
                                 std::string(typeName(operandType.base)) + "'",
                             expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::I32, outKind});

            case UnaryOp::LogicalNot:
                if (operandType.base != Type::Bool) {
                    addError("logical '!' requires 'bool', got '" +
                                 std::string(typeName(operandType.base)) + "'",
                             expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::Bool, outKind});
        }
        return recordExpr(expr, ExprType{Type::Error, outKind});
    }

    ExprType analyzeBinaryExpr(const BinaryExpr& expr) {
        const ValueKind outKind = inCodeContext() ? ValueKind::Code : ValueKind::Value;

        const ExprType lhs = analyzeExpr(*expr.left);
        const ExprType rhs = analyzeExpr(*expr.right);
        markMaterializedIfCode(*expr.left, lhs);
        markMaterializedIfCode(*expr.right, rhs);

        if (lhs.base == Type::Error || rhs.base == Type::Error) {
            return recordExpr(expr, ExprType{Type::Error, outKind});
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
                if (lhs.base != Type::I32 || rhs.base != Type::I32) {
                    addError("arithmetic/bitwise binary operator requires 'i32' operands", expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::I32, outKind});

            case BinaryOp::Lt:
            case BinaryOp::Le:
            case BinaryOp::Gt:
            case BinaryOp::Ge:
                if (lhs.base != Type::I32 || rhs.base != Type::I32) {
                    addError("relational comparison requires 'i32' operands", expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::Bool, outKind});

            case BinaryOp::Eq:
            case BinaryOp::Ne:
                if (lhs.base == Type::Void || rhs.base == Type::Void || lhs.base != rhs.base) {
                    addError("equality comparison requires matching 'i32' or 'bool' operands",
                             expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::Bool, outKind});

            case BinaryOp::LogicalAnd:
            case BinaryOp::LogicalOr:
                if (lhs.base != Type::Bool || rhs.base != Type::Bool) {
                    addError("logical operator requires 'bool' operands", expr.offset);
                    return recordExpr(expr, ExprType{Type::Error, outKind});
                }
                return recordExpr(expr, ExprType{Type::Bool, outKind});
        }
        return recordExpr(expr, ExprType{Type::Error, outKind});
    }

    ExprType analyzeBuiltinClamp(const CallExpr& call) {
        const ValueKind outKind = inCodeContext() ? ValueKind::Code : ValueKind::Value;
        result_.builtinClamps.insert(&call);

        if (call.args.size() != 2) {
            addError("built-in 'clamp' expects 2 arguments (value, range), got " +
                         std::to_string(call.args.size()),
                     call.offset);
            for (const auto& arg : call.args) {
                if (const auto* range = dynamic_cast<const RangeExpr*>(arg.get())) {
                    (void)analyzeExpr(*range->start);
                    (void)analyzeExpr(*range->end);
                } else {
                    (void)analyzeExpr(*arg);
                }
            }
            return recordExpr(call, ExprType{Type::Error, outKind});
        }

        const ExprType valType = analyzeExpr(*call.args[0]);
        markMaterializedIfCode(*call.args[0], valType);

        bool hasErr = (valType.base == Type::Error);
        if (valType.base != Type::Error && valType.base != Type::I32) {
            addError("built-in 'clamp' expects 'i32' value as first argument, got '" +
                         std::string(typeName(valType.base)) + "'",
                     call.args[0]->offset);
            hasErr = true;
        }

        const auto* range = dynamic_cast<const RangeExpr*>(call.args[1].get());
        if (!range) {
            (void)analyzeExpr(*call.args[1]);
            addError("built-in 'clamp' expects a range (start..end or start..=end) as second argument",
                     call.args[1]->offset);
            return recordExpr(call, ExprType{Type::Error, outKind});
        }

        const ExprType startType = analyzeExpr(*range->start);
        const ExprType endType = analyzeExpr(*range->end);
        markMaterializedIfCode(*range->start, startType);
        markMaterializedIfCode(*range->end, endType);

        if (startType.base == Type::Error || endType.base == Type::Error) {
            hasErr = true;
        }
        if (startType.base != Type::Error && startType.base != Type::I32) {
            addError("clamp range start must have type 'i32', got '" +
                         std::string(typeName(startType.base)) + "'",
                     range->start->offset);
            hasErr = true;
        }
        if (endType.base != Type::Error && endType.base != Type::I32) {
            addError("clamp range end must have type 'i32', got '" +
                         std::string(typeName(endType.base)) + "'",
                     range->end->offset);
            hasErr = true;
        }

        return recordExpr(call, ExprType{hasErr ? Type::Error : Type::I32, outKind});
    }

    ExprType analyzeBuiltinIo(const CallExpr& call) {
        const bool isRead = (call.callee == "read_i32");
        const bool isPrintln = (call.callee == "println");

        if (inCodeContext()) {
            addError("cannot call built-in IO function '" + std::string(call.callee) +
                         "' from a 'code' context",
                     call.offset);
        }
        if (inStaticProveDepth_ > 0) {
            addError("cannot call built-in IO function '" + std::string(call.callee) +
                         "' in a contract predicate",
                     call.offset);
        }

        if (isRead) {
            if (!call.args.empty()) {
                addError("built-in 'read_i32' expects 0 arguments, got " +
                             std::to_string(call.args.size()),
                         call.offset);
                for (const auto& arg : call.args) {
                    (void)analyzeExpr(*arg);
                }
                return recordExpr(call, ExprType{Type::Error, ValueKind::Value});
            }
            if (!inCodeContext() && inStaticProveDepth_ == 0) {
                result_.builtinIos[&call] = BuiltinIoKind::ReadI32;
            }
            return recordExpr(call, ExprType{Type::I32, ValueKind::Value});
        }

        if (call.args.size() != 1) {
            addError("built-in '" + std::string(call.callee) + "' expects 1 argument, got " +
                         std::to_string(call.args.size()),
                     call.offset);
            for (const auto& arg : call.args) {
                (void)analyzeExpr(*arg);
            }
            return recordExpr(call, ExprType{Type::Error, ValueKind::Value});
        }

        const ExprType argType = analyzeExpr(*call.args[0]);
        markMaterializedIfCode(*call.args[0], argType);

        if (argType.base == Type::Error) {
            return recordExpr(call, ExprType{Type::Error, ValueKind::Value});
        }
        if (argType.base != Type::I32 && argType.base != Type::Bool) {
            addError("built-in '" + std::string(call.callee) +
                         "' expects 'i32' or 'bool' argument, got '" +
                         std::string(typeName(argType.base)) + "'",
                     call.args[0]->offset);
            return recordExpr(call, ExprType{Type::Error, ValueKind::Value});
        }

        if (!inCodeContext() && inStaticProveDepth_ == 0) {
            if (argType.base == Type::I32) {
                result_.builtinIos[&call] =
                    isPrintln ? BuiltinIoKind::PrintlnI32 : BuiltinIoKind::PrintI32;
            } else {
                result_.builtinIos[&call] =
                    isPrintln ? BuiltinIoKind::PrintlnBool : BuiltinIoKind::PrintBool;
            }
        }
        return recordExpr(call, ExprType{Type::Void, ValueKind::Value});
    }

    ExprType analyzeCallExpr(const CallExpr& call) {
        if (call.callee == "clamp") {
            return analyzeBuiltinClamp(call);
        }
        if (call.callee == "print" || call.callee == "println" || call.callee == "read_i32") {
            return analyzeBuiltinIo(call);
        }

        const auto it = functionNameToIndex_.find(call.callee);
        if (it == functionNameToIndex_.end()) {
            addError("call to undeclared function '" + std::string(call.callee) + "'", call.offset);
            for (const auto& arg : call.args) {
                (void)analyzeExpr(*arg);
            }
            return recordExpr(call, ExprType{Type::Error, ValueKind::Value});
        }

        const std::size_t fnIndex = it->second;
        result_.callTargets[&call] = fnIndex;
        const FunctionInfo& sig = result_.functions[fnIndex];

        if (inCodeContext() && !sig.isCode) {
            addError("cannot call normal function '" + std::string(call.callee) +
                         "' from a 'code' context",
                     call.offset);
        }

        if (currentFunctionIsCode_ && sig.isCode && currentFunctionIndex_.has_value()) {
            codeCallGraph_[*currentFunctionIndex_].push_back({fnIndex, call.offset});
        }

        if (call.args.size() != sig.paramTypes.size()) {
            addError("function '" + std::string(call.callee) + "' expects " +
                         std::to_string(sig.paramTypes.size()) + " argument(s), got " +
                         std::to_string(call.args.size()),
                     call.offset);
        }

        const std::size_t count =
            call.args.size() < sig.paramTypes.size() ? call.args.size() : sig.paramTypes.size();
        for (std::size_t i = 0; i < call.args.size(); ++i) {
            const ExprType argType = analyzeExpr(*call.args[i]);
            if (!sig.isCode) {
                markMaterializedIfCode(*call.args[i], argType);
            }
            if (i < count && argType.base != Type::Error && sig.paramTypes[i] != Type::Error &&
                argType.base != sig.paramTypes[i]) {
                addError("argument " + std::to_string(i + 1) + " of '" + std::string(call.callee) +
                             "' expects '" + std::string(typeName(sig.paramTypes[i])) +
                             "', got '" + std::string(typeName(argType.base)) + "'",
                         call.args[i]->offset);
            }
        }

        const ValueKind resultKind = sig.isCode ? ValueKind::Code : ValueKind::Value;
        return recordExpr(call, ExprType{sig.returnType, resultKind});
    }

    void checkCodeFunctionRecursion(const Program& program) {
        (void)program;
        const std::size_t n = result_.functions.size();
        std::vector<int> state(n, 0);  // 0 = unvisited, 1 = visiting, 2 = done

        auto dfs = [&](auto& self, std::size_t u) -> void {
            state[u] = 1;
            for (const auto& [v, callOffset] : codeCallGraph_[u]) {
                if (state[v] == 1) {
                    addError("recursion in 'code' function '" +
                                 std::string(result_.functions[v].name) +
                                 "' is not supported yet",
                             callOffset);
                } else if (state[v] == 0) {
                    self(self, v);
                }
            }
            state[u] = 2;
        };

        for (std::size_t i = 0; i < n; ++i) {
            if (result_.functions[i].isCode && state[i] == 0) {
                dfs(dfs, i);
            }
        }
    }

    // Only same-region returns and assertions require control independently
    // of a loop's data outputs. Do not descend into nested Code expressions.
    bool requiresCodeControl(const Stmt& stmt) const {
        if (dynamic_cast<const ReturnStmt*>(&stmt)) return true;
        if (auto* c = dynamic_cast<const ContractStmt*>(&stmt))
            return c->kind == ContractStmtKind::Assert;
        if (auto* block = dynamic_cast<const BlockStmt*>(&stmt)) {
            for (const auto& child : block->statements)
                if (requiresCodeControl(*child)) return true;
        }
        if (auto* branch = dynamic_cast<const IfStmt*>(&stmt))
            return requiresCodeControl(*branch->thenBranch) ||
                   (branch->elseBranch && requiresCodeControl(*branch->elseBranch));
        if (auto* loop = dynamic_cast<const ForCondStmt*>(&stmt))
            return requiresCodeControl(*loop->body);
        if (auto* loop = dynamic_cast<const ForInStmt*>(&stmt))
            return requiresCodeControl(*loop->body);
        if (auto* loop = dynamic_cast<const ForInfiniteStmt*>(&stmt))
            return requiresCodeControl(*loop->body);
        return false;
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
        if (auto* loop = dynamic_cast<const ForInfiniteStmt*>(&stmt)) {
            return !inCodeContext() || requiresCodeControl(*loop->body);
        }
        return false;
    }

    std::unordered_map<std::string_view, std::size_t> functionNameToIndex_;
    std::vector<std::unordered_map<std::string_view, SymbolId>> scopes_;
    std::vector<EvalContext> contextStack_;
    std::vector<ReturnFrame> returnFrames_;
    std::vector<std::size_t> codeBaseScopeDepths_;
    std::optional<std::size_t> currentFunctionIndex_;
    bool currentFunctionIsCode_ = false;
    int inContractPredicateDepth_ = 0;
    int inStaticProveDepth_ = 0;
    std::vector<std::vector<std::pair<std::size_t, std::size_t>>> codeCallGraph_;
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
