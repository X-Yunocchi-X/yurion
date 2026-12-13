#pragma once

#include "parser.hpp"

#include <cstddef>
#include <cstdint>
#include <optional>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

namespace yurion {

enum class Type {
    I32,
    Bool,
    Void,
    Error,
};

enum class ValueKind {
    Value,
    Code,
};

enum class EvalContext {
    Normal,
    Code,
};

enum class BindingKind {
    Let,
    Var,
    Const,
    Param,
    LoopVar,
    ReturnResult,
};

enum class BuiltinIoKind {
    PrintI32,
    PrintBool,
    PrintlnI32,
    PrintlnBool,
    ReadI32,
};

struct ExprType {
    Type base = Type::Error;
    ValueKind kind = ValueKind::Value;

    bool operator==(const ExprType& other) const = default;
};

using SymbolId = std::size_t;

struct SymbolInfo {
    SymbolId id = 0;
    std::string_view name;
    Type baseType = Type::Error;
    ValueKind valueKind = ValueKind::Value;
    BindingKind bindingKind = BindingKind::Let;
    std::size_t scopeDepth = 0;
    std::optional<std::int32_t> constIntValue;
    std::optional<bool> constBoolValue;
};

struct FunctionInfo {
    std::size_t index = 0;
    std::string_view name;
    bool isExported = false;
    bool isCode = false;
    std::vector<Type> paramTypes;
    std::vector<SymbolId> paramSymbols;
    Type returnType = Type::Error;
};

struct SemaError {
    std::string message;
    std::size_t offset = 0;
};

// SemaResult owns all SymbolInfo/FunctionInfo entries by value and indexes
// AST nodes via non-owning pointers. Callers must keep the original source
// buffer and ParseResult alive while reading SemaResult side tables.
struct SemaResult {
    std::vector<SemaError> errors;
    std::vector<SymbolInfo> symbols;
    std::vector<FunctionInfo> functions;

    std::unordered_map<const Expr*, ExprType> exprTypes;
    std::unordered_map<const Expr*, EvalContext> exprContexts;
    std::unordered_set<const Expr*> materializedExprs;
    std::unordered_map<const CodeBlockExpr*, Type> codeBlockReturnTypes;

    std::unordered_map<const NameExpr*, SymbolId> nameBindings;
    std::unordered_map<const VarDeclStmt*, SymbolId> varDeclSymbols;
    std::unordered_map<const AssignStmt*, SymbolId> assignTargets;
    std::unordered_map<const IncDecStmt*, SymbolId> incDecTargets;
    std::unordered_map<const ForInStmt*, SymbolId> loopVarSymbols;
    std::unordered_map<const CallExpr*, std::size_t> callTargets;
    std::unordered_set<const CallExpr*> builtinClamps;
    std::unordered_map<const CallExpr*, BuiltinIoKind> builtinIos;
    std::unordered_map<const FunctionDecl*, std::size_t> functionIndices;
    // Maps functions that declare `ensures` (with non-void return type) to the
    // SymbolId of their special `result` binding.
    // Note: Sema validates predicate types and scoping only; it does NOT prove contracts.
    std::unordered_map<const FunctionDecl*, SymbolId> ensuresResultSymbols;

    bool ok() const {
        return errors.empty();
    }
};

// Performs semantic analysis on a successfully parsed program.
// Refuses to analyze if `parseResult` contains a syntax error.
SemaResult analyze(const ParseResult& parseResult);

std::string_view typeName(Type type);

}  // namespace yurion
