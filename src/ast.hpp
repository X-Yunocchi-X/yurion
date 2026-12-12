#pragma once

#include <cstddef>
#include <memory>
#include <string_view>
#include <utility>
#include <vector>

namespace yurion {

// All `std::string_view` fields in AST nodes borrow directly from the original
// source buffer passed to `lex()`. Callers must keep that source buffer alive
// for the entire lifetime of the AST (and any semantic results referencing it).

enum class UnaryOp {
    Plus,
    Minus,
    LogicalNot,
    BitNot,
};

enum class BinaryOp {
    Mul,
    Div,
    Mod,
    Add,
    Sub,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    Lt,
    Le,
    Gt,
    Ge,
    Eq,
    Ne,
    LogicalAnd,
    LogicalOr,
};

enum class VarDeclKind {
    Let,
    Var,
    Const,
};

enum class AssignOp {
    Assign,
    AddAssign,
    SubAssign,
    MulAssign,
    DivAssign,
    ModAssign,
    BitAndAssign,
    BitOrAssign,
    BitXorAssign,
    ShlAssign,
    ShrAssign,
};

enum class IncDecOp {
    PostInc,
    PostDec,
};

enum class ContractClauseKind {
    Requires,
    Ensures,
};

enum class ContractStmtKind {
    Prove,
    Assert,
    Trustme,
};

struct Expr {
    std::size_t offset = 0;

    explicit Expr(std::size_t off) : offset(off) {}
    virtual ~Expr() = default;

    Expr(const Expr&) = delete;
    Expr& operator=(const Expr&) = delete;
};

struct IntegerExpr final : Expr {
    std::string_view rawText;

    IntegerExpr(std::string_view text, std::size_t off)
        : Expr(off), rawText(text) {}
};

struct BoolExpr final : Expr {
    bool value;

    BoolExpr(bool val, std::size_t off)
        : Expr(off), value(val) {}
};

struct NameExpr final : Expr {
    std::string_view name;

    NameExpr(std::string_view n, std::size_t off)
        : Expr(off), name(n) {}
};

struct UnaryExpr final : Expr {
    UnaryOp op;
    std::unique_ptr<Expr> operand;

    UnaryExpr(UnaryOp o, std::unique_ptr<Expr> expr, std::size_t off)
        : Expr(off), op(o), operand(std::move(expr)) {}
};

struct BinaryExpr final : Expr {
    BinaryOp op;
    std::unique_ptr<Expr> left;
    std::unique_ptr<Expr> right;

    BinaryExpr(BinaryOp o, std::unique_ptr<Expr> lhs, std::unique_ptr<Expr> rhs, std::size_t off)
        : Expr(off), op(o), left(std::move(lhs)), right(std::move(rhs)) {}
};

struct CallExpr final : Expr {
    std::string_view callee;
    std::vector<std::unique_ptr<Expr>> args;
    bool isArrowCall = false;

    CallExpr(std::string_view fnName,
             std::vector<std::unique_ptr<Expr>> arguments,
             std::size_t off,
             bool arrowCall = false)
        : Expr(off), callee(fnName), args(std::move(arguments)), isArrowCall(arrowCall) {}
};

// Represents `start..end` (half-open) or `start..=end` (inclusive).
struct RangeExpr final : Expr {
    std::unique_ptr<Expr> start;
    std::unique_ptr<Expr> end;
    bool isInclusive = false;

    RangeExpr(std::unique_ptr<Expr> s,
              std::unique_ptr<Expr> e,
              std::size_t off,
              bool inclusive = false)
        : Expr(off), start(std::move(s)), end(std::move(e)), isInclusive(inclusive) {}
};

// Represents membership tests such as `x in 0..100` or `x in 0..=100`.
// `domain` is kept as a general Expr so future non-range domains remain representable.
struct InExpr final : Expr {
    std::unique_ptr<Expr> value;
    std::unique_ptr<Expr> domain;

    InExpr(std::unique_ptr<Expr> val, std::unique_ptr<Expr> dom, std::size_t off)
        : Expr(off), value(std::move(val)), domain(std::move(dom)) {}
};

// Represents chained relational comparisons such as `0 <= x < 100` without duplicating
// intermediate operands, preserving single-evaluation and short-circuit semantics.
struct ChainedComparisonExpr final : Expr {
    std::vector<std::unique_ptr<Expr>> operands;
    std::vector<BinaryOp> ops;

    ChainedComparisonExpr(std::vector<std::unique_ptr<Expr>> opsOperands,
                          std::vector<BinaryOp> operators,
                          std::size_t off)
        : Expr(off), operands(std::move(opsOperands)), ops(std::move(operators)) {}
};

struct BlockStmt;

// Represents either standalone `code { ... }` or the shorthand `{ ... }`
// initializer of `code let name = { ... };`.
struct CodeBlockExpr final : Expr {
    std::unique_ptr<BlockStmt> body;

    CodeBlockExpr(std::unique_ptr<BlockStmt> blk, std::size_t off);
    ~CodeBlockExpr() override;
};

struct Stmt {
    std::size_t offset = 0;

    explicit Stmt(std::size_t off) : offset(off) {}
    virtual ~Stmt() = default;

    Stmt(const Stmt&) = delete;
    Stmt& operator=(const Stmt&) = delete;
};

struct BlockStmt final : Stmt {
    std::vector<std::unique_ptr<Stmt>> statements;

    BlockStmt(std::vector<std::unique_ptr<Stmt>> stmts, std::size_t off)
        : Stmt(off), statements(std::move(stmts)) {}
};

struct VarDeclStmt final : Stmt {
    VarDeclKind kind;
    bool isCode = false;
    std::string_view name;
    // Empty when the type annotation is omitted and must be inferred.
    std::string_view typeName;
    std::size_t typeOffset = 0;
    std::unique_ptr<Expr> initializer;

    VarDeclStmt(VarDeclKind k,
                std::string_view varName,
                std::string_view type,
                std::size_t typeOff,
                std::unique_ptr<Expr> init,
                std::size_t off,
                bool codeBinding = false)
        : Stmt(off),
          kind(k),
          isCode(codeBinding),
          name(varName),
          typeName(type),
          typeOffset(typeOff),
          initializer(std::move(init)) {}
};

struct AssignStmt final : Stmt {
    AssignOp op;
    std::string_view target;
    std::unique_ptr<Expr> value;

    AssignStmt(AssignOp o, std::string_view lhs, std::unique_ptr<Expr> rhs, std::size_t off)
        : Stmt(off), op(o), target(lhs), value(std::move(rhs)) {}
};

struct IncDecStmt final : Stmt {
    IncDecOp op;
    std::string_view target;

    IncDecStmt(IncDecOp o, std::string_view lhs, std::size_t off)
        : Stmt(off), op(o), target(lhs) {}
};

struct ReturnStmt final : Stmt {
    // Null for `return;` in void functions.
    std::unique_ptr<Expr> value;

    ReturnStmt(std::unique_ptr<Expr> val, std::size_t off)
        : Stmt(off), value(std::move(val)) {}
};

struct IfStmt final : Stmt {
    std::unique_ptr<Expr> condition;
    std::unique_ptr<BlockStmt> thenBranch;
    // Either nullptr, another IfStmt (`else if`), or a BlockStmt (`else`).
    std::unique_ptr<Stmt> elseBranch;

    IfStmt(std::unique_ptr<Expr> cond,
           std::unique_ptr<BlockStmt> thenBlk,
           std::unique_ptr<Stmt> elseStmt,
           std::size_t off)
        : Stmt(off),
          condition(std::move(cond)),
          thenBranch(std::move(thenBlk)),
          elseBranch(std::move(elseStmt)) {}
};

struct ForCondStmt final : Stmt {
    std::unique_ptr<Expr> condition;
    std::unique_ptr<BlockStmt> body;

    ForCondStmt(std::unique_ptr<Expr> cond, std::unique_ptr<BlockStmt> blk, std::size_t off)
        : Stmt(off), condition(std::move(cond)), body(std::move(blk)) {}
};

struct ForInStmt final : Stmt {
    std::string_view varName;
    std::size_t varOffset = 0;
    std::unique_ptr<Expr> iterable;
    std::unique_ptr<BlockStmt> body;

    ForInStmt(std::string_view var,
              std::size_t varOff,
              std::unique_ptr<Expr> iter,
              std::unique_ptr<BlockStmt> blk,
              std::size_t off)
        : Stmt(off),
          varName(var),
          varOffset(varOff),
          iterable(std::move(iter)),
          body(std::move(blk)) {}
};

struct ForInfiniteStmt final : Stmt {
    std::unique_ptr<BlockStmt> body;

    ForInfiniteStmt(std::unique_ptr<BlockStmt> blk, std::size_t off)
        : Stmt(off), body(std::move(blk)) {}
};

struct CallStmt final : Stmt {
    std::unique_ptr<CallExpr> call;

    CallStmt(std::unique_ptr<CallExpr> c, std::size_t off)
        : Stmt(off), call(std::move(c)) {}
};

struct ContractStmt final : Stmt {
    ContractStmtKind kind;
    std::unique_ptr<Expr> predicate;

    ContractStmt(ContractStmtKind k, std::unique_ptr<Expr> pred, std::size_t off)
        : Stmt(off), kind(k), predicate(std::move(pred)) {}
};

struct ContractClause {
    ContractClauseKind kind;
    std::unique_ptr<Expr> predicate;
    std::size_t offset = 0;
};

struct Parameter {
    std::string_view name;
    std::string_view typeName;
    std::size_t offset = 0;
    std::size_t typeOffset = 0;
};

struct FunctionDecl {
    bool isExported = false;
    bool isCode = false;
    std::string_view name;
    std::vector<Parameter> params;
    std::string_view returnTypeName;
    std::size_t returnTypeOffset = 0;
    std::vector<ContractClause> contracts;
    std::unique_ptr<BlockStmt> body;
    std::size_t offset = 0;
};

struct Program {
    std::vector<FunctionDecl> functions;
};

inline CodeBlockExpr::CodeBlockExpr(std::unique_ptr<BlockStmt> blk, std::size_t off)
    : Expr(off), body(std::move(blk)) {}

inline CodeBlockExpr::~CodeBlockExpr() = default;

}  // namespace yurion
