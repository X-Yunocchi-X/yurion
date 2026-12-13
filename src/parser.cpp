#include "parser.hpp"

#include <cstddef>
#include <memory>
#include <optional>
#include <string>
#include <utility>
#include <vector>

namespace yurion {

namespace {

struct BinaryOpInfo {
    BinaryOp op;
    int precedence;
};

std::optional<BinaryOpInfo> getBinaryOpInfo(TokenKind kind) {
    // Precedence from lowest (1) to highest (10).
    // Bitwise operators intentionally bind tighter than comparison operators.
    switch (kind) {
        case TokenKind::PipePipe: return BinaryOpInfo{BinaryOp::LogicalOr, 1};
        case TokenKind::AmpAmp: return BinaryOpInfo{BinaryOp::LogicalAnd, 2};
        case TokenKind::EqualEqual: return BinaryOpInfo{BinaryOp::Eq, 3};
        case TokenKind::BangEqual: return BinaryOpInfo{BinaryOp::Ne, 3};
        case TokenKind::Less: return BinaryOpInfo{BinaryOp::Lt, 4};
        case TokenKind::LessEqual: return BinaryOpInfo{BinaryOp::Le, 4};
        case TokenKind::Greater: return BinaryOpInfo{BinaryOp::Gt, 4};
        case TokenKind::GreaterEqual: return BinaryOpInfo{BinaryOp::Ge, 4};
        case TokenKind::Pipe: return BinaryOpInfo{BinaryOp::BitOr, 5};
        case TokenKind::Caret: return BinaryOpInfo{BinaryOp::BitXor, 6};
        case TokenKind::Amp: return BinaryOpInfo{BinaryOp::BitAnd, 7};
        case TokenKind::LessLess: return BinaryOpInfo{BinaryOp::Shl, 8};
        case TokenKind::GreaterGreater: return BinaryOpInfo{BinaryOp::Shr, 8};
        case TokenKind::Plus: return BinaryOpInfo{BinaryOp::Add, 9};
        case TokenKind::Minus: return BinaryOpInfo{BinaryOp::Sub, 9};
        case TokenKind::Star: return BinaryOpInfo{BinaryOp::Mul, 10};
        case TokenKind::Slash: return BinaryOpInfo{BinaryOp::Div, 10};
        case TokenKind::Percent: return BinaryOpInfo{BinaryOp::Mod, 10};
        default: return std::nullopt;
    }
}

std::optional<AssignOp> getAssignOp(TokenKind kind) {
    switch (kind) {
        case TokenKind::Equal: return AssignOp::Assign;
        case TokenKind::PlusEqual: return AssignOp::AddAssign;
        case TokenKind::MinusEqual: return AssignOp::SubAssign;
        case TokenKind::StarEqual: return AssignOp::MulAssign;
        case TokenKind::SlashEqual: return AssignOp::DivAssign;
        case TokenKind::PercentEqual: return AssignOp::ModAssign;
        case TokenKind::AmpEqual: return AssignOp::BitAndAssign;
        case TokenKind::PipeEqual: return AssignOp::BitOrAssign;
        case TokenKind::CaretEqual: return AssignOp::BitXorAssign;
        case TokenKind::LessLessEqual: return AssignOp::ShlAssign;
        case TokenKind::GreaterGreaterEqual: return AssignOp::ShrAssign;
        default: return std::nullopt;
    }
}

class Parser {
public:
    explicit Parser(const std::vector<Token>& tokens) : tokens_(tokens) {}

    ParseResult parseProgram() {
        ParseResult result;
        while (!isAtEnd() && !hasError()) {
            auto fn = parseFunctionDecl();
            if (hasError()) {
                break;
            }
            result.program.functions.push_back(std::move(*fn));
        }
        result.error = std::move(error_);
        return result;
    }

private:
    bool hasError() const {
        return error_.has_value();
    }

    const Token& peek(std::size_t lookahead = 0) const {
        const std::size_t index = pos_ + lookahead;
        if (index >= tokens_.size()) {
            return tokens_.back();
        }
        return tokens_[index];
    }

    bool isAtEnd() const {
        return peek().kind == TokenKind::EndOfFile;
    }

    const Token& advance() {
        const Token& current = peek();
        if (!isAtEnd()) {
            ++pos_;
        }
        return current;
    }

    bool match(TokenKind kind) {
        if (peek().kind != kind) {
            return false;
        }
        advance();
        return true;
    }

    void setError(std::string message, std::size_t offset) {
        if (!error_.has_value()) {
            error_ = ParseError{std::move(message), offset};
        }
    }

    const Token* expect(TokenKind kind, const char* message) {
        if (peek().kind != kind) {
            setError(message, peek().offset);
            return nullptr;
        }
        return &advance();
    }

    std::optional<FunctionDecl> parseFunctionDecl() {
        FunctionDecl fn;
        fn.offset = peek().offset;

        if (match(TokenKind::KwExport)) {
            fn.isExported = true;
        }

        if (match(TokenKind::KwCode)) {
            fn.isCode = true;
            if (peek().kind == TokenKind::KwExport) {
                setError("invalid modifier combination: 'export' cannot follow 'code'", peek().offset);
                return std::nullopt;
            }
        }

        if (!expect(TokenKind::KwFunc, "expected 'func' keyword")) {
            return std::nullopt;
        }

        const Token* nameTok = expect(TokenKind::Identifier, "expected function name");
        if (!nameTok) {
            return std::nullopt;
        }
        fn.name = nameTok->lexeme;

        if (!expect(TokenKind::LParen, "expected '(' after function name")) {
            return std::nullopt;
        }

        if (peek().kind != TokenKind::RParen) {
            while (!hasError()) {
                const Token* paramName = expect(TokenKind::Identifier, "expected parameter name");
                if (!paramName) {
                    return std::nullopt;
                }
                if (!expect(TokenKind::Colon, "expected ':' after parameter name")) {
                    return std::nullopt;
                }
                const Token* paramType = expect(TokenKind::Identifier, "expected parameter type name");
                if (!paramType) {
                    return std::nullopt;
                }

                fn.params.push_back(Parameter{
                    paramName->lexeme,
                    paramType->lexeme,
                    paramName->offset,
                    paramType->offset,
                });

                if (!match(TokenKind::Comma)) {
                    break;
                }
            }
        }

        if (!expect(TokenKind::RParen, "expected ')' after parameter list")) {
            return std::nullopt;
        }

        const Token* retType = expect(TokenKind::Identifier, "expected explicit return type");
        if (!retType) {
            return std::nullopt;
        }
        fn.returnTypeName = retType->lexeme;
        fn.returnTypeOffset = retType->offset;

        while (!hasError() &&
               (peek().kind == TokenKind::KwRequires || peek().kind == TokenKind::KwEnsures)) {
            const bool isRequires = (peek().kind == TokenKind::KwRequires);
            const std::size_t clauseOffset = advance().offset;
            auto predicate = parseExpr();
            if (!predicate) {
                return std::nullopt;
            }
            fn.contracts.push_back(ContractClause{
                isRequires ? ContractClauseKind::Requires : ContractClauseKind::Ensures,
                std::move(predicate),
                clauseOffset,
            });
        }

        fn.body = parseBlock();
        if (!fn.body) {
            return std::nullopt;
        }

        return fn;
    }

    std::unique_ptr<BlockStmt> parseBlock() {
        const Token* openBrace = expect(TokenKind::LBrace, "expected '{'");
        if (!openBrace) {
            return nullptr;
        }

        std::vector<std::unique_ptr<Stmt>> statements;
        while (!isAtEnd() && peek().kind != TokenKind::RBrace && !hasError()) {
            auto stmt = parseStatement();
            if (!stmt) {
                return nullptr;
            }
            statements.push_back(std::move(stmt));
        }

        if (!expect(TokenKind::RBrace, "expected '}' to close block")) {
            return nullptr;
        }

        return std::make_unique<BlockStmt>(std::move(statements), openBrace->offset);
    }

    std::unique_ptr<Stmt> parseStatement() {
        switch (peek().kind) {
            case TokenKind::LBrace:
                return parseBlock();
            case TokenKind::KwCode:
                return parseCodeStmt();
            case TokenKind::KwLet:
                return parseVarDecl(VarDeclKind::Let, false, peek().offset);
            case TokenKind::KwVar:
                return parseVarDecl(VarDeclKind::Var, false, peek().offset);
            case TokenKind::KwConst:
                return parseVarDecl(VarDeclKind::Const, false, peek().offset);
            case TokenKind::KwReturn:
                return parseReturnStmt();
            case TokenKind::KwIf:
                return parseIfStmt();
            case TokenKind::KwFor:
                return parseForStmt();
            case TokenKind::KwProve:
                return parseContractStmt(ContractStmtKind::Prove);
            case TokenKind::KwAssert:
                return parseContractStmt(ContractStmtKind::Assert);
            case TokenKind::KwTrustme:
                return parseContractStmt(ContractStmtKind::Trustme);
            case TokenKind::Identifier:
                return parseIdentifierStmt();
            default:
                setError("expected statement", peek().offset);
                return nullptr;
        }
    }

    std::unique_ptr<Stmt> parseCodeStmt() {
        const std::size_t codeOffset = advance().offset;  // consume `code`

        if (peek().kind == TokenKind::KwLet) {
            return parseVarDecl(VarDeclKind::Let, true, codeOffset);
        }
        if (peek().kind == TokenKind::KwVar) {
            setError("'code var' is not supported", peek().offset);
            return nullptr;
        }
        if (peek().kind == TokenKind::KwConst) {
            setError("'code const' is not supported", peek().offset);
            return nullptr;
        }
        setError("expected 'let' after 'code' in statement", peek().offset);
        return nullptr;
    }

    std::unique_ptr<Stmt> parseVarDecl(VarDeclKind kind, bool isCode, std::size_t startOffset) {
        advance();  // consume `let` / `var` / `const`

        const Token* nameTok = expect(TokenKind::Identifier, "expected variable name");
        if (!nameTok) {
            return nullptr;
        }

        std::string_view typeName;
        std::size_t typeOffset = 0;
        if (match(TokenKind::Colon)) {
            const Token* typeTok = expect(TokenKind::Identifier, "expected type name after ':'");
            if (!typeTok) {
                return nullptr;
            }
            typeName = typeTok->lexeme;
            typeOffset = typeTok->offset;
        }

        if (!expect(TokenKind::Equal, "expected '=' in variable declaration")) {
            return nullptr;
        }

        std::unique_ptr<Expr> init;
        if (isCode && peek().kind == TokenKind::LBrace) {
            const std::size_t blockOffset = peek().offset;
            auto block = parseBlock();
            if (!block) {
                return nullptr;
            }
            init = std::make_unique<CodeBlockExpr>(std::move(block), blockOffset);
        } else {
            init = parseExpr();
            if (!init) {
                return nullptr;
            }
        }

        if (!expect(TokenKind::Semicolon, "expected ';' after variable declaration")) {
            return nullptr;
        }

        return std::make_unique<VarDeclStmt>(
            kind, nameTok->lexeme, typeName, typeOffset, std::move(init), startOffset, isCode);
    }

    std::unique_ptr<Stmt> parseContractStmt(ContractStmtKind kind) {
        const std::size_t startOffset = advance().offset;
        auto predicate = parseExpr();
        if (!predicate) {
            return nullptr;
        }
        if (!expect(TokenKind::Semicolon, "expected ';' after contract statement")) {
            return nullptr;
        }
        return std::make_unique<ContractStmt>(kind, std::move(predicate), startOffset);
    }

    std::unique_ptr<Stmt> parseReturnStmt() {
        const std::size_t startOffset = advance().offset;

        if (match(TokenKind::Semicolon)) {
            return std::make_unique<ReturnStmt>(nullptr, startOffset);
        }

        auto value = parseExpr();
        if (!value) {
            return nullptr;
        }

        if (!expect(TokenKind::Semicolon, "expected ';' after return expression")) {
            return nullptr;
        }

        return std::make_unique<ReturnStmt>(std::move(value), startOffset);
    }

    std::unique_ptr<Stmt> parseIfStmt() {
        const std::size_t startOffset = advance().offset;

        auto condition = parseExpr();
        if (!condition) {
            return nullptr;
        }

        auto thenBranch = parseBlock();
        if (!thenBranch) {
            return nullptr;
        }

        std::unique_ptr<Stmt> elseBranch;
        if (match(TokenKind::KwElse)) {
            if (peek().kind == TokenKind::KwIf) {
                elseBranch = parseIfStmt();
            } else {
                elseBranch = parseBlock();
            }
            if (!elseBranch) {
                return nullptr;
            }
        }

        return std::make_unique<IfStmt>(
            std::move(condition), std::move(thenBranch), std::move(elseBranch), startOffset);
    }

    std::unique_ptr<Stmt> parseForStmt() {
        const std::size_t startOffset = advance().offset;

        // Infinite loop: `for { ... }`
        if (peek().kind == TokenKind::LBrace) {
            auto body = parseBlock();
            if (!body) {
                return nullptr;
            }
            return std::make_unique<ForInfiniteStmt>(std::move(body), startOffset);
        }

        // Range or iterable loop: `for ident in iterable { ... }`
        if (peek().kind == TokenKind::Identifier && peek(1).kind == TokenKind::KwIn) {
            const Token& varTok = advance();
            advance();  // consume `in`

            auto iterable = parseExpr();
            if (!iterable) {
                return nullptr;
            }

            if (peek().kind == TokenKind::DotDot || peek().kind == TokenKind::DotDotEqual) {
                const bool inclusive = (peek().kind == TokenKind::DotDotEqual);
                const std::size_t rangeOffset = advance().offset;
                auto endExpr = parseExpr();
                if (!endExpr) {
                    return nullptr;
                }
                iterable = std::make_unique<RangeExpr>(
                    std::move(iterable), std::move(endExpr), rangeOffset, inclusive);
            }

            auto body = parseBlock();
            if (!body) {
                return nullptr;
            }

            return std::make_unique<ForInStmt>(
                varTok.lexeme, varTok.offset, std::move(iterable), std::move(body), startOffset);
        }

        // Condition loop: `for cond { ... }`
        auto condition = parseExpr();
        if (!condition) {
            return nullptr;
        }

        auto body = parseBlock();
        if (!body) {
            return nullptr;
        }

        return std::make_unique<ForCondStmt>(std::move(condition), std::move(body), startOffset);
    }

    std::unique_ptr<Stmt> parseIdentifierStmt() {
        const TokenKind nextKind = peek(1).kind;

        if (nextKind == TokenKind::LParen || nextKind == TokenKind::Arrow) {
            const std::size_t startOffset = peek().offset;
            auto expr = parsePostfix();
            if (!expr) {
                return nullptr;
            }
            auto* rawCall = dynamic_cast<CallExpr*>(expr.get());
            if (!rawCall) {
                setError("expected function call statement", startOffset);
                return nullptr;
            }
            std::unique_ptr<CallExpr> call(static_cast<CallExpr*>(expr.release()));
            if (!expect(TokenKind::Semicolon, "expected ';' after function call")) {
                return nullptr;
            }
            return std::make_unique<CallStmt>(std::move(call), startOffset);
        }

        if (nextKind == TokenKind::PlusPlus || nextKind == TokenKind::MinusMinus) {
            const Token& targetTok = advance();
            const Token& opTok = advance();
            if (!expect(TokenKind::Semicolon, "expected ';' after increment/decrement statement")) {
                return nullptr;
            }
            const IncDecOp op =
                opTok.kind == TokenKind::PlusPlus ? IncDecOp::PostInc : IncDecOp::PostDec;
            return std::make_unique<IncDecStmt>(op, targetTok.lexeme, targetTok.offset);
        }

        if (const auto assignOp = getAssignOp(nextKind); assignOp.has_value()) {
            const Token& targetTok = advance();
            advance();  // consume assignment operator
            auto value = parseExpr();
            if (!value) {
                return nullptr;
            }
            if (!expect(TokenKind::Semicolon, "expected ';' after assignment")) {
                return nullptr;
            }
            return std::make_unique<AssignStmt>(
                *assignOp, targetTok.lexeme, std::move(value), targetTok.offset);
        }

        setError("expected assignment, increment/decrement, or function call", peek(1).offset);
        return nullptr;
    }

    std::unique_ptr<Expr> parseExpr(int minPrecedence = 1) {
        auto lhs = parseUnary();
        if (!lhs) {
            return nullptr;
        }

        while (!hasError()) {
            // Level 4: membership check `lhs in start..end` / `lhs in start..=end` / `lhs in domain`.
            if (peek().kind == TokenKind::KwIn && minPrecedence <= 4) {
                const std::size_t inOffset = advance().offset;
                auto domain = parseExpr(5);
                if (!domain) {
                    return nullptr;
                }
                if (peek().kind == TokenKind::DotDot || peek().kind == TokenKind::DotDotEqual) {
                    const bool inclusive = (peek().kind == TokenKind::DotDotEqual);
                    const std::size_t rangeOffset = advance().offset;
                    auto endExpr = parseExpr(5);
                    if (!endExpr) {
                        return nullptr;
                    }
                    domain = std::make_unique<RangeExpr>(
                        std::move(domain), std::move(endExpr), rangeOffset, inclusive);
                }
                lhs = std::make_unique<InExpr>(std::move(lhs), std::move(domain), inOffset);
                continue;
            }

            const auto info = getBinaryOpInfo(peek().kind);
            if (!info.has_value() || info->precedence < minPrecedence) {
                break;
            }

            // Level 4: relational operators (<, <=, >, >=) support chaining (`0 <= x < 100`)
            // without duplicating intermediate operands.
            if (info->precedence == 4) {
                const std::size_t firstOpOffset = advance().offset;
                auto second = parseExpr(5);
                if (!second) {
                    return nullptr;
                }

                const auto nextInfo = getBinaryOpInfo(peek().kind);
                if (nextInfo.has_value() && nextInfo->precedence == 4) {
                    std::vector<std::unique_ptr<Expr>> operands;
                    std::vector<BinaryOp> ops;
                    operands.push_back(std::move(lhs));
                    operands.push_back(std::move(second));
                    ops.push_back(info->op);

                    while (!hasError()) {
                        const auto chainInfo = getBinaryOpInfo(peek().kind);
                        if (!chainInfo.has_value() || chainInfo->precedence != 4) {
                            break;
                        }
                        advance();
                        auto nextOperand = parseExpr(5);
                        if (!nextOperand) {
                            return nullptr;
                        }
                        ops.push_back(chainInfo->op);
                        operands.push_back(std::move(nextOperand));
                    }

                    lhs = std::make_unique<ChainedComparisonExpr>(
                        std::move(operands), std::move(ops), firstOpOffset);
                    continue;
                }

                lhs = std::make_unique<BinaryExpr>(
                    info->op, std::move(lhs), std::move(second), firstOpOffset);
                continue;
            }

            const std::size_t opOffset = advance().offset;
            auto rhs = parseExpr(info->precedence + 1);
            if (!rhs) {
                return nullptr;
            }

            lhs = std::make_unique<BinaryExpr>(
                info->op, std::move(lhs), std::move(rhs), opOffset);
        }

        return lhs;
    }

    std::unique_ptr<Expr> parseUnary() {
        switch (peek().kind) {
            case TokenKind::Plus: {
                const std::size_t off = advance().offset;
                auto operand = parseUnary();
                return operand ? std::make_unique<UnaryExpr>(UnaryOp::Plus, std::move(operand), off)
                               : nullptr;
            }
            case TokenKind::Minus: {
                const std::size_t off = advance().offset;
                auto operand = parseUnary();
                return operand ? std::make_unique<UnaryExpr>(UnaryOp::Minus, std::move(operand), off)
                               : nullptr;
            }
            case TokenKind::Bang: {
                const std::size_t off = advance().offset;
                auto operand = parseUnary();
                return operand ? std::make_unique<UnaryExpr>(UnaryOp::LogicalNot, std::move(operand), off)
                               : nullptr;
            }
            case TokenKind::Tilde: {
                const std::size_t off = advance().offset;
                auto operand = parseUnary();
                return operand ? std::make_unique<UnaryExpr>(UnaryOp::BitNot, std::move(operand), off)
                               : nullptr;
            }
            default:
                return parsePostfix();
        }
    }

    std::unique_ptr<Expr> parsePostfix() {
        auto expr = parsePrimary();
        if (!expr) {
            return nullptr;
        }

        while (!hasError() && match(TokenKind::Arrow)) {
            const Token* calleeTok =
                expect(TokenKind::Identifier, "expected function name after '->'");
            if (!calleeTok) {
                return nullptr;
            }
            expr = parseCallArgs(*calleeTok, std::move(expr));
            if (!expr) {
                return nullptr;
            }
        }

        return expr;
    }

    std::unique_ptr<Expr> parsePrimary() {
        const Token& tok = peek();
        switch (tok.kind) {
            case TokenKind::IntegerLiteral:
                advance();
                return std::make_unique<IntegerExpr>(tok.lexeme, tok.offset);

            case TokenKind::KwTrue:
                advance();
                return std::make_unique<BoolExpr>(true, tok.offset);

            case TokenKind::KwFalse:
                advance();
                return std::make_unique<BoolExpr>(false, tok.offset);

            case TokenKind::KwCode: {
                const std::size_t codeOffset = advance().offset;
                auto body = parseBlock();
                if (!body) {
                    return nullptr;
                }
                return std::make_unique<CodeBlockExpr>(std::move(body), codeOffset);
            }

            case TokenKind::Identifier:
                if (peek(1).kind == TokenKind::LParen) {
                    const Token& calleeTok = advance();
                    return parseCallArgs(calleeTok, nullptr);
                }
                advance();
                return std::make_unique<NameExpr>(tok.lexeme, tok.offset);

            case TokenKind::LParen: {
                advance();
                auto inner = parseExpr();
                if (!inner) {
                    return nullptr;
                }
                if (!expect(TokenKind::RParen, "expected ')' after expression")) {
                    return nullptr;
                }
                return inner;
            }

            default:
                setError("expected expression", tok.offset);
                return nullptr;
        }
    }

    std::unique_ptr<CallExpr> parseCallArgs(const Token& calleeTok,
                                            std::unique_ptr<Expr> firstArg) {
        if (!expect(TokenKind::LParen, "expected '(' in function call")) {
            return nullptr;
        }

        const bool isArrowCall = (firstArg != nullptr);
        std::vector<std::unique_ptr<Expr>> args;
        if (firstArg) {
            args.push_back(std::move(firstArg));
        }

        if (peek().kind != TokenKind::RParen) {
            while (!hasError()) {
                auto arg = parseExpr();
                if (!arg) {
                    return nullptr;
                }
                if (calleeTok.lexeme == "clamp" &&
                    (peek().kind == TokenKind::DotDot || peek().kind == TokenKind::DotDotEqual)) {
                    const bool inclusive = (peek().kind == TokenKind::DotDotEqual);
                    const std::size_t rangeOffset = advance().offset;
                    auto endExpr = parseExpr();
                    if (!endExpr) {
                        return nullptr;
                    }
                    arg = std::make_unique<RangeExpr>(
                        std::move(arg), std::move(endExpr), rangeOffset, inclusive);
                }
                args.push_back(std::move(arg));

                if (!match(TokenKind::Comma)) {
                    break;
                }
            }
        }

        if (!expect(TokenKind::RParen, "expected ')' after call arguments")) {
            return nullptr;
        }

        return std::make_unique<CallExpr>(
            calleeTok.lexeme, std::move(args), calleeTok.offset, isArrowCall);
    }

    const std::vector<Token>& tokens_;
    std::size_t pos_ = 0;
    std::optional<ParseError> error_;
};

}  // namespace

ParseResult parse(const LexResult& lexResult) {
    if (!lexResult.errors.empty()) {
        ParseResult result;
        result.error = ParseError{
            "cannot parse: input contains lexical errors",
            lexResult.errors.front().offset,
        };
        return result;
    }

    if (lexResult.tokens.empty() || lexResult.tokens.back().kind != TokenKind::EndOfFile) {
        ParseResult result;
        result.error = ParseError{"invalid token stream: missing EndOfFile token", 0};
        return result;
    }

    Parser parser(lexResult.tokens);
    return parser.parseProgram();
}

}  // namespace yurion
