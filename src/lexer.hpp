#pragma once

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

namespace yurion {

enum class TokenKind {
    // Keywords
    KwFunc,
    KwExport,
    KwCode,
    KwLet,
    KwVar,
    KwConst,
    KwReturn,
    KwIf,
    KwElse,
    KwFor,
    KwIn,
    KwTrue,
    KwFalse,
    KwRequires,
    KwEnsures,
    KwProve,
    KwAssert,
    KwTrustme,

    // Identifiers and literals
    Identifier,
    IntegerLiteral,

    // Arithmetic and increment/decrement operators
    Plus,
    Minus,
    Star,
    Slash,
    Percent,
    PlusPlus,
    MinusMinus,

    // Bitwise operators
    Amp,
    Pipe,
    Caret,
    Tilde,
    LessLess,
    GreaterGreater,

    // Assignment and compound assignment operators
    Equal,
    PlusEqual,
    MinusEqual,
    StarEqual,
    SlashEqual,
    PercentEqual,
    AmpEqual,
    PipeEqual,
    CaretEqual,
    LessLessEqual,
    GreaterGreaterEqual,

    // Comparison operators
    EqualEqual,
    BangEqual,
    Less,
    Greater,
    LessEqual,
    GreaterEqual,

    // Logical operators
    Bang,
    AmpAmp,
    PipePipe,

    // Brackets
    LParen,
    RParen,
    LBrace,
    RBrace,
    LBracket,
    RBracket,

    // Punctuation and range
    Comma,
    Semicolon,
    Colon,
    Dot,
    DotDot,
    DotDotEqual,
    Arrow,

    // Special
    EndOfFile,
};

// Token stores a non-owning view (`lexeme`) into the original source buffer.
// Callers must keep the source buffer alive for the entire lifetime of any
// Token returned by `lex()`.
struct Token {
    TokenKind kind;
    std::string_view lexeme;
    std::size_t offset;
};

struct LexError {
    std::string message;
    std::size_t offset;
};

struct LexResult {
    std::vector<Token> tokens;
    std::vector<LexError> errors;
};

// Tokenizes `source` in a single linear pass and always appends an EndOfFile token.
// The returned tokens borrow slices from `source`; do not pass a temporary string
// if you intend to inspect `Token::lexeme` afterward.
LexResult lex(std::string_view source);

std::string_view tokenKindName(TokenKind kind);

}  // namespace yurion
