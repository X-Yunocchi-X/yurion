#include "lexer.hpp"

#include <cstddef>
#include <string>
#include <string_view>

namespace yurion {

namespace {

bool isAsciiAlpha(unsigned char c) {
    return (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z');
}

bool isAsciiDigit(unsigned char c) {
    return c >= '0' && c <= '9';
}

bool isIdentStart(unsigned char c) {
    return isAsciiAlpha(c) || c == '_';
}

bool isIdentContinue(unsigned char c) {
    return isIdentStart(c) || isAsciiDigit(c);
}

bool isAsciiWhitespace(unsigned char c) {
    return c == ' ' || c == '\t' || c == '\r' || c == '\n';
}

TokenKind classifyIdentifier(std::string_view text) {
    if (text == "func") return TokenKind::KwFunc;
    if (text == "export") return TokenKind::KwExport;
    if (text == "code") return TokenKind::KwCode;
    if (text == "let") return TokenKind::KwLet;
    if (text == "var") return TokenKind::KwVar;
    if (text == "const") return TokenKind::KwConst;
    if (text == "return") return TokenKind::KwReturn;
    if (text == "if") return TokenKind::KwIf;
    if (text == "else") return TokenKind::KwElse;
    if (text == "for") return TokenKind::KwFor;
    if (text == "in") return TokenKind::KwIn;
    if (text == "true") return TokenKind::KwTrue;
    if (text == "false") return TokenKind::KwFalse;
    if (text == "requires") return TokenKind::KwRequires;
    if (text == "ensures") return TokenKind::KwEnsures;
    if (text == "prove") return TokenKind::KwProve;
    if (text == "assert") return TokenKind::KwAssert;
    if (text == "trustme") return TokenKind::KwTrustme;
    return TokenKind::Identifier;
}

class Scanner {
public:
    explicit Scanner(std::string_view source) : source_(source) {}

    LexResult scanAll() {
        LexResult result;

        while (true) {
            skipWhitespaceAndComments();
            if (isAtEnd()) {
                break;
            }
            scanNext(result);
        }

        result.tokens.push_back(Token{TokenKind::EndOfFile, {}, source_.size()});
        return result;
    }

private:
    bool isAtEnd() const {
        return pos_ >= source_.size();
    }

    unsigned char peek(std::size_t lookahead = 0) const {
        const std::size_t index = pos_ + lookahead;
        if (index >= source_.size()) {
            return 0;
        }
        return static_cast<unsigned char>(source_[index]);
    }

    unsigned char advance() {
        return static_cast<unsigned char>(source_[pos_++]);
    }

    bool match(unsigned char expected) {
        if (isAtEnd() || peek() != expected) {
            return false;
        }
        ++pos_;
        return true;
    }

    Token makeToken(TokenKind kind, std::size_t start) const {
        return Token{kind, source_.substr(start, pos_ - start), start};
    }

    void skipWhitespaceAndComments() {
        while (!isAtEnd()) {
            const unsigned char c = peek();
            if (isAsciiWhitespace(c)) {
                ++pos_;
                continue;
            }
            if (c == '/' && peek(1) == '/') {
                pos_ += 2;
                // Single-line comments run until LF or EOF; arbitrary UTF-8 bytes are allowed inside.
                while (!isAtEnd() && peek() != '\n') {
                    ++pos_;
                }
                continue;
            }
            break;
        }
    }

    void scanNext(LexResult& result) {
        const std::size_t start = pos_;
        const unsigned char c = advance();

        if (isIdentStart(c)) {
            while (!isAtEnd() && isIdentContinue(peek())) {
                ++pos_;
            }
            const std::string_view lexeme = source_.substr(start, pos_ - start);
            result.tokens.push_back(Token{classifyIdentifier(lexeme), lexeme, start});
            return;
        }

        if (isAsciiDigit(c)) {
            while (!isAtEnd() && isAsciiDigit(peek())) {
                ++pos_;
            }
            result.tokens.push_back(makeToken(TokenKind::IntegerLiteral, start));
            return;
        }

        switch (c) {
            case '+':
                if (match('+')) {
                    result.tokens.push_back(makeToken(TokenKind::PlusPlus, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::PlusEqual, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Plus, start));
                }
                return;

            case '-':
                if (match('-')) {
                    result.tokens.push_back(makeToken(TokenKind::MinusMinus, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::MinusEqual, start));
                } else if (match('>')) {
                    result.tokens.push_back(makeToken(TokenKind::Arrow, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Minus, start));
                }
                return;

            case '*':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::StarEqual : TokenKind::Star, start));
                return;

            case '/':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::SlashEqual : TokenKind::Slash, start));
                return;

            case '%':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::PercentEqual : TokenKind::Percent, start));
                return;

            case '=':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::EqualEqual : TokenKind::Equal, start));
                return;

            case '!':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::BangEqual : TokenKind::Bang, start));
                return;

            case '<':
                if (match('<')) {
                    result.tokens.push_back(
                        makeToken(match('=') ? TokenKind::LessLessEqual : TokenKind::LessLess, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::LessEqual, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Less, start));
                }
                return;

            case '>':
                if (match('>')) {
                    result.tokens.push_back(
                        makeToken(match('=') ? TokenKind::GreaterGreaterEqual : TokenKind::GreaterGreater, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::GreaterEqual, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Greater, start));
                }
                return;

            case '&':
                if (match('&')) {
                    result.tokens.push_back(makeToken(TokenKind::AmpAmp, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::AmpEqual, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Amp, start));
                }
                return;

            case '|':
                if (match('|')) {
                    result.tokens.push_back(makeToken(TokenKind::PipePipe, start));
                } else if (match('=')) {
                    result.tokens.push_back(makeToken(TokenKind::PipeEqual, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Pipe, start));
                }
                return;

            case '^':
                result.tokens.push_back(
                    makeToken(match('=') ? TokenKind::CaretEqual : TokenKind::Caret, start));
                return;

            case '~':
                result.tokens.push_back(makeToken(TokenKind::Tilde, start));
                return;

            case '(':
                result.tokens.push_back(makeToken(TokenKind::LParen, start));
                return;

            case ')':
                result.tokens.push_back(makeToken(TokenKind::RParen, start));
                return;

            case '{':
                result.tokens.push_back(makeToken(TokenKind::LBrace, start));
                return;

            case '}':
                result.tokens.push_back(makeToken(TokenKind::RBrace, start));
                return;

            case '[':
                result.tokens.push_back(makeToken(TokenKind::LBracket, start));
                return;

            case ']':
                result.tokens.push_back(makeToken(TokenKind::RBracket, start));
                return;

            case ',':
                result.tokens.push_back(makeToken(TokenKind::Comma, start));
                return;

            case ';':
                result.tokens.push_back(makeToken(TokenKind::Semicolon, start));
                return;

            case ':':
                result.tokens.push_back(makeToken(TokenKind::Colon, start));
                return;

            case '.':
                if (match('.')) {
                    result.tokens.push_back(
                        makeToken(match('=') ? TokenKind::DotDotEqual : TokenKind::DotDot, start));
                } else {
                    result.tokens.push_back(makeToken(TokenKind::Dot, start));
                }
                return;

            default:
                result.errors.push_back(LexError{"unexpected character", start});
                return;
        }
    }

    std::string_view source_;
    std::size_t pos_ = 0;
};

}  // namespace

LexResult lex(std::string_view source) {
    Scanner scanner(source);
    return scanner.scanAll();
}

std::string_view tokenKindName(TokenKind kind) {
    switch (kind) {
        case TokenKind::KwFunc: return "KwFunc";
        case TokenKind::KwExport: return "KwExport";
        case TokenKind::KwCode: return "KwCode";
        case TokenKind::KwLet: return "KwLet";
        case TokenKind::KwVar: return "KwVar";
        case TokenKind::KwConst: return "KwConst";
        case TokenKind::KwReturn: return "KwReturn";
        case TokenKind::KwIf: return "KwIf";
        case TokenKind::KwElse: return "KwElse";
        case TokenKind::KwFor: return "KwFor";
        case TokenKind::KwIn: return "KwIn";
        case TokenKind::KwTrue: return "KwTrue";
        case TokenKind::KwFalse: return "KwFalse";
        case TokenKind::KwRequires: return "KwRequires";
        case TokenKind::KwEnsures: return "KwEnsures";
        case TokenKind::KwProve: return "KwProve";
        case TokenKind::KwAssert: return "KwAssert";
        case TokenKind::KwTrustme: return "KwTrustme";
        case TokenKind::Identifier: return "Identifier";
        case TokenKind::IntegerLiteral: return "IntegerLiteral";
        case TokenKind::Plus: return "Plus";
        case TokenKind::Minus: return "Minus";
        case TokenKind::Star: return "Star";
        case TokenKind::Slash: return "Slash";
        case TokenKind::Percent: return "Percent";
        case TokenKind::PlusPlus: return "PlusPlus";
        case TokenKind::MinusMinus: return "MinusMinus";
        case TokenKind::Amp: return "Amp";
        case TokenKind::Pipe: return "Pipe";
        case TokenKind::Caret: return "Caret";
        case TokenKind::Tilde: return "Tilde";
        case TokenKind::LessLess: return "LessLess";
        case TokenKind::GreaterGreater: return "GreaterGreater";
        case TokenKind::Equal: return "Equal";
        case TokenKind::PlusEqual: return "PlusEqual";
        case TokenKind::MinusEqual: return "MinusEqual";
        case TokenKind::StarEqual: return "StarEqual";
        case TokenKind::SlashEqual: return "SlashEqual";
        case TokenKind::PercentEqual: return "PercentEqual";
        case TokenKind::AmpEqual: return "AmpEqual";
        case TokenKind::PipeEqual: return "PipeEqual";
        case TokenKind::CaretEqual: return "CaretEqual";
        case TokenKind::LessLessEqual: return "LessLessEqual";
        case TokenKind::GreaterGreaterEqual: return "GreaterGreaterEqual";
        case TokenKind::EqualEqual: return "EqualEqual";
        case TokenKind::BangEqual: return "BangEqual";
        case TokenKind::Less: return "Less";
        case TokenKind::Greater: return "Greater";
        case TokenKind::LessEqual: return "LessEqual";
        case TokenKind::GreaterEqual: return "GreaterEqual";
        case TokenKind::Bang: return "Bang";
        case TokenKind::AmpAmp: return "AmpAmp";
        case TokenKind::PipePipe: return "PipePipe";
        case TokenKind::LParen: return "LParen";
        case TokenKind::RParen: return "RParen";
        case TokenKind::LBrace: return "LBrace";
        case TokenKind::RBrace: return "RBrace";
        case TokenKind::LBracket: return "LBracket";
        case TokenKind::RBracket: return "RBracket";
        case TokenKind::Comma: return "Comma";
        case TokenKind::Semicolon: return "Semicolon";
        case TokenKind::Colon: return "Colon";
        case TokenKind::Dot: return "Dot";
        case TokenKind::DotDot: return "DotDot";
        case TokenKind::DotDotEqual: return "DotDotEqual";
        case TokenKind::Arrow: return "Arrow";
        case TokenKind::EndOfFile: return "EndOfFile";
    }
    return "Unknown";
}

}  // namespace yurion
