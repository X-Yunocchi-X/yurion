#include "lexer.hpp"

#include <cstddef>
#include <iostream>
#include <string>
#include <string_view>
#include <vector>

namespace {

using yurion::LexResult;
using yurion::Token;
using yurion::TokenKind;
using yurion::tokenKindName;

int gFailures = 0;

void fail(int line, const std::string& message) {
    std::cerr << "FAIL (line " << line << "): " << message << '\n';
    ++gFailures;
}

#define CHECK(cond)                                                 \
    do {                                                            \
        if (!(cond)) {                                              \
            fail(__LINE__, "condition failed: " #cond);             \
        }                                                           \
    } while (false)

struct ExpectedToken {
    TokenKind kind;
    std::string_view lexeme;
};

void checkTokens(int line, const LexResult& result, const std::vector<ExpectedToken>& expected) {
    if (!result.errors.empty()) {
        fail(line, "expected 0 errors, got " + std::to_string(result.errors.size()));
    }
    if (result.tokens.size() != expected.size()) {
        fail(line,
             "token count mismatch: expected " + std::to_string(expected.size()) +
                 ", got " + std::to_string(result.tokens.size()));
        return;
    }
    for (std::size_t i = 0; i < expected.size(); ++i) {
        const Token& actual = result.tokens[i];
        if (actual.kind != expected[i].kind || actual.lexeme != expected[i].lexeme) {
            fail(line,
                 "token[" + std::to_string(i) + "] mismatch: expected (" +
                     std::string(tokenKindName(expected[i].kind)) + ", \"" +
                     std::string(expected[i].lexeme) + "\"), got (" +
                     std::string(tokenKindName(actual.kind)) + ", \"" +
                     std::string(actual.lexeme) + "\")");
        }
    }
}

void testAddFunction() {
    const std::string source =
        "export func add(a: i32, b: i32) i32 {\n"
        "    return a + b;\n"
        "}\n";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::KwExport, "export"},
        {TokenKind::KwFunc, "func"},
        {TokenKind::Identifier, "add"},
        {TokenKind::LParen, "("},
        {TokenKind::Identifier, "a"},
        {TokenKind::Colon, ":"},
        {TokenKind::Identifier, "i32"},
        {TokenKind::Comma, ","},
        {TokenKind::Identifier, "b"},
        {TokenKind::Colon, ":"},
        {TokenKind::Identifier, "i32"},
        {TokenKind::RParen, ")"},
        {TokenKind::Identifier, "i32"},
        {TokenKind::LBrace, "{"},
        {TokenKind::KwReturn, "return"},
        {TokenKind::Identifier, "a"},
        {TokenKind::Plus, "+"},
        {TokenKind::Identifier, "b"},
        {TokenKind::Semicolon, ";"},
        {TokenKind::RBrace, "}"},
        {TokenKind::EndOfFile, ""},
    });

    CHECK(result.tokens[0].offset == 0);
    CHECK(result.tokens[1].offset == 7);
    CHECK(result.tokens[2].offset == 12);
    CHECK(result.tokens.back().offset == source.size());
}

void testKeywordsAndIdentifiers() {
    const std::string source =
        "func export code let var const return if else for in true false "
        "requires ensures prove assert trustme "
        "fn mut while code1 to guarantees result i32 usize isize void Func VAR True func1 letter variable _x_9";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::KwFunc, "func"},
        {TokenKind::KwExport, "export"},
        {TokenKind::KwCode, "code"},
        {TokenKind::KwLet, "let"},
        {TokenKind::KwVar, "var"},
        {TokenKind::KwConst, "const"},
        {TokenKind::KwReturn, "return"},
        {TokenKind::KwIf, "if"},
        {TokenKind::KwElse, "else"},
        {TokenKind::KwFor, "for"},
        {TokenKind::KwIn, "in"},
        {TokenKind::KwTrue, "true"},
        {TokenKind::KwFalse, "false"},
        {TokenKind::KwRequires, "requires"},
        {TokenKind::KwEnsures, "ensures"},
        {TokenKind::KwProve, "prove"},
        {TokenKind::KwAssert, "assert"},
        {TokenKind::KwTrustme, "trustme"},
        {TokenKind::Identifier, "fn"},
        {TokenKind::Identifier, "mut"},
        {TokenKind::Identifier, "while"},
        {TokenKind::Identifier, "code1"},
        {TokenKind::Identifier, "to"},
        {TokenKind::Identifier, "guarantees"},
        {TokenKind::Identifier, "result"},
        {TokenKind::Identifier, "i32"},
        {TokenKind::Identifier, "usize"},
        {TokenKind::Identifier, "isize"},
        {TokenKind::Identifier, "void"},
        {TokenKind::Identifier, "Func"},
        {TokenKind::Identifier, "VAR"},
        {TokenKind::Identifier, "True"},
        {TokenKind::Identifier, "func1"},
        {TokenKind::Identifier, "letter"},
        {TokenKind::Identifier, "variable"},
        {TokenKind::Identifier, "_x_9"},
        {TokenKind::EndOfFile, ""},
    });
}

void testIntegersAndNegativeSign() {
    const std::string source = "0 42 -42 99999999999999999999";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::IntegerLiteral, "0"},
        {TokenKind::IntegerLiteral, "42"},
        {TokenKind::Minus, "-"},
        {TokenKind::IntegerLiteral, "42"},
        {TokenKind::IntegerLiteral, "99999999999999999999"},
        {TokenKind::EndOfFile, ""},
    });
}

void testOperatorsAndLongestMatch() {
    const std::string source =
        "+ - * / % ++ -- "
        "& | ^ ~ << >> "
        "= += -= *= /= %= &= |= ^= <<= >>= "
        "== != < > <= >= "
        "! && || "
        "( ) { } [ ] , ; : . ..";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::Plus, "+"},
        {TokenKind::Minus, "-"},
        {TokenKind::Star, "*"},
        {TokenKind::Slash, "/"},
        {TokenKind::Percent, "%"},
        {TokenKind::PlusPlus, "++"},
        {TokenKind::MinusMinus, "--"},
        {TokenKind::Amp, "&"},
        {TokenKind::Pipe, "|"},
        {TokenKind::Caret, "^"},
        {TokenKind::Tilde, "~"},
        {TokenKind::LessLess, "<<"},
        {TokenKind::GreaterGreater, ">>"},
        {TokenKind::Equal, "="},
        {TokenKind::PlusEqual, "+="},
        {TokenKind::MinusEqual, "-="},
        {TokenKind::StarEqual, "*="},
        {TokenKind::SlashEqual, "/="},
        {TokenKind::PercentEqual, "%="},
        {TokenKind::AmpEqual, "&="},
        {TokenKind::PipeEqual, "|="},
        {TokenKind::CaretEqual, "^="},
        {TokenKind::LessLessEqual, "<<="},
        {TokenKind::GreaterGreaterEqual, ">>="},
        {TokenKind::EqualEqual, "=="},
        {TokenKind::BangEqual, "!="},
        {TokenKind::Less, "<"},
        {TokenKind::Greater, ">"},
        {TokenKind::LessEqual, "<="},
        {TokenKind::GreaterEqual, ">="},
        {TokenKind::Bang, "!"},
        {TokenKind::AmpAmp, "&&"},
        {TokenKind::PipePipe, "||"},
        {TokenKind::LParen, "("},
        {TokenKind::RParen, ")"},
        {TokenKind::LBrace, "{"},
        {TokenKind::RBrace, "}"},
        {TokenKind::LBracket, "["},
        {TokenKind::RBracket, "]"},
        {TokenKind::Comma, ","},
        {TokenKind::Semicolon, ";"},
        {TokenKind::Colon, ":"},
        {TokenKind::Dot, "."},
        {TokenKind::DotDot, ".."},
        {TokenKind::EndOfFile, ""},
    });
}

void testOperatorBoundariesAndNonComments() {
    // Verify:
    // - `...` -> DotDot + Dot
    // - `->`  -> Arrow (and `-`, `--`, `-=` remain distinct)
    // - `/*`  -> Slash + Star (multi-line comments are not supported)
    // - `<<==` -> LessLessEqual + Equal
    // - `>>==` -> GreaterGreaterEqual + Equal
    // - `a++++` -> Identifier + PlusPlus + PlusPlus (lexical validity only)
    const std::string source = "... ..= ..== -> - -- -= /* <<== >>== a++++";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::DotDot, ".."},
        {TokenKind::Dot, "."},
        {TokenKind::DotDotEqual, "..="},
        {TokenKind::DotDotEqual, "..="},
        {TokenKind::Equal, "="},
        {TokenKind::Arrow, "->"},
        {TokenKind::Minus, "-"},
        {TokenKind::MinusMinus, "--"},
        {TokenKind::MinusEqual, "-="},
        {TokenKind::Slash, "/"},
        {TokenKind::Star, "*"},
        {TokenKind::LessLessEqual, "<<="},
        {TokenKind::Equal, "="},
        {TokenKind::GreaterGreaterEqual, ">>="},
        {TokenKind::Equal, "="},
        {TokenKind::Identifier, "a"},
        {TokenKind::PlusPlus, "++"},
        {TokenKind::PlusPlus, "++"},
        {TokenKind::EndOfFile, ""},
    });
}

void testWhitespaceCrlfLfAndSingleLineComments() {
    // Contains UTF-8 bytes inside `//` comments ("\xE4\xB8\xAD\xE6\x96\x87" = "中文" in UTF-8).
    const std::string source =
        "let a = 1; // comment \xE4\xB8\xAD\xE6\x96\x87\r\n"
        "\tvar b = 2;\n"
        "// trailing comment without newline";

    const LexResult result = yurion::lex(source);
    checkTokens(__LINE__, result, {
        {TokenKind::KwLet, "let"},
        {TokenKind::Identifier, "a"},
        {TokenKind::Equal, "="},
        {TokenKind::IntegerLiteral, "1"},
        {TokenKind::Semicolon, ";"},
        {TokenKind::KwVar, "var"},
        {TokenKind::Identifier, "b"},
        {TokenKind::Equal, "="},
        {TokenKind::IntegerLiteral, "2"},
        {TokenKind::Semicolon, ";"},
        {TokenKind::EndOfFile, ""},
    });

    // Verify exact byte offsets across CRLF and UTF-8 comment.
    // "let a = 1; // comment " (22 bytes) + 6 UTF-8 bytes + "\r\n" (2 bytes) + "\t" (1 byte) = 31.
    CHECK(result.tokens[5].lexeme == "var");
    CHECK(result.tokens[5].offset == 31);
    CHECK(result.tokens.back().offset == source.size());
}

void testIllegalCharacters() {
    const std::string source = "let @ x = $ 1;";
    const LexResult result = yurion::lex(source);

    CHECK(result.errors.size() == 2);
    if (result.errors.size() == 2) {
        CHECK(result.errors[0].offset == 4);
        CHECK(result.errors[1].offset == 10);
    }

    CHECK(result.tokens.size() == 6);
    if (result.tokens.size() == 6) {
        CHECK(result.tokens[0].kind == TokenKind::KwLet);
        CHECK(result.tokens[1].kind == TokenKind::Identifier);
        CHECK(result.tokens[1].lexeme == "x");
        CHECK(result.tokens[1].offset == 6);
        CHECK(result.tokens[2].kind == TokenKind::Equal);
        CHECK(result.tokens[3].kind == TokenKind::IntegerLiteral);
        CHECK(result.tokens[4].kind == TokenKind::Semicolon);
        CHECK(result.tokens[5].kind == TokenKind::EndOfFile);
        CHECK(result.tokens[5].offset == source.size());
    }

    // Non-ASCII byte outside comment must also report a lexical error.
    const std::string utf8OutsideComment = "\xE4\xB8\xAD";
    const LexResult utf8Result = yurion::lex(utf8OutsideComment);
    CHECK(utf8Result.errors.size() == 3);
    CHECK(utf8Result.tokens.size() == 1);
    CHECK(utf8Result.tokens[0].kind == TokenKind::EndOfFile);
}

void testEmptyAndCommentOnlyInput() {
    {
        const std::string empty;
        const LexResult result = yurion::lex(empty);
        checkTokens(__LINE__, result, {
            {TokenKind::EndOfFile, ""},
        });
        CHECK(result.tokens[0].offset == 0);
    }
    {
        const std::string commentOnly = "  \t\r\n// only comment\n  ";
        const LexResult result = yurion::lex(commentOnly);
        checkTokens(__LINE__, result, {
            {TokenKind::EndOfFile, ""},
        });
        CHECK(result.tokens[0].offset == commentOnly.size());
    }
}

}  // namespace

int main() {
    testAddFunction();
    testKeywordsAndIdentifiers();
    testIntegersAndNegativeSign();
    testOperatorsAndLongestMatch();
    testOperatorBoundariesAndNonComments();
    testWhitespaceCrlfLfAndSingleLineComments();
    testIllegalCharacters();
    testEmptyAndCommentOnlyInput();

    if (gFailures != 0) {
        std::cerr << "lexer_tests failed with " << gFailures << " failure(s).\n";
        return 1;
    }

    std::cout << "All lexer tests passed.\n";
    return 0;
}
