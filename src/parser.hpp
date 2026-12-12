#pragma once

#include "ast.hpp"
#include "lexer.hpp"

#include <cstddef>
#include <optional>
#include <string>

namespace yurion {

struct ParseError {
    std::string message;
    std::size_t offset = 0;
};

struct ParseResult {
    Program program;
    std::optional<ParseError> error;

    bool ok() const {
        return !error.has_value();
    }
};

// Parses a token stream produced by `lex()`.
// Refuses to parse if `lexResult.errors` is non-empty, and stops on the first syntax error.
// The resulting AST borrows string_view slices from the original source buffer.
ParseResult parse(const LexResult& lexResult);

}  // namespace yurion
