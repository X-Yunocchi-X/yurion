#pragma once

#include "parser.hpp"

#include <cstddef>
#include <string>
#include <string_view>
#include <vector>

namespace yurion {

enum class Type {
    I32,
    Bool,
    Void,
    Error,
};

struct SemaError {
    std::string message;
    std::size_t offset = 0;
};

struct SemaResult {
    std::vector<SemaError> errors;

    bool ok() const {
        return errors.empty();
    }
};

// Performs semantic analysis on a successfully parsed program.
// Refuses to analyze if `parseResult` contains a syntax error.
SemaResult analyze(const ParseResult& parseResult);

std::string_view typeName(Type type);

}  // namespace yurion
