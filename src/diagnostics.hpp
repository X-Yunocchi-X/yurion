#pragma once

#include <cstddef>
#include <string>
#include <string_view>

namespace yurion {

struct SourceLocation {
    std::size_t line = 1;    // 1-based line number
    std::size_t column = 1;  // 1-based byte/character column on the line
    std::size_t lineStart = 0;
    std::size_t lineEnd = 0;  // Excludes trailing '\r' and '\n'
};

// Computes 1-based line and column for `offset` within `source`.
// Correctly handles LF, CRLF, empty files, and offsets at or past EOF.
SourceLocation locateOffset(std::string_view source, std::size_t offset);

// Formats a compiler error with source location, line snippet, and caret.
std::string formatSourceDiagnostic(std::string_view fileName,
                                   std::string_view source,
                                   std::size_t offset,
                                   std::string_view message);

// Formats a concise single-line location string: "<file>:<line>:<col>".
std::string formatLocationString(std::string_view fileName,
                                 std::string_view source,
                                 std::size_t offset);

}  // namespace yurion
