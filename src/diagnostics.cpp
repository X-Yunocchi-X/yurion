#include "diagnostics.hpp"

#include <algorithm>
#include <sstream>

namespace yurion {

SourceLocation locateOffset(std::string_view source, std::size_t offset) {
    const std::size_t clamped = std::min(offset, source.size());
    std::size_t line = 1;
    std::size_t lineStart = 0;

    for (std::size_t i = 0; i < clamped; ++i) {
        if (source[i] == '\r') {
            if (i + 1 < source.size() && source[i + 1] == '\n') {
                if (i + 1 < clamped) {
                    ++i;
                    ++line;
                    lineStart = i + 1;
                } else {
                    // Offset points to '\n' inside CRLF; keep it at end of current line.
                    break;
                }
            } else {
                ++line;
                lineStart = i + 1;
            }
        } else if (source[i] == '\n') {
            ++line;
            lineStart = i + 1;
        }
    }

    std::size_t lineEnd = lineStart;
    while (lineEnd < source.size() && source[lineEnd] != '\n' && source[lineEnd] != '\r') {
        ++lineEnd;
    }

    const std::size_t colOffset = std::min(clamped, lineEnd) - lineStart;
    return SourceLocation{line, colOffset + 1, lineStart, lineEnd};
}

std::string formatLocationString(std::string_view fileName,
                                 std::string_view source,
                                 std::size_t offset) {
    const SourceLocation loc = locateOffset(source, offset);
    std::ostringstream oss;
    oss << (fileName.empty() ? "<input>" : fileName) << ':' << loc.line << ':' << loc.column;
    return oss.str();
}

std::string formatSourceDiagnostic(std::string_view fileName,
                                   std::string_view source,
                                   std::size_t offset,
                                   std::string_view message) {
    const SourceLocation loc = locateOffset(source, offset);
    const std::string lineNumStr = std::to_string(loc.line);
    const std::string gutterPad(lineNumStr.size(), ' ');
    const std::string_view lineText = source.substr(loc.lineStart, loc.lineEnd - loc.lineStart);

    // Preserve literal tabs in the caret prefix so the caret aligns regardless
    // of terminal tab-stop width.
    std::string caretPrefix;
    const std::size_t prefixLen = std::min(loc.column - 1, lineText.size());
    caretPrefix.reserve(prefixLen);
    for (std::size_t i = 0; i < prefixLen; ++i) {
        caretPrefix.push_back(lineText[i] == '\t' ? '\t' : ' ');
    }

    std::ostringstream oss;
    oss << "error: " << message << '\n'
        << gutterPad << "--> " << (fileName.empty() ? "<input>" : fileName)
        << ':' << loc.line << ':' << loc.column << '\n'
        << gutterPad << " |\n"
        << lineNumStr << " | " << lineText << '\n'
        << gutterPad << " | " << caretPrefix << '^';
    return oss.str();
}

}  // namespace yurion
