cmake_minimum_required(VERSION 3.21)

project(yurion LANGUAGES CXX)

find_package(LLVM 21.1 REQUIRED CONFIG)

message(STATUS "Found LLVM ${LLVM_PACKAGE_VERSION}")

add_executable(yurion src/main.cpp)

set_target_properties(yurion PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_include_directories(yurion SYSTEM PRIVATE
    ${LLVM_INCLUDE_DIRS}
)

separate_arguments(LLVM_DEFINITIONS_LIST
    NATIVE_COMMAND "${LLVM_DEFINITIONS}"
)

target_compile_options(yurion PRIVATE
    ${LLVM_DEFINITIONS_LIST}
)

llvm_map_components_to_libnames(LLVM_LIBS core support)

target_link_libraries(yurion PRIVATE ${LLVM_LIBS})

add_library(yurion_lexer STATIC src/lexer.cpp)

set_target_properties(yurion_lexer PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_include_directories(yurion_lexer PUBLIC
    ${CMAKE_CURRENT_SOURCE_DIR}/src
)

add_executable(lexer_tests tests/lexer_tests.cpp)

set_target_properties(lexer_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(lexer_tests PRIVATE yurion_lexer)

enable_testing()
add_test(NAME yurion_lexer_tests COMMAND lexer_tests)
