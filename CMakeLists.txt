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

add_library(yurion_parser STATIC src/parser.cpp)

set_target_properties(yurion_parser PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(yurion_parser PUBLIC yurion_lexer)

add_library(yurion_sema STATIC src/sema.cpp)

set_target_properties(yurion_sema PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(yurion_sema PUBLIC yurion_parser)

add_executable(parser_tests tests/parser_tests.cpp)

set_target_properties(parser_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(parser_tests PRIVATE yurion_parser)

add_executable(sema_tests tests/sema_tests.cpp)

set_target_properties(sema_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(sema_tests PRIVATE yurion_sema)

add_library(yurion_abstract_value STATIC src/abstract_value.cpp)

set_target_properties(yurion_abstract_value PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_include_directories(yurion_abstract_value PUBLIC
    ${CMAKE_CURRENT_SOURCE_DIR}/src
)

target_include_directories(yurion_abstract_value SYSTEM PUBLIC
    ${LLVM_INCLUDE_DIRS}
)

target_compile_options(yurion_abstract_value PUBLIC
    ${LLVM_DEFINITIONS_LIST}
)

llvm_map_components_to_libnames(LLVM_SUPPORT_LIBS support)
target_link_libraries(yurion_abstract_value PUBLIC ${LLVM_SUPPORT_LIBS})

add_executable(abstract_value_tests tests/abstract_value_tests.cpp)

set_target_properties(abstract_value_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(abstract_value_tests PRIVATE yurion_abstract_value)

add_library(yurion_fact_analysis STATIC src/fact_analysis.cpp)

set_target_properties(yurion_fact_analysis PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(yurion_fact_analysis PUBLIC
    yurion_sema
    yurion_abstract_value
)

add_executable(fact_analysis_tests tests/fact_analysis_tests.cpp)

set_target_properties(fact_analysis_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)

target_link_libraries(fact_analysis_tests PRIVATE yurion_fact_analysis)

enable_testing()
add_test(NAME yurion_lexer_tests COMMAND lexer_tests)
add_test(NAME yurion_parser_tests COMMAND parser_tests)
add_test(NAME yurion_sema_tests COMMAND sema_tests)
add_test(NAME yurion_abstract_value_tests COMMAND abstract_value_tests)
add_test(NAME yurion_fact_analysis_tests COMMAND fact_analysis_tests)

add_library(yurion_codegen STATIC src/codegen.cpp)
target_link_libraries(yurion_codegen PUBLIC yurion_fact_analysis ${LLVM_LIBS})

add_executable(codegen_tests tests/codegen_tests.cpp)
target_link_libraries(codegen_tests PRIVATE yurion_codegen)
set_target_properties(yurion_codegen codegen_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)
add_test(NAME yurion_codegen_tests COMMAND codegen_tests)
find_program(YURION_LLI lli PATHS "${LLVM_TOOLS_BINARY_DIR}" NO_DEFAULT_PATH)
find_program(YURION_OPT opt PATHS "${LLVM_TOOLS_BINARY_DIR}" NO_DEFAULT_PATH)
if(YURION_LLI AND YURION_OPT)
    add_test(NAME yurion_codegen_execution
        COMMAND codegen_tests "${YURION_LLI}" "${YURION_OPT}")
else()
    message(WARNING "LLVM lli or opt unavailable; skipping CodeGen execution tests")
endif()

add_library(yurion_code_demand STATIC src/code_demand.cpp)
target_link_libraries(yurion_code_demand PUBLIC yurion_fact_analysis)

add_executable(code_demand_tests tests/code_demand_tests.cpp)
target_link_libraries(code_demand_tests PRIVATE yurion_code_demand)
set_target_properties(yurion_code_demand code_demand_tests PROPERTIES
    CXX_STANDARD 20
    CXX_STANDARD_REQUIRED ON
    CXX_EXTENSIONS OFF
)
add_test(NAME yurion_code_demand_tests COMMAND code_demand_tests)
