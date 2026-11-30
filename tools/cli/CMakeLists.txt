add_executable(
    bpftime-cli-cpp
    main.cpp
    software_perf_sampler.cpp
)

set_target_properties(bpftime-cli-cpp PROPERTIES OUTPUT_NAME "bpftime")

if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64|AMD64)$")
  target_sources(bpftime-cli-cpp PRIVATE static_loader.cpp)
  target_link_libraries(bpftime-cli-cpp PRIVATE elf)
  target_link_options(bpftime-cli-cpp PRIVATE "-Wl,--wrap=ptrace")
  if(BPFTIME_ENABLE_UNIT_TESTING AND TARGET bpftime-syscall-server)
    find_package(Python3 REQUIRED COMPONENTS Interpreter)
    add_executable(bpftime-static-loader-client test_static_loader_client.c)
    target_compile_options(bpftime-static-loader-client PRIVATE -ffreestanding -fno-stack-protector -fno-pie)
    target_link_options(bpftime-static-loader-client PRIVATE -nostdlib -static -no-pie -Wl,--entry=_start)
    add_library(bpftime-static-loader-fault SHARED test_static_loader_fault.c)
    set_target_properties(bpftime-static-loader-fault PROPERTIES
      OUTPUT_NAME bpftime-syscall-server
      LIBRARY_OUTPUT_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/static-loader-fault")
    add_test(NAME cli-static-loader COMMAND ${Python3_EXECUTABLE}
      ${CMAKE_CURRENT_SOURCE_DIR}/test_static_loader.py
      $<TARGET_FILE:bpftime-cli-cpp> $<TARGET_FILE:bpftime-static-loader-client>
      $<TARGET_FILE:bpftime-syscall-server> $<TARGET_FILE:bpftime-static-loader-fault>)
  endif()
endif()

target_include_directories(bpftime-cli-cpp PRIVATE ${FRIDA_CORE_INSTALL_DIR} ${SPDLOG_INCLUDE} ${argparse_INCLUDE} ${CMAKE_CURRENT_SOURCE_DIR}/../../runtime/include ${CMAKE_CURRENT_SOURCE_DIR}/../../runtime/src ${CMAKE_CURRENT_SOURCE_DIR}/../../vm/vm-core/include)
target_link_libraries(bpftime-cli-cpp PRIVATE spdlog::spdlog ${FRIDA_CORE_INSTALL_DIR}/libfrida-core.a argparse spdlog::spdlog bpftime_vm_compat runtime)
# Link the VM compat static libs exactly once via runtime to avoid duplicate symbols
if(${BPFTIME_UBPF_JIT})
  add_dependencies(bpftime-cli-cpp bpftime_ubpf_vm)
  target_link_options(bpftime-cli-cpp PUBLIC "-Wl,--whole-archive" "$<TARGET_FILE:bpftime_ubpf_vm>" "-Wl,--no-whole-archive")
  target_link_libraries(bpftime-cli-cpp PUBLIC bpftime_ubpf_vm)
endif()
if(${BPFTIME_LLVM_JIT})
  add_dependencies(bpftime-cli-cpp bpftime_llvm_vm llvmbpf_vm)
  target_sources(bpftime-cli-cpp PRIVATE $<TARGET_OBJECTS:bpftime_llvm_vm_obj>)
  target_link_libraries(bpftime-cli-cpp PUBLIC bpftime_llvm_vm)
endif()
set_property(TARGET bpftime-cli-cpp PROPERTY CXX_STANDARD 20)

target_compile_definitions(bpftime-cli-cpp PRIVATE _GNU_SOURCE)

add_dependencies(bpftime-cli-cpp spdlog::spdlog FridaCore argparse spdlog runtime bpftime_vm bpftime_vm_compat)

install(TARGETS bpftime-cli-cpp CONFIGURATIONS Release Debug RelWithDebInfo DESTINATION ~/.bpftime)

if(CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64|AMD64)$")
  target_link_libraries(bpftime-cli-cpp PRIVATE thread_db)
endif()

if(BPFTIME_ENABLE_UNIT_TESTING AND CMAKE_SYSTEM_NAME STREQUAL "Linux" AND CMAKE_SYSTEM_PROCESSOR MATCHES "^(x86_64|amd64|AMD64)$")
  find_package(Python3 COMPONENTS Interpreter REQUIRED)
  add_executable(bpftime-software-perf-test-helper test/software_perf_helper.c)
  target_link_libraries(bpftime-software-perf-test-helper PRIVATE pthread)
  target_compile_options(bpftime-software-perf-test-helper PRIVATE -fno-omit-frame-pointer)
  add_test(NAME software_perf_sampler
    COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/test/software_perf_sampler.py
      $<TARGET_FILE:bpftime-cli-cpp> $<TARGET_FILE:bpftime-syscall-server>
      $<TARGET_FILE:bpftime-software-perf-test-helper>)
  set_tests_properties(software_perf_sampler PROPERTIES SKIP_RETURN_CODE 77 TIMEOUT 40)
  if(BPFTIME_UBPF_JIT)
    set_tests_properties(software_perf_sampler PROPERTIES ENVIRONMENT "BPFTIME_VM_NAME=ubpf")
  endif()
  if(BPFTIME_LLVM_JIT AND BPFTIME_UBPF_JIT)
    add_test(NAME software_perf_sampler_llvm
      COMMAND ${Python3_EXECUTABLE} ${CMAKE_CURRENT_SOURCE_DIR}/test/software_perf_sampler.py
        $<TARGET_FILE:bpftime-cli-cpp> $<TARGET_FILE:bpftime-syscall-server>
        $<TARGET_FILE:bpftime-software-perf-test-helper>)
    set_tests_properties(software_perf_sampler_llvm PROPERTIES
      SKIP_RETURN_CODE 77 TIMEOUT 40 ENVIRONMENT "BPFTIME_VM_NAME=llvm")
  endif()
endif()
