// Native experiment using the real bpftime trap engine, without BPF helper admission changes.
#include "trap_uprobe_attach_impl.hpp"
#include <atomic>
#include <cerrno>
#include <csignal>
#include <cstdio>
#include <cstring>
#include <latch>
#include <thread>
#include <vector>
#include <sys/syscall.h>
#include <sys/mman.h>
#include <unistd.h>

extern "C" int owned_target(int);
extern "C" unsigned char owned_ret_site[], owned_target_end[];
asm(".text\n.p2align 4\n.global owned_target\n.type owned_target,@function\n"
    "owned_target: test %edi,%edi\njz 1f\nmov $7,%eax\nstc\n"
    ".global owned_ret_site\nowned_ret_site: ret\n"
    "1: mov $9,%eax\nclc\nret\n.global owned_target_end\nowned_target_end:\n"
    ".size owned_target,.-owned_target\n");
static std::atomic<unsigned> hits{}, bad_context{}, bad_host{};
static volatile sig_atomic_t forwarded;
static uintptr_t watched_begin, watched_end;
static int deny_write, deny_restore, denied;
static bool deny_rollback;
extern "C" int __real_mprotect(void *, size_t, int);
extern "C" int __wrap_mprotect(void *address, size_t length, int protection) {
    if (uintptr_t(address) >= watched_begin && uintptr_t(address) < watched_end) {
        int &remaining = (protection & PROT_WRITE) ? deny_write : deny_restore;
        if (remaining) {
            if (remaining > 0) --remaining;
            if (!(protection & PROT_WRITE) && deny_rollback) deny_write = -1;
            ++denied; errno = EACCES; return -1;
        }
    }
    return __real_mprotect(address, length, protection);
}
static int protection_at(void *address) {
    FILE *f = std::fopen("/proc/self/maps", "r");
    if (!f) return -1;
    char line[1024], permissions[5]; unsigned long lo, hi; int result = -1;
    while (std::fgets(line, sizeof line, f))
        if (std::sscanf(line, "%lx-%lx %4s", &lo, &hi, permissions) == 3 &&
                uintptr_t(address) >= lo && uintptr_t(address) < hi) {
            result = (permissions[0]=='r' ? PROT_READ : 0) |
                     (permissions[1]=='w' ? PROT_WRITE : 0) |
                     (permissions[2]=='x' ? PROT_EXEC : 0); break;
        }
    std::fclose(f); return result;
}
static int permission_case(const std::string &mode) {
    const size_t page = size_t(sysconf(_SC_PAGESIZE));
    auto *code = static_cast<unsigned char *>(mmap(nullptr, page, PROT_READ|PROT_WRITE,
        MAP_PRIVATE|MAP_ANONYMOUS, -1, 0));
    const unsigned char original[] = {0xb8,7,0,0,0,0xf9,0xc3,0x90};
    if (code == MAP_FAILED) return 10;
    std::memcpy(code, original, sizeof original);
    if (mprotect(code, page, PROT_READ|PROT_EXEC)) return 11;
    watched_begin = uintptr_t(code); watched_end = watched_begin + page;
    auto call = reinterpret_cast<int (*)()>(code);
    bpftime::attach::trap::trap_attach_impl engine;
    auto attach = [&] { return engine.create_uprobe_at(code+6, [](const bpftime::pt_regs &) { ++hits; }); };
    if (call() != 7) return 12;
    int failure = 0, recovery = 0; bool intermediate_trap = false;
    if (mode == "arm-write" || mode == "arm-rx" || mode == "arm-rollback") {
        if (mode == "arm-write") deny_write = 1;
        else deny_restore = 1;
        deny_rollback = mode == "arm-rollback";
        failure = attach(); intermediate_trap = code[6] == 0xcc;
        if (failure != -EIO || call() != 7 || hits != 0 ||
                intermediate_trap != (mode == "arm-rollback")) return 13;
        deny_write = deny_restore = 0; deny_rollback = false;
        const int id = attach();
        if (id < 0 || call() != 7 || hits != 1) return 14;
        recovery = engine.detach_by_id(id);
    } else if (mode == "detach-write" || mode == "detach-rx") {
        int id = attach();
        if (id < 0 || call() != 7 || hits != 1) return 15;
        if (mode == "detach-write") deny_write = -1; else deny_restore = 1;
        failure = engine.detach_by_id(id); intermediate_trap = code[6] == 0xcc;
        if (failure != -EIO || call() != 7 ||
                hits != (mode == "detach-write" ? 2u : 1u)) return 16;
        deny_write = deny_restore = 0;
        if (mode == "detach-rx") {
            id = attach(); if (id < 0 || call() != 7 || hits != 2) return 17;
        }
        recovery = engine.detach_by_id(id);
    } else return 18;
    const auto after = hits.load();
    const bool ok = recovery == 0 && denied > 0 &&
        std::memcmp(code, original, sizeof original) == 0 &&
        protection_at(code) == (PROT_READ|PROT_EXEC) && call() == 7 && hits == after;
    std::printf("{\"case\":\"%s\",\"failure\":%d,\"recovery\":%d,\"denied_mprotect\":%d,\"intermediate_trap\":%s,\"hits\":%u,\"bytes_restored\":%s,\"final_protection\":%d,\"accepted\":%s}\n",
        mode.c_str(), failure, recovery, denied, intermediate_trap ? "true" : "false",
        hits.load(), std::memcmp(code, original, sizeof original)==0 ? "true" : "false",
        protection_at(code), ok ? "true" : "false");
    return ok ? 0 : 19;
}
static void previous(int) { forwarded = forwarded + 1; }
static void exercise(unsigned iterations) {
    for (unsigned i = 0; i < iterations; ++i) {
        for (int argument : {1, 0}) {
            int value; unsigned long flags;
            errno = EMSGSIZE;
            asm volatile("call owned_target\n\tpushfq\n\tpopq %1"
                : "=a"(value), "=r"(flags) : "D"(argument)
                : "rcx", "rdx", "rsi", "r8", "r9", "r10", "r11", "cc", "memory");
            if (value != (argument ? 7 : 9) || (flags & 1) != unsigned(argument) || errno != EMSGSIZE)
                bad_host.fetch_add(1, std::memory_order_relaxed);
        }
    }
}
int main(int argc, char **argv) {
    if (argc == 3 && std::string(argv[1]) == "fault") return permission_case(argv[2]);
    const unsigned workers = argc > 1 ? unsigned(std::stoul(argv[1])) : 1;
    const bool late = argc > 2 && std::string(argv[2]) == "late";
    if (workers != 1 && workers != 4) return 3;
    static_assert(std::atomic<unsigned>::is_always_lock_free);
    const auto *start = reinterpret_cast<unsigned char *>(owned_target);
    const auto size = owned_target_end - start;
    unsigned char original[64];
    if (size > sizeof original || *owned_ret_site != 0xc3) return 4;
    std::memcpy(original, start, size);
    struct sigaction old{}, host{}; host.sa_handler = previous; sigemptyset(&host.sa_mask);
    if (sigaction(SIGTRAP, &host, &old)) return 5;
    unsigned long cet_status = 0; errno = 0;
    const long cet_result = syscall(SYS_arch_prctl, 0x5005, &cet_status);
    const int cet_errno = errno;
    exercise(10);
    bool restored = false;
    std::latch started(workers), go(1);
    std::vector<std::thread> threads;
    if (late) {
        for (unsigned i = 0; i < workers; ++i) threads.emplace_back([&] {
            exercise(10); started.count_down(); go.wait(); exercise(2000);
        });
        started.wait();
    }
    {
        bpftime::attach::trap::trap_attach_impl engine;
        int id = engine.create_uprobe_at(owned_ret_site, [](const bpftime::pt_regs &r) {
            hits.fetch_add(1, std::memory_order_relaxed);
            if (r.ax != 7 || r.ip != reinterpret_cast<uintptr_t>(owned_ret_site) || !(r.flags & 1) || !r.sp)
                bad_context.fetch_add(1, std::memory_order_relaxed);
            errno = EBUSY;
        });
        if (id < 0) {
            if (late) { go.count_down(); for (auto &t : threads) t.join(); }
            std::printf("attach_error=%d\n", id); return 6;
        }
        raise(SIGTRAP);
        if (late) go.count_down();
        else for (unsigned i = 0; i < workers; ++i) threads.emplace_back(exercise, 2000);
        for (auto &t : threads) t.join();
        if (engine.detach_by_id(id)) return 7;
        restored = std::memcmp(original, start, size) == 0;
        const auto count = hits.load(); exercise(10);
        if (hits.load() != count) return 8;
    }
    raise(SIGTRAP);
    sigaction(SIGTRAP, &old, nullptr);
    const bool ok = restored && hits == workers * 2000 && !bad_context && !bad_host && forwarded == 2;
    std::printf("{\"workers\":%u,\"preexisting_threads\":%s,\"hits\":%u,\"expected_hits\":%u,\"bad_context\":%u,\"bad_host\":%u,\"forwarded\":%d,\"bytes_restored\":%s,\"cet_query\":%ld,\"cet_errno\":%d,\"cet_status\":%lu,\"accepted\":%s}\n",
        workers, late ? "true" : "false", hits.load(), workers * 2000, bad_context.load(), bad_host.load(), int(forwarded), restored ? "true" : "false", cet_result, cet_errno, cet_status, ok ? "true" : "false");
    return ok ? 0 : 2;
}
