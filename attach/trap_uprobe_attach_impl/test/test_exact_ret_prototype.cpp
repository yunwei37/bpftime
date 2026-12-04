// Native experiment using the real bpftime trap engine, without BPF helper admission changes.
#include "trap_uprobe_attach_impl.hpp"
#include <atomic>
#include <cerrno>
#include <csignal>
#include <cstdio>
#include <cstring>
#include <thread>
#include <vector>
#include <sys/syscall.h>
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
    const unsigned workers = argc > 1 ? unsigned(std::stoul(argv[1])) : 1;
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
    {
        bpftime::attach::trap::trap_attach_impl engine;
        int id = engine.create_uprobe_at(owned_ret_site, [](const bpftime::pt_regs &r) {
            hits.fetch_add(1, std::memory_order_relaxed);
            if (r.ax != 7 || r.ip != reinterpret_cast<uintptr_t>(owned_ret_site) || !(r.flags & 1) || !r.sp)
                bad_context.fetch_add(1, std::memory_order_relaxed);
            errno = EBUSY;
        });
        if (id < 0) { std::printf("attach_error=%d\n", id); return 6; }
        raise(SIGTRAP);
        std::vector<std::thread> threads;
        for (unsigned i = 0; i < workers; ++i) threads.emplace_back(exercise, 2000);
        for (auto &t : threads) t.join();
        if (engine.detach_by_id(id)) return 7;
        restored = std::memcmp(original, start, size) == 0;
        const auto count = hits.load(); exercise(10);
        if (hits.load() != count) return 8;
    }
    raise(SIGTRAP);
    sigaction(SIGTRAP, &old, nullptr);
    const bool ok = restored && hits == workers * 2000 && !bad_context && !bad_host && forwarded == 2;
    std::printf("{\"workers\":%u,\"hits\":%u,\"expected_hits\":%u,\"bad_context\":%u,\"bad_host\":%u,\"forwarded\":%d,\"bytes_restored\":%s,\"cet_query\":%ld,\"cet_errno\":%d,\"cet_status\":%lu,\"accepted\":%s}\n",
        workers, hits.load(), workers * 2000, bad_context.load(), bad_host.load(), int(forwarded), restored ? "true" : "false", cet_result, cet_errno, cet_status, ok ? "true" : "false");
    return ok ? 0 : 2;
}
