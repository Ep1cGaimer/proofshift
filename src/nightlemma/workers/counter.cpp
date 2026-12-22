// Counts what `new` hands out, so that the memory of two versions can be compared. Loaded before the code under test, and never while anything is timed.
#include <cstddef>
#include <cstdlib>
#include <malloc.h>
#include <new>

static long long used = 0, peak = 0;

static void* take(std::size_t size) {
    void* p = std::malloc(size ? size : 1);
    if (!p) throw std::bad_alloc();
    used += static_cast<long long>(malloc_usable_size(p));
    if (used > peak) peak = used;
    return p;
}

static void give(void* p) {
    if (p) used -= static_cast<long long>(malloc_usable_size(p));
    std::free(p);
}

void* operator new(std::size_t size) { return take(size); }
void* operator new[](std::size_t size) { return take(size); }
void operator delete(void* p) noexcept { give(p); }
void operator delete[](void* p) noexcept { give(p); }
void operator delete(void* p, std::size_t) noexcept { give(p); }
void operator delete[](void* p, std::size_t) noexcept { give(p); }

extern "C" void nl_count_start() { peak = used; }
extern "C" long long nl_count_used() { return used; }
extern "C" long long nl_count_peak() { return peak; }
