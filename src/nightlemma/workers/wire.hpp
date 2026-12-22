// How values travel between the C++ worker and C++ code under test. Included after that code.
// The text is JSON; every reader knows its type, so nothing here has to guess.
#pragma once
#include <algorithm>
#include <chrono>
#include <csetjmp>
#include <csignal>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <tuple>
#include <type_traits>
#include <unordered_map>
#include <utility>
#include <vector>

namespace nl_wire {

struct In {
    const char* at;
    void take(char c) {
        while (*at == ' ' || *at == ',') ++at;
        if (*at != c) std::abort();
        ++at;
    }
    bool ends(char c) {
        while (*at == ' ' || *at == ',') ++at;
        if (*at != c) return false;
        ++at;
        return true;
    }
    std::string word() {
        std::string out;
        take('"');
        for (; *at != '"'; ++at) {
            if (*at != '\\') { out += *at; continue; }
            ++at;
            if (*at == 'n') out += '\n';
            else if (*at == 't') out += '\t';
            else if (*at == 'r') out += '\r';
            else out += *at;
        }
        ++at;
        return out;
    }
};

using Out = std::string;

template <class T> struct Struct;  // written out for every struct of the project

inline void read(In& in, double& v) {
    std::string hex = in.word();
    std::uint64_t bits = hex == "nan" ? 0x7ff8000000000000ULL : std::strtoull(hex.c_str(), nullptr, 16);
    std::memcpy(&v, &bits, 8);
}
inline void read(In& in, std::string& v) { v = in.word(); }
inline void read(In& in, bool& v) {
    while (*in.at == ' ' || *in.at == ',') ++in.at;
    v = *in.at == 't';
    in.at += v ? 4 : 5;
}
template <class T> std::enable_if_t<std::is_integral_v<T>> read(In& in, T& v) {
    while (*in.at == ' ' || *in.at == ',') ++in.at;
    char* end;
    if constexpr (std::is_signed_v<T>) v = static_cast<T>(std::strtoll(in.at, &end, 10));
    else v = static_cast<T>(std::strtoull(in.at, &end, 10));
    in.at = end;
}
template <class T> void read(In& in, std::vector<T>& v);
template <class T> void read(In& in, std::optional<T>& v);
template <class A, class B> void read(In& in, std::pair<A, B>& v);
template <class... P> void read(In& in, std::tuple<P...>& v);
template <class T> auto read(In& in, T& v) -> decltype(Struct<T>::read(in, v)) { Struct<T>::read(in, v); }

template <class T> void read(In& in, std::vector<T>& v) {
    in.take('[');
    while (!in.ends(']')) { v.emplace_back(); read(in, v.back()); }
}
template <class T> void read(In& in, std::optional<T>& v) {
    while (*in.at == ' ' || *in.at == ',') ++in.at;
    if (*in.at == 'n') { in.at += 4; return; }
    in.take('[');
    v.emplace();
    read(in, *v);
    in.take(']');
}
template <class A, class B> void read(In& in, std::pair<A, B>& v) {
    in.take('[');
    read(in, v.first);
    read(in, v.second);
    in.take(']');
}
template <class... P> void read(In& in, std::tuple<P...>& v) {
    in.take('[');
    std::apply([&](auto&... p) { (read(in, p), ...); }, v);
    in.take(']');
}

inline void write(Out& out, double v) {
    if (v != v) { out += "\"nan\""; return; }
    std::uint64_t bits;
    std::memcpy(&bits, &v, 8);
    char text[24];
    std::snprintf(text, sizeof text, "\"%016llx\"", static_cast<unsigned long long>(bits));
    out += text;
}
inline void write(Out& out, bool v) { out += v ? "true" : "false"; }
template <class T> std::enable_if_t<std::is_integral_v<T> && !std::is_same_v<T, bool>> write(Out& out, T v) { out += std::to_string(v); }
inline void write(Out& out, const std::string& v) {
    out += '"';
    for (char c : v) {
        if (c == '"' || c == '\\') { out += '\\'; out += c; }
        else if (static_cast<unsigned char>(c) < 32) { char text[8]; std::snprintf(text, sizeof text, "\\u%04x", c); out += text; }
        else out += c;
    }
    out += '"';
}
template <class T> void write(Out& out, const std::vector<T>& v);
template <class T> void write(Out& out, const std::optional<T>& v);
template <class A, class B> void write(Out& out, const std::pair<A, B>& v);
template <class... P> void write(Out& out, const std::tuple<P...>& v);
template <class T> auto write(Out& out, const T& v) -> decltype(Struct<T>::write(out, v)) { Struct<T>::write(out, v); }

inline void comma(Out& out) { if (out.back() != '[') out += ','; }
template <class T> void write(Out& out, const std::vector<T>& v) {
    out += '[';
    for (std::size_t i = 0; i < v.size(); ++i) { if (i) out += ','; write(out, v[i]); }
    out += ']';
}
template <class T> void write(Out& out, const std::optional<T>& v) {
    if (!v) { out += "null"; return; }
    out += '[';
    write(out, *v);
    out += ']';
}
template <class A, class B> void write(Out& out, const std::pair<A, B>& v) {
    out += '[';
    write(out, v.first);
    out += ',';
    write(out, v.second);
    out += ']';
}
template <class... P> void write(Out& out, const std::tuple<P...>& v) {
    out += '[';
    std::size_t i = 0;
    std::apply([&](const auto&... p) { ((out += (i++ ? "," : ""), write(out, p)), ...); }, v);
    out += ']';
}

// Undefined behaviour stops the checked build with a signal, and that is the answer.
inline sigjmp_buf home;
inline void caught(int) { siglongjmp(home, 1); }
inline void watch() {
    struct sigaction act {};
    act.sa_handler = caught;
    act.sa_flags = SA_NODEFER;
    for (int s : {SIGILL, SIGTRAP, SIGABRT, SIGSEGV, SIGFPE, SIGBUS}) sigaction(s, &act, nullptr);
}

template <class F> struct Target;
template <class R, class... A> struct Target<R (*)(A...)> {
    using Args = std::tuple<std::remove_cv_t<std::remove_reference_t<A>>...>;
    static inline std::vector<Args> prepared;

    static const char* call(R (*f)(A...), const char* wire) {
        static Out out;
        Args args;
        In in{wire};
        read(in, args);
        Out before;
        write(before, args);
        watch();
        if (sigsetjmp(home, 1)) return out = "{\"err\":\"ub\"}", out.c_str();
        try {
            R result = std::apply(f, args);
            Out after;
            write(after, args);
            if (after != before) return out = "{\"crash\":\"the function changed its arguments\"}", out.c_str();
            out = "{\"ok\":";
            write(out, result);
            out += "}";
        } catch (const std::out_of_range&) {
            out = "{\"err\":\"index\"}";
        } catch (const std::logic_error&) {
            out = "{\"err\":\"value\"}";
        } catch (const std::bad_optional_access&) {
            out = "{\"err\":\"value\"}";
        } catch (const std::exception& e) {
            out = "{\"crash\":";
            write(out, std::string(e.what()));
            out += "}";
        }
        return out.c_str();
    }

    static void prepare(const char* wire) {
        prepared.clear();
        In in{wire};
        read(in, prepared);
    }

    static long long run(R (*f)(A...), int repeat) {
        auto start = std::chrono::steady_clock::now();
        for (int r = 0; r < repeat; ++r) {
            for (auto& args : prepared) {
                R result = std::apply(f, args);
                asm volatile("" : : "g"(&result) : "memory");
            }
        }
        return std::chrono::duration_cast<std::chrono::nanoseconds>(std::chrono::steady_clock::now() - start).count();
    }
};

}  // namespace nl_wire

#define NL_EXPORT(function)                                                                                     \
    extern "C" __attribute__((visibility("default"))) const char* nl_call(const char* wire) {                  \
        return nl_wire::Target<decltype(&function)>::call(&function, wire);                                    \
    }                                                                                                          \
    extern "C" __attribute__((visibility("default"))) void nl_sort(double* xs, long n) { std::sort(xs, xs + n); } \
    extern "C" __attribute__((visibility("default"))) void nl_prepare(const char* wire) {                      \
        nl_wire::Target<decltype(&function)>::prepare(wire);                                                   \
    }                                                                                                          \
    extern "C" __attribute__((visibility("default"))) long long nl_run(int repeat) {                           \
        return nl_wire::Target<decltype(&function)>::run(&function, repeat);                                   \
    }
