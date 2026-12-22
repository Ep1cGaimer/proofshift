#pragma once
#include <algorithm>
#include <climits>
#include <cmath>
#include <cstdint>
#include <limits>
#include <map>
#include <stdexcept>
#include <string>
#include <tuple>
#include <unordered_map>
#include <utility>
#include <vector>

#include "types.hpp"

namespace samples {

constexpr int kLimit = 7;
const double kScale = -2.5;

inline int arithmetic(int a, int b) {
    int c = a + b * 3 - (a - b);
    c += 5;
    c -= b;
    c *= 2;
    ++c;
    return -c;
}

inline long mixed(int a, long b, unsigned c) {
    long d = a * 2 + b;
    d += a;
    int small = static_cast<int>(b * 31);
    small += b;
    unsigned e = c * 3u - 5u + a;
    std::int64_t wide = static_cast<std::int64_t>(e) * small;
    return d + wide + kLimit + INT_MAX;
}

inline long division(int a, int b, unsigned long c) {
    return a / b + a % b + static_cast<long>(c / static_cast<unsigned long>(b) % 7ul);
}

inline unsigned bits(unsigned a, int b, std::uint64_t c) {
    unsigned h = a ^ (a >> 16);
    h = (h & static_cast<unsigned>(b)) | ~a;
    h <<= 3;
    h ^= h >> b;
    return h + static_cast<unsigned>(c >> 33) + static_cast<unsigned>(b << 2) + static_cast<unsigned>(b >> 1);
}

inline bool comparisons(int a, long b, double c, unsigned d) {
    return (a < b && b <= 100) || (c > a && c != 2.5) || (!(a >= 0) && a == b) || d > a;
}

inline double floats(double a, double b, int n) {
    double c = a * b / 3 - n;
    c += 1;
    c = std::max(c, -a) + std::min(b, 0.1);
    return std::abs(c) + std::sqrt(a) * kScale + 1e-3 + static_cast<double>(n) / 7 - -b;
}

inline long casts(double a, long b) {
    long total = static_cast<int>(a) + static_cast<long>(static_cast<double>(b) / 4);
    return total + static_cast<int>(b) + static_cast<unsigned>(a);
}

inline int extremes(int a, int b, long c) {
    int low = std::min(a, b);
    long high = std::max<long>(c, a);
    return static_cast<int>(high % 1000) - std::abs(low) + std::numeric_limits<int>::max() / 4;
}

inline int choices(int a, int b) {
    int best = 0;
    if (a > b) {
        best = a;
    } else if (a == b) {
        return 0;
    } else {
        best = b > 10 ? 10 : b;
    }
    return best;
}

inline long sums(const std::vector<int>& xs) {
    long total = 0;
    for (int x : xs) {
        if (x < 0) continue;
        total += x;
    }
    for (std::size_t i = 0; i < xs.size(); ++i) total += static_cast<long>(xs[i]) * static_cast<long>(i);
    for (int i = static_cast<int>(xs.size()) - 1; i >= 0; --i) total = total % 1000003 * 3 + xs[i];
    for (long i = 1; i <= 4; i++) total -= i;
    return total;
}

inline int indexing(const std::vector<int>& xs, int i) {
    return xs[i] + xs[xs.size() - 1];
}

inline int checkedIndex(const std::vector<int>& xs, int i) {
    return xs.at(i);
}

inline int ends(const std::vector<int>& xs) {
    int a = xs.front();
    return a / 2 + xs.back() / 2;
}

inline int firstOver(const std::vector<int>& xs, int limit) {
    int seen = 0;
    for (int i = 0; i < static_cast<int>(xs.size()); ++i) {
        const int x = xs[i];
        if (x > limit) return i;
        if (x == limit) break;
        ++seen;
    }
    return -seen;
}

inline std::vector<int> vectors(std::vector<int> xs, int n) {
    std::vector<int> out(static_cast<std::size_t>(n));
    for (std::size_t i = 0; i < xs.size(); ++i) {
        xs[i] = xs[i] / 2;
        out[i % static_cast<std::size_t>(n)] += xs[i] / 2;
    }
    out[0]--;
    out.push_back(n);
    out.emplace_back(xs.empty() ? 1 : xs[0]);
    return out;
}

inline std::vector<std::vector<int>> grid(int rows, int columns) {
    std::vector<std::vector<int>> cells(rows, std::vector<int>(columns, 1));
    for (int r = 0; r < rows; ++r) {
        auto& row = cells[r];
        for (int c = 0; c < columns; ++c) row[c] = r * 10 + c;
        row.push_back(r);
    }
    cells[1][2] = kLimit;
    return cells;
}

inline std::vector<int> sorting(std::vector<int> xs) {
    std::sort(xs.begin(), xs.end());
    return xs;
}

inline std::vector<double> sortedFloats(const std::vector<double>& xs) {
    std::vector<double> ys = xs;
    std::sort(ys.begin(), ys.end());
    std::vector<double> zs(ys.begin(), ys.end());
    std::fill(ys.begin(), ys.end(), 2);
    zs.push_back(ys.size() > 0 ? ys[0] : 0.5);
    return zs;
}

inline std::vector<int> grouped(const std::vector<Load>& loads) {
    std::unordered_map<std::string, std::vector<int>> by;
    std::map<int, int> counts;
    for (const auto& load : loads) {
        by[load.road].push_back(load.id);
        counts[load.id % 3] += 1;
        ++counts[7];
    }
    std::vector<int> out;
    for (const Load& load : loads) {
        const auto& ids = by.at(load.road);
        out.push_back(static_cast<int>(ids.size()) + counts.at(load.id % 3));
        for (const int id : ids) out.push_back(id);
    }
    return out;
}

inline long lookups(const std::vector<std::string>& names, const std::vector<int>& values) {
    std::unordered_map<std::string, int> known;
    for (std::size_t i = 0; i < names.size(); ++i) {
        if (i >= values.size()) break;
        known[names[i]] = values[i];
    }
    return static_cast<long>(known.size());
}

inline long found(const std::vector<std::string>& names, const std::vector<int>& values, const std::string& wanted) {
    std::unordered_map<std::string, int> known;
    for (std::size_t i = 0; i < names.size(); ++i) known[names[i]] = values.at(i);
    long total = known.contains(wanted) ? 5 : 1;
    if (auto it = known.find(wanted); it != known.end()) total += it->second;
    auto other = known.find("a");
    if (other == known.end()) return total + static_cast<long>(known.count("b"));
    known["a"] = 3;
    return total * 2;
}

inline int throughIterator(const std::vector<int>& xs, int key) {
    std::unordered_map<int, int> last;
    for (int x : xs) last[x] = x / 2;
    const auto it = last.find(key);
    return it->second;
}

inline int optionals(const Load& load, std::optional<int> other) {
    std::optional<int> best;
    if (load.slot) best = *load.slot / 2;
    if (other.has_value() && (!best || *other > *best)) best = other;
    if (other == std::nullopt) return best.value_or(-1);
    return best.value() / 2;
}

inline int badOptional(std::optional<int> a, int which) {
    return which > 0 ? a.value() : *a;
}

inline std::vector<Point> structs(const std::vector<Point>& ps, double dx) {
    std::vector<Point> out;
    out.reserve(ps.size());
    for (const auto& p : ps) out.push_back({p.x + dx, p.y * p.x});
    Point last{dx};
    last.x += 1;
    out.push_back(last);
    out.push_back(Point{});
    out[0].y = 3;
    return out;
}

inline Load rebuilt(const Load& load, int extra) {
    Load next = load;
    next.parts.push_back(extra);
    next.road += "+" + std::to_string(extra);
    next.slot = std::nullopt;
    next.kg = 0;
    if (extra > 3) next.slot = extra;
    return next;
}

inline std::string text(int a, unsigned long b, double c, const std::string& s) {
    std::string out = "a" + std::to_string(a) + ", " + std::to_string(b);
    out += std::to_string(c) + s;
    return out;
}

inline int failures(int a) {
    if (a == 0) throw std::invalid_argument("zero");
    if (a == 1) throw std::out_of_range("one");
    return 10 / (a - 2);
}

inline int helper(int a, long b) {
    return static_cast<int>((a + b) % 1000);
}

inline long calls(int a, int b) {
    long total = helper(a, b);
    if (helper(b, a) > 3) total += helper(kLimit, total);
    return total;
}

inline double distance(const Point& a, const Point& b) {
    const double dx = a.x - b.x;
    const double dy = a.y - b.y;
    return std::hypot(dx, dy) + std::pow(dx, 2) + std::floor(dy) + std::sin(dx);
}

inline std::pair<int, double> pairs(const std::vector<std::pair<int, double>>& ps) {
    int count = 0;
    double sum = 0;
    for (const auto& [n, w] : ps) {
        count ^= n;
        sum += w;
    }
    auto both = std::make_pair(count, sum);
    if (both.first > 10) return {10, both.second};
    return both;
}

inline std::tuple<int, bool, long> tuples(int a) {
    return {a, a > 0, 5L};
}

inline bool strings(const std::string& a, const std::string& b) {
    return a == b || (a != "x" && b == "x");
}

inline std::vector<int> moved(const std::vector<int>& xs) {
    std::vector<std::vector<int>> rows;
    std::vector<int> row;
    for (int x : xs) row.push_back(x);
    rows.push_back(std::move(row));
    auto& first = rows.front();
    if (!first.empty()) first[0] = 5;
    return rows[0];
}

}  // namespace samples
