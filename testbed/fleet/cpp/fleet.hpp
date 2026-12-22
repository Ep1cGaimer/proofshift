#pragma once
#include <algorithm>
#include <cmath>
#include <cstddef>
#include <cstdint>
#include <unordered_map>
#include <vector>

namespace fleet {

struct Depot {
    int road;
    double minutes;
};

struct Order {
    int id;
    int road;
    int kg;
};

// The position of the first depot on each order's road, or -1.
inline std::vector<int> depot_for_orders(const std::vector<Order>& orders, const std::vector<Depot>& depots) {
    std::vector<int> out;
    for (const auto& order : orders) {
        int found = -1;
        for (int i = 0; i < static_cast<int>(depots.size()); ++i) {
            if (depots[i].road == order.road) {
                found = i;
                break;
            }
        }
        out.push_back(found);
    }
    return out;
}

// The total load of every `window` stops in a row.
inline std::vector<int> moving_load(const std::vector<int>& kg, int window) {
    std::vector<int> out;
    const int count = static_cast<int>(kg.size()) - window + 1;
    for (int i = 0; i < count; ++i) {
        int sum = 0;
        for (int j = i; j < i + window; ++j) sum += kg[j];
        out.push_back(sum);
    }
    return out;
}

// The waiting time at each rank, counted from the shortest, or -1 when there are not that many.
inline std::vector<double> waits_at_ranks(const std::vector<double>& waits, const std::vector<int>& ranks) {
    std::vector<double> out;
    for (const int rank : ranks) {
        std::vector<double> sorted = waits;
        std::sort(sorted.begin(), sorted.end());
        if (rank < 0 || rank >= static_cast<int>(sorted.size())) {
            out.push_back(-1.0);
        } else {
            out.push_back(sorted[rank]);
        }
    }
    return out;
}

// Minutes per route plus the tolls on the way, which lose value with the discount rate.
inline std::vector<double> route_costs(const std::vector<double>& minutes, const std::vector<double>& tolls, double rate) {
    std::vector<double> out;
    for (const double m : minutes) {
        double total = m * 0.4;
        double sum = 0;
        for (const double toll : tolls) sum += toll * std::exp(-rate);
        total += sum;
        out.push_back(total);
    }
    return out;
}

// A checksum after every message, as 32-bit receivers compute it.
inline std::vector<std::uint32_t> prefix_checksums(const std::vector<std::uint32_t>& words) {
    std::vector<std::uint32_t> out;
    for (std::size_t i = 0; i < words.size(); ++i) {
        std::uint32_t hash = 2166136261u;
        for (std::size_t j = 0; j < i + 1; ++j) hash = (hash ^ words[j]) * 16777619u;
        out.push_back(hash);
    }
    return out;
}

}  // namespace fleet
