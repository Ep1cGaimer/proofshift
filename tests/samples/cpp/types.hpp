#pragma once
#include <optional>
#include <string>
#include <vector>

namespace samples {

struct Point {
    double x;
    double y = 1.5;
};

struct Load {
    int id;
    long kg;
    std::string road;
    std::optional<int> slot;
    std::vector<int> parts;
};

}  // namespace samples
