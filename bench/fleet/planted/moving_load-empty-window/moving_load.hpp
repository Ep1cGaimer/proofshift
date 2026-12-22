inline std::vector<int> moving_load(const std::vector<int>& kg, int window) {
    std::vector<int> out;
    const int count = static_cast<int>(kg.size()) - window + 1;
    if (count <= 0 || window <= 0) return out;
    int sum = 0;
    for (int j = 0; j < window; ++j) sum += kg[j];
    out.push_back(sum);
    for (int i = 1; i < count; ++i) {
        sum = sum - kg[i - 1];
        sum += kg[i + (window - 1)];
        out.push_back(sum);
    }
    return out;
}
