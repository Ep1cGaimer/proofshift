inline std::vector<double> waits_at_ranks(const std::vector<double>& waits, const std::vector<int>& ranks) {
    std::vector<double> out;
    if (ranks.empty()) return out;
    std::vector<double> sorted = waits;
    std::sort(sorted.begin(), sorted.end());
    const int size = static_cast<int>(sorted.size());
    for (const int rank : ranks) {
        if (rank < 0 || rank >= size) {
            out.push_back(-1.0);
        } else {
            out.push_back(sorted[rank]);
        }
    }
    return out;
}
