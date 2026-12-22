inline std::vector<std::uint32_t> prefix_checksums(const std::vector<std::uint32_t>& words) {
    std::vector<std::uint32_t> out;
    out.reserve(words.size());
    std::uint32_t hash = 2166136261u;
    for (const std::uint32_t word : words) {
        hash = (hash ^ word) * 16777619u;
        out.push_back(hash);
    }
    return out;
}
