inline std::vector<double> route_costs(const std::vector<double>& minutes, const std::vector<double>& tolls, double rate) {
    const double discount = std::exp(-rate);
    double sum = 0;
    for (const double toll : tolls) sum += toll * discount;
    std::vector<double> out;
    out.reserve(minutes.size());
    for (const double m : minutes) out.push_back(m * 0.4 + sum);
    return out;
}
