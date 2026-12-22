inline std::vector<int> depot_for_orders(const std::vector<Order>& orders, const std::vector<Depot>& depots) {
    std::unordered_map<int, int> first;
    for (int i = 0; i < static_cast<int>(depots.size()); ++i) {
        const int road = depots[i].road;
        if (!first.contains(road)) first[road] = i;
    }
    std::vector<int> out;
    out.reserve(orders.size());
    for (const auto& order : orders) {
        const auto it = first.find(order.road);
        out.push_back(it == first.end() ? -1 : it->second);
    }
    return out;
}
