inline std::vector<int> depot_for_orders(const std::vector<Order>& orders, const std::vector<Depot>& depots) {
    std::unordered_map<int, int> position;
    for (int i = 0; i < static_cast<int>(depots.size()); ++i) position[depots[i].road] = i;
    std::vector<int> out;
    out.reserve(orders.size());
    for (const auto& order : orders) {
        const auto it = position.find(order.road);
        out.push_back(it == position.end() ? -1 : it->second);
    }
    return out;
}
