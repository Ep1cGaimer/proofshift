static List<Integer> totalsByRoad(List<Order> orders, List<String> roads) {
    Map<String, Integer> totals = new HashMap<>();
    for (Order order : orders) {
        if (order.kg() > 0) totals.merge(order.road(), order.kg(), Integer::sum);
    }
    List<Integer> out = new ArrayList<>(roads.size());
    for (String road : roads) out.add(totals.getOrDefault(road, 0));
    return out;
}
