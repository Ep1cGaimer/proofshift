static List<String> firstVisits(List<String> stops) {
    List<String> out = new ArrayList<>();
    Map<String, Boolean> seen = new HashMap<>();
    for (String stop : stops) {
        if (!seen.containsKey(stop)) {
            seen.put(stop, true);
            out.add(stop);
        }
    }
    return out;
}
