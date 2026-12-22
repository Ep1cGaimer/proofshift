static List<Integer> movingLoad(int[] kg, int window) {
    List<Integer> out = new ArrayList<>();
    int count = kg.length - window + 1;
    if (window <= 0) {
        for (int i = 0; i < count; i++) out.add(0);
        return out;
    }
    if (count <= 0) return out;
    int sum = 0;
    for (int j = 0; j < window; j++) sum += kg[j];
    out.add(sum);
    for (int i = 1; i < count; i++) {
        sum += kg[i + (window - 1)] - kg[i - 1];
        out.add(sum);
    }
    return out;
}
