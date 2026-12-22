static int[] chargeLevels(int[] change, int start) {
    int[] out = new int[change.length];
    int level = start;
    for (int i = 0; i < change.length; i++) {
        level = Math.max(0, Math.min(1000, level + change[i]));
        out[i] = level;
    }
    return out;
}
