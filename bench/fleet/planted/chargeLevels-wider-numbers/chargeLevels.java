static int[] chargeLevels(int[] change, int start) {
    int[] out = new int[change.length];
    int level = start;
    for (int i = 0; i < change.length; i++) {
        level = (int) Math.max(0L, Math.min(1000L, (long) level + change[i]));
        out[i] = level;
    }
    return out;
}
