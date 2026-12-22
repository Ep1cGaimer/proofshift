static double[] waitsAtRanks(double[] waits, int[] ranks) {
    double[] out = new double[ranks.length];
    double[] sorted = waits.clone();
    Arrays.sort(sorted);
    for (int i = 0; i < ranks.length; i++) out[i] = sorted[ranks[i]];
    return out;
}
