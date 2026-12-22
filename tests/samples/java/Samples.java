import java.util.ArrayList;
import java.util.Arrays;
import java.util.Collections;
import java.util.HashMap;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;

public final class Samples {
    private Samples() {}

    private static final int LIMIT = 7;
    private static final double SCALE = -2.5;
    private static final String TAG = "é\"\n";

    record Point(double x, double y) {}

    record Load(int id, long kg, String road, Integer slot, List<Integer> parts) {}

    static int arithmetic(int a, int b) {
        int c = a + b * 3 - (a - b);
        c += 5;
        c -= b;
        c *= 2;
        c++;
        return -c;
    }

    static long mixed(int a, long b) {
        long c = a * 2 + b;
        c += a;
        int small = (int) (b * 31);
        small += b;
        return c * small + LIMIT + Integer.MAX_VALUE + Long.MIN_VALUE;
    }

    static long division(int a, int b, long c) {
        return a / b + a % b + c / (b - 1) - c % 7;
    }

    static int bits(int a, int b, long c) {
        int h = a ^ (a >>> 16);
        h = (h & b) | ~a;
        h <<= 3;
        h ^= h >> b;
        return h + (int) (c >>> 33) + (int) (c << a) + (int) (c >> b);
    }

    static boolean comparisons(int a, long b, double c) {
        return (a < b && b <= 100) || (c > a && c != 2.5) || !(a >= 0) && a == b;
    }

    static double floats(double a, double b, int n) {
        double c = a * b / 3 - n;
        c += 1;
        c = Math.max(c, -a) + Math.min(b, 0.1);
        return Math.abs(c) + Math.sqrt(a) * SCALE + 1e-3 + (double) n / 7 - -b;
    }

    static long casts(double a, long b) {
        return (int) a + (long) a + (int) b + (long) (double) b;
    }

    static int extremes(int a, int b, long c) {
        return Math.abs(a) - Math.max(a, b) + (int) Math.min(c, a) + (int) Math.abs(c);
    }

    static int choices(int a, int b) {
        int best;
        if (a > b) {
            best = a;
        } else if (a == b) {
            return 0;
        } else {
            best = b > 10 ? 10 : b;
        }
        return best;
    }

    static long sums(int[] xs) {
        long total = 0;
        for (int x : xs) {
            if (x < 0) continue;
            total += x;
        }
        for (int i = 0; i < xs.length; i++) total += xs[i] * i;
        for (int i = xs.length - 1; i >= 0; i--) total = total * 3 + xs[i];
        for (long i = 1; i <= 4; i++) total -= i;
        return total;
    }

    static int indexing(int[] xs, List<Integer> ys, int i) {
        return xs[i] + ys.get(i + 1);
    }

    static int firstOver(List<Integer> xs, int limit) {
        int seen = 0;
        for (int i = 0; i < xs.size(); i++) {
            int x = xs.get(i);
            if (x > limit) return i;
            if (x == limit) break;
            seen++;
        }
        return -seen;
    }

    static int[] arrays(int[] xs, int n) {
        int[] out = new int[n];
        int[] copy = xs.clone();
        for (int i = 0; i < copy.length; i++) {
            copy[i] = copy[i] / 2 + i;
            out[i % n] += copy[i];
        }
        out[0]--;
        return out;
    }

    static int[][] grid(int rows, int columns) {
        int[][] cells = new int[rows][columns];
        for (int r = 0; r < rows; r++) {
            for (int c = 0; c < columns; c++) cells[r][c] = r * 10 + c;
        }
        cells[1][2] = LIMIT;
        return cells;
    }

    static List<Integer> lists(List<Integer> xs, int k) {
        List<Integer> out = new ArrayList<>(xs.size());
        for (Integer x : xs) out.add(x + k);
        out.set(0, k);
        out.add(xs.get(xs.size() - 1));
        List<Integer> copy = new ArrayList<>(out);
        copy.set(1, 99);
        out.add(copy.get(1));
        return xs.isEmpty() ? List.of(1, 2) : out;
    }

    static int[] sorting(int[] xs) {
        int[] ys = xs.clone();
        Arrays.sort(ys);
        return ys;
    }

    static List<Double> sortedFloats(List<Double> xs) {
        List<Double> ys = new ArrayList<>(xs);
        Collections.sort(ys);
        return ys;
    }

    static double[] filled(double[] xs, double v) {
        double[] ys = xs.clone();
        Arrays.fill(ys, v);
        ys[0] = 1;
        return ys;
    }

    static Map<String, Integer> counts(List<String> words) {
        Map<String, Integer> seen = new LinkedHashMap<>();
        for (String w : words) seen.merge(w, 1, Integer::sum);
        for (String w : words) seen.put(w + "!", seen.getOrDefault(w, 0) * 2);
        return seen;
    }

    static List<List<Integer>> groups(List<Load> loads) {
        Map<String, List<Integer>> byRoad = new LinkedHashMap<>();
        for (Load load : loads) byRoad.computeIfAbsent(load.road(), k -> new ArrayList<>()).add(load.id());
        List<List<Integer>> out = new ArrayList<>();
        for (List<Integer> ids : byRoad.values()) out.add(ids);
        for (Map.Entry<String, List<Integer>> e : byRoad.entrySet()) {
            if (e.getKey().equals("a")) out.add(e.getValue());
        }
        return out;
    }

    static long lookups(Map<String, Long> weights, List<String> names) {
        long total = weights.size();
        for (String name : names) {
            Long w = weights.get(name);
            if (w == null) {
                total--;
                continue;
            }
            total += w;
        }
        if (weights.containsKey("b") && weights.get("b") != null) total *= 2;
        return total;
    }

    static int unboxing(Map<Integer, Integer> m, int key) {
        int v = m.get(key);
        return v + 1;
    }

    static int nullable(Load load, Integer other) {
        Integer best = null;
        if (load.slot() != null) best = load.slot() + 1;
        if (other != null && (best == null || other > best)) best = other;
        int fallback = other == null ? -1 : other;
        return best == null ? fallback : best * 2;
    }

    static List<Point> records(List<Point> ps, double dx) {
        List<Point> out = new ArrayList<>();
        for (Point p : ps) out.add(new Point(p.x() + dx, p.y() * p.x()));
        return out;
    }

    static Load rebuilt(Load load, int extra) {
        List<Integer> parts = new ArrayList<>(load.parts());
        parts.add(extra);
        return new Load(load.id() + 1, load.kg(), load.road() + extra, null, parts);
    }

    static String text(int a, long b, double c, boolean d, String s) {
        String out = "a" + a + ", " + b + TAG + d;
        out += String.valueOf(c) + s;
        return out + Integer.toString(a);
    }

    static int failures(int a) {
        if (a == 0) throw new IllegalArgumentException("zero");
        if (a == 1) throw new NoSuchElementException();
        if (a == 2) throw new IndexOutOfBoundsException();
        if (a == 3) throw new ArithmeticException("three");
        if (a < 0) throw new NullPointerException();
        return 10 / (a - 4);
    }

    static int helper(int a, long b) {
        return (int) (a + b);
    }

    static long calls(int a, int b) {
        long total = helper(a, b);
        if (helper(b, a) > 3) total += Samples.helper(LIMIT, total);
        return total;
    }

    static double distance(Point a, Point b) {
        double dx = a.x() - b.x();
        double dy = a.y() - b.y();
        return Math.hypot(dx, dy) + Math.pow(dx, 2) + Math.floor(dy) + Math.toRadians(dx);
    }

    static boolean strings(String a, String b) {
        return a.equals(b) || !a.equals("x") && b.equals("x");
    }

    static int hashed(List<Integer> xs) {
        Map<Integer, Integer> last = new HashMap<>();
        int far = 0;
        for (int i = 0; i < xs.size(); i++) {
            Integer before = last.get(xs.get(i));
            if (before != null) far = Math.max(far, i - before);
            last.put(xs.get(i), i);
        }
        return far;
    }
}
