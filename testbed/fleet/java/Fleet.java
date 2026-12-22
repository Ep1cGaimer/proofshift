import java.util.ArrayList;
import java.util.Arrays;
import java.util.HashMap;
import java.util.List;
import java.util.Map;

public final class Fleet {
    private Fleet() {}

    public record Order(int id, String road, int kg) {}

    /** The total load on each of the roads. */
    static List<Integer> totalsByRoad(List<Order> orders, List<String> roads) {
        List<Integer> out = new ArrayList<>();
        for (String road : roads) {
            int total = 0;
            for (Order order : orders) {
                if (order.road().equals(road)) total += order.kg();
            }
            out.add(total);
        }
        return out;
    }

    /** The total load of every `window` stops in a row. */
    static List<Integer> movingLoad(int[] kg, int window) {
        List<Integer> out = new ArrayList<>();
        int count = kg.length - window + 1;
        for (int i = 0; i < count; i++) {
            int sum = 0;
            for (int j = i; j < i + window; j++) sum += kg[j];
            out.add(sum);
        }
        return out;
    }

    /** The waiting time at each rank, counted from the shortest. */
    static double[] waitsAtRanks(double[] waits, int[] ranks) {
        double[] out = new double[ranks.length];
        for (int i = 0; i < ranks.length; i++) {
            double[] sorted = waits.clone();
            Arrays.sort(sorted);
            out[i] = sorted[ranks[i]];
        }
        return out;
    }

    /** The battery level after every stop. It can't fall below zero or rise above 1000. */
    static int[] chargeLevels(int[] change, int start) {
        int[] out = new int[change.length];
        for (int i = 0; i < change.length; i++) {
            int level = start;
            for (int j = 0; j < i + 1; j++) level = Math.max(0, Math.min(1000, level + change[j]));
            out[i] = level;
        }
        return out;
    }

    /** The stops in the order they were first visited, each one once. */
    static List<String> firstVisits(List<String> stops) {
        List<String> out = new ArrayList<>();
        for (int i = 0; i < stops.size(); i++) {
            boolean seen = false;
            for (int j = 0; j < i; j++) {
                if (stops.get(j).equals(stops.get(i))) {
                    seen = true;
                    break;
                }
            }
            if (!seen) out.add(stops.get(i));
        }
        return out;
    }
}
