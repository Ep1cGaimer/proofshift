import java.io.BufferedReader;
import java.io.InputStreamReader;
import java.io.PrintStream;
import java.io.StringWriter;
import java.lang.reflect.Array;
import java.lang.reflect.GenericArrayType;
import java.lang.reflect.InvocationTargetException;
import java.lang.reflect.Method;
import java.lang.reflect.Modifier;
import java.lang.reflect.ParameterizedType;
import java.lang.reflect.RecordComponent;
import java.lang.reflect.Type;
import java.net.URL;
import java.net.URLClassLoader;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.ArrayList;
import java.util.Arrays;
import java.util.LinkedHashMap;
import java.util.List;
import java.util.Map;
import java.util.NoSuchElementException;
import java.util.stream.Stream;
import javax.tools.JavaCompiler;
import javax.tools.ToolProvider;

/**
 * Runs real Java methods for the crew, the way worker.py does for Python: one JSON request per line
 * in, one answer per line out. Old and new code are two class loaders in the same Java process, so
 * they can be timed side by side after the same warm-up.
 */
public final class Worker {
    private Worker() {}

    private static final Map<String, Slot> SLOTS = new LinkedHashMap<>();
    private static volatile Object sink;
    private static Map<?, ?> structs = Map.of();

    public static void main(String[] args) throws Exception {
        PrintStream out = System.out;
        System.setOut(System.err);
        BufferedReader in = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8), 1 << 20);
        for (String line = in.readLine(); line != null; line = in.readLine()) {
            Map<String, Object> reply = new LinkedHashMap<>();
            try {
                reply.put("answer", answer((Map<?, ?>) Json.parse(line)));
            } catch (Exception error) {
                reply.put("error", String.valueOf(error).substring(0, Math.min(600, String.valueOf(error).length())));
            }
            out.println(Json.write(reply));
            out.flush();
        }
    }

    private static Object answer(Map<?, ?> request) throws Exception {
        switch ((String) request.get("op")) {
            case "load":
                SLOTS.put((String) request.get("slot"), new Slot(request));
                return true;
            case "oracle":
                return true;
            case "calls":
                List<Object> out = new ArrayList<>();
                for (Object wire : (List<?>) request.get("cases")) out.add(SLOTS.get(request.get("slot")).call((List<?>) wire));
                return out;
            case "ask":
                return ask((String) request.get("name"), (List<?>) request.get("args"));
            default:
                long warm = request.get("warm_ms") == null ? 1500 : (Long) request.get("warm_ms");
                long fine = request.get("fine") == null ? 1 : (Long) request.get("fine");
                return bench((List<?>) request.get("cases"), ((Long) request.get("rounds")).intValue(), ((Number) request.get("floor_ms")).doubleValue(), warm, fine);
            case "memory":
                return memory((List<?>) request.get("cases"));
        }
    }

    private static Map<String, Object> one(String key, Object value) {
        Map<String, Object> out = new LinkedHashMap<>();
        out.put(key, value);
        return out;
    }

    private static Object failure(Throwable error) {
        String kind = error instanceof ArithmeticException ? "zeroDiv"
                : error instanceof IndexOutOfBoundsException ? "index"
                : error instanceof NullPointerException ? "null"
                : error instanceof NoSuchElementException ? "key"
                : error instanceof IllegalArgumentException || error instanceof NegativeArraySizeException ? "value" : null;
        return kind != null ? one("err", kind) : one("crash", String.valueOf(error));
    }

    private static final class Slot {
        final Method method;
        final Type[] types;
        final List<?> wires;
        final Object ret;

        Slot(Map<?, ?> request) throws Exception {
            Path dir = Path.of((String) request.get("dir"));
            Path classes = Files.createDirectories(dir.resolve(".classes"));
            List<String> args = new ArrayList<>(List.of("-proc:none", "-nowarn", "-d", classes.toString()));
            for (Object f : (List<?>) request.get("files")) args.add(dir.resolve((String) f).toString());
            JavaCompiler compiler = ToolProvider.getSystemJavaCompiler();
            StringWriter messages = new StringWriter();
            if (!compiler.getTask(messages, null, null, args.subList(0, 4), null, compiler.getStandardFileManager(null, null, null).getJavaFileObjects(args.subList(4, args.size()).toArray(String[]::new))).call()) {
                throw new IllegalStateException("it doesn't compile: " + messages);
            }
            Method found = null;
            URLClassLoader loader = new URLClassLoader(new URL[] {classes.toUri().toURL()}, null);
            try (Stream<Path> files = Files.walk(classes)) {
                for (Path p : files.filter(f -> f.toString().endsWith(".class")).sorted().toList()) {
                    String name = classes.relativize(p).toString().replace('/', '.');
                    for (Method m : loader.loadClass(name.substring(0, name.length() - 6)).getDeclaredMethods()) {
                        if (m.getName().equals(request.get("target")) && Modifier.isStatic(m.getModifiers()) && !m.isSynthetic()) found = m;
                    }
                }
            }
            if (found == null) throw new IllegalStateException(request.get("target") + " was not found");
            found.setAccessible(true);
            method = found;
            types = found.getGenericParameterTypes();
            wires = (List<?>) request.get("types");
            ret = request.get("ret");
            structs = (Map<?, ?>) request.get("structs");
        }

        Object[] args(List<?> wire) throws Exception {
            Object[] out = new Object[types.length];
            for (int i = 0; i < types.length; i++) out[i] = decode(wire.get(i), types[i]);
            return out;
        }

        Object call(List<?> wire) throws Exception {
            Object[] values = args(wire);
            String before = wireOf(values);
            Object result;
            try {
                result = method.invoke(null, values);
            } catch (InvocationTargetException error) {
                return failure(error.getCause());
            }
            if (!wireOf(values).equals(before)) return one("crash", "the function changed its arguments");
            return one("ok", encode(result, ret));
        }

        private String wireOf(Object[] values) throws Exception {
            List<Object> out = new ArrayList<>();
            for (int i = 0; i < values.length; i++) out.add(encode(values[i], wires.get(i)));
            return Json.write(out);
        }
    }

    // Values. Floats travel as the hex digits of their bits.

    private static Class<?> raw(Type t) {
        if (t instanceof Class<?> c) return c;
        if (t instanceof ParameterizedType p) return (Class<?>) p.getRawType();
        return Array.newInstance(raw(((GenericArrayType) t).getGenericComponentType()), 0).getClass();
    }

    private static Object decode(Object value, Type t) throws Exception {
        Class<?> c = raw(t);
        if (c == Integer.class || c == Long.class || c == Double.class || c == Boolean.class) {
            return value == null ? null : decodeOne(value instanceof List<?> box ? box.get(0) : value, c);
        }
        if (c.isPrimitive() || c == String.class) return decodeOne(value, c);
        if (c.isArray()) {
            Type item = t instanceof GenericArrayType g ? g.getGenericComponentType() : c.getComponentType();
            List<?> items = (List<?>) value;
            Object out = Array.newInstance(raw(item), items.size());
            for (int i = 0; i < items.size(); i++) Array.set(out, i, decode(items.get(i), item));
            return out;
        }
        if (c.isRecord()) {
            RecordComponent[] fields = c.getRecordComponents();
            Class<?>[] kinds = new Class<?>[fields.length];
            Object[] values = new Object[fields.length];
            for (int i = 0; i < fields.length; i++) {
                kinds[i] = fields[i].getType();
                values[i] = decode(((List<?>) value).get(i), fields[i].getGenericType());
            }
            var make = c.getDeclaredConstructor(kinds);
            make.setAccessible(true);
            return make.newInstance(values);
        }
        Type[] parts = ((ParameterizedType) t).getActualTypeArguments();
        if (Map.class.isAssignableFrom(c)) {
            Map<Object, Object> out = new LinkedHashMap<>();
            for (Object pair : (List<?>) value) out.put(decode(((List<?>) pair).get(0), parts[0]), decode(((List<?>) pair).get(1), parts[1]));
            return out;
        }
        List<Object> out = new ArrayList<>();
        for (Object item : (List<?>) value) out.add(decode(item, parts[0]));
        return out;
    }

    private static Object decodeOne(Object value, Class<?> c) {
        if (c == int.class || c == Integer.class) return Math.toIntExact((Long) value);
        if (c == double.class || c == Double.class) return number((String) value);
        return value;
    }

    private static double number(String hex) {
        return hex.equals("nan") ? Double.NaN : Double.longBitsToDouble(Long.parseUnsignedLong(hex, 16));
    }

    private static Object odd(Object value) {
        return one("odd", String.valueOf(value));
    }

    private static Object encode(Object value, Object t) throws Exception {
        if (t instanceof List<?> l && l.get(0).equals("opt")) return value == null ? null : List.of(encode(value, l.get(1)));
        if (value == null) return odd(null);
        if (t instanceof String s) {
            if (s.equals("float") && value instanceof Double d) return d.isNaN() ? "nan" : String.format("%016x", Double.doubleToRawLongBits(d));
            boolean fits = s.equals("i32") ? value instanceof Integer : s.equals("i64") ? value instanceof Long : s.equals("bool") ? value instanceof Boolean : value instanceof String;
            return fits && !s.equals("float") ? value : odd(value);
        }
        List<?> type = (List<?>) t;
        List<Object> out = new ArrayList<>();
        if (value instanceof Map<?, ?> map) {
            for (Map.Entry<?, ?> e : map.entrySet()) out.add(List.of(encode(e.getKey(), type.get(1)), encode(e.getValue(), type.get(2))));
        } else if (value instanceof List<?> items) {
            for (Object item : items) out.add(encode(item, type.get(1)));
        } else if (value.getClass().isArray()) {
            for (int i = 0; i < Array.getLength(value); i++) out.add(encode(Array.get(value, i), type.get(1)));
        } else if (value.getClass().isRecord() && structs.get(type.get(1)) instanceof List<?> fields) {
            RecordComponent[] parts = value.getClass().getRecordComponents();
            for (int i = 0; i < parts.length; i++) {
                Method read = parts[i].getAccessor();
                read.setAccessible(true);
                out.add(encode(read.invoke(value), ((List<?>) fields.get(i)).get(1)));
            }
        } else {
            return odd(value);
        }
        return out;
    }

    /** Asks Java itself for the answers that the proofs treat as unknown. */
    private static Object ask(String name, List<?> wire) throws Exception {
        try {
            if (name.equals("sorted")) {
                double[] xs = (double[]) decode(wire.get(0), double[].class);
                Arrays.sort(xs);
                return one("ok", encode(xs, List.of("list", "float")));
            }
            double x = number((String) wire.get(0));
            if (name.equals("java:")) return one("ok", String.valueOf(x));
            if (name.equals("java:d2i")) return one("ok", (int) x);
            if (name.equals("java:d2l")) return one("ok", (long) x);
            Class<?>[] kinds = new Class<?>[wire.size()];
            Arrays.fill(kinds, double.class);
            Object[] args = new Object[wire.size()];
            for (int i = 0; i < args.length; i++) args[i] = number((String) wire.get(i));
            Class<?> owner = name.startsWith("Strict") ? StrictMath.class : Math.class;
            return one("ok", encode(owner.getMethod(name.substring(name.indexOf('.') + 1), kinds).invoke(null, args), "float"));
        } catch (InvocationTargetException error) {
            return failure(error.getCause());
        }
    }

    // Timing

    private static long once(Slot slot, Object[][] prepared, int repeat) throws Exception {
        long start = System.nanoTime();
        for (int r = 0; r < repeat; r++) {
            for (Object[] args : prepared) sink = slot.method.invoke(null, args);
        }
        return System.nanoTime() - start;
    }

    /** What one call allocates, garbage included. Java doesn't say what the peak was. */
    private static Object memory(List<?> cases) throws Exception {
        com.sun.management.ThreadMXBean counter = (com.sun.management.ThreadMXBean) java.lang.management.ManagementFactory.getThreadMXBean();
        long me = Thread.currentThread().threadId();
        Slot[] slots = {SLOTS.get("old"), SLOTS.get("new")};
        List<Object> peaks = new ArrayList<>();
        for (Object row : cases) {
            List<Object> found = new ArrayList<>();
            for (Slot slot : slots) {
                Object[] args = slot.args((List<?>) ((List<?>) row).get(0));
                for (int i = 0; i < 3000; i++) sink = slot.method.invoke(null, args);
                long least = Long.MAX_VALUE;
                for (int i = 0; i < 5; i++) {
                    long before = counter.getThreadAllocatedBytes(me);
                    sink = slot.method.invoke(null, args);
                    least = Math.min(least, counter.getThreadAllocatedBytes(me) - before);
                }
                found.add(least);
            }
            peaks.add(found);
        }
        return one("peaks", peaks);
    }

    private static Object bench(List<?> cases, int rounds, double floorMs, long warmMs, long fine) throws Exception {
        Slot[] slots = {SLOTS.get("old"), SLOTS.get("new")};
        Object[][][] prepared = new Object[2][cases.size()][];
        for (int s = 0; s < 2; s++) for (int i = 0; i < cases.size(); i++) prepared[s][i] = slots[s].args((List<?>) cases.get(i));
        // Let the compiler optimise both before anything is measured.
        for (long start = System.nanoTime(); System.nanoTime() - start < warmMs * 1_000_000L; ) {
            once(slots[0], prepared[0], 1);
            once(slots[1], prepared[1], 1);
        }
        long slowest = Math.max(1, Math.max(once(slots[0], prepared[0], 1), once(slots[1], prepared[1], 1)));
        int repeat = (int) (floorMs * 1_000_000 / slowest) + 1;
        List<Object> samples = new ArrayList<>();
        for (int n = 0; n < rounds; n++) {
            if (fine == 1 || n % 20 == 0) System.gc();
            long[] taken = new long[2];
            for (int k = 0; k < 2; k++) {
                int s = n % 2 == 0 ? k : 1 - k;
                taken[s] = once(slots[s], prepared[s], repeat) * fine / repeat;
            }
            samples.add(List.of(taken[0], taken[1]));
        }
        return samples;
    }
}
