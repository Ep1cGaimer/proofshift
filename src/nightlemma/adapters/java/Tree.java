import com.sun.source.tree.*;
import com.sun.source.util.JavacTask;
import com.sun.source.util.SourcePositions;
import com.sun.source.util.TreePath;
import com.sun.source.util.Trees;
import java.math.BigInteger;
import java.net.URI;
import java.nio.charset.StandardCharsets;
import java.util.*;
import javax.lang.model.element.*;
import javax.lang.model.type.ArrayType;
import javax.lang.model.type.DeclaredType;
import javax.lang.model.type.TypeKind;
import javax.lang.model.type.TypeMirror;
import javax.lang.model.util.Elements;
import javax.tools.Diagnostic;
import javax.tools.DiagnosticCollector;
import javax.tools.JavaFileObject;
import javax.tools.SimpleJavaFileObject;
import javax.tools.ToolProvider;

/**
 * Java's own compiler reads the files and works out every type. This program turns the functions
 * that a target needs into the small tree that typed.py describes, and refuses anything else.
 */
public final class Tree {
    static final class Unsupported extends RuntimeException {
        Unsupported(String message) {
            super(message);
        }
    }

    record Source(String name, String text) {}

    record Function(CompilationUnitTree unit, ClassTree owner, MethodTree method) {}

    private static final Map<String, String> BOXES =
            Map.of("java.lang.Integer", "i32", "java.lang.Long", "i64", "java.lang.Double", "float", "java.lang.Boolean", "bool");
    private static final Set<String> LISTS = Set.of("java.util.List", "java.util.ArrayList");
    private static final Set<String> MAPS = Set.of("java.util.Map", "java.util.HashMap", "java.util.LinkedHashMap");
    private static final Set<String> MATH = Set.of(
            "sqrt", "cbrt", "sin", "cos", "tan", "asin", "acos", "atan", "atan2", "sinh", "cosh", "tanh", "exp", "expm1", "log", "log10",
            "log1p", "pow", "hypot", "floor", "ceil", "rint", "toRadians", "toDegrees", "signum");
    private static final Map<String, String> FAILURES = Map.of(
            "java.lang.IllegalArgumentException", "value", "java.lang.NumberFormatException", "value", "java.lang.NegativeArraySizeException", "value",
            "java.lang.IndexOutOfBoundsException", "index", "java.lang.ArrayIndexOutOfBoundsException", "index",
            "java.lang.ArithmeticException", "zeroDiv", "java.lang.NullPointerException", "null", "java.util.NoSuchElementException", "key");

    public static void main(String[] args) throws Exception {
        Map<String, Object> reply = new LinkedHashMap<>();
        try {
            Map<?, ?> request = (Map<?, ?>) Json.parse(new String(System.in.readAllBytes(), StandardCharsets.UTF_8));
            List<Source> sources = new ArrayList<>();
            for (Object s : (List<?>) request.get("sources")) {
                sources.add(new Source((String) ((Map<?, ?>) s).get("name"), (String) ((Map<?, ?>) s).get("text")));
            }
            Tree tree = new Tree(sources);
            reply.put("ok", request.get("op").equals("methods") ? tree.methods() : tree.program((String) request.get("target")));
        } catch (Unsupported error) {
            reply.put("unsupported", error.getMessage());
        }
        System.out.println(Json.write(reply));
    }

    private final JavacTask task;
    private final DiagnosticCollector<JavaFileObject> problems = new DiagnosticCollector<>();
    private final List<Source> sources;
    private final List<CompilationUnitTree> units = new ArrayList<>();
    private final SourcePositions positions;
    private final Trees trees;
    private final Elements elements;
    private final Map<String, List<Function>> functions = new LinkedHashMap<>();
    private final Map<String, Object> structs = new LinkedHashMap<>();
    private final Map<String, TypeElement> records = new HashMap<>();
    private final Map<Element, String> ids = new HashMap<>();
    /** Variables of for-each loops. They take items out of a list or a map, so they are never null. */
    private final Set<Element> loops = new HashSet<>();
    private final Deque<String> waiting = new ArrayDeque<>();
    private CompilationUnitTree unit;

    private Tree(List<Source> sources) throws java.io.IOException {
        this.sources = sources;
        List<JavaFileObject> files = new ArrayList<>();
        for (Source s : sources) {
            files.add(new SimpleJavaFileObject(URI.create("string:///" + s.name()), JavaFileObject.Kind.SOURCE) {
                @Override
                public CharSequence getCharContent(boolean ignoreErrors) {
                    return s.text();
                }
            });
        }
        var compiler = ToolProvider.getSystemJavaCompiler();
        task = (JavacTask) compiler.getTask(null, null, problems, List.of("-proc:none", "-Xlint:none"), null, files);
        for (CompilationUnitTree u : task.parse()) units.add(u);
        trees = Trees.instance(task);
        positions = trees.getSourcePositions();
        elements = task.getElements();
        check();
    }

    private void check() {
        for (Diagnostic<? extends JavaFileObject> d : problems.getDiagnostics()) {
            if (d.getKind() == Diagnostic.Kind.ERROR) {
                throw new Unsupported("line " + d.getLineNumber() + ": it doesn't compile: " + d.getMessage(Locale.ENGLISH));
            }
        }
    }

    /** What each file declares, with positions, for cutting a function out and putting another in. */
    private Object methods() {
        List<Object> out = new ArrayList<>();
        for (CompilationUnitTree u : units) {
            for (com.sun.source.tree.Tree type : u.getTypeDecls()) {
                if (!(type instanceof ClassTree c)) continue;
                for (com.sun.source.tree.Tree member : c.getMembers()) {
                    boolean method = member instanceof MethodTree;
                    MethodTree m = method ? (MethodTree) member : null;
                    out.add(node("class", c.getSimpleName().toString(), "file", u.getSourceFile().getName().substring(1),
                            "kind", method ? "method" : "other", "name", method ? m.getName().toString() : "",
                            "start", positions.getStartPosition(u, member), "end", positions.getEndPosition(u, member),
                            "head", method ? m.getModifiers().getFlags() + " " + m.getReturnType() + " " + m.getName() + " " + m.getParameters() : "",
                            "plain", method && m.getModifiers().getAnnotations().isEmpty() && m.getModifiers().getFlags().contains(Modifier.STATIC)
                                    && m.getThrows().isEmpty() && m.getTypeParameters().isEmpty()));
                }
            }
        }
        return node("types", units.stream().mapToInt(u -> u.getTypeDecls().size() + u.getImports().size()).sum(), "members", out);
    }

    private Object program(String target) throws java.io.IOException {
        task.analyze();
        check();
        for (CompilationUnitTree u : units) {
            for (com.sun.source.tree.Tree type : u.getTypeDecls()) if (type instanceof ClassTree c) collect(u, c);
        }
        Map<String, Object> done = new LinkedHashMap<>();
        waiting.add(target);
        while (!waiting.isEmpty()) {
            String name = waiting.remove();
            if (done.containsKey(name)) continue;
            List<Function> found = functions.getOrDefault(name, List.of());
            if (found.isEmpty()) throw new Unsupported(name + " is not a static method in these files");
            if (found.size() > 1) throw new Unsupported(name + " has more than one version; give each its own name");
            done.put(name, function(found.get(0)));
        }
        return node("lang", "java", "structs", structs, "functions", done);
    }

    private void collect(CompilationUnitTree u, ClassTree c) {
        for (com.sun.source.tree.Tree member : c.getMembers()) {
            if (member instanceof ClassTree inner) collect(u, inner);
            if (member instanceof MethodTree m && m.getBody() != null && m.getModifiers().getFlags().contains(Modifier.STATIC)) {
                functions.computeIfAbsent(m.getName().toString(), k -> new ArrayList<>()).add(new Function(u, c, m));
            }
        }
    }

    // Types

    private Unsupported stop(com.sun.source.tree.Tree at, String message) {
        long start = positions.getStartPosition(unit, at);
        return new Unsupported((start < 0 ? "" : "line " + unit.getLineMap().getLineNumber(start) + ": ") + message);
    }

    private static Map<String, Object> node(Object... parts) {
        Map<String, Object> out = new LinkedHashMap<>();
        for (int i = 0; i < parts.length; i += 2) out.put((String) parts[i], parts[i + 1]);
        return out;
    }

    private Map<String, Object> make(com.sun.source.tree.Tree at, String kind, Object type, Object... parts) {
        Map<String, Object> out = node("k", kind, "t", type, "line", unit.getLineMap().getLineNumber(positions.getStartPosition(unit, at)));
        out.putAll(node(parts));
        return out;
    }

    private Map<String, Object> statement(com.sun.source.tree.Tree at, String kind, Object... parts) {
        Map<String, Object> out = node("s", kind, "line", unit.getLineMap().getLineNumber(positions.getStartPosition(unit, at)));
        out.putAll(node(parts));
        return out;
    }

    private Element element(com.sun.source.tree.Tree t) {
        return trees.getElement(TreePath.getPath(unit, t));
    }

    private TypeMirror type(com.sun.source.tree.Tree t) {
        return trees.getTypeMirror(TreePath.getPath(unit, t));
    }

    private static String nameOf(TypeMirror t) {
        return t instanceof DeclaredType d ? ((TypeElement) d.asElement()).getQualifiedName().toString() : "";
    }

    private static boolean isBox(TypeMirror t) {
        return BOXES.containsKey(nameOf(t));
    }

    /** A boxed number on its own may be null. Inside a list or a map it may not: nothing null is ever stored there. */
    private Object typeOf(TypeMirror t, com.sun.source.tree.Tree at) {
        return isBox(t) ? List.of("opt", BOXES.get(nameOf(t))) : inner(t, at);
    }

    private Object inner(TypeMirror t, com.sun.source.tree.Tree at) {
        switch (t.getKind()) {
            case INT: return "i32";
            case LONG: return "i64";
            case DOUBLE: return "float";
            case BOOLEAN: return "bool";
            case ARRAY:
                TypeMirror item = ((ArrayType) t).getComponentType();
                if (isBox(item)) throw stop(at, "an array of " + item + " can hold null; use a List or a primitive array");
                return List.of("list", inner(item, at));
            case DECLARED: break;
            default: throw stop(at, "the type " + t + " is not supported");
        }
        String name = nameOf(t);
        List<? extends TypeMirror> parts = ((DeclaredType) t).getTypeArguments();
        if (BOXES.containsKey(name)) return BOXES.get(name);
        if (name.equals("java.lang.String")) return "str";
        if (LISTS.contains(name) && parts.size() == 1) return List.of("list", inner(parts.get(0), at));
        if (MAPS.contains(name) && parts.size() == 2) {
            Object key = inner(parts.get(0), at);
            if (!Set.of("i32", "i64", "str", "bool").contains(key)) throw stop(at, "map keys can be Integer, Long, Boolean or String, not " + parts.get(0));
            return List.of("dict", key, inner(parts.get(1), at));
        }
        if (name.equals("java.util.Map.Entry") && parts.size() == 2) return List.of("tuple", inner(parts.get(0), at), inner(parts.get(1), at));
        TypeElement type = (TypeElement) ((DeclaredType) t).asElement();
        if (type.getKind() == ElementKind.RECORD && parts.isEmpty()) return List.of("rec", struct(type, at));
        throw stop(at, "the type " + t + " is not supported");
    }

    private String struct(TypeElement type, com.sun.source.tree.Tree at) {
        String name = type.getSimpleName().toString();
        TypeElement known = records.putIfAbsent(name, type);
        if (known != null) {
            if (!known.equals(type)) throw stop(at, "two records are called " + name);
            return name;
        }
        for (Element e : type.getEnclosedElements()) {
            boolean special = e.getKind() == ElementKind.CONSTRUCTOR || (e.getKind() == ElementKind.METHOD && type.getRecordComponents().stream().anyMatch(c -> c.getAccessor().equals(e)));
            if (special && elements.getOrigin(e) == Elements.Origin.EXPLICIT && trees.getTree(e) != null && written(e)) {
                throw stop(at, "the record " + name + " has its own constructor or accessor; only plain records are supported");
            }
        }
        List<Object> fields = new ArrayList<>();
        structs.put(name, fields);
        for (RecordComponentElement c : type.getRecordComponents()) fields.add(List.of(c.getSimpleName().toString(), typeOf(c.asType(), at)));
        return name;
    }

    /** Whether a record member stands in the source. The compiler puts the ones it adds at the record's own position. */
    private boolean written(Element e) {
        TreePath path = trees.getPath(e);
        TreePath owner = trees.getPath(e.getEnclosingElement());
        if (path == null || owner == null) return false;
        long at = positions.getStartPosition(path.getCompilationUnit(), path.getLeaf());
        return at > positions.getStartPosition(owner.getCompilationUnit(), owner.getLeaf());
    }

    // Functions and statements

    private Object function(Function f) {
        unit = f.unit();
        MethodTree m = f.method();
        if (!m.getTypeParameters().isEmpty()) throw stop(m, "generic methods are not supported");
        ExecutableElement e = (ExecutableElement) element(m);
        if (e.isVarArgs()) throw stop(m, "a variable number of arguments is not supported");
        if (e.getModifiers().contains(Modifier.SYNCHRONIZED)) throw stop(m, "synchronized is not supported");
        List<Object> params = new ArrayList<>();
        for (VariableTree p : m.getParameters()) params.add(node("id", id(element(p)), "name", p.getName().toString(), "t", typeOf(type(p), p)));
        return node("params", params, "ret", typeOf(e.getReturnType(), m), "body", block(m.getBody(), e.getReturnType()), "line", unit.getLineMap().getLineNumber(positions.getStartPosition(unit, m)));
    }

    private String id(Element e) {
        return ids.computeIfAbsent(e, k -> "v" + ids.size());
    }

    private List<Object> block(StatementTree s, TypeMirror ret) {
        List<Object> out = new ArrayList<>();
        if (s instanceof BlockTree b) {
            for (StatementTree x : b.getStatements()) statement(x, ret, out);
        } else if (s != null) {
            statement(s, ret, out);
        }
        return out;
    }

    private void statement(StatementTree s, TypeMirror ret, List<Object> out) {
        if (s instanceof BlockTree b) {
            out.add(statement(s, "block", "body", block(b, ret)));
        } else if (s instanceof VariableTree v) {
            Map<String, Object> made = statement(s, "decl", "id", id(element(v)), "name", v.getName().toString(), "t", typeOf(type(v), v));
            if (v.getInitializer() != null) made.put("init", want(v.getInitializer(), type(v)));
            out.add(made);
        } else if (s instanceof ExpressionStatementTree x) {
            out.add(action(x.getExpression()));
        } else if (s instanceof IfTree i) {
            out.add(statement(s, "if", "c", want(i.getCondition(), null), "a", block(i.getThenStatement(), ret), "b", block(i.getElseStatement(), ret)));
        } else if (s instanceof ReturnTree r) {
            if (r.getExpression() == null) throw stop(s, "return needs a value");
            out.add(statement(s, "ret", "e", want(r.getExpression(), ret)));
        } else if (s instanceof BreakTree b) {
            if (b.getLabel() != null) throw stop(s, "break with a label is not supported");
            out.add(statement(s, "break"));
        } else if (s instanceof ContinueTree c) {
            if (c.getLabel() != null) throw stop(s, "continue with a label is not supported");
            out.add(statement(s, "cont"));
        } else if (s instanceof ThrowTree t) {
            String kind = t.getExpression() instanceof NewClassTree ? FAILURES.get(nameOf(type(t.getExpression()))) : null;
            if (kind == null) throw stop(s, "throw is supported for " + String.join(", ", new TreeSet<>(FAILURES.keySet())));
            out.add(statement(s, "fail", "kind", kind));
        } else if (s instanceof EnhancedForLoopTree f) {
            VariableTree v = f.getVariable();
            loops.add(element(v));
            out.add(statement(s, "foreach", "id", id(element(v)), "name", v.getName().toString(), "t", inner(type(v), v), "src", source(f.getExpression()), "body", block(f.getStatement(), ret)));
        } else if (s instanceof ForLoopTree f) {
            out.add(counted(f, ret));
        } else if (!(s instanceof EmptyStatementTree)) {
            throw stop(s, s.getKind().toString().toLowerCase(Locale.ROOT).replace('_', ' ') + " is not supported");
        }
    }

    /** `for (int i = a; i < b; i++)`, and the same downwards. */
    private Object counted(ForLoopTree f, TypeMirror ret) {
        String shape = "a for loop must look like for (int i = a; i < b; i++) or for (int i = a; i > b; i--)";
        if (f.getInitializer().size() != 1 || f.getUpdate().size() != 1 || !(f.getInitializer().get(0) instanceof VariableTree v) || v.getInitializer() == null) throw stop(f, shape);
        Element counter = element(v);
        if (!(bare(f.getCondition()) instanceof BinaryTree test) || !names(test.getLeftOperand(), counter)) throw stop(f, shape);
        boolean up = steps(f.getUpdate().get(0).getExpression(), counter, true);
        if (!up && !steps(f.getUpdate().get(0).getExpression(), counter, false)) throw stop(f, shape);
        Object t = typeOf(type(v), v);
        if (!t.equals("i32") && !t.equals("i64")) throw stop(v, "the counter must be int or long");
        ExpressionTree limit = test.getRightOperand();
        Map<String, Object> to = want(limit, null);
        switch (test.getKind()) {
            case LESS_THAN, GREATER_THAN -> {}
            case LESS_THAN_EQUAL, GREATER_THAN_EQUAL -> {
                Object value = to.get("v");
                boolean less = test.getKind() == com.sun.source.tree.Tree.Kind.LESS_THAN_EQUAL;
                if (!to.get("k").equals("lit") || !(value instanceof Number n)) throw stop(limit, less ? "write i < limit + 1; with <= the loop never ends when the limit is the largest number" : "write i > limit - 1; with >= the loop never ends when the limit is the smallest number");
                long moved = Math.addExact(n.longValue(), less ? 1 : -1);
                if (to.get("t").equals("i32") && moved != (int) moved) throw stop(limit, "this loop never ends");
                to.put("v", moved);
            }
            default -> throw stop(f, shape);
        }
        boolean rises = test.getKind() == com.sun.source.tree.Tree.Kind.LESS_THAN || test.getKind() == com.sun.source.tree.Tree.Kind.LESS_THAN_EQUAL;
        if (rises != up) throw stop(f, shape);
        if (t.equals("i64") && to.get("t").equals("i32")) to = make(limit, "cast", "i64", "e", to);
        return statement(f, "count", "id", id(counter), "name", v.getName().toString(), "t", t, "from", want(v.getInitializer(), type(v)), "to", to, "down", !up, "body", block(f.getStatement(), ret));
    }

    private boolean names(ExpressionTree e, Element wanted) {
        return bare(e) instanceof IdentifierTree i && wanted.equals(element(i));
    }

    private boolean steps(ExpressionTree e, Element counter, boolean up) {
        if (e instanceof UnaryTree u) {
            var kind = u.getKind();
            boolean fits = up ? kind == com.sun.source.tree.Tree.Kind.POSTFIX_INCREMENT || kind == com.sun.source.tree.Tree.Kind.PREFIX_INCREMENT
                    : kind == com.sun.source.tree.Tree.Kind.POSTFIX_DECREMENT || kind == com.sun.source.tree.Tree.Kind.PREFIX_DECREMENT;
            return fits && names(u.getExpression(), counter);
        }
        return e instanceof CompoundAssignmentTree c && c.getKind() == (up ? com.sun.source.tree.Tree.Kind.PLUS_ASSIGNMENT : com.sun.source.tree.Tree.Kind.MINUS_ASSIGNMENT)
                && names(c.getVariable(), counter) && c.getExpression() instanceof LiteralTree l && Integer.valueOf(1).equals(l.getValue());
    }

    /** An expression that is used as a statement: assignments and the calls that change something. */
    private Object action(ExpressionTree e) {
        e = bare(e);
        if (e instanceof AssignmentTree a) {
            return statement(e, "set", "lhs", place(a.getVariable()), "e", want(a.getExpression(), type(a.getVariable())));
        }
        if (e instanceof CompoundAssignmentTree a) {
            Map<String, Object> now = place(a.getVariable());
            Map<String, Object> value = now.get("t").equals("str") ? make(e, "concat", "str", "es", List.of(now, text(a.getExpression())))
                    : arithmetic(e, sign(a.getKind(), a), plain(now, a), want(a.getExpression(), null));
            return statement(e, "set", "lhs", now, "e", back(value, now, e), "compound", true);
        }
        if (e instanceof UnaryTree u) {
            String sign = switch (u.getKind()) {
                case POSTFIX_INCREMENT, PREFIX_INCREMENT -> "+";
                case POSTFIX_DECREMENT, PREFIX_DECREMENT -> "-";
                default -> throw stop(u, "this statement does nothing");
            };
            Map<String, Object> now = place(u.getExpression());
            return statement(e, "set", "lhs", now, "e", back(arithmetic(e, sign, plain(now, u), make(e, "lit", "i32", "v", 1)), now, e), "compound", true);
        }
        if (e instanceof MethodInvocationTree call) return changing(call);
        throw stop(e, "this statement is not supported");
    }

    /** `x op= y` casts the result back to the type of x. */
    private Map<String, Object> back(Map<String, Object> value, Map<String, Object> lhs, ExpressionTree at) {
        Object t = lhs.get("t") instanceof List<?> l && l.get(0).equals("opt") ? l.get(1) : lhs.get("t");
        return value.get("t").equals(t) ? value : make(at, "cast", t, "e", value);
    }

    private Object changing(MethodInvocationTree call) {
        ExecutableElement method = (ExecutableElement) element(call.getMethodSelect());
        String owner = ((TypeElement) method.getEnclosingElement()).getQualifiedName().toString();
        String name = method.getSimpleName().toString();
        List<? extends ExpressionTree> args = call.getArguments();
        if ((owner.equals("java.util.Arrays") || owner.equals("java.util.Collections")) && name.equals("sort") && args.size() == 1) {
            return statement(call, "sort", "lhs", place(args.get(0)));
        }
        if (owner.equals("java.util.Arrays") && name.equals("fill") && args.size() == 2) {
            return statement(call, "refill", "lhs", place(args.get(0)), "e", want(args.get(1), ((ArrayType) type(args.get(0))).getComponentType()));
        }
        if (call.getMethodSelect() instanceof MemberSelectTree select && !method.getModifiers().contains(Modifier.STATIC)) {
            TypeMirror on = type(select.getExpression());
            List<? extends TypeMirror> parts = on instanceof DeclaredType d ? d.getTypeArguments() : List.of();
            if (LISTS.contains(nameOf(on))) {
                TypeMirror item = parts.get(0);
                if (name.equals("add") && args.size() == 1) return statement(call, "push", "lhs", place(select.getExpression()), "e", stored(args.get(0), item));
                if (name.equals("set")) {
                    Map<String, Object> lhs = make(call, "get", inner(item, call), "e", place(select.getExpression()), "i", want(args.get(0), null), "kind", "index");
                    return statement(call, "set", "lhs", lhs, "e", stored(args.get(1), item));
                }
                if (name.equals("sort") && args.get(0) instanceof LiteralTree) return statement(call, "sort", "lhs", place(select.getExpression()));
            }
            if (MAPS.contains(nameOf(on))) {
                if (name.equals("put")) {
                    return statement(call, "put", "m", place(select.getExpression()), "key", key(args.get(0), parts.get(0)), "e", stored(args.get(1), parts.get(1)));
                }
                if (name.equals("merge") && args.get(2) instanceof MemberReferenceTree r && r.getName().contentEquals("sum") && isBox(type(r.getQualifierExpression()))) {
                    return statement(call, "merge", "m", place(select.getExpression()), "key", key(args.get(0), parts.get(0)), "e", stored(args.get(1), parts.get(1)));
                }
            }
        }
        throw stop(call, "calling " + name + " as a statement is not supported");
    }

    /** A value that goes into a list or a map. */
    private Map<String, Object> stored(ExpressionTree e, TypeMirror t) {
        Map<String, Object> made = expr(e);
        if (!made.get("t").equals(inner(t, e)) && !(made.get("t") instanceof List)) throw stop(e, "null can't be stored here");
        return made;
    }

    /** A map looks a key up by its exact type, so an int never finds a Long. */
    private Map<String, Object> key(ExpressionTree e, TypeMirror t) {
        Map<String, Object> made = expr(e);
        if (!made.get("t").equals(inner(t, e))) throw stop(e, "this key must be a " + t + " that can't be null");
        return made;
    }

    /** Something that can be changed: a variable, an array element, a part of a list, or a map entry made on demand. */
    private Map<String, Object> place(ExpressionTree e) {
        e = bare(e);
        if (e instanceof MethodInvocationTree call && call.getMethodSelect() instanceof MemberSelectTree select && select.getIdentifier().contentEquals("computeIfAbsent")) {
            TypeMirror on = type(select.getExpression());
            if (MAPS.contains(nameOf(on)) && call.getArguments().get(1) instanceof LambdaExpressionTree make && make.getBody() instanceof NewClassTree fresh) {
                List<? extends TypeMirror> parts = ((DeclaredType) on).getTypeArguments();
                return make(e, "slot", inner(parts.get(1), e), "m", place(select.getExpression()), "key", key(call.getArguments().get(0), parts.get(0)), "new", expr(fresh));
            }
        }
        Map<String, Object> made = expr(e);
        if (!Set.of("var", "get", "field", "slot").contains(made.get("k"))) throw stop(e, "this can't be changed in place; put it in a variable first");
        return made;
    }

    // Expressions

    private static ExpressionTree bare(ExpressionTree e) {
        while (e instanceof ParenthesizedTree p) e = p.getExpression();
        return e;
    }

    /** An expression where Java wants a value of type `t`. Without `t`, any number or boolean that isn't null. */
    private Map<String, Object> want(ExpressionTree e, TypeMirror t) {
        Map<String, Object> made = expr(e);
        return t == null || t.getKind().isPrimitive() ? plain(made, e) : made;
    }

    /** Java unboxes by itself, and throws when there is nothing in the box. */
    private Map<String, Object> plain(Map<String, Object> e, com.sun.source.tree.Tree at) {
        return e.get("t") instanceof List<?> t && t.get(0).equals("opt") ? make(at, "unwrap", t.get(1), "e", e, "kind", "null") : e;
    }

    private String sign(com.sun.source.tree.Tree.Kind kind, com.sun.source.tree.Tree at) {
        return switch (kind) {
            case PLUS, PLUS_ASSIGNMENT -> "+";
            case MINUS, MINUS_ASSIGNMENT -> "-";
            case MULTIPLY, MULTIPLY_ASSIGNMENT -> "*";
            case DIVIDE, DIVIDE_ASSIGNMENT -> "/";
            case REMAINDER, REMAINDER_ASSIGNMENT -> "%";
            case AND, AND_ASSIGNMENT -> "&";
            case OR, OR_ASSIGNMENT -> "|";
            case XOR, XOR_ASSIGNMENT -> "^";
            case LEFT_SHIFT, LEFT_SHIFT_ASSIGNMENT -> "<<";
            case RIGHT_SHIFT, RIGHT_SHIFT_ASSIGNMENT -> ">>";
            case UNSIGNED_RIGHT_SHIFT, UNSIGNED_RIGHT_SHIFT_ASSIGNMENT -> ">>>";
            default -> throw stop(at, "this operator is not supported");
        };
    }

    private static Object wider(Object a, Object b) {
        return a.equals("float") || b.equals("float") ? "float" : a.equals("i64") || b.equals("i64") ? "i64" : a;
    }

    private Map<String, Object> arithmetic(ExpressionTree at, String sign, Map<String, Object> a, Map<String, Object> b) {
        Object t = sign.contains("<") || sign.contains(">") ? a.get("t") : wider(a.get("t"), b.get("t"));
        return make(at, "bin", t, "op", sign, "a", a, "b", b);
    }

    private Map<String, Object> literal(ExpressionTree at, Object value) {
        if (value == null) return make(at, "null", "null");
        if (value instanceof Integer) return make(at, "lit", "i32", "v", value);
        if (value instanceof Long) return make(at, "lit", "i64", "v", value);
        if (value instanceof Boolean) return make(at, "lit", "bool", "v", value);
        if (value instanceof String) return make(at, "lit", "str", "v", value);
        if (value instanceof Double d) return make(at, "lit", "float", "v", new BigInteger(Long.toUnsignedString(Double.doubleToRawLongBits(d))));
        throw stop(at, "a " + value.getClass().getSimpleName() + " is not supported");
    }

    private Map<String, Object> expr(ExpressionTree tree) {
        ExpressionTree e = bare(tree);
        if (e instanceof LiteralTree l) return literal(e, l.getValue());
        if (e instanceof IdentifierTree || e instanceof MemberSelectTree) return name(e);
        if (e instanceof ArrayAccessTree a) {
            return make(e, "get", inner(type(e), e), "e", expr(a.getExpression()), "i", want(a.getIndex(), null), "kind", "index");
        }
        if (e instanceof UnaryTree u) return unary(u);
        if (e instanceof BinaryTree b) return binary(b);
        if (e instanceof ConditionalExpressionTree c) {
            return make(e, "cond", typeOf(type(e), e), "c", want(c.getCondition(), null), "a", want(c.getTrueExpression(), type(e)), "b", want(c.getFalseExpression(), type(e)));
        }
        if (e instanceof TypeCastTree c) {
            if (!type(c).getKind().isPrimitive()) throw stop(e, "only casts to int, long and double are supported");
            return make(e, "cast", inner(type(c), e), "e", want(c.getExpression(), null));
        }
        if (e instanceof MethodInvocationTree call) return call(call);
        if (e instanceof NewClassTree n) return create(n);
        if (e instanceof NewArrayTree n) return array(n, (ArrayType) type(n));
        throw stop(e, e.getKind().toString().toLowerCase(Locale.ROOT).replace('_', ' ') + " is not supported inside an expression");
    }

    private Map<String, Object> name(ExpressionTree e) {
        if (e instanceof MemberSelectTree s && s.getIdentifier().contentEquals("length") && type(s.getExpression()).getKind() == TypeKind.ARRAY) {
            return make(e, "size", "i32", "e", expr(s.getExpression()));
        }
        if (!(element(e) instanceof VariableElement v)) throw stop(e, e + " is not supported here");
        if (v.getConstantValue() != null) return literal(e, v.getConstantValue());
        if (v.getKind() == ElementKind.LOCAL_VARIABLE || v.getKind() == ElementKind.PARAMETER) {
            return make(e, "var", loops.contains(v) ? inner(v.asType(), e) : typeOf(v.asType(), e), "id", id(v), "name", v.getSimpleName().toString());
        }
        throw stop(e, v.getSimpleName() + " is a field; only constants, local variables and parameters are supported");
    }

    private Map<String, Object> unary(UnaryTree u) {
        return switch (u.getKind()) {
            case UNARY_MINUS -> {
                if (bare(u.getExpression()) instanceof LiteralTree l && l.getValue() instanceof Double d) yield literal(u, -d);
                Map<String, Object> x = want(u.getExpression(), null);
                yield make(u, "neg", x.get("t"), "e", x);
            }
            case UNARY_PLUS -> want(u.getExpression(), null);
            case BITWISE_COMPLEMENT -> {
                Map<String, Object> x = want(u.getExpression(), null);
                yield make(u, "inv", x.get("t"), "e", x);
            }
            case LOGICAL_COMPLEMENT -> make(u, "not", "bool", "e", want(u.getExpression(), null));
            default -> throw stop(u, "++ and -- are supported as statements of their own");
        };
    }

    private static boolean isNull(ExpressionTree e) {
        return bare(e) instanceof LiteralTree l && l.getValue() == null;
    }

    private Map<String, Object> binary(BinaryTree b) {
        ExpressionTree left = b.getLeftOperand();
        ExpressionTree right = b.getRightOperand();
        switch (b.getKind()) {
            case CONDITIONAL_AND: return make(b, "and", "bool", "a", want(left, null), "b", want(right, null));
            case CONDITIONAL_OR: return make(b, "or", "bool", "a", want(left, null), "b", want(right, null));
            case EQUAL_TO:
            case NOT_EQUAL_TO:
                if (isNull(left) || isNull(right)) {
                    Map<String, Object> test = make(b, "isnull", "bool", "e", expr(isNull(left) ? right : left));
                    return b.getKind() == com.sun.source.tree.Tree.Kind.EQUAL_TO ? test : make(b, "not", "bool", "e", test);
                }
                if (!type(left).getKind().isPrimitive() && !type(right).getKind().isPrimitive()) {
                    throw stop(b, "== on objects compares which object it is, not its value; use equals, or primitive numbers");
                }
                break;
            default:
        }
        String test = switch (b.getKind()) {
            case EQUAL_TO -> "==";
            case NOT_EQUAL_TO -> "!=";
            case LESS_THAN -> "<";
            case LESS_THAN_EQUAL -> "<=";
            case GREATER_THAN -> ">";
            case GREATER_THAN_EQUAL -> ">=";
            default -> null;
        };
        if (test != null) return make(b, "cmp", "bool", "op", test, "a", want(left, null), "b", want(right, null));
        if (nameOf(type(b)).equals("java.lang.String")) return make(b, "concat", "str", "es", List.of(text(left), text(right)));
        return arithmetic(b, sign(b.getKind(), b), want(left, null), want(right, null));
    }

    private Map<String, Object> text(ExpressionTree e) {
        Map<String, Object> made = expr(e);
        return made.get("t").equals("str") ? made : make(e, "text", "str", "e", made);
    }

    private Map<String, Object> source(ExpressionTree e) {
        if (bare(e) instanceof MethodInvocationTree call && call.getMethodSelect() instanceof MemberSelectTree s && MAPS.contains(nameOf(type(s.getExpression())))) {
            Map<String, Object> map = expr(s.getExpression());
            List<?> parts = (List<?>) map.get("t");
            switch (s.getIdentifier().toString()) {
                case "entrySet": return make(e, "entries", List.of("list", List.of("tuple", parts.get(1), parts.get(2))), "m", map);
                case "keySet": return make(e, "keys", List.of("list", parts.get(1)), "m", map);
                case "values": return make(e, "values", List.of("list", parts.get(2)), "m", map);
                default:
            }
        }
        return expr(e);
    }

    private Map<String, Object> call(MethodInvocationTree call) {
        ExecutableElement method = (ExecutableElement) element(call.getMethodSelect());
        TypeElement holder = (TypeElement) method.getEnclosingElement();
        String owner = holder.getQualifiedName().toString();
        String name = method.getSimpleName().toString();
        List<? extends ExpressionTree> args = call.getArguments();
        if (method.getModifiers().contains(Modifier.STATIC)) return statically(call, method, owner, name, args);
        if (!(call.getMethodSelect() instanceof MemberSelectTree select)) throw stop(call, name + " is not a static method");
        TypeMirror on = type(select.getExpression());
        if (on.getKind() == TypeKind.ARRAY && name.equals("clone")) {
            Map<String, Object> base = expr(select.getExpression());
            return make(call, "copy", base.get("t"), "e", base);
        }
        List<? extends TypeMirror> parts = on instanceof DeclaredType d ? d.getTypeArguments() : List.of();
        Map<String, Object> base = expr(select.getExpression());
        if (LISTS.contains(nameOf(on)) || MAPS.contains(nameOf(on))) {
            Map<String, Object> size = make(call, "size", "i32", "e", base);
            if (name.equals("size")) return size;
            if (name.equals("isEmpty")) return make(call, "cmp", "bool", "op", "==", "a", size, "b", make(call, "lit", "i32", "v", 0));
        }
        if (LISTS.contains(nameOf(on)) && name.equals("get")) {
            return make(call, "get", inner(parts.get(0), call), "e", base, "i", want(args.get(0), null), "kind", "index");
        }
        if (MAPS.contains(nameOf(on))) {
            Object value = inner(parts.get(1), call);
            if (name.equals("get")) return make(call, "mapget", List.of("opt", value), "m", base, "key", key(args.get(0), parts.get(0)));
            if (name.equals("containsKey")) return make(call, "maphas", "bool", "m", base, "key", key(args.get(0), parts.get(0)));
            if (name.equals("getOrDefault")) return make(call, "mapor", value, "m", base, "key", key(args.get(0), parts.get(0)), "d", stored(args.get(1), parts.get(1)));
        }
        if (nameOf(on).equals("java.util.Map.Entry") && (name.equals("getKey") || name.equals("getValue"))) {
            int at = name.equals("getKey") ? 0 : 1;
            return make(call, "proj", inner(parts.get(at), call), "e", base, "i", at);
        }
        if (nameOf(on).equals("java.lang.String") && name.equals("equals") && nameOf(type(args.get(0))).equals("java.lang.String")) {
            return make(call, "same", "bool", "a", base, "b", expr(args.get(0)));
        }
        if (holder.getKind() == ElementKind.RECORD && args.isEmpty() && holder.getRecordComponents().stream().anyMatch(c -> c.getSimpleName().contentEquals(name))) {
            return make(call, "field", typeOf(type(call), call), "e", base, "f", name);
        }
        throw stop(call, "the method " + name + " of " + on + " is not supported");
    }

    private Map<String, Object> statically(MethodInvocationTree call, ExecutableElement method, String owner, String name, List<? extends ExpressionTree> args) {
        if (trees.getTree(method) != null) {
            List<Object> made = new ArrayList<>();
            for (int i = 0; i < args.size(); i++) made.add(want(args.get(i), method.getParameters().get(i).asType()));
            waiting.add(name);
            return make(call, "call", typeOf(method.getReturnType(), call), "n", name, "as", made);
        }
        if (owner.equals("java.lang.Math") || owner.equals("java.lang.StrictMath")) {
            List<Object> made = new ArrayList<>();
            for (ExpressionTree a : args) made.add(want(a, null));
            Object t = inner(method.getReturnType(), call);
            if (name.equals("abs")) return make(call, "abs", t, "e", made.get(0));
            if (name.equals("max") || name.equals("min")) return make(call, "minmax", t, "op", name, "a", made.get(0), "b", made.get(1));
            if (MATH.contains(name)) return make(call, "math", "float", "n", holderName(owner) + "." + name, "as", made);
        }
        if (owner.equals("java.lang.String") && name.equals("valueOf") || isBox(method.getEnclosingElement().asType()) && name.equals("toString") && args.size() == 1) {
            if (type(args.get(0)).getKind().isPrimitive()) return make(call, "text", "str", "e", expr(args.get(0)));
        }
        if (isBox(method.getEnclosingElement().asType()) && name.equals("valueOf") && type(args.get(0)).getKind().isPrimitive()) return expr(args.get(0));
        if (owner.equals("java.util.List") && name.equals("of") && !method.isVarArgs()) {
            TypeMirror item = ((DeclaredType) type(call)).getTypeArguments().get(0);
            List<Object> made = new ArrayList<>();
            for (ExpressionTree a : args) made.add(stored(a, item));
            return make(call, "listof", inner(type(call), call), "es", made, "frozen", true);
        }
        throw stop(call, "calling " + owner + "." + name + " is not supported");
    }

    private static String holderName(String owner) {
        return owner.substring(owner.lastIndexOf('.') + 1);
    }

    private Map<String, Object> create(NewClassTree n) {
        TypeMirror t = type(n);
        List<? extends ExpressionTree> args = n.getArguments();
        if (n.getClassBody() != null) throw stop(n, "anonymous classes are not supported");
        String name = nameOf(t);
        boolean sized = args.size() == 1 && type(args.get(0)).getKind() == TypeKind.INT;
        if (sized && !(bare(args.get(0)) instanceof LiteralTree) && !expr(args.get(0)).get("k").equals("size")) {
            throw stop(n, "a starting capacity must be a plain number, or the size of a list");
        }
        if (name.equals("java.util.ArrayList")) {
            if (args.isEmpty() || sized) return make(n, "listof", inner(t, n), "es", List.of());
            return make(n, "copy", inner(t, n), "e", source(args.get(0)));
        }
        if (name.equals("java.util.HashMap") || name.equals("java.util.LinkedHashMap")) {
            boolean ordered = name.equals("java.util.LinkedHashMap");
            if (args.isEmpty() || sized) return make(n, "emptymap", inner(t, n), "ordered", ordered);
            throw stop(n, "copying a map is not supported; add its entries in a loop");
        }
        if (t instanceof DeclaredType d && d.asElement().getKind() == ElementKind.RECORD) {
            Object made = inner(t, n);
            List<Object> values = new ArrayList<>();
            List<? extends RecordComponentElement> fields = ((TypeElement) d.asElement()).getRecordComponents();
            for (int i = 0; i < args.size(); i++) values.add(want(args.get(i), fields.get(i).asType()));
            return make(n, "new", made, "r", ((List<?>) made).get(1), "as", values);
        }
        throw stop(n, "new " + t + " is not supported");
    }

    private Map<String, Object> array(NewArrayTree n, ArrayType t) {
        TypeMirror item = t.getComponentType();
        if (n.getInitializers() != null) {
            List<Object> made = new ArrayList<>();
            for (ExpressionTree x : n.getInitializers()) {
                made.add(bare(x) instanceof NewArrayTree a && a.getType() == null ? array(a, (ArrayType) item) : want(x, item));
            }
            return make(n, "listof", inner(t, n), "es", made);
        }
        Map<String, Object> filled = null;
        TypeMirror part = t;
        for (int i = 0; i < n.getDimensions().size(); i++) part = ((ArrayType) part).getComponentType();
        Object zero = switch (part.getKind()) {
            case INT, LONG -> 0;
            case DOUBLE -> 0;
            case BOOLEAN -> false;
            default -> throw stop(n, "a new array of " + part + " starts out full of null; use a List");
        };
        Object now = inner(part, n);
        for (int i = n.getDimensions().size() - 1; i >= 0; i--) {
            Map<String, Object> x = filled == null ? make(n, "lit", now, "v", zero) : filled;
            now = List.of("list", now);
            filled = make(n, "fill", now, "n", want(n.getDimensions().get(i), null), "x", x);
        }
        return filled;
    }
}
