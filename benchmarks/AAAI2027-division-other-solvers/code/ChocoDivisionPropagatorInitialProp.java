package org.chocosolver.examples.integer;

import java.util.*;
import java.util.Objects;

import org.chocosolver.solver.Model;
import org.chocosolver.solver.Solver;
import org.chocosolver.solver.variables.IntVar;

public class ChocoDivisionPropagatorInitialProp {
    static final int INF = Integer.MAX_VALUE;
    static final int MINF = Integer.MIN_VALUE;

    static int min(int a, int b) {
        return Math.min(a, b);
    }

    static int max(int a, int b) {
        return Math.max(a, b);
    }

    static class Itv {
        int l;
        int u;

        Itv() {
            this.l = MINF;
            this.u = INF;
        }

        Itv(Itv other) {
            this.l = other.l;
            this.u = other.u;
        }

        Itv(int l, int u) {
            this.l = l;
            this.u = u;
        }

        int lb() {
            return l;
        }

        void setLb(int l) {
            this.l = l;
        }

        int ub() {
            return u;
        }

        void setUb(int u) {
            this.u = u;
        }

        boolean isBot() {
            return l > u || l == INF || u == MINF;
        }

        void join(Itv other) {
            l = min(l, other.l);
            u = max(u, other.u);
        }

        void joinbot(Itv other) {
            int mask = (isBot() ? 0 : 1) | (other.isBot() ? 0 : 2);
            switch (mask) {
                case 0:
                    l = INF;
                    u = MINF;
                    break;
                case 1:
                    break;
                case 2:
                    l = other.l;
                    u = other.u;
                    break;
                case 3:
                    join(other);
                    break;
                default:
                    throw new AssertionError("Unexpected mask");
            }
        }

        void meet(Itv other) {
            l = max(l, other.l);
            u = min(u, other.u);
        }

        void meetBot() {
            l = INF;
            u = MINF;
        }

        Itv neg() {
            return new Itv(-u, -l);
        }

        static Itv top() {
            return new Itv(MINF, INF);
        }

        static Itv bot() {
            return new Itv(INF, MINF);
        }

        boolean leq(Itv other) {
            return lb() >= other.lb() && ub() <= other.ub();
        }

        @Override
        public boolean equals(Object obj) {
            if (!(obj instanceof Itv)) return false;
            Itv other = (Itv) obj;
            return lb() == other.lb() && ub() == other.ub();
        }

        @Override
        public int hashCode() {
            return Objects.hash(l, u);
        }

        @Override
        public String toString() {
            return "[" + l + "," + u + "]";
        }
    }

    static Itv fjoin(Itv a, Itv b) {
        return new Itv(min(a.l, b.l), max(a.u, b.u));
    }

    static Itv fjoinbot(Itv a, Itv b) {
        int mask = (a.isBot() ? 0 : 1) | (b.isBot() ? 0 : 2);
        switch (mask) {
            case 0:
                return Itv.bot();
            case 1:
                return a;
            case 2:
                return b;
            case 3:
                return fjoin(a, b);
            default:
                throw new AssertionError("Unexpected mask");
        }
    }

    enum Sig {
        TDIV, FDIV, CDIV, EDIV
    }

    static int signum(int val) {
        return Integer.compare(val, 0);
    }

    // Truncated division (default in Java/C++).
    static int tdiv(int x, int y) {
        return x / y;
    }

    // Floor division.
    static int fdiv(int x, int y) {
        return x / y - ((signum(x % y) == -signum(y)) ? 1 : 0);
    }

    // Ceil division.
    static int cdiv(int x, int y) {
        return x / y + ((signum(x % y) == signum(y)) ? 1 : 0);
    }

    // Euclidean division.
    static int ediv(int x, int y) {
        return x / y - (((x % y) >= 0) ? 0 : signum(y));
    }

    static int div(int a, Sig op, int b) {
        switch (op) {
            case TDIV:
                return tdiv(a, b);
            case CDIV:
                return cdiv(a, b);
            case FDIV:
                return fdiv(a, b);
            case EDIV:
                return ediv(a, b);
            default:
                throw new AssertionError("Unexpected division op");
        }
    }

    static int op(int a, Sig op, int b) {
        switch (op) {
            case TDIV:
            case CDIV:
            case FDIV:
            case EDIV:
                return div(a, op, b);
            default:
                throw new AssertionError("Unexpected op");
        }
    }

    @FunctionalInterface
    interface Prop {
        void apply(Sig sig, Itv x2, Itv y2, Itv z2);
    }

    /* Greatest Fixpoint */
    static int gfp(Sig sig, Itv x2, Itv y2, Itv z2, Prop p) {
        Itv x3, y3, z3;
        int iter = 0;
        do {
            x3 = new Itv(x2);
            y3 = new Itv(y2);
            z3 = new Itv(z2);
            p.apply(sig, x2, y2, z2);
            iter++;
        } while (!(x2.isBot() || y2.isBot() || z2.isBot())
                && (!x2.equals(x3) || !y2.equals(y3) || !z2.equals(z3)));
        return iter;
    }

    static boolean isDiv(Sig sig) {
        return sig == Sig.TDIV || sig == Sig.CDIV || sig == Sig.FDIV || sig == Sig.EDIV;
    }

    /* CONCRETE PROPAGATION */
    static void concretePropagation(Sig sig, Itv r1, Itv r2, Itv r3) {
        Itv x2 = Itv.bot();
        Itv y2 = Itv.bot();
        Itv z2 = Itv.bot();

        for (int a = r1.lb(); a <= r1.ub(); ++a) {
            for (int b = r2.lb(); b <= r2.ub(); ++b) {
                for (int c = r3.lb(); c <= r3.ub(); ++c) {
                    if ((!isDiv(sig) || c != 0) && a == op(b, sig, c)) {
                        x2.join(new Itv(a, a));
                        y2.join(new Itv(b, b));
                        z2.join(new Itv(c, c));
                    }
                }
            }
        }

        r1.meet(x2);
        r2.meet(y2);
        r3.meet(z2);
    }

    static void propagateChoco(Sig sig, Itv r1, Itv r2, Itv r3) {
        Model model = new Model("division-propagation-only");

        IntVar x = model.intVar("x", r1.lb(), r1.ub(), true);
        IntVar y = model.intVar("y", r2.lb(), r2.ub(), true);
        IntVar z = model.intVar("z", r3.lb(), r3.ub(), true);
        // x = y / z
        switch(sig) {
            case TDIV:
                model.div(y, z, x).post();
                break;
        }
        Solver solver = model.getSolver();
        boolean sat = solver.solve();
        if (!sat) {
            r1.meetBot();
        }
        else {
            r1.setLb(x.getLB());
            r1.setUb(x.getUB());
            r2.setLb(y.getLB());
            r2.setUb(y.getUB());
            r3.setLb(z.getLB());
            r3.setUb(z.getUB());
        }
    }

    static class Statistics {
        long bottomPropagations;
        long idempotentPropagations;
        long bottomConcrete;
        long abstractPropagNs;
        long concretePropagNs;
        Map<Integer, Long> fpIterations;

        Statistics() {
            this.abstractPropagNs = 0;
            this.concretePropagNs = 0;
            this.idempotentPropagations = 0;
            this.bottomPropagations = 0;
            this.bottomConcrete = 0;
            this.fpIterations = new HashMap<>();
        }

        void merge(Statistics other) {
            abstractPropagNs += other.abstractPropagNs;
            concretePropagNs += other.concretePropagNs;
            idempotentPropagations += other.idempotentPropagations;
            bottomPropagations += other.bottomPropagations;
            bottomConcrete += other.bottomConcrete;

            for (Map.Entry<Integer, Long> entry : other.fpIterations.entrySet()) {
                fpIterations.merge(entry.getKey(), entry.getValue(), Long::sum);
            }
        }

        void print(long total) {
            System.out.println("  Total concrete propagation time (ms): " + concretePropagNs / 1_000_000);
            System.out.println("  Total abstract propagation time (ms): " + abstractPropagNs / 1_000_000);
            for (Map.Entry<Integer, Long> entry : fpIterations.entrySet()) {
                System.out.printf("  Iterations to fixpoint: %d, Count: %d%n", entry.getKey(), entry.getValue());
            }
            System.out.printf("Bottom propagations: %d (%.2f%%)%n",
                    bottomPropagations, 100.0 * bottomPropagations / total);
            System.out.printf("Bottom concrete propagations: %d (%.2f%%)%n",
                    bottomConcrete, 100.0 * bottomConcrete / total);
            System.out.printf("Idempotent propagations: %d (%.2f%%)%n",
                    idempotentPropagations, 100.0 * idempotentPropagations / total);
            System.out.printf("Double propagations: %d (%.2f%%)%n",
                    fpIterations.getOrDefault(1, 0L) + fpIterations.getOrDefault(2, 0L),
                    100.0 * (fpIterations.getOrDefault(1, 0L) + fpIterations.getOrDefault(2, 0L)) / total);
            System.out.printf("Triple propagations: %d (%.2f%%)%n",
                    fpIterations.getOrDefault(1, 0L) + fpIterations.getOrDefault(2, 0L) + fpIterations.getOrDefault(3, 0L),
                    100.0 * (fpIterations.getOrDefault(1, 0L) + fpIterations.getOrDefault(2, 0L) + fpIterations.getOrDefault(3, 0L)) / total);
        }

        void printCsv(long total) {
            StringBuilder iters = new StringBuilder("\"{");
            boolean first = true;
            for (Map.Entry<Integer, Long> entry : fpIterations.entrySet()) {
                if (!first) iters.append(",");
                iters.append(entry.getKey()).append(":").append(entry.getValue());
                first = false;
            }
            iters.append("}\"");

            System.out.print((concretePropagNs / 1_000_000) + "," + (abstractPropagNs / 1_000_000) + ",");
            System.out.print(bottomPropagations + "," + (100.0 * bottomPropagations / total) + ",");
            System.out.print(bottomConcrete + "," + (100.0 * bottomConcrete / total) + ",");
            System.out.print(idempotentPropagations + "," + (100.0 * idempotentPropagations / total) + ",");
            System.out.print(iters);
        }
    }

    static int propagate(
            Sig sig, int xl, int xu, int yl, int yu, int zl, int zu,
            Statistics stats, Prop p) {

        int notBest = 0;
        Itv x2 = new Itv(xl, xu);
        Itv y2 = new Itv(yl, yu);
        Itv z2 = new Itv(zl, zu);

        // Compute the concrete intervals.
        Itv cx = new Itv(x2);
        Itv cy = new Itv(y2);
        Itv cz = new Itv(z2);

        long start = System.nanoTime();
        concretePropagation(sig, cx, cy, cz);
        long end = System.nanoTime();
        stats.concretePropagNs += (end - start);

        // Compute the abstract intervals.
        start = System.nanoTime();
        int iter = gfp(sig, x2, y2, z2, p);
        end = System.nanoTime();
        stats.abstractPropagNs += (end - start);

        stats.fpIterations.merge(iter, 1L, Long::sum);

        if (iter == 1 || (iter == 2 && !(x2.isBot() || y2.isBot() || z2.isBot()))) {
            stats.idempotentPropagations++;
        }

        boolean abstractBot = x2.isBot() || y2.isBot() || z2.isBot();
        stats.bottomPropagations += abstractBot ? 1 : 0;

        boolean concreteBot = cx.isBot() || cy.isBot() || cz.isBot();
        stats.bottomConcrete += concreteBot ? 1 : 0;

        // If both are bottom, propagator is sound and complete on tested values.
        if (!(abstractBot && concreteBot)) {
            // Check soundness.
            if (abstractBot || !(cx.leq(x2) && cy.leq(y2) && cz.leq(z2))) {
                System.out.printf(
                        "Unsound propagator for x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                        xl, xu, yl, yu, zl, zu);
                System.out.printf(
                        "  Concrete x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                        cx.lb(), cx.ub(), cy.lb(), cy.ub(), cz.lb(), cz.ub());
                System.out.printf(
                        "  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                        x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
                throw new IllegalStateException("Unsound propagator");
            }
            // Check best propagator.
            else if (!cx.equals(x2) || !cy.equals(y2) || !cz.equals(z2)) {
                if (x2.lb() == x2.ub() && y2.lb() == y2.ub() && z2.lb() == z2.ub()) {
                    System.out.printf(
                            "Incomplete propagator on singleton for x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                            xl, xu, yl, yu, zl, zu);
                    System.out.printf(
                            "  Concrete x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                            cx.lb(), cx.ub(), cy.lb(), cy.ub(), cz.lb(), cz.ub());
                    System.out.printf(
                            "  Abstract x=[%d,%d] y=[%d,%d] z=[%d,%d]%n",
                            x2.lb(), x2.ub(), y2.lb(), y2.ub(), z2.lb(), z2.ub());
                    throw new IllegalStateException("Incomplete propagator on singleton");
                } else {
                    ++notBest;
                }
            }
        }

        return notBest;
    }

    enum PropKind {
        BASIC_DIV
    }

    static String sigToString(Sig sig) {
        switch (sig) {
            case FDIV:
                return "FDIV";
            case CDIV:
                return "CDIV";
            case TDIV:
                return "TDIV";
            case EDIV:
                return "EDIV";
            default:
                return "UNKNOWN_SIG";
        }
    }

    static String propKindToString(PropKind propKind) {
        switch (propKind) {
            case BASIC_DIV:
                return "BASIC_DIV";
            default:
                return "UNKNOWN_PROP_KIND";
        }
    }

    public static void main(String[] args) {
        boolean csv = true;

        if (csv) {
            System.out.println("operation,propagator,width,total,not_best,not_best_percentage,best,best_percentage,concrete_time_ms,abstract_time_ms,bottom_propagations,bottom_propagations_percent,bottom_concrete_propagations,bottom_concrete_propagations_percent,idempotent_propagations,idempotent_propagations_percent,fixpoint_iterations_dict");
        }

        List<Sig> ops = Arrays.asList(Sig.TDIV);
        PropKind propKind = PropKind.BASIC_DIV;

        for (Sig sig : ops) {
            long notBest = 0;
            long total = 0;
            int max = 20;

            Statistics stats = new Statistics();

            for (int bound = 0; bound <= max; ++bound) {
                Itv x = new Itv(-bound, bound);
                Itv y = new Itv(-bound, bound);
                Itv z = new Itv(-bound, bound);

                for (int xl = x.lb(); xl <= x.ub(); ++xl) {
                    for (int xu = xl; xu <= x.ub(); ++xu) {
                        for (int yl = y.lb(); yl <= y.ub(); ++yl) {
                            for (int yu = yl; yu <= y.ub(); ++yu) {
                                for (int zl = z.lb(); zl <= z.ub(); ++zl) {
                                    for (int zu = zl; zu <= z.ub(); ++zu) {
                                        // Skip values already tested with smaller bounds.
                                        Itv prev = new Itv(-(bound - 1), bound - 1);
                                        if (new Itv(xl, xu).leq(prev)
                                                && new Itv(yl, yu).leq(prev)
                                                && new Itv(zl, zu).leq(prev)) {
                                            continue;
                                        }

                                        int r = propagate(sig, xl, xu, yl, yu, zl, zu, stats, ChocoDiv::propagateChoco);
                                        notBest += r;
                                        total++;
                                    }
                                }
                            }
                        }
                    }
                }

                if (csv) {
                    System.out.printf(
                            "%s,%s,%d,%d,%d,%.2f,%d,%.2f,",
                            sigToString(sig),
                            propKindToString(propKind),
                            2 * bound + 1,
                            total,
                            notBest,
                            100.0 * ((double) notBest / (double) total),
                            total - notBest,
                            100.0 * ((double) (total - notBest) / (double) total)
                    );
                    stats.printCsv(total);
                    System.out.println();
                    System.out.flush();
                } else {
                    System.out.printf("%s (%s): ", sigToString(sig), propKindToString(propKind));
                    System.out.println("Sound and complete on singleton.");
                    System.out.printf("Not the best on %d examples for %d tested (%.2f%%).%n",
                            notBest, total, 100.0 * ((double) notBest / (double) total));
                    System.out.printf("The best on %d examples for %d tested (%.2f%%).%n",
                            total - notBest, total, 100.0 * ((double) (total - notBest) / (double) total));
                    stats.print(total);
                    System.out.flush();
                }
            }
        }
    }
}