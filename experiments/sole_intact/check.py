"""Finite controls for the intact-mark proof. No equivalence search."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
OLD = HERE.parent / "sole_uniform"
sys.path.insert(0, str(OLD))

from brief import trees
from exits import Body, tie
from first_returns import special
from layer import check, evaluate, height, n, node, pref, product, rigid, spine, strip
from second_run import calc, mul, system
from spaced import last, left, whole
from wrap import cost


def replace_y(tree, w):
    if isinstance(tree, str):
        check(tree == "y")
        return w
    return tuple(replace_y(t, w) for t in tree)


def built(t, gap, v1, filler):
    """Make the literal hit at t and the other y at l=t+gap."""
    start = (v1,) + ("y",) * (t-1) if t > 1 else ("y",)
    if gap:
        start += filler + ("y",)
    check(len(start) == t+gap)
    w = spine(start)
    return start + tuple(replace_y(slot, w) for slot in start[:t-1]) + (w,)


def square():
    return built(1, 3, "y", (special(2, 2, 2, 2), (("x", "x"), ("x", ("x", "y")))))


def collisions():
    # Original six wrap examples, then the stronger free-head example.
    for e in (1, 2, 4):
        l, r = special(e, e, e, e)
        for pair in ((l, r), (r, l)):
            yield 1, built(1, 3, "y", pair)
    yield 1, square()
    for t in range(1, 6):
        for first in (("y",) if t == 1 else ("y", ("y", "y"))):
            for e in (1, 2, 3):
                slots = (special(e, e, e, e),) + (("y", "x"),) * (e-1)
                if t+len(slots)+1 >= 4:
                    yield t, built(t, len(slots)+1, first, slots)
    # Auxiliary controls with no x, deliberately outside condition 2.
    for t in (4, 5, 6):
        for first in ("y", ("y", "y")):
            yield t, built(t, 0, first, ())


def modes(slots, bound, ground):
    a = spine(slots)
    for named in (False, True):
        if named:
            expose = system(a, bound, bound, ground)
            yield calc, mul, expose
        else:
            expose = whole(a)
            yield lambda tree, x, y: evaluate(tree, x, y, product), product, expose
        expose.cache_clear()
        node.cache_clear()


def list_start(mult, expose, x, v, ground):
    u = strip(mult(x, v))[1]
    return u if ground else expose(u)[1]


def check_hits(stats):
    for t, slots in collisions():
        a, d = spine(slots), len(slots)
        l = d-t
        rho = min(map(cost, slots[:-1]))
        check(slots[t-1] == slots[l-1] == slots[-1][1] == "y")
        check(rho <= cost(slots[-1][0]))
        if t == l:
            check(rho == float("inf"))
            stats["auxiliary_middle_letters"] += 1
        else:
            check(rho < float("inf") and t < l)
            stats["paired_letters"] += 1
            stats["paired_tied_in_both"] += int(all(map(tie, Body(slots).tables())))
        for ground in (True, False):
            for build, mult, expose in modes(slots, 200, ground):
                z = node("z")
                def x(k):
                    return n(k) if ground else pref(z, k)

                # One contraction from T, and a different prefix count for P T.
                tval = mult(mult(n(0), n(0)), n(0))
                p, u = strip(tval)
                q, v = strip(mult(n(0), build(a, n(0), n(0))))
                check(p == q == 1 and expose(u) == expose(v))
                check(strip(mult(n(0), tval)) == (2, u))
                stats["divergent_control_pairs"] += 2

                for length in (4, 11, 23):
                    for shift in (0, 1):
                        size = length-shift
                        m = size+36
                        mark = build(a, n(0), x(m))
                        v = expose(mark)[1]
                        check(rigid(v) and expose(v)[1] is x(m))
                        run = list_start(mult, expose, x(size), v, ground)
                        check(last(expose, run, 2*size) is v)
                        block = left(expose, run, d*(size-1))
                        hit = left(expose, block, d-t)
                        check(hit is mark and left(expose, hit, t) is v)
                        if t < l:
                            seen = left(expose, block, d-l)
                            check(expose(seen)[1] is v)
                            check(left(expose, seen, l-t) is mark)
                            stats["complementary_choices"] += 1
                        else:
                            stats["auxiliary_middle_hits"] += 1
                        if not ground:
                            low = build(a, n(0), v)
                            check(left(expose, low, d-t) is mark)
                            stats["low_U_hits"] += 1
                            first = left(expose, mark, d-1)
                            check(expose(first)[0] is z)
                            if t < l:
                                for distance in range(1, d+1):
                                    at = left(expose, seen, distance)
                                    check(left(expose, at, l-t+d-1-distance) is first)
                                    stats["context_paths"] += 1


def check_free_heads(stats):
    slots = square()
    a = spine(slots)
    check(Body(slots).tables() == (((2, 2), (2, 2)),)*2)
    for i in (32, 67, 119):
        for ground in (True, False):
            expose = system(a, i, i, ground)
            z = node("z")
            for m in (i, i-1):
                b = n(m) if ground else pref(z, m)
                mark = node("K", 1, m) if ground else node("U", 0, m, z)
                low = node("K", 1, i) if ground else node("U", 0, i, z)
                v = calc(slots[-1], n(0), b)
                check(expose(mark) == (v, v) and expose(v)[1] is b)
                check(not rigid(b) and expose(low) is not None)
                label = expose(expose(v)[0])[1]
                count, head = strip(label)
                check(count == 1 and not rigid(label))
                check(head is (node("K", 1, m+2) if ground else node("U", 0, m+2, z)))
                check(expose(head) is None)
                stats["free_head_ground" if ground else "free_head_unary"] += 1
            expose.cache_clear()
            node.cache_clear()


def high_copy(t, w):
    if t == "x":
        return "y"
    if t == "y":
        return w
    return high_copy(t[0], w), high_copy(t[1], w)


def contains_x(t):
    return t == "x" if isinstance(t, str) else any(map(contains_x, t))


def distinguish(t, u, v, w, low, high, p, ground, d, expose, stats):
    """Compare actual slot values, never assuming that the high offset is visible."""
    while t != "x" and t[0] != "x":
        right = int(not contains_x(t[0]))
        u, v = (expose(strip(z)[1])[right] for z in (u, v))
        t = t[right]
    if t == "x":
        check(u is low and v is high and low is not high)
        stats["bare_x"] += 1
        return

    # Strip the ground action or enter the unary delay, and remove p blocks.
    u, v = (last(expose, strip(z)[1], 2*p+int(not ground)) for z in (u, v))
    operand = t[1]
    while isinstance(operand, tuple) and operand[0] != "x":
        u, v = expose(strip(u)[1])[0], expose(v)[0]
        operand = operand[0]
    check(rigid(v))
    if operand == "x":
        check(u is low and not rigid(u))
        stats["operand_is_x"] += 1
    elif operand == "y":
        check(u is w and expose(u)[1] is high and expose(v)[1] is not high)
        other = expose(v)[1]
        check(rigid(other) or
              (other.kind in ("s", "n") and other.args[0] < high.args[0]))
        stats["operand_reaches_end"] += 1
    elif ground:
        # The literal V2=x sees zero at the start of the stripped low run.
        u = expose(left(expose, strip(u)[1], d-2))[1]
        v = expose(left(expose, v, d-2))[1]
        check(u is n(0) and v is not n(0))
        stats["operand_reaches_stack_action"] += 1
    else:
        # The low action has inert left child, the longer suffix still exposes.
        check(expose(u)[0].kind == "z" and expose(expose(v)[0]) is not None)
        stats["operand_reaches_prefix_action"] += 1


def middle(stats):
    for size in range(2, 5):
        for t in trees(size):
            if not contains_x(t):
                continue
            first = t, "x", special(2, 2, 2, 2), "y"
            wtree = spine(first)
            slots = first + (high_copy(t, wtree), "y", "y", wtree)
            d, a = len(slots), spine(slots)
            check(d == 8 and slots[3] == "y" and cost(slots[1]) == 0)
            stats["middle_letters"] += 1
            stats["middle_tied_in_both"] += int(all(map(tie, Body(slots).tables())))
            for ground in (True, False):
                for build, _, expose in modes(slots, 500, ground):
                    z = node("z")
                    for p in (4, 13):
                        j = p + 2*height(a)+10
                        low, high = (n(k) if ground else pref(z, k) for k in (p, j))
                        mark = build(a, n(0), high)
                        w = expose(mark)[1]
                        check(left(expose, mark, 4) is w and expose(w)[1] is high)
                        partial = left(expose, build(a, low, w), 4)
                        check(expose(partial)[1] is w and left(expose, partial, 4) is w)
                        u, v = (expose(left(expose, arg, 3))[1] for arg in (partial, mark))
                        distinguish(t, u, v, w, low, high, p, ground, d, expose, stats)
                        stats["middle_tests"] += 1


def main():
    stats = Counter()
    check_free_heads(stats)
    check_hits(stats)
    middle(stats)
    dependencies = ("brief", "exits", "final_y", "first_returns", "layer",
                    "second_run", "spaced", "wrap")
    paths = [Path(__file__)] + [OLD / (name+".py") for name in dependencies]
    hashes = {str(p.relative_to(HERE.parent)): sha256(p.read_bytes()).hexdigest()
              for p in paths}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
