"""Tests for P x y = x (y V y). No ceiling search."""
from collections import Counter
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

from exits import Body, tie
from first_returns import high, special
from layer import check, evaluate, height, j, n, node, pref, product, rigid, spine, strip
from second_run import calc, mul, system
from spaced import left, whole
from terminal import compare


def placements(tree, key, i, beta_path):
    """Path to a selected right leaf, with a hidden leaf option for x."""
    if isinstance(tree, str):
        return
    a, b = tree
    if a == key:
        kind = "stack"
    elif isinstance(a, tuple) and a[0] == key:
        kind = "prefix"
    else:
        kind = "rigid"
    if b == key:
        if kind == "rigid":
            yield "F", False
        elif beta_path is not None:
            before = i-1 if kind == "stack" else 0
            yield "F"*(before+1)+"L"+"F"*i+beta_path, True
    for p, hidden in placements(a, key, i, beta_path):
        yield "L"+p, hidden
    move = {"stack": i, "rigid": 1, "prefix": 2}
    for p, hidden in placements(b, key, i, beta_path):
        yield "F"*move[kind]+p, hidden


def read(expose, t, path):
    for label in path:
        t = expose(strip(t)[1])[label == "F"]
    return t


def minimum(paths):
    best = min(s.count("L") for s, _ in paths)
    return best, [(s, h) for s, h in paths if s.count("L") == best]


def alternatives(expose, t, budget, steps, target, stats):
    stats["positions"] += 1
    if t.kind == "n":
        stats["hits"] += 1
        # The high-index test does not preclude small stacks created
        # by the zero layer. Keep all level-one counterexamples.
        if t is n(1):
            stats["one_in_slot" if target else "one_in_layer"] += 1
        else:
            check(t is target and budget == 0, t.args, budget)
            stats["target_hits"] += 1
        return
    if not steps:
        return
    x = strip(t)[1]
    if x.kind == "z":
        return
    l, r = expose(x)
    if budget:
        alternatives(expose, l, budget-1, steps-1, target, stats)
    alternatives(expose, r, budget, steps-1, target, stats)


def probe(v, a, i, stats):
    base = node("z")
    beta, ys = minimum(list(placements(v, "y", i, None)))
    alpha, xs = minimum(list(placements(v, "x", i, ys[0][0])))
    check(max(alpha, beta) <= height(v))
    stats["alpha_"+str(alpha)] += 1
    for named in (True, False):
        expose = system(a, 200, 200, True) if named else whole(a)
        mult = mul if named else product
        t = calc(v, base, n(i)) if named else evaluate(v, base, n(i), product)
        for p, _ in ys:
            check(read(expose, t, p) is n(i))
            stats["y_tests"] += 1
        g = strip(mult(n(i+13), n(0)))[1]
        branch = expose(left(expose, g, 2*i+1))[1]
        for p, hidden in xs:
            check(len(p) <= (2*height(a)+8)*(i+3))
            check(read(expose, branch, p) is n(i))
            stats["hidden" if hidden else "visible"] += 1
        alternatives(expose, branch, alpha, 8, n(i), stats)
        alternatives(expose, expose(left(expose, g, 2*i))[1], alpha, 8, None, stats)
        t = calc(a, base, n(i)) if named else evaluate(a, base, n(i), product)
        for _ in range(11):
            t = expose(t)[1]
            check(rigid(t))
            check(read(expose, t, "L"+"F"*i+ys[0][0]) is n(i))
            stats["orbit_tests"] += 1
        expose.cache_clear()
    node.cache_clear()


def terminal(a, i, stats):
    z = node("z")
    for x in (n(i), pref(z, i), pref(j(z, pref(z, i+1)), i)):
        expose = whole(a)
        starts = [evaluate(a, x, n(k), product) for k in (0, 1, 2, i-1, i, i+1)]
        pairs = list(combinations(starts, 2))
        for t in starts:
            y = expose(t)[1]
            check(rigid(y))
            pairs.append((t, evaluate(a, x, y, product)))
        for t, u in pairs:
            result = compare(lambda w: j(*expose(w)), t, u, 1000)
            stats["pairs"] += 1
            if result is None:
                stats["unknown"] += 1
            else:
                d, kind = result
                stats["mismatch_"+kind] += 1
                stats["max_depth"] = max(stats["max_depth"], d)
        expose.cache_clear()
    node.cache_clear()


def cases():
    for e in (1, 2, 3):
        l, r = special(e, e, e, e)
        for t in ((l, r), (r, l)):
            yield t
            for op in "xy":
                yield high(op, t, 2)
                yield (op, t), "x"
                yield (t, op), ("x", "x")
                yield op, (t, "y")
            for _ in range(4):
                t = t, "y"
                yield ("x", t), "x"
                yield t, ("x", "x")


def main():
    stats = Counter()
    for v in dict.fromkeys(cases()):
        slots = (v, "y")
        a = spine(slots)
        stats["letters"] += 1
        if all(map(tie, Body(slots).tables())):
            stats["both_ties"] += 1
        for i in (11, 18):
            probe(v, a, i, stats)
            terminal(a, i, stats)
    files = ("duo.py", "terminal.py", "spaced.py", "second_run.py",
             "layer.py", "first_returns.py", "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
