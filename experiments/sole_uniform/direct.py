"""Direct projection controls for simultaneous assignments, never a decision oracle."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import hashlib
import json
import sys
from both import Both, jumps, offsets
from check import power, require


def cases():
    for c, a, r, g in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 1, 1, 0),
                       (0, 1, 1, 2), (2, 2, 1, 1), (3, 1, 1, -1)):
        v = jumps(c, a, r, g)
        for order in permutations(range(4)):
            e = order.index(1)+2
            f = order.index(3)+2
            if e >= 3 and f >= 4:
                yield tuple(v[i] for i in order), c, a, r, g, e, f
        yield ("x",)+v, c, a, r, g, 4, 6
        yield v+("x",), c, a, r, g, 3, 5
        yield v+(("x", "x"),), c, a, r, g, 3, 5


def left(e, v, n):
    return e.walk(v, "L"*n)


def right(e, v):
    return e.walk(v, "R")


def check_ground(e, i, j, r, first, second, counts):
    E = e.node("K", 1, j)
    F = e.node("K", i, 0)
    target = e.node("K", i+r, 0)
    for source, turns in ((E, e.d-first), (F, e.d*i-second)):
        p = left(e, source, turns)
        require(right(e, p) == e.prefix(target), e.tails, i, j, e.nodes[p])
        counts["ground_paths"] += 1
    require(left(e, E, e.d-1) == e.node("K", j, 0))
    require(e.trace(e.open(F))[e.d*(i-1)-1] == i-2, e.tails, i)


def check_unary(e, i, j, r, first, second, counts):
    z = e.node("K", 41, 43)
    U = e.node("U", j, z)
    Z = e.node("Z", i-1, z)
    target = e.node("Z", i+r-1, z)
    require(left(e, U, e.d-1) == e.node("Z", j-1, z))
    require(left(e, U, e.d) == z)
    c = right(e, Z)
    require(left(e, c, e.d*i-1) == z)
    require(right(e, left(e, c, e.d*i-e.d-1)) == e.prefix_many(i-2, z))
    for start, length, turns in ((U, e.d, e.d-first), (c, e.d*i-1, e.d*i-second)):
        w = start
        bound = 10*(e.d+1)*(e.height+2)**2
        for step in range(length-1):
            l = length-step
            s = l-1
            v = right(e, w)
            if e.nodes[v][0] not in ("n", "s"):
                t = len(e.trace(v))
                if e.first(v) == (41, 43):
                    require(t <= s+bound, e.tails, i, j, t, s)
                else:
                    require(t <= bound, e.tails, i, j, t)
                counts["right_lengths"] += 1
            if step <= turns:
                if l == e.d and start == c:
                    require(v == e.prefix_many(i-2, z), e.tails)
                    counts["equal_lengths"] += 1
                if l < e.d:
                    rest = turns-step
                    require(rest <= e.d-4)
                    alt = right(e, left(e, U, rest))
                    if alt == target:
                        counts["same_target_at_shorter_length"] += 1
                    counts["shorter_lengths"] += 1
                if l > e.d:
                    require(left(e, w, e.d-1) != e.node("Z", j-1, z))
                    counts["longer_lengths"] += 1
            if step == turns:
                require(v == target, e.tails, i, j, e.nodes[v])
                counts["unary_paths"] += 1
            w = left(e, w, 1)


def check_offsets(e, i, j, first, second, counts):
    # Necessary zero positions only. Do not expand a large rule.
    d = e.d
    length = d*(i-1)
    for u in range(d-first+1):
        v = d-1-u
        require(d <= v+d-1 < length)
        counts["E_offsets"] += 1
    for u in range(d*i-second+1):
        v = u+d-1
        if v+d-1 < length:
            require(v+d-1 >= d)
        elif v == d*i-2:
            require(u == length-1)
            require(e.tails[-1] != "y" and i-2 > e.height)
            counts["possible_second_alignment"] += 1
        else:
            gap = abs(v-(d*i-2))
            require(d <= gap+d-1 < d*(min(i, j)-1))
        counts["F_offsets"] += 1


def test_last(counts):
    for v2 in ("y", ("y", "y"), ("x", "x")):
        args = (v2,)+jumps(3, 1, 1, -1)+("y",)
        e = Both(args)
        require(offsets(e) == (True, 3, 1, 1, -1), args, offsets(e))
        for i in (4, 5):
            j = i-2
            check_ground(e, i, j, 1, 4, 6, counts)
            check_unary(e, i, j, 1, 4, 6, counts)
            z = e.node("K", 41, 43)
            U = e.node("U", j, z)
            c = right(e, e.node("Z", i-1, z))
            competitor = left(e, c, e.d*(i-1)-1)
            require(right(e, competitor) == right(e, U), args, i)
            require(left(e, right(e, left(e, U, e.d-1)), e.d*j-1) == z)
            back = left(e, right(e, left(e, competitor, e.d-1)), e.d*j-1)
            require(right(e, back) == e.prefix_many(j-1, z))
            counts["right_returns"] += 1
        counts["last_letters"] += 1
        counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
        e.clear()


def main():
    counts = Counter()
    for args, c, a, r, g, first, second in cases():
        e = Both(args)
        require(offsets(e) == (True, c, a, r, g), args, offsets(e))
        require(c+g-r == a > 0 and r > 0)
        require(args[-1] not in (power("x", u, "y") for u in range(e.height+1)))
        for i in (4, 5):
            j = i+r-c
            check_ground(e, i, j, r, first, second, counts)
            check_unary(e, i, j, r, first, second, counts)
        for i in (15, 28, 50):
            check_offsets(e, i, i+r-c, first, second, counts)
        counts["letters"] += 1
        counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
        e.clear()
    test_last(counts)
    src = (Path(__file__).with_name(n) for n in ("direct.py", "both.py", "nested.py",
                                                "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
