"""Where a switch can turn. Compare numerical tests with direct projected routes."""
from collections import Counter
from itertools import permutations
from pathlib import Path
import hashlib
import json
import sys
from both import jumps, offsets
from cancel import example
from check import power, records, require
from slices import controls, from_slot, marks, parts, positive, test
from spacing import Lazy
from turns import cases, children, contender, routes, table, values


def tails():
    x, y = "xy"
    yield example()
    for c, a, r, g in ((0, 1, 1, 2), (1, 1, 1, 1), (1, 1, 2, 2),
                       (2, 1, 1, 0), (3, 1, 1, -1)):
        EY, EX, FY, FX = jumps(c, a, r, g)
        E = EY if not c else (EX, EY)
        F = FX, FY
        for b in (1, 2, 3):
            FY2 = power(y, g+2, x), power(y, b, y)
            EY2 = power(x, a+1, y), power(x, b, x)
            G = EY2 if not c else (EX, EY2)
            for ey, fy in ((E, F), (G, (FX, FY2))):
                for l, m in ((ey, fy), (fy, ey)):
                    yield l, m
                    yield (l, m), y
                    yield y, (m, l)
                    yield (l, m), (m, l)
                    yield ((l, x), y), ((m, y), x)
            if r >= c > 0:
                other = power(y, r-c+1, x), y
                for f in (FY, FY2):
                    yield E, (other, (FX, f))
                    yield (other, (FX, f)), E
                    yield E, ((other, FX), f)
            if c > r:
                for t in (EX, E, G):
                    for w in (x, (y, x), EY, FY):
                        yield (y, (t, w)), F
                        yield F, (y, (t, w))
                        yield F, (y, ((t, w), w)), EY
                        yield (y, ((t, w), w)), FY, FX
        if not c:
            for a1, a2 in permutations((E, FY)):
                yield (FX, (a1, a2)), y
                yield (FX, (a1, a2)), (x, y)
                yield (FX, (a1, a2)), ((x, x), x)
    yield ((power(y, 2, x), y), (((y, y), power(y, 3, x)), ((x, x), (x, y)))), x


def belongs(e, F, x, y, u, v):
    return {f: marks(t, x, y, u, v, e.height) for f, t in parts(e.tails, F)}


def candidate(tab, row, i, j, d):
    if not row.start:
        return None
    g, mode, n, b = row.start
    if mode == "K":
        return g if (n, b) == (j, 0) else None
    after = tab(b).start
    if i == j and n == i-1 and after and after[0] == d-2:
        return g


def Ftest(route, f, c, tab, d, i, j, opposite):
    l = d-1 if f in (2, 3) else 0
    for t, side in route:
        if not side:
            l = min(l+1, d-1)
            continue
        w = tab(t[0])
        if w.number is None:
            g = candidate(tab, w, i, j, d)
            if g is not None and 0 <= d-2-g <= l and c in opposite[g+2]:
                return "F_slot"
            l = d-1 if max(w.prefixes) else 0
        elif w.number:
            l = d-1
    return "pass"

def prefix(route, c, tab, n, d, a, m, opposite):
    s = 0
    for t, side in route:
        if s >= m:
            break
        row = tab(t[0])
        if not side:
            s += 1
        elif row.number is None:
            if s < a:
                return "E_layer" if s % d != d-1 else None
            return "E_slot" if c in opposite[d-(s-a)] else None
        elif row.number >= n:
            return "E_high"
        else:
            s += d*row.number
    if s < m:
        return "E_early"
    return "E_second" if c in opposite[2] else None


def Etest(route, c, tab, i, j, d, opposite):
    for k, (t, side) in enumerate(route):
        n = tab(t[0]).number
        if not side or n is None or n < j:
            continue
        b = tab(t[1])
        m = d*(i-n)-2
        if not b.start or b.start[0] != m or min(b.prefixes):
            continue
        ans = prefix(route[k+1:], c, tab, j, d, m-d+2, m, opposite)
        if ans:
            return ans
    return "pass"


def selected(e, F, C, i, j, u, v):
    x, y = (i-1, 0) if F else (0, j)
    for f, t in enumerate(e.tails, 2):
        if C:
            target = power("y", u-i+1, "x") if F else power("x", C, "y")
            for p in routes(t, (target, "y" if F else "x")):
                yield "X", f, p
        for record, a, b in dict.fromkeys(positive(e, t, x, y, u, v)):
            for p in routes(t, record):
                yield "Y", f, p
    if F:
        spine = ("y", "x"), e.tails[0]
        if any(rec == spine for rec, _, _ in positive(e, spine, x, y, u, v)):
            yield "Y", 0, ()
    elif not C:
        yield "X", 1, ()


def trace(e, c, f, route, F, unary, z, i, j, u, v):
    # Compute actual moves from the assignments, independent of the turn tests.
    n = i-1 if F else j
    high = e.prefix_many(n, z) if unary else e.n(n)
    val = values(e, high, e.n(0)) if F else values(e, e.n(0), high)
    left = e.node("U", j, z) if unary else e.node("K", 1, j)
    right = e.node("Z", i-1, z) if unary else e.node("K", i, 0)
    visited = []

    def move(t, directions):
        for m in directions:
            visited.append((t, m))
            t = e.walk(t, m)
        return t

    e.log.clear()
    w = right if F else left
    if F:
        w = move(w, "R"*unary+"L"*(e.d*(i-1)))
    if f >= 2:
        w = from_slot(e, f, w, val, route, unary, F, move, i)
        t = route[-1][0][route[-1][1]] if route else e.tails[f-2]
    else:
        w = move(w, "L"*(e.d-2 if not f else e.d-1))
        t = ("y", "x"), e.tails[0]
    end = len(visited)
    if c == "Y":
        _, (a, b) = records(t, *((n, 0) if F else (0, n)))
        if a > e.height:
            require(a == v+1)
            w = move(w, "R"*unary+"L"*(e.d*a-1))
            a = b
        xy = next((k, p) for k, arg in enumerate(e.tails, 2) for p in routes(arg, ("x", "y")))
        while a > 1:
            w = move(w, "L"*(e.d*(a-1)))
            deep = values(e, e.n(a-1), e.prefix_many(v, z) if unary else e.n(v))
            w = from_slot(e, xy[0], w, deep, xy[1], unary, False, move)
            a -= 1
        require(w == (e.node("U", v, z) if unary else e.node("K", 1, v)))
    else:
        require(w == (e.node("Z", u-1, z) if unary else e.node("K", u, 0)))
    return visited, end, left if F else right, w


def observation(e, child):
    row = e.nodes[child]
    return row if row[0] == "n" else e.strip(child)[0]


def replay(e, path, other, target, z, i, j, unary):
    # Test the complete suffix against the other root. No numerical mark test.
    w = other
    for k, (x, direction) in enumerate(path):
        tag, a, b = e.nodes[w]
        if w == z:
            return "hole"
        if k and ((unary and ((tag == "U" and a >= j) or (tag == "Z" and a+1 >= i))) or
                  (not unary and tag == "K" and ((b == 0 and a >= i) or (a == 1 and b >= j)))):
            return "earlier_label"
        l, r = children(e, w)
        if observation(e, r) != observation(e, children(e, x)[1]):
            return "right_observation"
        w = l if direction == "L" else e.strip(r)[1]
    return "found" if w == target else "different_root"


def run(e, i, counts, replay_all):
    _, C, _, R, G = offsets(e)
    z = e.node("K", 53, 59)
    j, u, v = i+R-C, i+R, i+G
    result = []
    for F in (False, True):
        tab = table("y" if F else "x", i-1 if F else j, e.d)
        opposite = belongs(e, not F, *((0, j) if F else (i-1, 0)), u, v)
        row = []
        for c, f, path in selected(e, F, C, i, j, u, v):
            outcome = (Ftest(path, f, c, tab, e.d, i, j, opposite) if F else
                       Etest(path, c, tab, i, j, e.d, opposite))
            row.append(outcome)
            if not replay_all:
                continue
            counts[outcome] += 1
            for unary in (False, True):
                visited, end, other, target = trace(e, c, f, path, F, unary, z, i, j, u, v)
                counts["unary" if unary else "ground"] += 1
                for k in range(1, end):
                    w, _ = visited[k]
                    counts["positions"] += 1
                    if contender(e, w, i, j, F, unary, z):
                        status = replay(e, visited[k:], other, target, z, i, j, unary)
                        counts[status] += 1
                        require(outcome != "pass" or status != "found",
                                e.tails, i, j, F, unary, c, f, k, outcome)
        require(row)
        result.append(row)
    return result


def main():
    counts, groups = Counter(), Counter()
    old = dict.fromkeys([*cases(), *controls()])
    for args in dict.fromkeys([*old, *tails()]):
        e = Lazy(args)
        prior = list(test(args))
        sample = args in old
        if not prior:
            groups["old_outside" if sample else "new_outside"] += 1
            e.clear()
            continue
        rows = run(e, 17, counts, not sample or not all(s or t for s, t in prior))
        require(run(e, 29, counts, False) == rows)
        before = all(s or t for s, t in prior)
        after = all(s or t or "pass" in row for (s, t), row in zip(prior, rows))
        groups[("old_" if sample else "new_")+("prior" if before else "slot" if after else "open")] += 1
        if args == example():
            require(not before and after)
        counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
        e.clear()
    src = (Path(__file__).with_name(n) for n in ("slot.py", "slices.py", "cancel.py", "turns.py",
                                                "spacing.py", "both.py", "nested.py", "diagonal.py",
                                                "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "letters": groups, "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
