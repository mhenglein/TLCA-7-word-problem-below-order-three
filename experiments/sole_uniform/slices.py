"""Two coordinates, independent choices of exit and the full positive routes."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from check import power, records, require
from both import jumps, offsets
from spacing import Eager, Lazy
from turns import cases, children, decide, routes, table, values


def kind(a, b, u, v, h):
    if (a, b) == (u, 0):
        return "X"
    if b and min(a, b) <= h and max(a-1, b) == v:
        return "Y"


def marks(part, x, y, u, v, h):
    pairs, _ = records((part,), x, y)
    return {k for a, b in pairs if (k := kind(a, b, u, v, h))}


def parts(args, F):
    head = "y", "x"
    if not F:
        yield 1, head
    for k, t in enumerate(args, 2):
        head = head, t
        yield k, head if F and k <= 3 else t


def test(args):
    e = Lazy(args)
    eps, c, a, r, g = offsets(e)
    if not (eps and r > 0 and a == c+g-r > 0):
        return
    i = 3*e.height+20
    j, u, v = i+r-c, i+r, i+g
    for F in (False, True):
        x, y = (i-1, 0) if F else (0, j)
        labels = [marks(t, x, y, u, v, e.height) for _, t in parts(args, F)]
        require(set.union(*labels) == {"X", "Y"})
        one = {next(iter(s)) for s in labels if len(s) == 1}
        zero, high = "yx" if F else "xy"
        target = power(zero, r+1 if F else c, high), zero
        n = x+y
        tab = table(zero, n, e.d)
        turn = (not F and not c) or any(
            decide(path, f, tab, n, e.d, i, j, c, F) == "pass"
            for f, t in enumerate(args, 2) for path in routes(t, target))
        yield one, turn
    e.clear()


def positive(e, t, x, y, u, v):
    if isinstance(t, str):
        return
    _, (a, b) = records(t, x, y)
    if a and b and kind(a, b, u, v, e.height) == "Y":
        yield t, a, b
    for sub in t:
        yield from positive(e, sub, x, y, u, v)


def check_part(e, t, F, v, u, h, x, y, z, sums):
    predicted = marks(t, x, y, u, v, h)
    for unary in (False, True):
        high = e.prefix_many(x+y, z) if unary else e.n(x+y)
        val = values(e, high, e.n(0)) if F else values(e, e.n(0), high)
        root = val(t)
        seen = set()
        if unary:
            for tag, n, parameter in e.uses(root):
                k = "X" if tag == "Z" else "Y"
                limit = u if tag == "Z" else v
                require(n <= limit, t, n, limit)
                if n == limit:
                    require(parameter == z)
                    seen.add(k)
        else:
            for a, b in e.info(root)[0]:
                if k := kind(a, b, u, v, h):
                    seen.add(k)
        require(seen == predicted, t, F, unary, seen, predicted)
        sums["eager_parts"] += 1


def from_slot(e, f, w, val, path, unary, F, move, i=0):
    d = e.d
    w = move(w, "L"*(d-f))
    if F and f == 2:
        w = move(w, "R"*unary+"L"*(d*i))
    else:
        w = e.strip(move(w, "R"))[1]
        if not unary and f == (3 if F else 2):
            w = move(w, "L"*d)
    require(w == e.strip(val(e.tails[f-2]))[1])
    for t, b in path:
        if b == 0:
            w = move(w, "L")
        else:
            op = val(t[0])
            tag, p, *_ = e.nodes[op]
            if tag == "n":
                w = move(w, "L"*(d*p))
            else:
                w = e.strip(move(w, "R"))[1]
                w = move(w, "L"*(d*e.strip(op)[0]))
        require(w == e.strip(val(t[b]))[1], e.tails, f, t, b)
    return w


def paths(e, i, j, u, v, F, sums):
    x, y = (i-1, 0) if F else (0, j)
    d, h = e.d, e.height
    z = e.node("K", 53, 59)
    xy = [(k, p) for k, t in enumerate(e.tails, 2) for p in routes(t, ("x", "y"))]
    require(xy)
    pool = []
    for f, t in enumerate(e.tails, 2):
        for record, a, b in dict.fromkeys(positive(e, t, x, y, u, v)):
            pool.extend((f, p, a, b) for p in routes(t, record))
    if F:
        for record, a, b in positive(e, (("y", "x"), e.tails[0]), x, y, u, v):
            if record == (("y", "x"), e.tails[0]):
                pool.append((0, (), a, b))
    require(pool, e.tails, x, y, u, v)
    for unary in (False, True):
        high = e.prefix_many(x+y, z) if unary else e.n(x+y)
        val = values(e, high, e.n(0)) if F else values(e, e.n(0), high)
        start = (e.node("Z", i-1, z) if F else e.node("U", j, z)) if unary else (
            e.node("K", i, 0) if F else e.node("K", 1, j))
        for f, route, a, b in pool:
            points = []
            e.log.clear()

            def move(w, directions):
                for ch in directions:
                    points.append(w)
                    w = e.walk(w, ch)
                return w

            w = start
            if F:
                w = move(w, "R"*unary+"L"*(d*(i-1)))
            if f:
                w = from_slot(e, f, w, val, route, unary, F, move, i)
            else:
                w = move(w, "L"*(d-2))
                sums["spine_records"] += 1
            if a > h:
                require(a == v+1 and b <= h)
                w = move(w, "R"*unary+"L"*(d*a-1))
                t = b
                sums["high_first"] += 1
            else:
                require(b == v)
                t = a
                sums["high_second"] += 1
            while t > 1:
                if not unary:
                    require(e.nodes[w] == ("K", t, v))
                w = move(w, "L"*(d*(t-1)))
                y1 = e.prefix_many(v, z) if unary else e.n(v)
                deeper = values(e, e.n(t-1), y1)
                k, p = xy[(t+i)%len(xy)]
                w = from_slot(e, k, w, deeper, p, unary, False, move)
                t -= 1
                sums["decrements"] += 1
            require(w == (e.node("U", v, z) if unary else e.node("K", 1, v)))
            rights = sum(entry[0] == "R" for entry in e.log)
            require(rights <= (h+5)**2)
            sums["most_rights"] = max(rights, sums["most_rights"])
            for a0 in points[1:]:
                tag, *data = e.nodes[a0]
                require(tag not in ("s", "n") and a0 != z)
                if not unary and tag == "K":
                    require(data[0] > 1 and data[1] > 0)
                if unary and tag in ("U", "Z"):
                    require(data[0]+(tag == "Z") < min(i, j))
            sums["positions"] += len(points)-1
            sums["unary" if unary else "ground"] += 1


def controls():
    x, y = "xy"
    for c, a, r, g in ((1, 1, 1, 1), (1, 1, 2, 2), (2, 1, 1, 0),
                       (3, 1, 1, -1), (0, 1, 1, 2)):
        e1, ex, f1, fx = jumps(c, a, r, g)
        for t in (1, 2, 3):
            a1 = power(x, t, x), power(x, a, y)
            a2 = power(x, a+1, y), power(x, t, x)
            b1 = power(y, t, y), power(y, g+1, x)
            b2 = power(y, g+2, x), power(y, t, y)
            yield a1, ex, b1, fx
            yield b1, fx, a1, ex
            yield b2, a2, ex, fx
            yield ex, a2, fx, b2
            yield (fx, b2), a1, b1, (ex, a2)
            if g == -1:
                yield power(y, t, y), fx, a1, ex
        yield (fx, f1), e1, (power(y, 3, y), power(y, g+1, x))
        yield (fx, f1), e1


def small():
    for t in ((1, 1, 1, 1), (2, 1, 1, 0), (0, 1, 1, 2)):
        a, b, d, f = jumps(*t)
        yield a, b, d, f
        yield f, d, a, b
        yield d, f, b, a


def main():
    sums, classes = Counter(), Counter()
    for args in dict.fromkeys([*cases(), *controls()]):
        rows = list(test(args))
        if not rows:
            classes["outside"] += 1
            continue
        if all(turn for one, turn in rows):
            classes["turns"] += 1
        elif all(turn or "X" in one for one, turn in rows):
            classes["adds_X"] += 1
        elif all(turn or one for one, turn in rows):
            classes["adds_Y"] += 1
        else:
            classes["unsettled_by_test"] += 1
        e = Lazy(args)
        _, c, _, r, g = offsets(e)
        for F in (False, True):
            for i in (15, 22):
                paths(e, i, i+r-c, i+r, i+g, F, sums)
        sums["lazy_peak_DAG"] = max(sums["lazy_peak_DAG"], len(e.nodes))
        e.clear()
    for args in small():
        e = Eager(args)
        eps, c, a, r, g = offsets(e)
        if eps and r > 0 and a == c+g-r > 0:
            i = 6
            for F in (False, True):
                x, y = (i-1, 0) if F else (0, i+r-c)
                for _, t in parts(args, F):
                    check_part(e, t, F, i+g, i+r, e.height, x, y, e.node("K", 53, 59), sums)
        sums["eager_peak_DAG"] = max(sums["eager_peak_DAG"], len(e.nodes))
        e.clear()
    src = (Path(__file__).with_name(n) for n in ("slices.py", "turns.py", "spacing.py", "both.py",
                                                "nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": sums, "letters": classes}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
