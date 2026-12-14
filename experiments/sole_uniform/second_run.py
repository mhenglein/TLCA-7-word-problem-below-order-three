"""Projection controls with delayed literal products, d >= 3."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from brief import trees
from first_returns import high, special
from layer import check, evaluate, height, j, n, node, pref, spine, strip


def delay(u, i, end, v):
    return v if i == end else node("layer", u, i, end, v)


def mul(x, y):
    if x.kind == "n":
        i = x.args[0]
        if not i:
            return pref(y)
        if y.kind == "n":
            return pref(node("K", i, y.args[0]))
        return pref(node("U", i-1, *strip(y)))
    p, u = strip(x)
    if p and y.kind == "n":
        return node("C", p, y.args[0], u)
    return j(u, delay(u, 0, p, y))


def calc(t, x, y):
    return evaluate(t, x, y, mul, lambda s: node("S", *strip(s)))


def system(a, m, f, ground):
    @cache
    def expose(t):
        k, v = t.kind, t.args
        if k == "J":
            return v
        if k == "K":
            i, q = v
            if ground and ((i == 1 and q > m) or (i > f+1 and q == 0)):
                return None
            z = calc(a, n(i-1), n(q))
            return expose(delay(None, 0, i-1, z))
        if k == "U":
            i, p, u = v
            if not ground and not i and p > m:
                return None
            return expose(delay(None, 0, i+1, pref(u, p)))
        if k == "C":
            p, i, u = v
            if not ground and not i and p > f+1:
                return None
            return u, delay(u, 0, p, n(i))
        if k == "S":
            p, u = v
            return u, delay(u, 0, p, pref(u, p))
        if k == "layer":
            u, i, end, y = v
            x = n(i) if u is None else pref(u, i)
            return expose(calc(a, x, delay(u, i+1, end, y)))
        check(k == "z", k)
        return None
    return expose


def stream(expose, t, length):
    out = []
    for _ in range(length):
        pair = expose(t)
        if pair is None:
            break
        t, v = pair
        out.append(v.args[0] if v.kind == "n" else -1)
    return out


def child(expose, t, i):
    for _ in range(i):
        t = expose(t)[0]
    return strip(expose(t)[1])[1]


def ground_check(a, d, m, f, stats):
    expose = system(a, m, f, True)
    p, q = node("K", 1, m), node("K", f+1, 0)
    span = d*(max(m, f)+2*height(a)+8)
    one = stream(expose, p, span)
    two = stream(expose, q, span+d*f)
    check(one[2*d-3] == 0)
    for t in range(d*f+1):
        stats["ground_positions"] += 1
        w = two[t:t+span]
        if any(x != y for x, y in zip(one, w)):
            stats["left_observation"] += 1
        elif min(len(one), len(w)) < span and len(one) != len(w):
            stats["one_stops"] += 1
        else:
            x = stream(expose, child(expose, p, d-2), span)
            y = stream(expose, child(expose, q, t+d-2), span)
            check(any(i != j for i, j in zip(x, y)), "inconclusive", a, m, f, t)
            stats["second_branch"] += 1
    expose.cache_clear()
    node.cache_clear()


def unary_check(a, d, first, m, f, stats):
    expose = system(a, m, f, False)
    z = node("z")
    x, y = pref(z, f), n(0)

    def select(tree):
        if tree == "x":
            return x, ""
        if tree == "y":
            return y, None
        u, p = select(tree[0])
        v, q = select(tree[1])
        t = calc(tree, x, y)
        if p is None and q is None:
            return t, None
        if strip(t)[0] >= f:
            return t, ""
        if strip(u)[0] >= f:
            return t, action(t, strip(u)[0])
        if p is not None:
            return t, "L"+p
        if u.kind == "n":
            path = "L"*(d*u.args[0])
        else:
            path = "R"+"L"*(d*strip(u)[0])
        if strip(v)[0] < f:
            return t, path+q
        if path == "R" or expose(strip(t)[1]) is None:
            return t, path if path == "R" else ""
        r = read(t, path[:-1])
        return t, path[:-1]+action(r, strip(v)[0])

    def read(t, path):
        for label in path:
            t = expose(strip(t)[1])[label == "R"]
        return t

    def action(t, g):
        if expose(strip(t)[1]) is None:
            return ""
        return "R"+"L"*(d*(g-2)+d-2)+"R"

    v, path = select(first)
    if path is not None:
        t = read(v, path)
        check(path.count("R") <= height(a)+3)
        if strip(t)[0] >= f-2:
            c, base = t.args
            stats["raw"] += 1
        else:
            t = strip(t)[1]
            check(t.kind in ("U", "C") and expose(t) is None)
            c = t.args[0 if t.kind == "C" else 1]
            base = t.args[2]
            stats["free"] += 1
        check(c >= f-2 and base is z, first)
    else:
        stats["no_x"] += 1
    expose.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    l, r = special(1, 1, 1, 1)
    examples = [v for i in range(1, 5) for v in trees(i) if v != "x"]
    for x, y in (("x", "y"), ("y", "x")):
        examples.extend([high(x, y, 5), (high(x, y, 4), y),
                         (high(x, y, 4), (x, y)), ((x, (x, x)), high(x, y, 3))])
    for v in examples:
        for slots in ((v, "x", (l, r)), (v, "x", l, r), (v, "x", "y", l, r)):
            a = spine(slots)
            f = 2*height(a)+16
            for diff in (-2, 0, 2):
                m = f+diff
                stats["assignments"] += 1
                ground_check(a, len(slots), m, f, stats)
                unary_check(a, len(slots), v, m, f, stats)
    files = ("second_run.py", "first_returns.py", "exits.py", "brief.py", "layer.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
