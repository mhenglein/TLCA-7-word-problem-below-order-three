"""Check the short tables on actual named products and test the four rises."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from layer import check, evaluate, height, j, n, node, pref, spine, strip


@cache
def trees(k):
    if k == 1:
        return ("x", "y")
    return tuple((v, w) for i in range(1, k)
                 for v in trees(i) for w in trees(k-i))


def comb(t):
    return isinstance(t, str) or isinstance(t[0], str) and comb(t[1])


def short(slots):
    v = slots[0]
    if len(slots) == 2:
        if not all(isinstance(t, str) for t in slots):
            return "two", 1 + int(comb(v))
        return
    s = 0
    while isinstance(v, tuple) and isinstance(v[0], str):
        s += 1
        last, v = v
    if isinstance(v, str):
        if s and v == last and slots[0] != ("x", "x"):
            return "comb", None
        return
    b, c = v
    if height(b) == 1 and not height(c):
        return
    if not comb(b):
        e = 0
    elif not comb(c):
        e = 1
    else:
        e = 1 + int(height(b) == 1)
    return "one", s + 2 + e


def uniform(t, w):
    return t == w if isinstance(t, str) else all(uniform(u, w) for u in t)


def equal_bottoms(t):
    if isinstance(t, str):
        return True
    if all(isinstance(u, str) for u in t):
        return t[0] == t[1]
    return all(equal_bottoms(u) for u in t)


def shape(v):
    return v.kind == "n", v.args[0] if v.kind in ("s", "n") else 0


def test(slots, stats):
    data = short(slots)
    if not data:
        return
    kind, special = data
    stats[kind] += 1
    a = spine(slots)
    h = height(a)
    lo = 2*(h+5)+h+2
    all_x, all_y = (uniform(slots[0], w) for w in "xy")

    def pair(i, k):
        if i == 1 and k == 0:
            if kind == "comb":
                return True, h+1
            return False, special
        if i == 1 and kind != "two":
            return False, 2 + int(kind == "comb" and k == 1 and all_x)
        return False, 1 + int(kind == "comb" and i == 2 and not k and all_y)

    def arithmetic(t, x, y):
        if isinstance(t, str):
            return (x if t == "x" else y), -1
        (s, p), l = arithmetic(t[0], x, y)
        (z, q), r = arithmetic(t[1], x, y)
        if s and not p:
            return (z, q+1), max(l, r)
        out = pair(p, q) if s and z else (False, int(s))
        return out, max(l, r, max(p-1, q) if p else -1)

    passed = True
    for high, stack in product("xy", (True, False)):
        verdicts = []
        for level in (lo, lo+7):
            env = {"x": (True, 0), "y": (True, 0)}
            env[high] = stack, level
            (_, out), m = arithmetic(a, **env)
            check(out <= 2*h+5)
            stats["high_trials"] += 1
            verdicts.append(m <= level)
        check(verdicts[0] == verdicts[1])
        passed &= verdicts[0]
    if equal_bottoms(a):
        check(passed)
        stats["equal_bottoms"] += 1
    stats[kind + ("_pass" if passed else "_fail")] += 1

    # Direct construction of finite (unopened) products for small indices.
    z = node("z")

    def A(x, y):
        def square(t):
            return node("S", *strip(t))
        return evaluate(a, x, y, mul, square)

    def D(u, p, v):
        for i in reversed(range(p)):
            v = A(pref(u, i), v)
        return v

    @cache
    def mul(x, y):
        (s, p), (t, q) = shape(x), shape(y)
        if s and not p:
            return pref(y)
        if s and t:
            stack, k = pair(p, q)
            return n(k) if stack else pref(node("K", p, q), k)
        if s:
            return pref(node("U", p-1, *strip(y)))
        u = strip(x)[1]
        if not p:
            return j(u, y)
        if t:
            return node("C", p, q, u)
        return j(u, D(u, p, y))

    @cache
    def weight(t):
        m = -1
        if t.kind in ("C", "K", "U"):
            p, q = t.args[:2]
            m = max(p - int(t.kind != "U"), q)
        if t.kind == "S":
            m = t.args[0]
        return max([m] + [weight(v) for v in t.args if hasattr(v, "kind")])

    for i, k in product(range(1, 5), range(5)):
        t = mul(n(i-1), A(n(i-1), n(k)))
        check(shape(t) == shape(mul(n(i), n(k))), slots, i, k)
        check(weight(t) <= max(i, k)+2*h+5)
        stats["stack_equations"] += 1
    for p, q in product(range(3), repeat=2):
        v = pref(z, q)
        for i in reversed(range(p+1)):
            v = A(n(i), v)
        check(weight(v) <= 2*h+5)
        while v != z:
            check(v.kind in ("C", "J", "S"))
            v = v.args[0] if v.kind == "J" else v.args[-1]
        stats["U_paths"] += 1
        if p:
            c = j(z, D(z, p, n(q)))
            s = j(z, D(z, p, pref(z, p)))
            check(weight(c) <= 2*h+5 and weight(s) <= p)
            check(s == mul(pref(z, p), pref(z, p)))
            stats["C_paths"] += 1
            stats["square_checks"] += 1
    mul.cache_clear()
    weight.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    for k in range(2, 6):
        for t in trees(k):
            test((t,), stats)
            test(t, stats)
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("brief.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
