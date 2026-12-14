"""Check addresses of the farthest F and Z in a tied first-return table."""
from collections import Counter
from hashlib import sha256
from itertools import permutations, product
import json
from pathlib import Path
import sys

from brief import shape
from exits import Body, ordinary, stack, tie
from first_returns import bodies, high, special
from layer import check, evaluate, j, n, node, pref, strip


def cost(w):
    return w.count("R"), w.count("L")


def minima(words):
    c = min(map(cost, words))
    return {w for w in words if cost(w) == c}


def factor(left, right):
    """Can left be T right for some set T of nonempty words?"""
    candidates = {w[:-len(z)] for w in left for z in right
                  if len(z) < len(w) and w.endswith(z)}
    good = {p for p in candidates if all(p+z in left for z in right)}
    return {p+z for p in good for z in right} == left


def separate(p, q):
    cp, cq = (cost(next(iter(m))) for m in (p, q))
    if cp == cq:
        return p != q
    return not (factor(p, q) if cp > cq else factor(q, p))


def literal(b, ground, row, level, target):
    """Mark syntactic patterns and prepend according to the shape table."""
    zero, large = "yx" if row else "xy"
    pattern = high(zero, large, target+1-level), zero

    def go(t):
        if t == zero:
            return stack(0), set()
        if t == large:
            return (stack(level) if ground else ordinary(level)), set()
        (s, p), l = go(t[0])
        (a, q), r = go(t[1])
        if s and not p:
            ret = (a, q+1)
        elif s:
            k = 1
            if a and p == 1:
                k = b.special if not q else 1 + int(b.d == 1)
            ret = ordinary(k)
        else:
            ret = ordinary(0)
        if t == pattern:
            return ret, {""}
        add = ("" if s else "R") + "L"*(b.d*p)
        return ret, {"L"+w for w in l} | {add+w for w in r}

    head = ("" if ground else "R") + "L"*(level*b.d) if row else ""
    return minima({head+w for w in go(b.a)[1]})


def projected(b, ground, row, level, target):
    """Build reduced terms. Keep the left spine of each delay, skipping copies."""
    z = node("z")
    end = node("F" if ground else "Z", target+1, 0)

    def delay(k, v):
        for _ in range(k):
            for _ in range(b.d):
                v = j(strip(v)[1], z)
        return v

    def mul(x, y):
        (s, p), (t, q) = shape(x), shape(y)
        if s and not p:
            return pref(y)
        if s and t:
            k = (b.special if p == 1 and not q else
                 2 if p == 1 and b.d == 1 else 1)
            return pref(node("F", p, q), k)
        if s:
            return pref(delay(p, y))
        if p and t:
            return node("Z", p, q, strip(x)[1])
        return j(strip(x)[1], delay(p, y))

    large = n(level) if ground else pref(z, level)
    x, y = (large, n(0)) if row else (n(0), large)
    root = evaluate(b.a, x, y, mul, lambda _: z)
    if ground:
        root = mul(x, root)
    elif row:
        root = j(z, delay(level, root))
    found = set()
    todo = [(root, "")]
    while todo:
        v, w = todo.pop()
        v = strip(v)[1]
        if v.kind == end.kind and v.args[:2] == end.args:
            found.add(w)
        elif v.kind == "J":
            todo.extend([(v.args[0], w+"L"), (v.args[1], w+"R")])
        elif v.kind == "Z":
            todo.append((v.args[2], w+"L"))
    node.cache_clear()
    return minima(found)


def match(b, ground, table, f):
    (a, _), (c, e) = table
    sets = []
    for row, level in enumerate((f+c-a, f)):
        m = literal(b, ground, row, level, f+e)
        other = projected(b, ground, row, level, f+e)
        check(m == other, b.a, table, ground, row, m, other)
        sets.append(m)
    return sets


def group(xs):
    if len(xs) == 1:
        yield xs[0]
    for k in range(1, len(xs)):
        for u, v in product(group(xs[:k]), group(xs[k:])):
            yield u, v


def slots(xs):
    if not xs:
        yield ()
    for k in range(1, len(xs)+1):
        for u, v in product(group(xs[:k]), slots(xs[k:])):
            yield (u,)+v


def arrange(args):
    (x, y), (u, v) = special(*args)
    for p in permutations((x, y, u, v)):
        yield from slots(p)


def main():
    stats = Counter()
    check(factor({"LLR", "LRL", "RLR", "RRL"}, {"LR", "RL"}))
    check(not factor({"LLR", "LRL", "RLR"}, {"LR", "RL"}))
    check(separate({"RRL"}, {"RLR"}))
    check(not separate({"RRL"}, {"RRL"}))

    def trial(b, kind):
        passed = []
        stats[kind+"_letters"] += 1
        for i, t in enumerate(b.tables()):
            if not tie(t):
                passed.append(True)
                continue
            (a, _), (c, e) = t
            tag = kind+("_unary" if i else "_ground")
            results = set()
            for f in (4*b.B, 4*b.B+13):
                p, q = match(b, not i, t, f)
                stats["sets"] += 2
                results.add(separate(p, q))
                if kind == "blocks":
                    m = f+c-a
                    l = 1 if i else 2
                    start = "R" if i else ""
                    check(p == {start+"L"*(m+1)+"R"+"L"*l}, p)
                    check(q == {start+"L"*f+"RR"+"L"*l}, q)
            check(len(results) == 1)
            passed.append(results.pop())
            stats[tag+"_distinct" if passed[-1] else tag+"_residual"] += 1
        stats[kind+("_passed" if all(passed) else "_residual")] += 1

    for _, b in bodies():
        if any(map(tie, b.tables())):
            trial(b, "blocks")
    for args in ((1, 1, 1, 1), (2, 3, 1, 2)):
        for seq in arrange(args):
            trial(Body(seq), "permuted")

    files = ("address.py", "first_returns.py", "exits.py", "layer.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
