"""Compare symbolic first returns with a finite dependency-graph search."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from brief import shape, trees
from exits import Body, marked, source, tie
from layer import check, evaluate, n, node, pref


def direct(b, stats):
    # Actual D subtrees on two nonstacks add at most S calls.
    # Collect every other call as the tree is evaluated.
    @cache
    def layer(a, v, outer):
        calls = set()

        def mul(x, y):
            (s, p), (t, q) = shape(x), shape(y)
            if s and p == 0:
                return pref(y)
            if s and t:
                calls.add(("K", p, q))
                k = (b.special if p == 1 and not q else
                     2 if p == 1 and b.d == 1 else 1)
                return pref(z, k)
            if s:
                calls.add(("U", p-1, q))
                return pref(z)
            if t and p:
                calls.add(("C", p, q))
            return z

        t = evaluate(b.a, a, v, mul, lambda _: z)
        if outer:
            mul(a, t)
        return calls

    z = node("z")

    @cache
    def successors(name):
        tag, i, k = name
        if tag == "K":
            return layer(n(i-1), n(k), True)
        if tag == "C":
            return layer(pref(z, i-1), n(k), False)
        calls = set(layer(n(i), pref(z, k), False))
        for a in range(i):
            calls.update(layer(n(a), z, False))
        return calls

    def inspect(ground, row, level):
        seen = set()
        todo = list(successors(source(ground, row, level)))
        maxima = [0, 0]
        while todo:
            key = todo.pop()
            if key in seen:
                continue
            seen.add(key)
            check(len(seen) <= 20000, "unresolved graph", b.a)
            hit = marked(key, ground)
            if hit:
                col, index = hit
                maxima[col] = max(maxima[col], index)
                continue
            # Prune only with the elementary bound outside the two
            # marked families. The other pass can be unbounded.
            symbol, p, q = key
            if ground:
                weight = {"K": max(p-1, q), "U": p, "C": q}[symbol]
            else:
                weight = {"K": 0, "U": q, "C": p}[symbol]
            if weight >= level-b.h-6:
                todo.extend(successors(key))
        stats["visits"] += len(seen)
        stats["largest_graph"] = max(stats["largest_graph"], len(seen))
        return tuple(k-level if k >= level-b.h-6 else None for k in maxima)

    # Use a smaller level with a disjoint low range.
    level = 3*b.h+15
    found = tuple(tuple(inspect(g, row, level) for row in (0, 1))
                  for g in (True, False))
    layer.cache_clear()
    successors.cache_clear()
    node.cache_clear()
    return found

def high(x, y, k):
    if not k:
        return y
    return x, high(x, y, k-1)


def special(a, b, c, d):
    def core(x, y, i):
        return ((x, x), high(x, y, i))

    def throw(x, y, i):
        return high(x, y, i+1), x

    return ((core("x", "y", a), throw("x", "y", b)),
            (core("y", "x", c), throw("y", "x", d)))


def bodies():
    for k in range(3, 7):
        for t in trees(k):
            slots = []
            while not isinstance(t, str):
                slots.append(t[1])
                t = t[0]
            if t != "y":
                continue
            try:
                b = Body(tuple(reversed(slots)))
            except ValueError:
                continue
            yield "small", b
    for args in product((1, 2, 3), repeat=4):
        yield "blocks", Body((special(*args),))
    for a, c in product((1, 2, 4), repeat=2):
        x = (("x", "x"), high("x", "y", a))
        y = (("y", "y"), high("y", "x", c))
        yield "both", Body(((x, y),))
        yield "both", Body(((y, x),))
    for t in (("x", "y"), ("y", "x")):
        x, y = t
        for q in range(1, 4):
            left = (x, high(x, y, q))
            for r in (x, y):
                for v in ((left, r), (x, (left, r)), (left, (r, r))):
                    yield "spine", Body(("y", (x, x), (y, y), v))


def main():
    stats = Counter()
    examples = {}
    for kind, b in bodies():
        test = b.tables()
        check(test == b.tables(4*b.B+17))
        other = direct(b, stats)
        check(other == test, b.a, test, other)
        stats[kind] += 1
        stats["letters"] += 1
        stats["rows"] += 4
        key = "".join("1" if x else "0" for x in (b.xx, b.xy, b.yx, b.yy))
        stats["bottoms_" + key] += 1
        if kind == "both":
            check(not any(map(tie, test)))
        tag = tuple(map(tie, test))
        stats["ties_" + "".join(str(int(x)) for x in tag)] += 1
        if any(tag):
            examples.setdefault(str(tag), {"A": b.a, "tables": test})
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("exits.py", "first_returns.py", "brief.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats, "examples": examples}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
