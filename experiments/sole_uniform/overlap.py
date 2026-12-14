"""Overlap criterion, switched positions, and prefix origin in whole openings."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product as choices
import json
from pathlib import Path
import sys

from layer import (Node, b, check, evaluate, height, j, n, node, pref,
                   product, specialize, spine)


def edges(word, t):
    return {(a, b) for a, b in zip(word[t:], word) if "." not in (a, b)}


def colorable(pairs):
    # Four inputs in order x,y of the outer layer then x,y of the inner.
    for a, c, u, v in choices((0, 1), repeat=4):
        if a == c == u == v:
            continue
        if all((a if x == "x" else c) == (u if y == "x" else v)
               for x, y in pairs):
            return True
    return False


def bounds(word):
    if "x" not in word or "y" not in word:
        return None
    p = max(word.index("x"), word.index("y"))
    q = next((i for i in range(1, len(word)) if len(edges(word, i)) < 3),
             len(word)) - 1
    if not all(z in word[p+1:q+1] for z in "xy"):
        return None
    for t in range(1, p+1):
        if not all(z in {a for a, _ in edges(word[:q+1], t)} for z in "xy"):
            return None
    return p, q


def family(r):
    return "."*r + "xy" + "x"*r + "y" + "x"*(r+1) + "y"


def positions(word, p, q, counts):
    for t in range(1, q+1):
        check(not colorable(edges(word, t)))
    for z in "xy":
        i = word.index(z)
        for u in range(1, i+1):
            # First literal B on the opposing path at u.
            k = next(j for j in range(u, q+1)
                     if word[j] == z and word[j-u] in "xy")
            check(i <= k <= q)
            counts["changed_target"] += int(k != i)
            # Any intervening B proof after passing that literal B
            # must still give overlap on both segments.
            for j in range(u+1, k+1):
                check(1 <= j-u <= q and 1 <= j <= q)
                counts["later_stop"] += 1
            # A proof strictly before u can restart a search.
            for j in range(1, u):
                check(j+i <= 2*p)
                counts["earlier_stop"] += 1
    counts["accepted"] += 1


@cache
def subs(t):
    result = {t}
    for x in t.args:
        if isinstance(x, Node):
            result.update(subs(x))
    return result


def openings(counts, r):
    x, y = "x", "y"
    v = ((x, y), (y, (x, x)))
    w = ((y, (y, x)), y)
    other = ((x, (x, y)), x)
    initial = (y, (y, y), v, w, other)
    slots = tuple((v, w, other)[i % 3] if z == "." else z
                  for i, z in enumerate(family(r)))
    tree = spine(initial + tuple(reversed(slots)))
    z = node("z")
    raw = node("R", n(0))
    args = [n(0), n(3), z, raw, pref(z, 12), pref(b(z, raw), 9),
            node("h", 1)]
    for mode in "GU":
        phi = specialize(mode, 24, b(z, j(z, n(3))))
        for a, c in choices(args, repeat=2):
            def mul(u, v):
                return product(u, v, mode)

            t = evaluate(tree, a, c, mul)
            check(phi(t) == evaluate(tree, phi(a), phi(c), product))
            counts["opening_" + mode] += 1
            for index, slot in enumerate(slots):
                check(t.kind == "J")
                t, observed = t.args
                if slot in ("x", "y"):
                    check(observed == (a if slot == "x" else c))
                else:
                    check(observed == evaluate(slot, a, c, mul))
                    if index == 0 and observed not in (a, c):
                        counts["wrong_last_projection"] += 1
                    for term in subs(observed):
                        if term.kind == "s" and term.args[0] > height(slot):
                            body = term.args[1]
                            check(body in subs(a) or body in subs(c))
                            counts["high_origins"] += 1
            subs.cache_clear()
        phi.cache_clear()
    node.cache_clear()


def main():
    counts = Counter()
    for mask in choices((False, True), repeat=4):
        pairs = {pair for pair, use in zip(choices("xy", repeat=2), mask) if use}
        check(colorable(pairs) == (len(pairs) < 3))
        counts["graphs"] += 1
    shortest = {}
    for size in range(1, 11):
        for tail in choices(".xy", repeat=size-1):
            word = "." + "".join(tail)
            counts["patterns"] += 1
            result = bounds(word)
            if result:
                positions(word, *result, counts)
                r = len(word) - len(word.lstrip("."))
                shortest.setdefault(r, word)
    for r in range(1, 51):
        p, q = bounds(family(r))
        check(p == r+1 and q == 2*r+2)
        counts["family"] += 1
    for r in range(1, 6):
        openings(counts, r)
    digests = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
               for p in ("overlap.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "counts": counts,
                      "shortest": shortest, "sha256": digests},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
