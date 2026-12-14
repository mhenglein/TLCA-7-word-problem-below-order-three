"""Look for literal mismatches in full one-layer openings."""
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import sys

from brief import trees
from layer import b, check, evaluate, n, node, pref, product, spine, strip


@cache
def has_x(s):
    if isinstance(s, str):
        return s == "x"
    return has_x(s[0]) or has_x(s[1])


def compare(layer, left, right, limit):
    # Compare actual finite observations, avoiding identical shared pairs.
    queue = deque([(left, right, 0)])
    seen = set()
    while queue and len(seen) < limit:
        a, c, depth = queue.popleft()
        if a is c or (a, c) in seen:
            continue
        seen.add((a, c))
        if a.kind == "n" or c.kind == "n":
            return depth, "stack"
        i, x = strip(a)
        j, y = strip(c)
        if i != j:
            return depth, "count"
        if x is y:
            continue
        if x.kind == "z" or y.kind == "z":
            return depth, "inert"
        x, y = layer(x), layer(y)
        check(x.kind == y.kind == "J")
        for u, v in zip(x.args, y.args):
            queue.append((u, v, depth+1))
    if not queue:
        return None
    # After the breadth limit, inspect each side child of a long left path.
    a, c = left, right
    for depth in range(160):
        check(a.kind in ("J", "B", "z") and c.kind in ("J", "B", "z"))
        if a is c:
            break
        if a.kind == "z" or c.kind == "z":
            return depth, "inert"
        (a, u), (c, v) = layer(a).args, layer(c).args
        if u is v:
            continue
        if u.kind == "n" or v.kind == "n":
            return depth+1, "stack"
        if strip(u)[0] != strip(v)[0]:
            return depth+1, "count"
    return None


def trial(first, g, ground, stats, limit):
    a = spine([first, "x", ("y", "y")])

    @cache
    def layer(t):
        if t.kind == "B":
            return evaluate(a, *t.args, product)
        return t

    param = node("z")
    high = n(g) if ground else pref(param, g)
    stacks = [n(j) for j in (0, 1, 2, 5, g-1, g, g+1)]
    total = Counter()
    for base in (param, b(n(0), n(0))):
        values = [pref(base, i) for i in (0, 1, 2, 4, g-2)]
        for v, w in combinations(stacks+values, 2):
            if base is not param and w.kind == "n":
                continue
            key = ("stacks" if w.kind == "n" else
                   "mixed" if v.kind == "n" else "prefixes")
            result = compare(layer, b(high, v), b(high, w), limit)
            if result is None:
                total["unknown"] += 1
                continue
            depth, kind = result
            stats["max_depth"] = max(stats["max_depth"], depth)
            total[kind] += 1
            total[key] += 1
    layer.cache_clear()
    node.cache_clear()
    stats.update(total)


def main():
    limit = 2000
    firsts = [v for i in range(2, 5) for v in trees(i) if has_x(v)]
    firsts.extend([(("y", ("y", "y")), ("y", "x")),
                   (("y", "y"), (("y", "x"), "x")),
                   (((("y", "y"), "y"), "y"), "x"),
                   ("x", ("x", ("x", ("x", "x"))))])
    counts = {}
    for ground in (True, False):
        stats = Counter()
        for first in firsts:
            trial(first, 17, ground, stats, limit)
        counts["ground" if ground else "unary"] = stats
    files = ("terminal.py", "layer.py", "brief.py")
    hashes = {f: sha256(Path(__file__).with_name(f).read_bytes()).hexdigest()
              for f in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": counts, "first_slots": len(firsts),
                      "g": 17, "pair_limit": limit}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
