"""Check candidate collisions when the first two products give a prefix."""
from collections import Counter, deque
from functools import cache
from hashlib import sha256
from itertools import product as lists
import json
from pathlib import Path
import sys

from layer import (b, check, evaluate, j, n, node, pref, product, rigid,
                   specialize, spine, strip)
from repeat import read


def comb(word):
    t = word[-1]
    for op in word[-2::-1]:
        t = op, t
    return t


def witness(left, right, expose):
    # Only return an actual disagreement after L, F and stripping.
    todo, seen = deque([(left, right, "")]), set()
    while todo and len(seen) < 256:
        a, c, path = todo.popleft()
        if a == c or (a, c) in seen:
            continue
        seen.add((a, c))
        if len(path) > 24:
            break
        a, c = expose(a), expose(c)
        if a.kind == c.kind == "J":
            for code, u, v in zip("FL", reversed(a.args), reversed(c.args)):
                todo.append((u, v, path + code))
        elif a.kind == c.kind == "s" and strip(a)[0] == strip(c)[0]:
            todo.append((strip(a)[1], strip(c)[1], path + "S"))
        elif a != c:
            return path
    raise AssertionError("no witness found in range")


def run(first, second, last, s, stats):
    C = spine((first, second))
    A = spine((first, second, "y" if last == "x" else "x") + (last,)*s)
    z = node("z")
    values = [n(0), n(1), n(3), z, pref(z), j(z, n(0)), node("h", 1)]

    @cache
    def expose(t):
        if t.kind != "B":
            return t
        return evaluate(A, *t.args, product)

    for mode in "GU":
        phi = specialize(mode, 12, b(z, n(1)))

        def mul(u, v):
            return product(u, v, mode)

        for a in values:
            for c in values:
                initial = evaluate(C, a, c, mul)
                out = evaluate(A, a, c, mul)
                check(phi(out) == expose(b(phi(a), phi(c))))
                check(out.kind == "J")
                observed = read(out, s, s, last)
                check(read(out, 0, s, last) == (a if last == "x" else c))
                if rigid(initial):
                    check(observed == (c if last == "x" else a))
                    stats["ordinary_" + mode] += 1
                    continue
                p, t = strip(initial)
                check(c == n(0) and p == 1)
                check(observed == b(t, n(0) if last == "x" else a))
                recovered = n(0) if last == "x" else read(observed, 0, s, last)
                check(recovered == (c if last == "x" else a))
                stats["extra_" + mode + "_" + last] += 1
                # In any mixed match these are forced by F and E.
                alt = (a, observed) if last == "x" else (observed, c)
                other = evaluate(C, *alt, mul)
                if not rigid(other):
                    stats["also_prefixed"] += 1
                    continue
                path = witness(phi(t), phi(other), expose)
                stats["excluded_" + last] += 1
                stats["max_depth_" + last] = max(stats["max_depth_" + last], len(path))
        phi.cache_clear()
    expose.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    seconds = ["x", "y", ("x", "x"), ("y", "y"),
               (("x", "y"), "x"), (("y", ("y", "x")), "y")]
    for length in range(1, 5):
        for word in lists("xy", repeat=length):
            for second in seconds:
                for last in "xy":
                    for s in (1, 2, 3):
                        run(comb(word), second, last, s, stats)
                        stats["letters"] += 1
    digests = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
               for p in ("prefixed.py", "layer.py", "repeat.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": digests,
                      "counts": stats, "floor": 12}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
