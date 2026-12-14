"""Add a mixed initial part to the branching examples and check all rises."""
from collections import Counter
from hashlib import sha256
from itertools import product as pairs
import json
from pathlib import Path
import sys

from branches import (assemble, depth, filler, leaves, literal, place, square,
                      verify, visible)
from layer import (check, evaluate, height, n, node, pref, product, spine)
from leaves import estimate, max_index, root


def replace(t):
    if t == filler:
        x, y = "x", "y"
        return spine((((y, (y, x)), y), ((x, (x, y)), x), square))
    return replace(t[0]), t[1]


def run(a, d, counts):
    obs, primary = place(a, d)
    tree = replace(assemble(obs))
    got = visible(tree)
    check(got == obs and verify(got, primary))
    check(min(w.count("R") for w in got) == d)
    u = tree
    while isinstance(u, tuple):
        u, v = u
        check(isinstance(v, tuple))
    check(u == "y")
    z = node("z")
    rises = []
    for k in (height(tree)+2, height(tree)+11):
        for high, swap in pairs((n(k), pref(z, k)), (False, True)):
            a1, a2 = (high, n(0)) if swap else (n(0), high)
            t = evaluate(tree, a1, a2, product)
            pair = lambda x: (x.kind == "n", root(x))
            slots, m = estimate(tree, pair(a1), pair(a2))
            check(slots == (False, 0) and m == max_index(t) == k+1)
            rises.append(m-k)
            for path, label in got.items():
                check(literal(t, path) == (a1 if label == "x" else a2))
                counts["observations"] += 1
            counts["increases"] += 1
        max_index.cache_clear()
    node.cache_clear()
    return dict(tail=a, rights=d, leaves=leaves(tree), height=height(tree),
                slots=depth(tree), rises=rises)


def main():
    counts = Counter()
    examples = [run(a, d, counts) for a, d in [(0, 2), (1, 2), (0, 3), (2, 4)]]
    files = ("branch_growth.py", "branches.py", "leaves.py", "layer.py")
    digests = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
               for p in files}
    print(json.dumps({"python": sys.version.split()[0], "counts": counts,
                      "examples": examples, "sha256": digests},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
