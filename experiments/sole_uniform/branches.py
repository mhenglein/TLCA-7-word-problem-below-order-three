"""Build and check visible sets on application trees without direct slots."""
from collections import Counter
from hashlib import sha256
from itertools import product as pairs
import json
from pathlib import Path
import sys

from layer import (b, check, evaluate, height, j, n, node, pref, product,
                   specialize, spine)

square = ("x", "x")
filler = spine((square,)*3)


def parents(w):
    return [w[:i] for i in range(len(w))]


def depth(t):
    k = 0
    while isinstance(t, tuple):
        t = t[0]
        k += 1
    return k


def visible(t, root=""):
    if isinstance(t, str):
        return {root: t}
    if depth(t[0]) < 3:
        return {}
    return visible(t[0], root+"L") | visible(t[1], root+"R")


def assemble(obs, p=""):
    if p in obs:
        return obs[p]
    if not any(u.startswith(p) for u in obs):
        return filler if p.endswith("L") else square
    return assemble(obs, p+"L"), assemble(obs, p+"R")


def overlap(obs, p):
    return {(obs[p+u], z) for u, z in obs.items() if p+u in obs}


def verify(obs, primary):
    # Find alternatives from scratch, with no knowledge of the placement.
    if any(obs.get(primary[z]) != z for z in "xy"):
        return False
    prefixes = {p for w in obs for p in parents(w)}
    safe = {p for p in prefixes if not p or len(overlap(obs, p)) >= 3}
    usable = {w for w in obs if all(p in safe for p in parents(w))}
    for z, w in primary.items():
        if w not in usable:
            return False
        for p in parents(w):
            if not all(any(u.startswith(p+"L") and obs[u] == color
                           for u in usable) for color in "xy"):
                return False
            if p and not any(p+q in usable and obs[p+q] == z for q in usable):
                return False
    return True


def place(a, d):
    # A short substitute for the very long padding in the existence proof.
    primary = dict(x="L"*a+"R"*d, y="L"*(a+1)+"R"*d)
    obs = {w: z for z, w in primary.items()}
    for p in sorted({p for w in primary.values() for p in parents(w)}):
        base = p+"L"*(a+2)+"R"*(d-1)
        obs[base+"R"] = "x"
        obs[base+"LR"] = "y"
    required = {p for u in obs for p in parents(u) if p}
    # Fill missing pairs by increasing their first left run.
    for p in sorted(required, key=lambda x: (-len(x), x)):
        for color, source in pairs("xy", repeat=2):
            edges = overlap(obs, p)
            if len(edges) >= 3:
                break
            if (color, source) in edges:
                continue
            for i in range(a, 100):
                u = "L"*i + "R"*d
                if (u in obs and obs[u] != source) or p+u in obs:
                    continue
                if any(w.startswith(t) or t.startswith(w) for t in (u, p+u)
                       for w in obs if t != w):
                    continue
                if (p+u).startswith(u):
                    continue
                obs[u] = source
                obs[p+u] = color
                break
            else:
                raise AssertionError("no placement in range")
    return obs, primary


def leaves(t):
    return 1 if isinstance(t, str) else leaves(t[0])+leaves(t[1])


def literal(t, path):
    for side in path:
        check(t.kind == "J")
        t = t.args[side == "R"]
    return t


def run(a, d, counts):
    obs, primary = place(a, d)
    tree = assemble(obs)
    got = visible(tree)
    check(got == obs and verify(got, primary))
    check(min(w.count("R") for w in got) == d)
    check(all(w.startswith("L"*a) for w in got))
    u = tree
    while isinstance(u, tuple):
        u, v = u
        check(isinstance(v, tuple))
    check(u == "y")
    # Negative control at a mandatory left depth.
    check(not verify(visible((square, tree[1])), primary))
    # Delete one observation other than either primary and test afresh.
    for w in sorted(obs):
        if w not in primary.values():
            reduced = dict(obs)
            reduced.pop(w)
            if not verify(visible(assemble(reduced)), primary):
                counts["deletion_failure"] += 1
                break
    z = node("z")
    raw = node("R", n(1))
    xs = [n(0), n(2), pref(z, 3), b(z, n(1)), raw, node("h", 1)]
    for mode in "GU":
        phi = specialize(mode, 16, j(z, n(2)))
        for x, y in pairs(xs, repeat=2):
            t = evaluate(tree, x, y, lambda l, r: product(l, r, mode))
            ordinary = evaluate(tree, phi(x), phi(y), product)
            check(ordinary == phi(t))
            for path, arg in got.items():
                value = x if arg == "x" else y
                check(literal(t, path) == value)
                check(literal(ordinary, path) == phi(value))
                counts["observations"] += 1
            counts["openings_"+mode] += 1
        phi.cache_clear()
    node.cache_clear()
    result = dict(tail=a, rights=d, visible=len(obs), leaves=leaves(tree),
                  height=height(tree), slots=depth(tree))
    if (a, d) == (0, 2):
        result["paths"] = obs
    return result


def main():
    counts = Counter()
    examples = [run(a, d, counts) for a, d in [(0, 2), (1, 2), (0, 3), (2, 4)]]
    digests = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
               for p in ("branches.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "counts": counts,
                      "examples": examples, "sha256": digests},
                     sort_keys=True, indent=2))


if __name__ == "__main__":
    main()
