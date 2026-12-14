"""Boundary controls for small raw offsets and the final mixed delay."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both
from check import require, h as height
from lift import Symbolic, ground, letters


def low(g, t, h, i):
    # No symbolic names. Inspect the entire literal ground support.
    todo = [t]
    seen = set()
    while todo:
        x = todo.pop()
        if x in seen:
            continue
        seen.add(x)
        tag, a, *args = g.nodes[x]
        if tag == "K":
            b, = args
            if not b and a > i:
                return False
            if b and min(a, b) <= h and max(a-1, b) > i:
                return False
        elif tag == "J":
            todo.extend((a, args[0]))
        elif tag == "s":
            todo.append(a)
        elif tag != "n":
            require(tag in ("U", "Z", "S", "Q"))
            todo.append(args[0])
    return True


def support(tails, N, counts):
    e, g = Symbolic(tails), Both(tails)
    h = max(1, e.height)
    require(N > h)
    phi = ground(e, g, N)
    # Test both edges of an offset allowance 1. Put a forbidden F in
    # one aligned nonstack parameter and a permitted high diagonal in another.
    forbidden = e.node("R", 2, e.n(0))
    diag = e.node("R", 3, e.high(3))
    for c in range(4):
        candidates = [(e.node("R", c, e.n(0)), c <= 1),
                      (e.node("R", c, e.high(0)), True)]
        for j in range(1, h+1):
            candidates.extend(((e.node("R", c, e.n(j)), c <= 2),
                               (e.node("K", j, ("h", c)), c <= 1)))
        if N+c <= 5:
            for r, ok in ((forbidden, False), (diag, True)):
                candidates.append((e.node("R", c, e.prefix(r)), ok))
        for x, ok in candidates:
            require(low(g, phi(x), h, N+1) == ok, tails, N, e.nodes[x], ok)
            counts["accepted" if ok else "rejected"] += 1
            if c and N+c <= 5:
                require(g.open(phi(x)) == g.open(phi(e.open(x))))
                counts["opened_pairs"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(g.nodes))
    phi.cache_clear()
    g.clear()
    e.clear()


def delays(tails, N, counts):
    g = Both(tails)
    d = g.d
    t = g.node("K", 1, 0)
    for p in (0, 1, 2, 3):
        b = g.prefix_many(p, t)
        prefix, u = g.strip(g.product(g.n(N), b))
        require(prefix == 1)
        last = g.walk(u, "L"*(d*N-1))
        require((g.nodes[last][0] == "Q") == (p == 1))
        require(g.walk(last, "L") == t)
        r = g.walk(last, "R")
        counts["last_steps"] += 1
        if p == 0:
            require(r == g.n(N-1))
            continue
        x = r
        for _ in range(d*(p-1)):
            require(g.nodes[g.walk(x, "R")][0] != "n")
            counts["initial_nonstacks"] += 1
            x = g.walk(x, "L")
        z = g.walk(x, "L"*(d-1))
        expected = g.product(g.n(N-1), g.prefix_many(p-1, t))
        require(g.strip(expected) == (1, z))
        require(g.walk(z, "L"*(d-1)+"R") == g.n(0))
        edge = g.walk(z, "L"*(d*(N-1)-1))
        child = g.walk(edge, "R")
        if p == 1:
            require(child == g.n(N-2))
            counts["p_one"] += 1
        else:
            require(g.nodes[child][0] != "n")
            counts["p_larger"] += 1
        require(g.walk(edge, "L") == t)
    counts["largest_DAG"] = max(counts["largest_DAG"], len(g.nodes))
    g.clear()


def main():
    counts = Counter()
    for tails in letters():
        counts["letters"] += 1
        for N in (3, 4):
            delays(tails, N, counts)
        support(tails, max(3, max(map(height, tails))+1), counts)
    src = [Path(__file__).with_name(n) for n in ("advice.py", "lift.py", "both.py",
                                                  "nested.py", "diagonal.py", "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
