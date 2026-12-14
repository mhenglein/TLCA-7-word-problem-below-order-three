"""Common beginnings at a fixed vector of four offsets."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import sys

from both import jumps, offsets
from check import power, require
from slices import test
from slot import belongs, run, selected, trace
from spacing import Lazy
from window import Symbolic, replay


def tower(n):
    x,y = "xy"
    E, _, D, B = jumps(0, 1, 1, 2)
    def theta(t):
        if t == x:
            return y
        if t == y:
            return power(y, 2, x)
        return theta(t[0]), theta(t[1])

    W = x
    for _ in range(n):
        W = ((B, D), theta(W))
    return E, W


def check(n, i, counts):
    args = tower(n)
    e = Lazy(args)
    s = Symbolic(e, 1)
    z = e.node("K", 53, 59)
    require(offsets(e) == (True, 0, 1, 1, 2))
    require(list(test(args))[1] == (set(), False))
    require(run(e, i, Counter(), False)[1] == ["F_slot"])
    j = i+1
    o = belongs(e, False, 0, j, j, j+1)
    (choice,) = selected(e, True, 0, i, j, j, j+1)
    for unary in (False, True):
        (position,) = s.positions(*choice, True, unary, i, j, o)
        a, b, at, moves = position
        require(moves == 0 and not s.distinguish(a, b, unary, n-1))
        counts["common_beginnings"] += 1
        visited, _, other, _ = trace(e, *choice, True, unary, z, i, j, j, j+1)
        k, q = n-1, 2 if unary else 3
        path = "R"*n+"L"*(k-1-q)+"RR"
        replay(e, visited[at][0], other, ("obs", path), i, j, unary, z)
        for ch in path:
            require(s.strip(a)[0] == s.strip(b)[0] == (0, 0))
            a, b = (s.open(w)[int(ch == "R")] for w in (a, b))
        require(s.strip(a)[0] == ((1, 1) if unary else (0, 1)))
        require(s.strip(b)[0] == (0, 0))
        counts["positive_counts"] += 1
        counts["longest_path"] = max(counts["longest_path"], len(path))
    require(i > 2*s.bound)
    counts["max_affine_threshold"] = max(counts["max_affine_threshold"], 2*s.bound+1)
    counts["max_symbolic_DAG"] = max(counts["max_symbolic_DAG"], len(s.terms))
    counts["max_concrete_DAG"] = max(counts["max_concrete_DAG"], len(e.nodes))
    e.clear()
    s.clear()


def main():
    counts = Counter()
    for n in range(5, 10):
        check(n, 100, counts)
    src = (Path(__file__).with_name(n) for n in ("depth.py", "window.py", "slot.py", "slices.py",
                                                "cancel.py", "turns.py", "spacing.py", "both.py",
                                                "nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
