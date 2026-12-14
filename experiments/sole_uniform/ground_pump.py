"""Small positive checks for the missing outer layer and the Q walk."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both
from check import require
from lift import letters


def read(g, v, k):
    out = []
    for _ in range(k):
        op, v, t = g.nodes[g.open(v)]
        require(op == "J")
        tag, i, *_ = g.nodes[t]
        out.append(i if tag == "n" else None)
    return tuple(out), v


def check(tails, counts):
    g = Both(tails)
    n, d = g.n, g.d
    z = g.node("K", 1, 0)
    for N in (3, 4):
        positive = tuple(a for j in range(1, N-1) for a in g.block(j))
        require(0 not in positive)
        inputs = [n(0), n(1), n(N), z, g.prefix(z), g.prefix_many(2, z)]
        for b in inputs:
            p, raw = g.strip(g.product(n(N), b))
            require(p == 1)
            # Direct delay with no U at the outer step.
            terminal = b
            for k in reversed(range(1, N)):
                terminal = g.A(n(k), terminal)
            require(g.nodes[terminal][0] == "J")
            require(g.walk(raw, "L"*d) == terminal)
            require(g.open(raw) == g.A(n(0), terminal))
            actual, _ = read(g, terminal, d*(N-2))
            require(actual == positive, tails, b, actual, positive)
            counts["terminals"] += 1
            counts["zero_free_observations"] += len(actual)
            if g.nodes[raw][0] == "U":
                require(g.nodes[raw] == ("U", 0, terminal))
                counts["surviving_U"] += 1
            # Each proper residual on this first block can be
            # reached without looking inside the missing-layer term.
            for s in range(1, d):
                at = g.walk(raw, "L"*s)
                require(g.walk(at, "L"*(d-s)) == terminal)
                counts["residuals"] += 1
        for t in range(1, N+1):
            for v in (z, g.node("U", 1, z)):
                q = g.node("Q", t, v)
                h = g.walk(q, "R"+"L"*(d-1))
                require(g.strip(g.product(n(t), v)) == (1, h))
                observations, end = read(g, h, d*t)
                require(observations == tuple(a for j in range(t) for a in g.block(j)))
                require(end == v)
                counts["Q_walks"] += 1
                counts["Q_observations"] += len(observations)
                if t <= N-2:
                    _, raw = g.strip(g.product(n(N), v))
                    extra = g.walk(raw, "L"*(d*t+d-1)+"R")
                    require(extra == n(t))
                    counts["following_block"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(g.nodes))
    g.clear()


def main():
    counts = Counter()
    for tails in letters():
        check(tails, counts)
        counts["letters"] += 1
    src = [Path(__file__).with_name(n) for n in ("ground_pump.py", "lift.py", "both.py",
                                                  "nested.py", "diagonal.py", "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
