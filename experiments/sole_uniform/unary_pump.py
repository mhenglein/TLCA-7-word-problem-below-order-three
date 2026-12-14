"""Separate ceiling controls. Compare direct high products to the two cuts."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both
from check import require
from lift import letters
from unary_lift import Unary, substitute


def ordinary(g, root, ceiling):
    tag, m, *_ = g.nodes[root]
    if tag in ("Z", "U") and m + int(tag == "Z") > ceiling:
        return None
    return g.open(root)


def label_max(e, x):
    # Skip high indices while keeping all nested ordinary arguments.
    todo, seen = [x], set()
    out = 0
    while todo:
        t = todo.pop()
        if t in seen:
            continue
        seen.add(t)
        tag, a, *v = e.nodes[t]
        if tag in ("T", "W", "h", "K", "n"):
            continue
        if tag == "J":
            todo.extend((a, v[0]))
        elif tag == "s":
            todo.append(a)
        else:
            require(tag in ("Z", "S", "Q", "U", "R"))
            if tag in ("Z", "U"):
                out = max(out, a + int(tag == "Z"))
            todo.append(v[0])
    return out


def raw_child(e, c, v):
    # Direct I as used in the separate system. Check against
    # specialization below, without replaying single decrements.
    for k in reversed(range(c)):
        v = e.A(e.high(k), v)
    return v


def verify(tails, n, counts):
    # Two floors n and n-1, each with separate allowance 1.
    e, g = Unary(tails), Both(tails)
    r = g.node("K", 2, 1)
    phi = substitute(e, g, n, r)
    psi = substitute(e, g, n-1, r)
    hole = e.node("K", 1, 1)
    a = e.node("R", 2, e.n(0))
    b = e.node("W", 1)
    operands = [e.n(0), e.n(1), e.high(0), e.prefix(hole), a, b,
                e.node("U", n+1, a), e.node("Z", n, b),
                e.prefix_many(2, e.node("S", 1, a))]
    for c in range(3):
        w = e.node("W", c)
        for sub, ceiling in ((phi, n+1), (psi, n)):
            root = ordinary(g, sub(w), ceiling)
            if c <= 1:
                require(root == sub(e.open(w)))
                counts["active_W"] += 1
            else:
                require(root is None)
                counts["inactive_W"] += 1
            # Check even an inactive W body at its last residual.
            body = sub(e.open(w))
            final = g.walk(body, "L"*(g.d-1))
            require(final == sub(e.node("R", c, e.n(0))))
            require((ordinary(g, final, ceiling) is None) == (c > 1))
            counts["residual_Z"] += 1
        for v in operands:
            x = e.node("R", c, v)
            active = c <= 1 or v != e.n(0)
            if active:
                child = raw_child(e, c, v)
                require(label_max(e, child) <= max(label_max(e, v), n),
                        tails, n, c, e.nodes[v])
                counts["small_child_bounds"] += 1
            for sub, ceiling in ((phi, n+1), (psi, n)):
                root = ordinary(g, sub(x), ceiling)
                if not active:
                    require(root is None)
                    counts["inactive_zero"] += 1
                    continue
                actual = sub(e.node("R", 0, child))
                require(root is not None and root == ordinary(g, actual, ceiling))
                counts["matching_raw_exposures"] += 1
                if e.nodes[child][0] not in ("h", "n"):
                    _, u = e.strip(child)
                    require(g.walk(root, "R"+"L"*(g.d*(ceiling-1))) == sub(u))
                    counts["rank_paths"] += 1
    # The ordinary index does not shift. Substitution alone cannot
    # take the following two openings to active openings.
    for v in operands[6:8]:
        require(ordinary(g, phi(v), n+1) is not None)
        require(ordinary(g, psi(v), n) is None)
        counts["unchanged_ordinary_index"] += 1
    counts["largest_ground"] = max(counts["largest_ground"], len(g.nodes))
    counts["largest_symbolic"] = max(counts["largest_symbolic"], len(e.nodes))
    phi.cache_clear()
    psi.cache_clear()
    e.clear()
    g.clear()


def main():
    counts = Counter()
    for tails in letters():
        verify(tails, 3, counts)
        counts["letters"] += 1
    src = [Path(__file__).with_name(n) for n in ("unary_pump.py", "unary_lift.py",
        "lift.py", "both.py", "nested.py", "diagonal.py", "local.py", "check.py")]
    return {"python": sys.version.split()[0],
            "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
