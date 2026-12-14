"""One-prefix shift in the finite-count argument. All equalities require finite proofs."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from both import Both
from check import require
from lift import letters


class Free(Both):
    def __init__(self, tails):
        super().__init__(tails)
        self.proved = {}
        self.z = self.node("K", 101, 103)
        self.shift = cache(self.shift)
        self.level = cache(self.level)

    def open(self, t):
        # In fact no K equation is allowed in any of these equality checks.
        require(self.nodes[t][0] != "K", "unexpected K opening", self.nodes[t])
        return super().open(t)

    def level(self, t):
        tag, i, *args = self.nodes[t]
        if tag in ("K", "n"):
            return 0
        if tag == "s":
            return self.level(i)
        v = args[0]
        if tag == "J":
            return max(self.level(i), self.level(v))
        return max(self.level(v), i + int(tag == "Z") if tag in ("U", "Z") else 0)

    def shift(self, t):
        if t == self.z:
            return self.prefix(t)
        tag, i, *args = self.nodes[t]
        if tag in ("K", "n"):
            return t
        if tag == "s":
            return self.prefix(self.shift(i))
        v = args[0]
        if tag == "J":
            return self.product(self.shift(i), self.shift(v))
        if v != self.z:
            return self.node(tag, i, self.shift(v))
        if tag == "Q":
            return self.product(self.prefix_many(2, v), self.n(i))
        require(tag in ("U", "Z", "S"))
        return self.node(tag, i+1, v)

    def prove(self, left, right):
        # Acyclic derivations by congruence or common exposure.
        active = set()
        todo = [((left, right), None)]
        while todo:
            pair, needs = todo.pop()
            if pair in self.proved:
                continue
            if needs is not None:
                self.proved[pair] = 1 + max(self.proved[k] for k in needs)
                active.remove(pair)
                continue
            require(pair not in active, "UNKNOWN cyclic proof search", pair)
            require(len(active)+len(self.proved) < 200_000, "UNKNOWN pair cap")
            a, b = pair
            if a == b:
                self.proved[pair] = 0
                continue
            v, w = self.nodes[a], self.nodes[b]
            if v[0] == w[0] == "s":
                deps = [(v[1], w[1])]
            elif v[0] in ("Q", "Z", "U", "S") and v[:2] == w[:2]:
                deps = [(v[2], w[2])]
            else:
                require(v[0] not in ("n", "s") and w[0] not in ("n", "s"), pair)
                x, l, r = self.nodes[self.open(a)]
                y, ll, rr = self.nodes[self.open(b)]
                require(x == y == "J")
                deps = [(l, ll), (r, rr)]
            active.add(pair)
            todo.append((pair, deps))
            todo.extend((d, None) for d in deps)

    def clear(self):
        self.shift.cache_clear()
        self.level.cache_clear()
        super().clear()


def test(tails, counts):
    e = Free(tails)
    z = e.z
    vals = [e.n(t) for t in range(3)]
    vals += [e.prefix_many(p, z) for p in range(3)]
    vals += [e.node("J", z, b) for b in vals]
    vals += [e.node(tag, 1, z) for tag in ("Q", "U", "Z", "S")]
    for a in vals:
        for b in vals:
            for op in (e.product, e.A):
                before = op(a, b)
                shifted = e.shift(before)
                after = op(e.shift(a), e.shift(b))
                e.prove(shifted, after)
                require(e.level(shifted) <= max(2, e.level(before)+1))
                counts["products_and_layers"] += 1
                if shifted != after:
                    counts["nonliteral_products_or_layers"] += 1

    for t in (z, e.node("J", z, e.n(0)), e.node("K", 1, 0)):
        for tag in ("U", "S", "Q", "Z"):
            for j in ((0, 1, 2) if tag in ("Q", "U") else (1, 2)):
                root = e.node(tag, j, t)
                a = e.open(root)
                b = e.shift(a)
                shifted = e.shift(root)
                e.prove(shifted, b)
                counts["equations"] += 1
                if tag in ("U", "Z") and t == z:
                    require(e.nodes[shifted] == (tag, j+1, z))
                    require(e.nodes[b][0] == "J")
                    require(e.level(b) <= max(2, 1+e.level(a)))
                    counts["label_presentations"] += 1
    for j in (2, 3):
        for tag, m in (("U", j), ("Z", j-1)):
            a = e.node(tag, m, z)
            b = e.node(tag, m+1, z)
            chain = e.d if tag == "U" else 1
            # Read corresponding paths in the same-index presentation
            # before and after replacing the parameter by a rigid tree.
            p = e.node("J", z, e.prefix(z))
            for u in (z, p):
                for label in (a, b):
                    name, index, _ = e.nodes[label]
                    v = e.node(name, index, u)
                    for _ in range(chain):
                        v = e.walk(v, "L")
                        counts["left_steps"] += 1
                    require(v == u)
                    counts["parameter_paths"] += 1
    counts["max_dag"] = max(counts["max_dag"], len(e.nodes))
    counts["max_derived_height"] = max(counts["max_derived_height"], max(e.proved.values()))
    counts["max_pairs"] = max(counts["max_pairs"], len(e.proved))
    e.clear()


if __name__ == "__main__":
    checks = Counter()
    for slots in letters():
        test(slots, checks)
    src = [Path(__file__).with_name(n) for n in
           ("per_letter.py", "lift.py", "both.py", "nested.py",
            "diagonal.py", "local.py", "check.py")]
    print(json.dumps({"python": sys.version.split()[0],
                      "sources": {p.name: sha256(p.read_bytes()).hexdigest() for p in src},
                      "checks": checks}, indent=2, sort_keys=True))
