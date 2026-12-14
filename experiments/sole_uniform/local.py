"""V2 extension. Test mixed products and the local trace factorization."""
from collections import Counter
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
from check import Values, h, power, records, require, rises, subtrees, trees


class Local(Values):
    def __init__(self, tails):
        super().__init__(None, tails)
        self.d = 1 + len(tails)
        self.block = cache(self.block)
        self.trace = cache(self.trace)

    def A(self, x, y):
        w = self.product(y, x)
        for t in self.tails:
            w = self.product(w, self.eval(t, x, y))
        return w

    def block(self, j):
        return tuple(j if v == "x" else None for v in reversed(self.tails)) + (j,)

    def trace(self, t):
        """Pre-literal observations, with prefix removal on entry."""
        row = self.nodes[t]
        if row[0] == "K":
            return ()
        if row[0] == "s":
            return self.trace(row[1])
        if row[0] == "J":
            _, r, v = row
            w = self.nodes[v]
            return (w[1] if w[0] == "n" else None,) + self.trace(r)
        require(row[0] in ("Q", "Z"), row)
        return (None,) + self.trace(row[2])

    def parses(self, m, word):
        """Recognize B_m by all possible factorizations."""
        ok = {0}
        for i, token in enumerate(word):
            if i not in ok:
                continue
            if token is None or token >= m:
                ok.add(i+1)
            for t in range(max(m, 1), 1+(len(word)-i)//self.d):
                candidate = tuple(x for j in range(t) for x in self.block(j))
                end = i+len(candidate)
                if word[i:end-1] == candidate[:-1] and word[end-1] in (candidate[-1], None):
                    ok.add(end)
        return len(word) in ok

    def safety(self, v, counts, visited):
        if v in visited:
            return
        visited.add(v)
        sym, *args = self.nodes[v]
        if sym in ("K", "n"):
            return
        children = args if sym == "J" else args[-1:]
        for child in children:
            self.safety(child, counts, visited)
        if sym == "Q":
            m, r = args
        elif sym == "J" and self.nodes[args[1]][0] == "n":
            m, r = self.nodes[args[1]][1], args[0]
        else:
            return
        require(self.parses(m, self.trace(r)), self.tails, m, self.trace(r))
        counts["local_safety_predicates"] += 1

    def walk(self, v, directions):
        for ch in directions:
            row = self.nodes[self.open(v)]
            require(row[0] == "J" and ch in "LR", row, ch)
            v = row[1 if ch == "L" else 2]
        return v


def check_one(tails, counts):
    e = Local(tails)
    height = max(map(h, tails))
    R = rises(tails)[-1]
    counts["lists"] += 1
    counts["positive_R" if R else "zero_R"] += 1
    z = e.node("K", 17, 21)
    visited = set()
    for m in range(3):
        v = z
        for _ in range(3):
            for a, b in ((e.n(m), v), (v, e.n(m))):
                w = e.product(a, b)
                require(e.info(w)[0] == {(17, 21)}, tails, a, b)
                require(e.parses(m, e.trace(w)), tails, m, e.trace(w))
                e.safety(w, counts, visited)
                counts["mixed_contexts"] += 1
            v = e.prefix(v)

    for sym, j in [("Q", i) for i in range(3)] + [("Z", 1), ("Z", 2)]:
        t = e.node(sym, j, z)
        v = e.open(t)
        support, _, zmax = e.info(v)
        require(support == {(17, 21)}, tails, sym, j)
        require(zmax <= max(height, j+R if sym == "Z" else 0), tails, sym, j)
        require(e.nodes[v][:2] == ("J", z), tails)
        e.safety(v, counts, visited)
        counts["unary_rules"] += 1
        if (sym == "Z" and R and
                (power("y", R+1, "x"), "y") in set(subtrees(tails[0]))):
            path = "R" + "L"*(e.d*j+e.d-2) + "R" + "L"*(e.d*(j+1))
            actual = e.walk(t, path)
            arg = z
            for _ in range(j):
                arg = e.prefix(arg)
            expected = e.eval(tails[0], arg, e.n(0))
            while e.nodes[expected][0] == "s":
                expected = e.nodes[expected][1]
            require(actual == expected and e.info(actual)[2] >= j+R, path, tails)
            counts["selected_second_argument_paths"] += 1

    for i in range(1, 4):
        for j in range(3):
            k = e.node("K", i, j)
            solution = e.open(k)
            support, b, _ = e.info(solution)
            B = max(i-1, j)
            predicted, num = records(tails, i-1, j)
            if j:
                predicted.add((j, i-1))
            elif num[0] is not None:
                predicted.add((i, num[0]))
            require(predicted == support, tails, i, j)
            require(b <= B+height+1 and all(max(k0) >= B for k0 in support), tails, i, j)
            initial = [v for t in range(i-1) for v in e.block(t)]
            actual, next_k = e.left_group(k)
            if j:
                prefix = list(reversed(num[1:])) + [None]
                require(actual == initial+prefix and next_k == (j, i-1), tails, i, j)
            else:
                if R:
                    require((i+R, 0) in predicted, i, R, tails)
                offset = e.d*i-2
                target = e.walk(k, "L"*offset)
                run = []
                for _ in range(len(initial)):
                    _, target, arg = e.nodes[e.open(target)]
                    argrow = e.nodes[arg]
                    run.append(argrow[1] if argrow[0] == "n" else None)
                require(actual[:len(initial)] == initial == run, i, tails, run)
                counts["second_F_runs"] += 1
            counts["K_openings"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    for op in (e.block, e.trace, e.open, e.A, e.product, e.info):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def main():
    counts = Counter()
    for size in range(2, 5):
        for second in trees(size):
            for third in ("x", "y", ("x", "y"), ("y", "x")):
                check_one((second, third), counts)
    for r in (1, 2):
        growth = (power("y", r+1, "x"), "y")
        for second in (growth, (("x", "y"), growth), ("y", growth)):
            check_one((second, "x"), counts)
            check_one((second, "y", ("x", "y")), counts)
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (Path(__file__), Path(__file__).with_name("check.py"))},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
