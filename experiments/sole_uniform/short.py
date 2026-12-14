"""Direct controls for P x y = x (y x V), V mixed nonleaf."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from check import h, records, require, rises, trees
from local import Local


class Short(Local):
    def product(self, x, y):
        if self.nodes[x] == ("n", 1) and self.nodes[y] == ("n", 0):
            return self.prefix(self.prefix(self.node("K", 1, 0)))
        return super().product(x, y)

    def open(self, t):
        if self.nodes[t] == ("K", 1, 0):
            p = self.n(0)
            return self.open(self.A(p, self.eval(self.tails[0], p, p)))
        return super().open(t)


def run_case(v, counts):
    e = Short((v,))
    p = e.n(0)
    d0 = e.node("K", 1, 0)
    t = e.product(e.n(1), p)
    require(t == e.prefix(e.prefix(d0)), v)
    body = ("x", (("y", "x"), v))
    counts["letters"] += 1
    height, rise = h(v), rises((v,))[-1]
    counts["positive_R" if rise else "zero_R"] += 1
    for x in (p, e.n(1), t):
        for y in (p, e.n(1), t):
            e.check_equal(e.product(e.product(p, x), y), e.eval(body, x, y), 24)
            counts["root_contractions"] += 1

    visited = set()
    for sym, j in [("Q", i) for i in range(3)] + [("Z", 1), ("Z", 2)]:
        u = e.node(sym, j, d0)
        w = e.open(u)
        kinds, b, z = e.info(w)
        require(kinds == {(1, 0)} and e.nodes[w][:2] == ("J", d0), v, sym, j)
        require(b <= (max(1, j) if sym == "Q" else 1), v, sym, j)
        require(z <= max(height, j+rise if sym == "Z" else 0), v, sym, j)
        e.safety(w, counts, visited)
        counts["unary_rules"] += 1
        if sym == "Z" and rise:
            arg = d0
            for _ in range(j):
                arg = e.prefix(arg)
            expected = e.eval(v, arg, p)
            while e.nodes[expected][0] == "s":
                expected = e.nodes[expected][1]
            reached = e.walk(u, "R" + "L"*(2*j) + "R" + "L"*(2*(j+1)))
            require(reached == expected and e.info(reached)[2] >= j+rise, v, j)
            counts["selected_paths"] += 1

    for i in range(1, 5):
        for j in range(3):
            k = e.node("K", i, j)
            w = e.open(k)
            require(e.nodes[w][0] == "J", v, i, j)
            support, b, _ = e.info(w)
            predicted, (number,) = records((v,), i-1, j)
            initial = [x for m in range(i-1) for x in (None, m)]
            if j:
                predicted.add((j, i-1))
                require(e.left_group(k) == (initial+[None], (j, i-1)), v, i, j)
                counts["positive_groups"] += 1
            elif i > 1:
                if number is not None:
                    require(number > 0, v, i)
                    predicted.add((i, number))
                require(e.trace(w)[:len(initial)] == tuple(initial[:-1]+[None]), v, i)
                start = e.walk(k, "L"*(2*i-2))
                require(e.trace(e.open(start))[:len(initial)] == tuple(initial), v, i)
                counts["paired_F_runs"] += 1
            else:
                if number is not None:
                    extra, _ = records((v,), 0, number)
                    predicted |= extra | {(number, 0)}
                    counts["D_stack"] += 1
                else:
                    counts["D_nonstack"] += 1
            require(predicted == support, v, i, j, predicted, support)
            if k == d0:
                require(b <= 2*height+2, v)
            else:
                size = max(i-1, j)
                require(b <= size+height+1 and all(max(p) >= size for p in support), v, i, j)
            if not j and rise:
                require((i+rise, 0) in support, v, i, rise)
                counts["direct_F_jumps"] += 1
            counts["K_openings"] += 1
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    for op in (e.block, e.trace, e.open, e.A, e.product, e.info):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def main():
    counts = Counter()
    for size in range(2, 5):
        for v in trees(size):
            run_case(v, counts)
    jump = (("y", ("y", "x")), "y")
    for v in ((jump, "y"), ("y", jump), (("y", jump[0]), "y")):
        run_case(v, counts)
    sources = (Path(__file__).with_name(n) for n in ("short.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
