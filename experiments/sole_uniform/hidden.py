"""Check hidden-index contacts and the left groups at a nonleaf first argument."""
from collections import Counter, deque
from functools import cache
import hashlib
import json
from pathlib import Path
import sys
from check import h, records, require, rises, subtrees, trees
from mixed import Mixed


class Probes(Mixed):
    def __init__(self, args):
        super().__init__(args)
        self.mu = cache(self.mu)
        self.z = self.node("K", 17, 31)  # an opaque stop in every distance search

    def mu(self, value):
        sym, *args = self.nodes[value]
        if sym == "K":
            require(value == self.z)
            return 0
        if sym == "n":
            return args[0]
        if sym == "J":
            return max(map(self.mu, args))
        return max(self.mu(args[-1]), args[0] if sym == "Q" else 0)

    def distance(self, v, t, limit, counts):
        # Explore both branches. In particular do not prune by the proposed
        # numerical bound, the assignment, the presence of a name, or mu.
        todo = deque([(0, v)])
        seen = set()
        while todo:
            cost, u = todo.popleft()
            while self.nodes[u][0] == "s":
                u = self.nodes[u][1]
            if u in seen:
                continue
            seen.add(u)
            require(len(seen) <= 50_000, "state cap reached", t, self.tails)
            if self.nodes[u] == ("n", t):
                return cost
            if self.nodes[u][0] == "n" or u == self.z or cost == limit:
                continue
            require(self.nodes[u][0] != "K")
            tag, l, r = self.nodes[self.open(u)]
            require(tag == "J")
            todo.extend(((cost+1, l), (cost+1, r)))
            counts["distance_expansions"] += 1
        return None


def template(v, d):
    labels = ["x", "y"]
    gaps = [d-1, 0]
    while True:
        l, r = v
        if isinstance(l, str) and isinstance(r, str):
            return labels, gaps, l == "y"
        if isinstance(l, str):
            labels.append(l)
            gaps.append(0)
            v = r
        else:
            gaps[-1] += 1
            v = l


def is_tie(body):
    a, _ = records((body,), 0, 1)
    b, _ = records((body,), 1, 0)
    c = max([0]+[p-1 for p, q in a if not q])
    x = max([0]+[max(p-2, q-1) for p, q in a if q])
    g = max([-1000]+[max(p-3, q-2) for p, q in b if q])
    r = rises((body,))[-1]
    return r and x == c+g-r > 0


def cases():
    xy, yx = ("x", "y"), ("y", "x")
    g = (("y", yx), "y")
    for size in range(2, 5):
        for v in trees(size):
            for w in (xy, yx, g):
                if {xy, yx} <= set(subtrees(v)) | set(subtrees(w)):
                    yield v, w
    # Distinct first-argument walks, with and without a visible x.
    for v in (xy, yx, ("x", xy), ("y", yx), (xy, yx),
              ("x", ("y", xy)), ("y", ("x", yx))):
        controls = (g, (xy, "x"), ("y", xy), ("x", ("y", yx)))
        yield (v,) + controls
        yield (v,) + controls + ("x",)


def test(e, counts):
    labels, gaps, swap = template(e.tails[0], e.d)
    counts["lists"] += 1
    counts["swapping" if swap else "fixed"] += 1
    if is_tie(e.body):
        counts["ties"] += 1
        if "x" not in e.tails:
            counts["ties_without_visible_x"] += 1
    for a, b in ((1, 1), (1, 2), (2, 1), (2, 2)):
        x, y = e.left_group(e.node("K", a+1, b))
        predicted = sum(gaps) + e.d*sum(a if tag == "x" else b for tag in labels)
        require(len(x) == predicted and y == ((b, a) if swap else (a, b)), e.tails, a, b)
        counts["positive_groups"] += 1
    for t in range(1, 3):
        w = e.A(e.n(t), e.z)
        cost = e.distance(w, t, h(e.body)*(e.d*(t+1)+1), counts)
        require(cost is not None, "no path within bound", t, e.tails)
        counts["short_contacts"] += 1
        counts["highest_contact_cost"] = max(counts["highest_contact_cost"], cost)
        b = e.z
        for p in range(3):
            wp = e.A(e.n(t), b)
            require(e.distance(wp, t, cost-1, counts) is None, "earlier", e.tails, t, p)
            require(e.mu(wp) == t, e.tails, t, p)
            counts["modified_block_bounds"] += 1
            for i in range(e.d):
                require(e.mu(e.walk(wp, "L"*i)) >= t-1, e.tails, t, i, p)
                counts["residuals"] += 1
            j = t+1
            for x, y in ((e.n(j), b), (b, e.n(j))):
                v = e.product(x, y)
                require(e.distance(v, t, cost, counts) is None, "delay", e.tails, t, p, j)
                counts["delays"] += 1
            b = e.prefix(b)
    counts["largest_DAG"] = max(counts["largest_DAG"], len(e.nodes))
    for op in (e.mu, e.block, e.trace, e.open, e.A, e.product, e.info):
        op.cache_clear()
    e.by_node.clear()
    e.nodes.clear()


def main():
    counts = Counter()
    for args in cases():
        test(Probes(args), counts)
    sources = (Path(__file__).with_name(n) for n in ("hidden.py", "mixed.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in sources},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
