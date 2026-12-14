"""Literal pairs and finite observation certificates for a fixed tied letter."""
from collections import Counter, deque
from itertools import combinations, product
from pathlib import Path
import hashlib
import json
import sys
from both import Both, offsets
from check import power, require


def example():
    x, y = "xy"
    return (((power(y, 2, x), y), ((y, y), power(y, 3, x))),
            (x, (y, y)), (x, ((y, y), y)), ((x, x), (x, y)))


def scan(e, root):
    # Traverse the DAG itself without exposing any names.
    todo, seen = [root], set()
    while todo:
        v = todo.pop()
        if v in seen:
            continue
        seen.add(v)
        tag, *args = e.nodes[v]
        if tag not in ("K", "n"):
            todo.extend(args if tag == "J" else args[-1:])
    return seen


def bit_term(e, bits):
    r = e.node("S", 1, e.node("K", 1, 0))
    for b in reversed(bits):
        pair = e.node("J", r, r)
        r = e.node("J", pair, r) if b else pair
    return r


def witness(e, a, b, cap):
    # Search independently for a prefix mismatch on actual projections.
    todo = deque([(a, b, "")])
    while todo:
        a, b, path = todo.popleft()
        p, a = e.strip(a)
        q, b = e.strip(b)
        if p != q:
            return path
        if a == b or len(path) >= cap or "n" in (e.nodes[a][0], e.nodes[b][0]):
            continue
        x, u = e.nodes[e.open(a)][1:]
        y, v = e.nodes[e.open(b)][1:]
        todo.extend(((x, y, path+"L"), (u, v, path+"R")))
    raise ValueError("UNKNOWN within the search cap")


def check(e, p, counts):
    # A fresh marker is used only in products and syntax membership.
    z = e.node("K", 403, 409)
    terms = scan(e, e.open(e.node("Z", p, z)))
    for k in range(p-1):
        v = e.prefix_many(k, z)
        require(e.node("J", z, v) in terms)
        gs = [bit_term(e, s) for length in range(p-k-1)
              for s in product((0, 1), repeat=length)]
        require(len(set(gs)) == len(gs) == 2**(p-1-k)-1)
        for g in gs:
            require(e.node("J", g, v) in terms)
            counts["literal_pairs"] += 1
        for a, b in combinations(gs, 2):
            path = witness(e, a, b, 10)
            counts["distinguished"] += 1
            counts["longest_path"] = max(counts["longest_path"], len(path))
        counts["groups"] += 1
    return len(terms)


def main():
    e = Both(example())
    require(offsets(e) == (True, 0, 1, 1, 2))
    counts = Counter()
    counts["offset_checks"] += 1
    sizes = {str(p): check(e, p, counts) for p in range(2, 6)}
    counts["peak_DAG"] = len(e.nodes)
    e.clear()
    src = (Path(__file__).with_name(n) for n in ("cancel.py", "both.py", "nested.py",
                                                "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts, "nodes_per_opening": sizes}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
