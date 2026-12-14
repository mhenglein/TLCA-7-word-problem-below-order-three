"""Two independent checks of a fixed tie at growing indices. Standard library."""
from collections import Counter
from heapq import heappop, heappush
import hashlib
import json
from pathlib import Path
import sys

from both import jumps, offsets
from check import require
from slot import belongs, selected
from spacing import Lazy
from turns import children
from window import Symbolic


def mirror():
    x, y = "xy"
    EY, EX, FY, FX = jumps(2, 1, 1, 0)
    return (EX, EY), (((x, y), (FX, FY)), ((x, y), (x, y)))


def sources(e, i, unary, z):
    if unary:
        return e.node("U", i-1, z), e.node("Z", i-1, z)
    return e.node("K", 1, i-1), e.node("K", i, 0)


def stop(e, i, unary, z, t):
    if t == z or e.nodes[t][0] == "n":
        return "dead"
    tag, p, q = e.nodes[t]
    if unary:
        if tag == "Z" and p >= i:
            return "X" if p == i else "dead"
        if tag == "U" and p >= i:
            return "Y" if p == i else "dead"
    elif tag == "K":
        if q == 0 and p > i:
            return "X" if p == i+1 else "dead"
        if p == 1 and q >= i:
            return "Y" if q == i else "dead"


def shortest(e, i, unary, z, source, tau):
    # Uniform-cost search uses no rank, shortest-route or shape prediction.
    todo = [(0, source)]
    settled, found = set(), {}
    while todo:
        cost, t = heappop(todo)
        if t in settled:
            continue
        settled.add(t)
        name = stop(e, i, unary, z, t)
        if name:
            if name != "dead":
                found.setdefault(name, cost)
                if len(found) == 2:
                    return (found["X"], found["Y"]), len(settled)
            continue
        for child in children(e, t):
            p, r = e.strip(child)
            heappush(todo, (cost+1+p*tau, r))
    raise RuntimeError("UNKNOWN without both targets")


def metric(i, unary, tau, F):
    if unary:
        x = 3*i+2 if F else 3
        return x, x+tau
    x = 3*i+7 if F else 6
    return x, x+3


def search(i, unary, tau, counts):
    e = Lazy(mirror())
    z = e.node("K", 293, 291)
    distances = []
    for F, source in enumerate(sources(e, i, unary, z)):
        pair, n = shortest(e, i, unary, z, source, tau)
        require(pair == metric(i, unary, tau, F), i, unary, tau, F, pair)
        distances.append(pair)
        counts["targets_found"] += 2
        counts["vertices_settled"] += n
    counts["search_DAG_max"] = max(counts["search_DAG_max"], len(e.nodes))
    e.clear()
    return distances


def long_paths(i, unary, counts):
    e = Lazy(mirror())
    z = e.node("K", 293, 291)
    E, F = sources(e, i, unary, z)
    enter = "R"*unary + "L"*(3*(i-1)) + "R" + "LLL"*(not unary)
    V = e.walk(F, enter)
    # Literal shared child. On the other side compare opposite ends of the run.
    require(children(e, E)[0] == children(e, V)[0])
    if unary:
        path = "RLR"+"L"*(3*(i-1)-1)
        require(e.walk(V, path) == z)
        t = e.walk(E, path)
        require(t != z and children(e, t)[1] == e.prefix_many(i-2, z))
        counts["unary_returns"] += 1
    else:
        path = "RL"+"L"*(3*i-3)+"R"
        require(e.walk(V, path) == e.n(0) and e.walk(E, path) != e.n(0))
        counts["ground_zeros"] += 1
    counts["longest_observation"] = max(counts["longest_observation"], len(path))
    for f, start in enumerate((E, F)):
        for k, target in enumerate("XY"):
            path = enter*f + "LR" + "LLL"*(not unary) + ("L" if not k else "R"+"LLL"*(not unary))
            v, prefixes = start, 0
            for bit in path:
                require(not stop(e, i, unary, z, v))
                p, v = e.strip(children(e, v)[int(bit == "R")])
                prefixes += p
            require(stop(e, i, unary, z, v) == target)
            for tau in (0, 1):
                require(len(path)+tau*prefixes == metric(i, unary, tau, f)[k])
            counts["witness_paths"] += 1
    counts["long_path_DAG_max"] = max(counts["long_path_DAG_max"], len(e.nodes))
    e.clear()


def inspect(i, depth, counts):
    e = Lazy(mirror())
    require(offsets(e) == (True, 2, 1, 1, 0))
    g = Symbolic(e, -1)
    j = i-1
    opp = belongs(e, False, 0, j, i+1, i)
    for unary in (False, True):
        same = {}
        for c, f, path in selected(e, True, 2, i, j, i+1, i):
            (pair,) = g.positions(c, f, path, True, unary, i, j, opp)
            require(c not in same)
            same[c] = pair
        require(same["X"] == same["Y"])
        a, b, at, skip = same["X"]
        require(at == 3*(i-1)+1+unary+3*(not unary) and skip == 0)
        require(g.distinguish(a, b, unary, depth) is None)
        counts["symbolic_pairs_without_witness"] += 1
    require(2*g.bound < i)
    counts["extra_threshold"] = 2*g.bound+1
    counts["symbolic_DAG"] = len(g.terms)
    g.clear()
    e.clear()


def main():
    src = (Path(__file__).with_name(n) for n in ("mirror.py", "window.py", "slot.py", "slices.py",
                                                "cancel.py", "turns.py", "spacing.py", "both.py",
                                                "nested.py", "diagonal.py", "check.py", "local.py"))
    counts = Counter()
    inspect(100, 16, counts)
    for i in (16, 31, 61):
        for unary in (False, True):
            long_paths(i, unary, counts)
    search_cases = [(i, u, tau) for i in (4, 6) for u in (False, True) for tau in (0, 1)]
    search_cases += [(7, False, 0), (7, False, 1), (7, True, 1)]
    found = {f"{i} {'unary' if u else 'ground'} {tau}": search(i, u, tau, counts)
             for i, u, tau in search_cases}
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "search": found, "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
