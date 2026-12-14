"""Check eligible paths and shorter alternatives on actual delayed products."""

from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from brief import trees
from exits import Body, tie
from first_returns import special
from layer import check, height, n, node, pref, product, spine, strip
from second_run import mul, system
from spaced import left, whole


def eligible(t, i, ground):
    """List paths to x excluding x as operator. Count F's from syntax."""
    if t == "x":
        yield ""
    elif t != "y":
        a, b = t
        if a != "x":
            for p in eligible(a, i, ground):
                yield "L"+p
        if a == "x":
            cost = i+int(not ground)
        else:
            cost = 1+int(ground and a != "y" and a[0] == "x")
        for p in eligible(b, i, ground):
            yield "F"*cost+p


def pick(slots, i, ground):
    full = [(off, path) for off, t in enumerate(slots[::-1])
            for path in eligible(t, i, ground)]
    rho = min(p.count("L") for _, p in full)
    return rho, [(o, p) for o, p in full if p.count("L") == rho]


def follow(expose, v, path, ground):
    for label in path:
        if ground:
            v = strip(v)[1]
        u = expose(v)
        check(u is not None)
        v = u[label == "F"]
    return v


def check_others(expose, v, remain, budget, target, ground, stats):
    # Independent of eligible(). Branch from the actual two children,
    # with only the depth limit and number of left steps as restrictions.
    stats["positions"] += 1
    if ground:
        if v.kind == "n":
            check(v is target and not budget)
            stats["stack_hits"] += 1
            return
        v = strip(v)[1]
    elif v.kind == "s":
        check(v is target and not budget)
        stats["prefix_hits"] += 1
        return
    if not remain or v.kind == "z":
        return
    l, r = expose(v)
    if budget:
        check_others(expose, l, remain-1, budget-1, target, ground, stats)
    check_others(expose, r, remain-1, budget, target, ground, stats)


def test(slots, stats):
    a = spine(slots)
    stats["letters"] += 1
    try:
        table = Body(slots).tables()
    except ValueError:
        stats["unmixed"] += 1
    else:
        if all(map(tie, table)):
            stats["both_ties"] += 1
    stats["cost_"+str(pick(slots, 1, True)[0])] += 1
    for i in (1, 3, 7):
        q = 6
        m = i+q+4
        base = node("z")
        for mult, expose in [(mul, system(a, m, m, True)), (product, whole(a))]:
            for ground in (True, False):
                rho, tests = pick(slots, i, ground)
                if ground:
                    v = strip(mult(n(m), n(0)))[1]
                    target = n(i)
                else:
                    v = expose(mult(pref(base, m), n(0)))[1]
                    target = pref(base, i)
                w = left(expose, v, len(slots)*i)
                for offset, path in tests:
                    check(len(path) <= height(a)*(i+2))
                    branch = expose(left(expose, w, offset))[1]
                    check(follow(expose, branch, path, ground) is target)
                    stats["stack_paths" if ground else "prefix_paths"] += 1
                    stats["max_inside"] = max(stats["max_inside"], len(path))
                for _ in slots:
                    w, branch = expose(w)
                    check_others(expose, branch, q, rho, target, ground, stats)
                    stats["probes"] += 1
            expose.cache_clear()
        node.cache_clear()


def cases():
    l, r = special(1, 1, 1, 1)
    for size in range(2, 5):
        for t in trees(size):
            if list(eligible(t, 1, True)):
                yield t, "y", ("x", "y"), "y"
    for t in (("y", "x"), ("x", "x"), l, r, (l, r)):
        for _ in range(5):
            yield "y", ("x", t), ("x", "y"), "y"
            yield ("x", ("x", "y")), "y", t, "y", "y"
            yield t, t, "y", t, "y"
            t = t, "y"


def main():
    stats = Counter()
    for slots in dict.fromkeys(cases()):
        test(slots, stats)
    files = ("final_y.py", "spaced.py", "second_run.py", "layer.py",
             "first_returns.py", "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
