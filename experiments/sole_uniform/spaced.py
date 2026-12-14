"""Check the observations against delayed names and literal whole products."""

from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from brief import trees
from exits import Body, tie
from first_returns import special
from layer import check, evaluate, height, n, node, pref, product, rigid, spine, strip
from second_run import mul, system


def whole(a):
    @cache
    def expose(t):
        if t.kind == "J":
            return t.args
        check(t.kind == "B", t.kind)
        return expose(evaluate(a, *t.args, product))
    return expose


def left(expose, v, k):
    for _ in range(k):
        v = expose(v)[0]
    return v


def last(expose, v, k):
    for _ in range(k):
        check(rigid(v))
        v = expose(v)[1]
    return v


def verify(slots, stats):
    d = len(slots)
    offset = d-1-slots.index("x")
    first = slots[::-1].index("x")
    check(d >= 4 and slots[0] != "x" and slots[-1] == "y")
    check(1 <= first <= offset <= d-2)
    a = spine(slots)
    m = 2*height(a)+15
    z = node("z")
    r = node("J", z, pref(z, m+1))
    stats["letters"] += 1
    stats["first_x_"+str(d-offset)] += 1
    if first != offset:
        stats["multiple_x"] += 1
    if all(map(tie, Body(slots).tables())):
        stats["two_ties"] += 1

    for mult, expose in [(mul, system(a, m, m, True)), (product, whole(a))]:
        for v in (n(0), n(1), n(m+2), z, pref(r, m+2)):
            run = mult(n(m), v)
            check(strip(run)[0] == 1)
            run = strip(run)[1]
            check(last(expose, run, m) is v)
            curr = run
            for i in range(m-1):
                block = []
                for _ in range(d):
                    curr, y = expose(curr)
                    block.append(y.args[0] if y.kind == "n" else None)
                check(block[offset] == i)
                if i:
                    check(set(block) <= {None, i} and block.index(i) == first)
                else:
                    check(0 not in block[offset+1:])
                stats["blocks"] += 1
            if v.kind != "n":
                check(left(expose, curr, d) is strip(v)[1])
                check(expose(left(expose, curr, offset))[1] is n(m-1))
            stats["ground_ends"] += 1

            action = mult(pref(r, m), v)
            u, curr = expose(action)
            check(u is r and last(expose, curr, m) is v)
            for i in range(m-1):
                check(expose(left(expose, curr, offset))[1] is pref(r, i))
                curr = left(expose, curr, d)
                stats["action_tests"] += 1
            if v.kind != "n":
                check(left(expose, curr, d) is strip(v)[1])
            stats["action_ends"] += 1

        u = strip(mult(n(1), pref(r, m)))[1]
        check(expose(u)[1] is pref(r, m))
        w = left(expose, u, d-1)
        check(expose(w)[0] is r)
        check(expose(left(expose, expose(w)[1], d*(m-2)+offset))[1] is pref(r, m-2))
        stats["first_products"] += 1
        expose.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    l, r = special(1, 1, 1, 1)
    for v in [t for i in range(1, 5) for t in trees(i) if t != "x"] + [l, r, (l, r)]:
        for slots in ((v, "x", (l, r), "y"), (v, l, "x", r, "y"),
                      (v, r, l, "x", "y"), (v, "x", r, "x", l, "y"),
                      (v, r, "y", l, "x", (l, r), "y")):
            verify(slots, stats)
    files = ("spaced.py", "second_run.py", "layer.py", "first_returns.py",
             "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
