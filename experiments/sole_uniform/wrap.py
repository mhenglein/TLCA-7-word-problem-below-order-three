"""Two-right observations and exact collisions on dropping (2)."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from exits import Body, tie
from final_y import check_others, follow
from first_returns import special
from layer import check, evaluate, height, n, node, pref, product, rigid, spine, strip
from second_run import calc, mul, system
from spaced import last, left, whole


def paths(t, i, ground):
    if t == "x":
        yield ""
    elif t != "y":
        u, v = t
        if u != "x":
            for w in paths(u, i, ground):
                yield "L"+w
        if u == "x":
            count = 2*i+int(not ground)
        else:
            count = 3 if ground and u != "y" and u[0] == "x" else 1
        for w in paths(v, i, ground):
            yield "F"*count+w


def cost(t):
    return min((w.count("L") for w in paths(t, 1, False)), default=float("inf"))


def instances():
    for e in (1, 2, 4):
        l, r = special(e, e, e, e)
        for a, b in ((l, r), (r, l)):
            yield True, ("y", a, b, "y", (spine(("y", a, b)), "y"))
            p, q = a, b
            for _ in range(3):
                for c in (spine(("y", p, q)), spine(("y", "y", "y"))):
                    for t in (p, ("x", p), ("y", "x"), "x"):
                        yield False, (p, q, t, (c, "y"))
                        yield False, ("y", p, t, q, (c, "y"))
                        yield False, (t if t != "x" else p, "y", q, p, (c, "y"))
                p, q = (p, "y"), (q, "y")


def symbol(v):
    if v.kind == "n":
        return ("n", v.args[0])
    p, u = strip(v)
    return ("inert" if u.kind == "z" else "rigid", p)


def mismatch(expose, t, u, word):
    for edge in word:
        if symbol(t) != symbol(u):
            return True
        if symbol(t) != ("rigid", 0):
            return False
        t, u = (expose(v)[edge == "F"] for v in (t, u))
    return symbol(t) != symbol(u)


def marks(d, build, expose, i, ground, paired, stats):
    # Force the second F to pass at a literal y. At level zero
    # do the same for a literal x in the prefix list.
    z = node("z")
    b = n(i+30) if ground else pref(z, i+30)
    mark = build(n(0), b)
    v = expose(mark)[1]
    check(rigid(v) and expose(v)[1] is b)
    if paired:
        check(expose(mark)[0] is v)
        x = n(i-1) if ground else pref(z, i-1)
        check(left(expose, build(x, v), 4) is mark)
        stats["exact_ground" if ground else "exact_unary"] += 1
        if not ground:
            check(left(expose, build(n(0), v), 4) is mark)
            stats["exact_low_u"] += 1
        return
    tests = [(n(i), v)] if ground else [(pref(z, i), v), (n(0), v), (v, build(z, v))]
    for x, y in tests:
        start = build(x, y)
        for t in range(1, d+1):
            w = left(expose, start, d-t)
            stats["mark_positions"] += 1
            if mismatch(expose, w, mark, "FF"):
                stats["ff"] += 1
            elif mismatch(expose, w, mark, "L"*t+"F"):
                stats["earlier_slot"] += 1
            elif mismatch(expose, w, mark, "L"*d):
                stats["parameter"] += 1
            else:
                stats["unknown"] += 1


def run(paired, slots, stats):
    a, d = spine(slots), len(slots)
    rho = min(map(cost, slots[:-1]))
    check(cost(slots[-1][0]) >= rho and rho <= height(a))
    check(paired == any(slots[t-1] == slots[d-t-1] == "y" for t in range(1, d)))
    both = all(map(tie, Body(slots).tables()))
    if paired:
        check(both)
        stats["paired"] += 1
    else:
        stats["letters"] += 1
        stats["rho_"+str(rho)] += 1
        if both:
            stats["both_ties"] += 1
            if all(isinstance(t, tuple) for t in slots):
                stats["both_no_leaf"] += 1
    z = node("z")
    for named in (True, False):
        expose = system(a, 500, 500, True) if named else whole(a)
        mult = mul if named else product

        def build(x, y):
            return calc(a, x, y) if named else evaluate(a, x, y, product)

        for i in ((4, 17, 63) if paired else (1, 3, 7)):
            m = i+9
            for ground in (True, False):
                marks(d, build, expose, i, ground, paired, stats)
                if paired:
                    continue
                x = n(m) if ground else pref(z, m)
                for end in (n(0), n(m+1), z, pref(z, m+2)):
                    action = mult(x, end)
                    t = strip(action)[1] if ground else expose(action)[1]
                    check(last(expose, t, 2*m) is end)
                    stats["ends"] += 1
                action = mult(x, n(0))
                t = strip(action)[1] if ground else expose(action)[1]
                block = left(expose, t, d*i)
                target = n(i) if ground else pref(z, i)
                for slot in reversed(slots):
                    block, branch = expose(block)
                    for w in paths(slot, i, ground):
                        if w.count("L") == rho:
                            check(len(w) <= 3*height(a)*(i+2))
                            check(follow(expose, branch, w, ground) is target)
                            stats["readouts"] += 1
                    check_others(expose, branch, 6, rho, target, ground, stats)
        expose.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    for paired, slots in dict.fromkeys(instances()):
        run(paired, slots, stats)
    files = ("wrap.py", "final_y.py", "spaced.py", "second_run.py",
             "layer.py", "first_returns.py", "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
