"""The third application can hide a zero terminal forever."""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import sys

from exits import Body, tie
from first_returns import high, special
from layer import check, evaluate, j, n, node, pref, product, rigid, spine, strip
from second_run import calc, mul, system
from spaced import whole
from terminal import compare


def cases():
    for power in (1, 2, 4):
        l, r = special(power, power, power, power)
        for second in [(l, r), (r, l), ("x", (l, r)), ((r, l), "y")]:
            for last in "yx":
                for s in range(int(last == "x"), 6):
                    yield high("y", last, s), second, last, s
            yield ("x", "x"), second, None, None
            yield (("x", "y"), "x"), second, None, None


def test(first, second, y_or_x, s, stats):
    slots = (first, second, "y")
    stats["letters"] += 1
    if all(map(tie, Body(slots).tables())):
        stats["both_ties"] += 1
    a = spine(slots)
    for p in (9, 19):
        for opaque in (False, True):
            z = node("z")
            r = z if opaque else j(z, pref(z, 3))
            for ground in (True, False):
                if ground and opaque:
                    continue
                x = n(p) if ground else pref(r, p)
                for named in (True, False):
                    expose = system(a, 100, 100, True) if named else whole(a)
                    mult = mul if named else product

                    def val(t, u, v):
                        return calc(t, u, v) if named else evaluate(t, u, v, product)

                    zero = val(a, x, n(0))
                    u, b = expose(zero)
                    if y_or_x == "y":
                        v = val(second, x, n(0))
                        check(u is strip(mult(n(s+1), v))[1])
                        stats["infinite_form"] += 1
                        for _ in range(12):
                            check(rigid(b))
                            expected = strip(mult(n(s+1), val(second, u, n(0))))[1]
                            u, b = expose(b)
                            check(expected is u)
                            stats["orbit_steps"] += 1
                    elif y_or_x == "x" and ground:
                        check(rigid(b) and expose(b)[1] is n(0))
                        stats["extra_step"] += 1
                    else:
                        check(b is n(0))
                        stats["direct"] += 1

                    # Only the initial right child can be a nonzero match.
                    candidate = expose(zero)[1]
                    if not named and rigid(candidate):
                        other = val(a, x, candidate)
                        result = compare(lambda t: j(*expose(t)), zero, other, 1200)
                        stats["candidates"] += 1
                        if result is None:
                            stats["unknown"] += 1
                        else:
                            depth, kind = result
                            stats["max_depth"] = max(stats["max_depth"], depth)
                            stats["mismatch_"+kind] += 1
                    expose.cache_clear()
                node.cache_clear()


def main():
    stats = Counter()
    for row in cases():
        test(*row, stats)
    files = ("third.py", "terminal.py", "spaced.py", "second_run.py",
             "layer.py", "first_returns.py", "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
