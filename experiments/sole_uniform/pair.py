"""Compare the two minimum languages simultaneously at a tie."""
from collections import Counter
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
import sys

from address import arrange, cost, literal, minima
from exits import Body, marked, ordinary, source, stack, tie
from layer import check


def delta(left, right):
    a, b = cost(next(iter(left)))
    c, d = cost(next(iter(right)))
    return a-c, b-d


def match(first, second):
    a, b = delta(*first), delta(*second)
    if a != b:
        return "displacement"
    if a == (0, 0):
        return ("residual" if all(p == q for p, q in (first, second))
                else "equal_cost")
    (l, r), (x, y) = first, second
    if a < (0, 0):
        l, r, x, y = r, l, y, x
    candidates = {w[:-len(z)] for w in l for z in r
                  if len(z) < len(w) and w.endswith(z)}
    good = {p for p in candidates if all(p+z in l for z in r)
            and all(p+z in x for z in y)}
    if {p+z for p in good for z in r} == l and {p+z for p in good for z in y} == x:
        return "residual"
    return "prefix"


def steps(b, x, y):
    """All (address, immediate K/U/C call) pairs at one evaluation."""
    def go(t):
        if isinstance(t, str):
            return (x if t == "x" else y), []
        (s, p), left = go(t[0])
        (a, q), right = go(t[1])
        add = ("" if s else "R") + "L"*(b.d*p)
        found = [("L"+w, z) for w, z in left] + [(add+w, z) for w, z in right]
        if s and not p:
            return (a, q+1), found
        if s and a:
            k = (b.special if p == 1 and not q else
                 2 if p == 1 and b.d == 1 else 1)
            return ordinary(k), found+[("", ("K", p, q))]
        if s:
            return ordinary(1), found+[("", ("U", p-1, q))]
        if p and a:
            found.append(("", ("C", p, q)))
        return ordinary(0), found

    return go(b.a)


def unary(b, table, f):
    (a, _), (c, e) = table
    t = f+c

    @cache
    def advance(key):
        if key == ("U", 0, t):
            return {""}
        tag, p, q = key
        if tag == "U":
            head = "L"*(b.d*p)
            x, y = stack(p), ordinary(q)
        else:
            check(tag == "C")
            head = "R"+"L"*(b.d*(p-1))
            x, y = ordinary(p-1), stack(q)
        words = set()
        for w, dest in steps(b, x, y)[1]:
            k, i, j = dest
            if (k == "C" and i == t+1 and j > 0) or (k == "U" and j == t):
                words.update(head+w+v for v in advance(dest))
        return minima(words)

    starts = (f+c-a, f)
    first = [advance(source(False, i, n)) for i, n in enumerate(starts)]
    second = [literal(b, False, i, n, f+e) for i, n in enumerate(starts)]
    advance.cache_clear()
    return first, second


def ground_edges(b, key, t):
    k, i, j = key
    if k == "K":
        (_, p), layer = steps(b, stack(i-1), stack(j))
        if i > 1:
            yield "", ("U", i-2, p)
        head = "L"*(b.d*(i-1))
    elif k == "C":
        _, layer = steps(b, ordinary(i-1), stack(j))
        head = "R"+"L"*(b.d*(i-1))
    else:
        check(k == "U")
        for q in range(i, t-1, -1):
            head = "L"*(b.d*q)
            _, layer = steps(b, stack(q), ordinary(j if q == i else 0))
            for w, dest in layer:
                yield head+w, dest
        return
    for w, dest in layer:
        yield head+w, dest


def ground(b, table, f, cut=1):
    """Stop all chains at K(cut,t) if reached, or at I on the short side."""
    (a, _), (c, e) = table
    t = f+c
    check(1 <= cut <= t)

    @cache
    def chain(v):
        if v in (1, cut):
            return {""}
        words = {w for w, key in ground_edges(b, ("K", v, t), t)
                 if key == ("K", v-1, t)}
        return {w+z for w in minima(words) for z in chain(v-1)}

    def initial(key, seen):
        if key in seen:
            return
        k, i, j = key
        if k == "K" and j == t and i <= t:
            yield i, ""
            return
        for w, dest in ground_edges(b, key, t):
            mark = marked(dest, True)
            if mark != (0, t) and (mark or b.score(dest, True) != t):
                continue
            for v, z in initial(dest, seen | {key}):
                yield v, w+z

    starts = (f+c-a, f)
    first = []
    for i, n in enumerate(starts):
        short, long = set(), set()
        for v, w in initial(source(True, i, n), set()):
            (long if v >= cut else short).update(w+z for z in chain(v))
        first.append((minima(short) if short else None, minima(long) if long else None))
    second = [literal(b, True, i, n, f+e) for i, n in enumerate(starts)]
    chain.cache_clear()
    return first, second


def complete(b, table, f):
    first, second = ground(b, table, f)
    return [x[1] for x in first], second


def variants():
    """Alternative origins for a first-column rise of one."""
    def local(x, y):
        square = (x, x)
        high = (x, y)
        high2 = (x, high)
        low = (square, square)
        return ((square, high), (high, high), (high2, low), (low, high),
                (high2, square), ((x, square), high), (high2, (x, square)))

    for i, a in enumerate(local("x", "y")):
        for j, c in enumerate(local("y", "x")):
            b = (("x", ("x", "y")), "x")
            d = (("y", ("y", "x")), "y")
            for seq in (("y", a, b, c, d), (((a, b), (c, d)), ("x", "x"))):
                yield (i, j), Body(seq)


def conditions(p, q, cap):
    if delta(*p)[0] != delta(*q)[0]:
        return False
    for a, b in (p, q):
        check(len(a) == len(b) == 1)
        x, y = next(iter(a))[-cap:], next(iter(b))[-cap:]
        if not (x.endswith(y) or y.endswith(x)):
            return False
    return True


def main():
    from address import separate
    from first_returns import special
    from pair_graph import search
    stats = Counter()
    for args in ((1, 1, 1, 1), (2, 3, 1, 2)):
        for seq in arrange(args):
            b = Body(seq)
            stats["four_block_arrangements"] += 1
            for i, t in enumerate(b.tables()):
                check(t == (args[:2], args[2:]))
                x, y = (unary if i else complete)(b, t, 4*b.B+7)
                if not separate(*y):
                    stats["previous_unary" if i else "previous_ground"] += 1
                    check(match(x, y) == "displacement")
                stats["survive_four"] += int(conditions(x, y, 4))
                check(not conditions(x, y, 5))
                stats["eliminated_by_five"] += 1

    for _, b in variants():
        stats["alternative_origins"] += 1
        for i, t in enumerate(b.tables()):
            if not tie(t):
                continue
            f = b.B+7
            x, y = (unary if i else complete)(b, t, f)
            check(x == search(b, not i, t, f, stats), b.a, i)
            stats["sets"] += 2
            outcome = match(x, y)
            stats[("unary_" if i else "ground_")+outcome] += 1
            if not i:
                cut = f+t[1][0]-b.h-3
                pairs, _ = ground(b, t, f, cut)
                if all(short is None for short, long in pairs):
                    stats["both_long"] += 1
                    check(match([p[1] for p in pairs], y) == outcome)
                for full, (short, long) in zip(x, pairs):
                    if short is None:
                        stats["long"] += 1
                        check(all(any(w.startswith(v) for v in long) for w in full))
                    elif long is None:
                        check(short == full)
                        stats["short"] += 1
                    else:
                        stats["mixed"] += 1

    left, right = special(1, 1, 1, 1)
    b = Body(("y", "x", left, right))
    for i, t in enumerate(b.tables()):
        x, y = (unary if i else complete)(b, t, 4*b.B+7)
        check(match(x, y) == "residual")
        stats["aligned"] += 1
    files = ("pair.py", "pair_graph.py", "address.py", "first_returns.py",
             "exits.py", "layer.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
