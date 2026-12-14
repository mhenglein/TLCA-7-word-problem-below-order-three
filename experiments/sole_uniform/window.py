"""Symbolic observations at candidate switches, with the two-square products."""
from collections import Counter, deque
from functools import cache
import hashlib
import json
from pathlib import Path
import sys

from both import offsets
from check import require
from slices import test
from slot import belongs, candidate, prefix, run, selected, tails, trace
from spacing import Lazy
from turns import children, table

# An index (a,b) means a*i+b with a=0 or 1.
ZERO, ONE = (0, 0), (0, 1)
INDEX = (1, 0)


def shift(index, by):
    return index[0], index[1]+by


class Symbolic:
    """D(q,l,t,b) stands for layers l,...,t−1 from the outside inward.

    In a D, q=None uses stacks. Otherwise q is the rigid base of the
    prefixed inputs. The seed b may be any value. Never expand all layers.
    """
    def __init__(self, e, delta):
        self.e, self.j = e, shift(INDEX, delta)
        require(e.d >= 3)
        self.terms, self.seen = [], {}
        self.bound = max(1, abs(delta))
        self.z = self.node("z")
        self.product = cache(self.product)
        self.value = cache(self.value)
        self.force = cache(self.force)
        self.open = cache(self.open)

    def clear(self):
        for f in (self.product, self.value, self.force, self.open):
            f.cache_clear()
        self.terms.clear()
        self.seen.clear()

    def watch(self, n):
        require(n[0] in (0, 1) and n >= ZERO)
        self.bound = max(self.bound, abs(n[1]))
        return n

    def node(self, *key):
        if key not in self.seen:
            require(len(self.terms) < 200000, "UNKNOWN at DAG cap")
            self.seen[key] = len(self.terms)
            self.terms.append(key)
        return self.seen[key]

    def stack(self, n):
        return self.node("n", self.watch(n))

    def strip(self, t):
        tag, *args = self.terms[t]
        if tag == "n":
            return None, args[0]
        if tag == "s":
            return tuple(args)
        return ZERO, t

    def rigid(self, t):
        p, r = self.strip(t)
        require(p is not None)
        return r

    def wrap(self, p, r):
        require(self.strip(r)[0] == ZERO)
        return self.node("s", self.watch(p), r) if p != ZERO else r

    def layers(self, q, lo, hi, b):
        self.watch(lo)
        self.watch(hi)
        require(lo <= hi)
        return self.node("D", q, lo, hi, b) if lo < hi else b

    def product(self, a, b):
        p, u = self.strip(a)
        k, v = self.strip(b)
        if p is None:
            if u == ZERO:
                if k is None:
                    return self.stack(shift(v, 1))
                return self.wrap(shift(k, 1), v)
            if k is None:
                return self.wrap(ONE, self.node("K", u, v))
            if u == ONE:
                w = self.node("U", k, v)
            else:
                w = self.node("U", ZERO, self.layers(None, ONE, u, b))
            return self.wrap(ONE, w)
        if p == ZERO:
            return self.node("J", u, b)
        if k is None:
            if p == ONE:
                return self.node("Q", v, u)
            if v == ZERO:
                return self.node("Z", self.watch(shift(p, -1)), u)
        return self.node("J", u, self.layers(u, ZERO, p, b))

    def value(self, t, x, y):
        if t == "x":
            return x
        if t == "y":
            return y
        if t == ("y", "y"):
            p, u = self.strip(y)
            if p is not None and p != ZERO:
                return self.node("S", p, u)
        return self.product(self.value(t[0], x, y), self.value(t[1], x, y))

    def A(self, x, y):
        w = self.value(self.e.body, x, y)
        require(self.strip(w)[0] == ZERO)
        return w

    def force(self, t):
        row = self.terms[t]
        if row[0] != "D":
            return t
        _, q, lo, hi, b = row
        a = self.stack(lo) if q is None else self.wrap(lo, q)
        return self.A(a, self.layers(q, shift(lo, 1), hi, b))

    def open(self, t):
        tag, p, u = self.terms[self.force(t)]
        if tag == "K":
            return self.open(self.layers(None, ZERO, p, self.stack(u)))
        if tag == "U":
            return self.open(self.A(self.stack(ZERO), self.wrap(p, u)))
        if tag == "Q":
            return u, self.A(u, self.stack(p))
        if tag == "Z":
            return u, self.layers(u, ZERO, shift(p, 1), self.stack(ZERO))
        if tag == "S":
            return u, self.layers(u, ZERO, p, self.wrap(p, u))
        require(tag == "J", tag)
        return p, u

    def high(self, t, unary):
        tag, a, b = self.terms[self.force(t)]
        if unary:
            if tag == "U" and a > self.j:
                return tag, a
            if tag == "Z" and self.watch(shift(a, 1)) > INDEX:
                return tag, a
        elif tag == "K" and ((a == ONE and b > self.j) or (b == ZERO and a > INDEX)):
            return tag, a, b

    def active(self, t, unary):
        tag, a, b = self.terms[self.force(t)]
        if tag != "K":
            return True
        h = self.watch((0, self.e.height))
        return not unary and min(a, b) <= h

    def distinguish(self, x, y, unary, depth):
        q = deque([(x, y, "", True)])
        seen = set()
        while q:
            a, b, path, wide = q.popleft()
            key = a, b, wide
            if a == b or key in seen:
                continue
            seen.add(key)
            p, r = self.strip(a)
            k, s = self.strip(b)
            if p != k or (p is None and r != s):
                return "obs", path
            if p is None or r == s or self.z in (r, s):
                continue
            if wide:
                ha, hb = self.high(r, unary), self.high(s, unary)
                if ha != hb:
                    return "tag", path
                wide = not ha and self.active(r, unary) and self.active(s, unary)
            if len(path) < depth:
                for bit, m, n in zip("LR", self.open(r), self.open(s)):
                    q.append((m, n, path+bit, wide))
        return None

    def op(self, base, n):
        return self.stack(n) if base is None else self.wrap(n, base)

    def final(self, a, v):
        # Retain only the last d−2 proper predecessors of stripped v.
        w = self.A(a, v)
        hist = []
        for _ in range(self.e.d):
            hist.append(w)
            w = self.open(w)[0]
        require(w == self.rigid(v))
        return hist[2:]

    def positions(self, c, f, path, F, unary, i, j, opposite):
        # Numeric positions count moves in the independent replay only.
        # Candidate terms use affine indices throughout.
        if f < 2:
            return
        d, n = self.e.d, i-1 if F else j
        tab = table("y" if F else "x", n, d)
        r = self.z if unary else None
        high = self.op(r, shift(INDEX, n-i))
        zero = self.stack(ZERO)
        x, y = (high, zero) if F else (zero, high)
        other = self.node("U", self.j, self.z) if unary else self.node("K", ONE, self.j)

        def val(t):
            return self.value(t, x, y)

        at = d*(i if F else 1)-f+int(F and unary)
        hist = []
        if F and f == 2:
            at += d*i+int(unary)
            hist = self.final(high, val(self.e.tails[0]))
        else:
            at += 1
            if not unary and f == (3 if F else 2):
                at += d
                if F:
                    q = self.product(self.stack(INDEX), val(self.e.tails[0]))
                    hist = self.final(self.rigid(q), val(self.e.tails[1]))
        for idx, (t, side) in enumerate(path):
            w = self.rigid(val(t))
            if not side:
                hist = (hist+[w])[-(d-2):]
                at += 1
                continue
            op, v = tab(t[0]), val(t[1])
            if F and op.number is None:
                g = candidate(tab, op, i, j, d)
                if g is not None and 0 <= d-2-g <= len(hist) and c in opposite[g+2]:
                    s = d-2-g
                    yield hist[-s] if s else w, other, at-s, 0
            if not F and op.number is not None and op.number >= j:
                N = op.number
                b = tab(t[1])
                m = d*(i-N)-2
                if (b.start and b.start[0] == m and not b.prefixes[unary]
                        and prefix(path[idx+1:], c, tab, j, d, m-d+2, m, opposite)):
                    # Immediately after the N aligned layers.
                    last = self.layers(r, shift(INDEX, N-i), INDEX, zero)
                    moves = d*N+int(unary)
                    yield self.rigid(v), last, at+moves, moves
            p, a = self.strip(val(t[0]))
            if p is None:
                if a != ZERO:
                    hist = self.final(self.stack(shift(a, -1)), v)
                at += d*(i*a[0]+a[1])
            else:
                hist = self.final(self.wrap(shift(p, -1), a), v) if p != ZERO else []
                at += 1+d*(i*p[0]+p[1])


def replay(e, A, B, cert, i, j, unary, z):
    """Check a concrete inequality on the prescribed branch of the two DAGs."""
    def obs(t):
        p, r = e.strip(t)
        return ("n", e.nodes[r][1]) if e.nodes[r][0] == "n" else ("s", p)

    def high(t):
        tag, a, b = e.nodes[t][:3]
        if unary:
            if (tag == "U" and a > j) or (tag == "Z" and a+1 > i):
                return tag, a
        elif tag == "K" and ((a == 1 and b > j) or (b == 0 and a > i)):
            return tag, a, b

    kind, path = cert
    for step in path:
        require(obs(A) == obs(B) and obs(A)[0] == "s")
        A, B = e.strip(A)[1], e.strip(B)[1]
        require(z not in (A, B))
        if kind == "tag":
            require(high(A) is None and high(B) is None)
        A, B = (children(e, t)[int(step == "R")] for t in (A, B))
    if kind == "obs":
        require(obs(A) != obs(B), A, B, path)
    else:
        require(high(e.strip(A)[1]) != high(e.strip(B)[1]), A, B, path)


def inspect(args, i, depth, counts, words, print_unknown=False):
    e = Lazy(args)
    _, C, _, R, G = offsets(e)
    j, u, v = i+R-C, i+R, i+G
    prior = list(test(args))
    if not prior or all(s or ok for s, ok in prior):
        e.clear()
        return "previous"
    rows = run(e, i, Counter(), False)
    if all(s or ok or "pass" in row for (s, ok), row in zip(prior, rows)):
        e.clear()
        return "slot"
    g = Symbolic(e, j-i)
    z = e.node("K", 53, 59)
    alls = True
    for F, (s, ok), row in zip((False, True), prior, rows):
        if s or ok or "pass" in row:
            continue
        opposite = belongs(e, not F, *((0, j) if F else (i-1, 0)), u, v)
        for unary in (False, True):
            any_pass = False
            for c, f, path in selected(e, F, C, i, j, u, v):
                visited, end, other, target = trace(e, c, f, path, F, unary, z, i, j, u, v)
                passed = True
                seen = 0
                for X, Y, at, moves in g.positions(c, f, path, F, unary, i, j, opposite):
                    seen += 1
                    counts["E_to_F" if moves else "F_to_E"] += 1
                    cert = g.distinguish(X, Y, unary, depth)
                    if not cert:
                        passed = False
                        counts["unknown"] += 1
                        continue
                    words[cert[0]+"_"+(cert[1] or "root")] += 1
                    lhs = visited[at][0] if at < len(visited) else target
                    require(at <= len(visited))
                    rhs = e.walk(other, "R"*int(unary)+"L"*(moves-int(unary))) if moves else other
                    replay(e, lhs, rhs, cert, i, j, unary, z)
                    counts["replay"] += 1
                if not seen:
                    counts["no_candidate"] += 1
                any_pass |= passed
            if not any_pass and print_unknown:
                print("unresolved", F, unary, args)
            alls &= any_pass
    require(2*g.bound < i, g.bound, i)
    counts["max_affine_threshold"] = max(counts["max_affine_threshold"], 2*g.bound+1)
    counts["max_symbolic_DAG"] = max(counts["max_symbolic_DAG"], len(g.terms))
    counts["max_concrete_DAG"] = max(counts["max_concrete_DAG"], len(e.nodes))
    e.clear()
    g.clear()
    return "window" if alls else "unknown"


def main():
    counts, words, groups = Counter(), Counter(), Counter()
    for args in dict.fromkeys(tails()):
        groups[inspect(args, 31, 6, counts, words)] += 1
    src = (Path(__file__).with_name(n) for n in ("window.py", "slot.py", "slices.py", "cancel.py",
                                                "turns.py", "spacing.py", "both.py", "nested.py",
                                                "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "letters": groups, "checks": counts, "paths": words}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
