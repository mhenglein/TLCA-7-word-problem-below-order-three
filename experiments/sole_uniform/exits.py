"""First-return tests for a mixed body. None denotes minus infinity."""

from brief import short
from layer import height, spine


def subtrees(t):
    yield t
    if not isinstance(t, str):
        for u in t:
            yield from subtrees(u)


def stack(i):
    return True, i


def ordinary(i):
    return False, i


def marked(name, ground):
    tag, p, q = name
    if ground and tag == "K":
        if p == 1 and q:
            return 0, q
        if p > 1 and not q:
            return 1, p-1
    if not ground:
        if tag == "U" and not p and q:
            return 0, q
        if tag == "C" and p > 1 and not q:
            return 1, p-1
    return None


def source(ground, row, n):
    if ground:
        return ("K", n+1, 0) if row else ("K", 1, n)
    return ("C", n+1, 0) if row else ("U", 0, n)


def tie(table):
    (a, b), (c, d) = table
    return None not in (a, b, c, d) and a > 0 and d > 0 and a+d == b+c


class Body:
    def __init__(self, slots):
        self.a = spine(slots)
        self.h = height(self.a)
        self.d = len(slots)
        self.B = 4*(self.h+6)
        ts = set(subtrees(self.a))
        self.xx, self.xy, self.yx, self.yy = (
            pair in ts for pair in (("x", "x"), ("x", "y"), ("y", "x"), ("y", "y")))
        if not ((self.xx or self.yy) and (self.xy or self.yx)
                and slots and slots[0] != "x"):
            raise ValueError("requires mixed bottom types and first slot different from x")
        self.dx = any((("x", a), "x") in ts for a in ts)
        self.dy = any((("y", a), "x") in ts for a in ts)
        self.px = any(("x", ("x", a)) in ts for a in ts)
        self.special = short(slots)[1] if self.d <= 2 else 1

    def calls(self, name):
        """All K,U,C occurrences. The U tail uses a shorter list as a summary."""
        found = set()

        def mul(a, b):
            (s, p), (t, q) = a, b
            if s and not p:
                return t, q+1
            if s and t:
                found.add(("K", p, q))
                if p != 1:
                    return ordinary(1)
                return ordinary(self.special if not q else 1 + int(self.d == 1))
            if s:
                found.add(("U", p-1, q))
                return ordinary(1)
            if p and t:
                found.add(("C", p, q))
            return ordinary(0)

        def go(t):
            if t == "x":
                return x
            if t == "y":
                return y
            return mul(go(t[0]), go(t[1]))

        tag, p, q = name
        if tag == "K":
            x, y = stack(p-1), stack(q)
            mul(x, go(self.a))
        elif tag == "U":
            x, y = stack(p), ordinary(q)
            go(self.a)
            if p:
                # Alias for scanning all remaining layers at count zero.
                found.add(("U", p-1, 0))
        else:
            assert tag == "C"
            x, y = ordinary(p-1), stack(q)
            go(self.a)
        return found

    def score(self, name, ground):
        tag, p, q = name
        if ground:
            if tag == "K" and p > 1 and q:
                if not self.xy:
                    return max(p-q, q-p+1)
                return max(p-1, q) if self.xx or self.yx or self.dx or self.dy else q
            if self.xy and tag == "C" and q:
                return q if self.yy else q-1
            if self.xy and tag == "U" and p:
                if self.xx or self.dx or (self.yx and q):
                    return p
                if self.yx and self.px:
                    return p-1
        elif tag == "U" and p:
            return q if self.xy else q-p
        elif tag == "C" and q and self.yx:
            return p-1 if self.xy else p-q
        return 0

    def row(self, ground, row, n):
        scores = [self.B, self.B]
        for name in self.calls(source(ground, row, n)):
            col, high = marked(name, ground) or (0, self.score(name, ground))
            scores[col] = max(scores[col], high)
        return tuple(k-n if k > self.B else None for k in scores)

    def tables(self, n=None):
        if n is None:
            n = 4*self.B
        return tuple(tuple(self.row(ground, row, n) for row in (0, 1))
                     for ground in (True, False))
