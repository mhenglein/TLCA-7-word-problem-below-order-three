"""The A020 comparison for square iterates. See README for the input grammar."""
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "repeat"))
from compare_repeat import apply_n, check_body, raw_head, uses
from compare_binders import Constant, equal_closed


@dataclass(frozen=True)
class Head:
    n: int
    m: int

    def __post_init__(self):
        if type(self.n) is not int or type(self.m) is not int or self.n < 0 or self.m < 1:
            raise ValueError("a square head requires n >= 0 and m >= 1")


@dataclass(frozen=True)
class Tower:
    base: Head | None = None  # None is the first projection K.
    height: int = 0

    def __post_init__(self):
        if self.base is not None and not isinstance(self.base, Head):
            raise ValueError("invalid base")
        if type(self.height) is not int or self.height < 0:
            raise ValueError("expected a nonnegative tower height")


K = Tower()


def binary(n, m):
    return Tower(Head(n, m))


@dataclass(frozen=True)
class Call:
    kind: str
    tower: Tower

    def period(self):
        d = self.tower
        if self.kind == "Y":
            assert d.height == d.base.n
            return d.base.m - 1
        assert self.kind == "X" and 1 <= d.height < d.base.m
        return d.base.m - d.height - 1


def square(t, n):
    for _ in range(n):
        t = t, t
    return t


def pure(t):
    return t == 0 or (isinstance(t, tuple) and len(t) == 2 and all(map(pure, t)))


def fill(t, arg):
    if t == 0:
        return arg
    if not isinstance(t, tuple) or len(t) == 1:
        return t  # All inner abstractions are closed.
    return fill(t[0], arg), fill(t[1], arg)


def partial(b, t):
    """Return the value of B(n,m) t, preserving rank."""
    first, rest = square(0, b.n), b.m
    if isinstance(t, Tower):
        if t.height >= rest:
            return Tower(t.base, t.height - rest)
        if t.height:
            first, rest = 0, rest - t.height
        body = first
        if t.base is not None:
            body = apply_n((first, square(0, t.base.n)), 0, t.base.m)
        return (apply_n(body, 0, rest - 1),)
    while rest:
        head = raw_head(t)
        if head is None:
            return (apply_n((t, first), 0, rest),)
        body, = head
        if uses(body):
            return (apply_n(fill(body, first), 0, rest),)
        t, first, rest = body, 0, rest - 1
    return t  # lambda z. t z


@dataclass(frozen=True)
class Ordinary:
    term: object
    index: int | None = None  # Q_i, or an inert term N when absent
    wrappers: int = 0


class SingleBase:
    """Section 5. The towers in this calculation have one fixed non-K base."""

    def __init__(self, b):
        self.b = b
        self.n, self.m = b.n, b.m

    def d(self, j):
        return Tower(self.b, j)

    def q(self, i):
        assert 0 <= i < self.m
        return Ordinary(partial(self.b, self.d(i)), i)

    def materialize(self, v):
        if isinstance(v, Tower):
            return v
        t = v.term
        for _ in range(v.wrappers):
            t = partial(self.b, t)
        return t

    def powers(self, j):
        """S_n(D_j). Once a square is ordinary, the next one is inert."""
        if self.n <= j:
            return self.d(j - self.n)
        q = self.q(0)
        if self.n == j + 1:
            return q
        return Ordinary(square(q.term, self.n - j - 1))

    def tail(self, l, j, count):
        """Reduce D_l followed by count copies of D_j."""
        d = self.d(j)
        v = count - l
        if v <= 0:
            return self.d(-v)
        if j >= self.m:
            height = 0
            for _ in range(v):
                height = height - 1 if height else j - self.m
            return self.d(height)
        if v == 1:
            return self.q(j)
        if j or self.n == 0:
            call = Constant(Call("X" if j else "Y", d))
            return Ordinary(apply_n(call, Constant(d), v - 2))
        u = self.materialize(self.powers(0))
        return Ordinary(apply_n((u, u), Constant(d), 2*self.m - 1 + v - 2))

    def letter(self, i, j):
        """Q_i D_j, always a tower, a Q or an inert term."""
        d = self.d(j)
        if i == 0:
            if j == self.n:
                return Ordinary(Constant(Call("Y", d)))
            if j > self.n:
                return self.tail(j - self.n - 1, j, 2*self.m - 1)
            u = self.materialize(self.powers(j))
            return Ordinary(apply_n((u, u), Constant(d), 2*self.m - 1))
        if j:
            return self.tail(j - 1, j, 2*self.m - i - 1)
        if self.n == 0:
            return self.tail(0, 0, 2*self.m - i)
        u = self.materialize(self.powers(0))
        return Ordinary(apply_n((u, u), Constant(d), 3*self.m - i - 2))

    def feed(self, f, j):
        """Feed one tower D_j to f. A recursive wrapper call has lower depth."""
        if isinstance(f, Tower):
            return self.tail(f.height, j, 1)
        if not f.wrappers:
            if f.index is not None:
                return self.letter(f.index, j)
            return Ordinary((f.term, Constant(self.d(j))))
        g = Ordinary(f.term, f.index, f.wrappers - 1)
        v = self.powers(j)
        if isinstance(v, Tower):
            z = self.feed(g, v.height)
        else:
            z = Ordinary((self.materialize(g), self.materialize(v)))
        for _ in range(self.m):
            assert isinstance(z, Tower) or not z.wrappers
            z = self.feed(z, j)
        return z

    def tree(self, a, d):
        if a == 0:
            return d
        f, g = self.tree(a[0], d), self.tree(a[1], d)
        if isinstance(g, Tower):
            return self.feed(f, g.height)
        if isinstance(f, Tower):
            if f.height:
                return self.d(f.height - 1)
            return Ordinary(g.term, g.index, g.wrappers + 1)
        return Ordinary((self.materialize(f), self.materialize(g)))


def one_tower(a, d):
    if d.base is None:
        if a == 0:
            return d
        f = one_tower(a[0], d)
        if f.height:
            return Tower(None, f.height - 1)
        return Tower(None, one_tower(a[1], d).height + 1)
    base = SingleBase(d.base)
    return base.materialize(base.tree(a, d))


def protected(v):
    return Constant(v) if isinstance(v, Tower) else v


def multiply(f, arg):
    if isinstance(f, Tower):
        if f.height:
            return Tower(f.base, f.height - 1)
        if f == K:
            return Tower(arg.base, arg.height + 1) if isinstance(arg, Tower) else (arg,)
        return partial(f.base, arg)
    if not isinstance(arg, Tower):
        return f, arg
    head = raw_head(f)
    if head is None:
        return f, Constant(arg)
    body, = head
    if not uses(body):
        return body
    if pure(body):
        return one_tower(body, arg)
    op, args = body, []
    while isinstance(op, tuple) and len(op) == 2 and pure(op[1]):
        args.append(op[1])
        op = op[0]
    if args and not uses(op) and raw_head(op) is None:
        for a in reversed(args):
            op = op, protected(one_tower(a, arg))
        return op

    def insert(t):
        if t == 0:
            return arg
        if not uses(t):
            return t
        return multiply(insert(t[0]), insert(t[1]))
    return insert(body)


def value(t):
    if isinstance(t, Tower):
        return t
    if not isinstance(t, tuple) or len(t) not in (1, 2):
        raise ValueError("expected a closed input")
    if len(t) == 1:
        check_body(t[0])
        return t
    return multiply(value(t[0]), value(t[1]))


def equations(l, r):
    calls = {}
    def visit(t):
        if isinstance(t, Constant) and isinstance(t.name, Call):
            calls[t] = apply_n(t, Constant(t.name.tower), t.name.period())
        elif isinstance(t, tuple):
            for child in t:
                visit(child)
    visit(l)
    visit(r)
    return calls.items()


def equivalent(s, t):
    l, r = value(s), value(t)
    if isinstance(l, Tower) or isinstance(r, Tower):
        return l == r
    return equal_closed(l, r, equations(l, r))
