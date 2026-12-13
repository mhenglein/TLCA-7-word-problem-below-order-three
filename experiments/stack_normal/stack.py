"""Single nonerasing binary atom. See C048 (weak) and C049 (lambda)."""
from dataclasses import dataclass

P = "P"


def leaves(t):
    if isinstance(t, str):
        return {t}
    if not isinstance(t, tuple) or len(t) != 2:
        raise ValueError("expected a leaf or a binary fork")
    return leaves(t[0]) | leaves(t[1])


def contains(t, part):
    return t == part or isinstance(t, tuple) and any(contains(u, part) for u in t)


def stack(i, tail=P):
    for _ in range(i):
        tail = (P, tail)
    return tail


@dataclass(frozen=True)
class Record:
    closed: bool
    index: int

    def below(self, other):
        if self.closed != other.closed:
            return False
        if self.closed:
            return self.index == other.index
        return self.index <= other.index


@dataclass(frozen=True)
class Value:
    root: Record
    arguments: frozenset[Record] = frozenset()

    def tests(self):
        return self.arguments | {self.root}

    def offset(self, n):
        return Value(Record(self.root.closed, self.root.index + n), self.arguments)


def closed(i):
    return Value(Record(True, i))


def variable(i=0):
    return Value(Record(False, i))


def comb(t):
    """Read the letters of a right comb, including its final leaf."""
    letters = []
    while isinstance(t, tuple):
        op, t = t
        if isinstance(op, tuple):
            return None
        letters.append(op)
    return "".join(letters) + t


class Atom:
    def __init__(self, body):
        if leaves(body) != {"x", "y"}:
            raise ValueError("body must use exactly x and y")
        self.body = body
        self.xx = contains(body, ("x", "x"))
        self.yy = contains(body, ("y", "y"))
        self.letters = comb(body)

    def table(self, i, j):
        """Return the closed stack index, or None for no weak normal form."""
        if i == 0:
            return j + 1
        s = self.letters
        if s is None:
            return None
        k = len(s) - 1
        if s == "x" * k + "y":
            return j + k**i
        if s == "yx":
            return i - j if i > j else j - i + 1
        if s == "x" * (k - 1) + "yx":
            if i == 1 and j in (0, 1):
                return (k - 1) * (j + 1) + 1
            return None
        if j != 0:
            return None
        if s == "y" * k + "x":
            return i - 1 + k
        if s == "y" * (k - 1) + "xy":
            return 1 + (k - 1) * i
        return k if i == 1 else None

    def weak(self, word):
        if leaves(word) != {P}:
            raise ValueError("word must use P alone")

        def visit(t):
            if t == P:
                return 0
            left, right = map(visit, t)
            if left is None or right is None:
                return None
            return self.table(left, right)

        return visit(word)

    def _product(self, left, right, path):
        a, b = left.root, right.root
        if a.closed and b.closed:
            k = self.table(a.index, b.index)
            return None if k is None else closed(k)
        if a.index == 0:
            if a.closed:
                return right.offset(1)
            return Value(a, left.arguments | right.tests())
        if self.yy and b.closed and b.index > 0:
            return None
        if any(u.below(a) and v.below(b) for u, v in path):
            return None
        return self._body(left.offset(-1), right, path + ((a, b),))

    def _body(self, x, y, path=()):
        def visit(t):
            if t == "x":
                return x
            if t == "y":
                return y
            left = visit(t[0])
            if left is None:
                return None
            right = visit(t[1])
            if right is None:
                return None
            return self._product(left, right, path)

        return visit(self.body)

    def normalizes(self, word):
        """Decide existence of a beta-eta normal form. No step cutoff."""
        if leaves(word) != {P}:
            raise ValueError("word must use P alone")
        if self.xx:
            return word == P
        if self.letters is not None and self.letters == "x" * (len(self.letters) - 1) + "y":
            # Weak evaluation is total. S_i opens over P^(k^i) z for i > 0.
            return True
        i = self.weak(word)
        return i is not None and self._test(i, set())

    def _test(self, i, done):
        if i == 0 or i in done:
            return True
        result = self._body(closed(i - 1), variable())
        if result is None:
            return False
        for component in result.tests():
            # All B(j) succeed when there is no x x in the body.
            if component.closed:
                if component.index >= i or not self._test(component.index, done):
                    return False
        done.add(i)
        return True
