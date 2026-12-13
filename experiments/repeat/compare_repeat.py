"""Compare application trees over K, freely passed W_m, and closed abstractions."""
from dataclasses import dataclass
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "closed_binders"))
from compare_binders import Constant, HOLE, equal_closed, heads


@dataclass(frozen=True)
class Tower:
    """C^height(K) when m=0, otherwise C^height(W_m)."""
    m: int
    height: int = 0

    def __post_init__(self):
        if (type(self.m) is not int or self.m < 0 or self.m == 1
                or type(self.height) is not int or self.height < 0):
            raise ValueError("expected K or W_m with m >= 2 and nonnegative height")


K = Tower(0)


def apply_n(f, arg, n):
    assert n >= 0
    for _ in range(n):
        f = f, arg
    return f


def diagonal(p):
    return (apply_n(0, 0, p - 1),)


def uses(t):
    """The only possible free variable in a body is the innermost one."""
    if isinstance(t, tuple):
        return len(t) == 2 and (uses(t[0]) or uses(t[1]))
    return t == 0


def raw_head(t):
    """Keep every original abstraction, including eta duplicates."""
    bodies, letters, indices = [], [], {}

    def label(u):
        if isinstance(u, Constant):
            return u
        if u == 0:
            return HOLE
        if len(u) == 2:
            return label(u[0]), label(u[1])
        if u not in indices:
            body = label(u[0])
            indices[u] = len(bodies)
            bodies.append(body)
            letters.append(u)
        return indices[u]

    tree = label(t)
    table = heads(bodies)

    def result(u):
        if isinstance(u, Constant):
            return None
        if isinstance(u, int):
            return u
        f = result(u[0])
        return None if f is None else table[f, result(u[1])]

    i = result(tree)
    return None if i is None else letters[i]


def repeat(n, t):
    """Represent lambda z. t z ... z with n copies."""
    while n > 1:
        if isinstance(t, Tower):
            k, m = t.height, t.m
            if n <= k + 1:
                return Tower(m, k - n + 1)
            return diagonal(m + n - k - 1)
        h = raw_head(t)
        if h is None:
            return (apply_n(t, 0, n),)
        t, = h
        n -= 1
        if uses(t):
            return (apply_n(t, 0, n),)
    return t


def diagonal_at_tower(copies, d):
    """Apply M_(copies+1) to d, so start with d and copies more arguments."""
    k, m = d.height, d.m
    if copies <= k:
        return Tower(m, k - copies)
    remaining = copies - k
    if m >= k + 2:
        if remaining == 1:
            return repeat(m, d)
        return apply_n(Constant(("call", d)), Constant(d), remaining - 2)
    # Every next step stays a tower. The supplied argument is always d.
    height = 0
    for _ in range(remaining):
        if height:
            height -= 1
        else:
            height = k + 1 - m
    return Tower(m, height)


def multiply(f, arg):
    if isinstance(f, Tower):
        if f.height:
            return Tower(f.m, f.height - 1)
        if f == K:
            if isinstance(arg, Tower):
                return Tower(arg.m, arg.height + 1)
            return (arg,)
        return repeat(f.m, arg)
    if not isinstance(arg, Tower):
        return f, arg
    head = raw_head(f)
    if head is None:
        return f, Constant(arg)
    body, = head
    if not uses(body):
        return body
    root, copies = body, 0
    while isinstance(root, tuple) and len(root) == 2 and root[1] == 0:
        root = root[0]
        copies += 1
    if root == 0:
        return diagonal_at_tower(copies, arg)
    if copies and not uses(root) and raw_head(root) is None:
        return apply_n(root, Constant(arg), copies)

    def insert(t):
        if t == 0:
            return arg
        if not uses(t):
            return t
        return multiply(insert(t[0]), insert(t[1]))

    return insert(body)


def comparison_term(t):
    if isinstance(t, Constant):
        if isinstance(t.name, Tower):
            return t
        _, d = t.name
        padding = d.m - d.height - 2
        if padding == 0:
            return t
        h = (apply_n((0, 0), Constant(d), padding),)
        return h, h
    if isinstance(t, tuple):
        return tuple(map(comparison_term, t))
    return t


def check_body(t):
    if type(t) is int and t == 0:
        return
    if not isinstance(t, tuple) or len(t) not in (1, 2):
        raise ValueError("each nested abstraction must be closed")
    for child in t:
        check_body(child)


def value(t):
    if isinstance(t, Tower):
        return t
    if not isinstance(t, tuple) or len(t) not in (1, 2):
        raise ValueError("expected a closed expression")
    if len(t) == 1:
        check_body(t[0])
        return t
    return multiply(value(t[0]), value(t[1]))


def equivalent(s, t):
    l, r = value(s), value(t)
    if isinstance(l, Tower) or isinstance(r, Tower):
        return l == r
    return equal_closed(comparison_term(l), comparison_term(r))
