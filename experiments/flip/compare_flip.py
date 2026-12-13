"""A010. Finite stack lookup for Lark, reversal and the erasing alphabet."""
from functools import cache
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "lark"))
import compare_lark as lark
from compare_lark import (L, R, ROOT, app, const, diagonal, first, old, repeat,
                          unary)

F, H, I, K = ("F", 0), ("H",), unary("x"), first("x")
UNKNOWN, DEAD = ("?",), ("dead",)
INERT = lark.INERT | {"P", "h", "r", "dead"}


def reverse(n, t):
    return H if t == H and n == 0 else ("V", n, t)


def shift(n, v):
    match v:
        case ("V", k, t):
            return reverse(k+n, t)
        case ("H",):
            return reverse(n, H)
        case ("F", m):
            return ("F", n+m)
    return ("J", n, v) if v[0] in INERT else lark.shift(n, v)


def terminal(t):
    while t[0] in {"C", "V"}:
        t = t[-1]
    return t


def square(t):
    match t:
        case ("V", 0, v):
            return square(v)
        case ("V", n, v):
            return ("P", n, v)
        case ("F", 0):
            return reverse(0, F)
        case ("F", 1):
            return H
        case ("F", n):
            return reverse(0, repeat(diagonal, n-2, ("r", n)))
        case ("H",):
            return ("h",)
        case ("U" | "K" | "D", *_):
            return apply(t, t)
        case ("?",):
            return UNKNOWN
    return diagonal(t) if t[0] in INERT else lark.square(t)


def orbit(t):
    while t[0] not in INERT:
        u = square(t)
        if t == K or u == t:
            return ("cycle", t)
        t = u
    return ("O", t)


def traverse(b, t, trial=None):
    """The entire right side, including the constant binder for D."""
    v = old.fold(b[1], t, lambda x, y: apply(x, y, trial))
    return const(v) if b[0] == "D" else v


def summary(v):
    base, depth = old.split(v)
    return old.tower(DEAD, depth) if base[0] in INERT else v


@cache
def entry(t):
    """Use t as the key. Its terminal is the only operator requiring a table."""
    b = terminal(t)
    assert b[0] in {"U", "D"} and b != I
    e, length = int(b[0] == "D"), len(old.spine(b[1]))
    s, i = old.split(t)
    if i >= length:
        return old.tower(s, i-length+e)
    for p in range(e, 3):
        answer = traverse(b, t, (t, old.tower(UNKNOWN, p)))
        base, j = old.split(answer)
        if base == UNKNOWN:
            assert p <= j <= p+e
            if j > p:
                if p == 2:
                    return ("W", t)
                continue
        if base == UNKNOWN or base[0] in INERT:
            return old.tower(("X", t, j), j)
        return answer
    raise AssertionError("cutoff")


def apply(f, t, trial=None):
    while f[0] in {"V", "H"}:
        if f == H:
            if t == H:
                return ("h",)
            f, t = t, H
        else:
            f, t = repeat(square, f[1], t), f[2]
    if f[0] in INERT:
        return DEAD if trial else ("pair", f, t)
    if f in {UNKNOWN, I, K}:
        return UNKNOWN if f == UNKNOWN else t if f == I else const(t)
    match f:
        case ("C", v):
            return v
        case ("W", _):
            return f
        case ("F", m):
            return reverse(0, repeat(square, m, t))
        case ("L", m):
            return shift(1, repeat(square, m, t))
        case ("R",):
            return orbit(t)
        case ("J", n, v):
            return ("pair", v, repeat(square, n, t))
        case ("U" | "D", a):
            if trial and t == trial[0]:
                assert terminal(t) == f
                return trial[1]
            if terminal(t) == f:
                result = entry(t)
                return summary(result) if trial else result
            if trial:
                base, i = old.split(t)
                if base[0] == "W":
                    return base
                assert base == UNKNOWN or base[0] in INERT
                depth = int(f[0] == "D") + max(0, i-len(old.spine(a)))
                return old.tower(UNKNOWN if base == UNKNOWN else DEAD, depth)
            return traverse(f, t)
    raise ValueError(f)


def evaluate(t):
    match t:
        case ("app", l, r):
            return apply(evaluate(l), evaluate(r))
        case ("C", v):
            return const(evaluate(v))
        case ("T", n, v) if n >= 1:
            return shift(n, evaluate(v))
        case ("V", n, v) if n >= 0:
            return reverse(n, evaluate(v))
        case ("F" | "L", m) if m >= 0:
            return t
    return old.evaluate(t)


def parts(v):
    return (v[:2], v[2:]) if v[0] in {"P", "V"} else lark.parts(v)


@cache
def expansion(v):
    match v:
        case ("X", t, j):
            rhs = traverse(terminal(t), t)
            base, depth = old.split(rhs)
            assert depth == j and base[0] in INERT
            return base
        case ("P", n, u):
            return ("pair", repeat(diagonal, n-1, v), u)
        case ("r", n):
            return repeat(diagonal, n-1, v)
    return lark.expansion(v)


def same_value(s, t):
    return lark.close(s, t, parts, expansion)


def equivalent(s, t):
    return same_value(evaluate(s), evaluate(t))
