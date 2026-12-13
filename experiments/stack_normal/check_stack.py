"""Reference checks by literal contraction. No table in either interpreter."""
from collections import Counter
from functools import cache
from itertools import product
import json

from stack import Atom, P, Record, Value, closed, stack, variable

LIMIT = 48
VISITS = 8000


class Return(Exception):
    """An active contracted redex has reappeared at a subterm."""


class Cutoff(Exception):
    pass


def direct(t, body=None):
    """Weak if body supplied, else beta. Reduce children before the parent."""
    remaining = LIMIT
    visits = VISITS

    def tick():
        nonlocal visits
        if visits == 0:
            raise Cutoff
        visits -= 1

    def replace(b, x, y):
        if isinstance(b, str):
            return x if b == "x" else y
        return replace(b[0], x, y), replace(b[1], x, y)

    def shift(u, amount, depth=0):
        tick()
        if isinstance(u, int):
            return u + amount if u >= depth else u
        return tuple(shift(v, amount, depth + (len(u) == 1)) for v in u)

    def subst(u, arg, depth=0):
        tick()
        if isinstance(u, int):
            if u == depth:
                return shift(arg, depth)
            return u - (u > depth)
        return tuple(subst(v, arg, depth + (len(u) == 1)) for v in u)

    def reduce(u, active):
        nonlocal remaining
        tick()
        if not isinstance(u, tuple):
            return u
        if len(u) == 1:
            return (reduce(u[0], frozenset(shift(r, 1) for r in active)),)
        left = reduce(u[0], active)
        right = reduce(u[1], active)
        root = left, right
        if body is not None:
            if not isinstance(left, tuple) or left[0] != P:
                return root
        elif not isinstance(left, tuple) or len(left) != 1:
            return root
        if root in active:
            raise Return
        if remaining == 0:
            raise Cutoff
        remaining -= 1
        out = replace(body, left[1], right) if body is not None else subst(left[0], right)
        return reduce(out, active | {root})

    try:
        result = reduce(t, frozenset())
    except Return:
        return "return", None
    except Cutoff:
        return "unknown", None
    return "normal", result


def translate(body, word):
    def tree(t, env):
        if isinstance(t, str):
            return env[t]
        return tree(t[0], env), tree(t[1], env)

    atom = ((tree(body, {"x": 1, "y": 0}),),)
    return tree(word, {P: atom})


@cache
def trees(n, alphabet):
    if n == 1:
        return tuple(alphabet)
    return tuple(t for i in range(1, n) for t in product(trees(i, alphabet),
                                                         trees(n-i, alphabet)))


def uses(t, leaf):
    return t == leaf or isinstance(t, tuple) and any(uses(u, leaf) for u in t)


def examples():
    # Unequal kinds, fixed closed indices, comparable open indices.
    assert not Record(True, 0).below(Record(False, 1))
    assert not Record(True, 0).below(Record(True, 1))
    assert Record(False, 0).below(Record(False, 1))
    # P = lambda x y.(x x) y eta-contracts to lambda x.x x.
    eta = (("x", "x"), "y")
    a = Atom(eta)
    pp = stack(1)
    assert a.weak(stack(2)) == 2 and a.weak((pp, pp)) is None
    assert not a.normalizes(stack(2)) and not a.normalizes((pp, pp))
    assert translate(eta, P) == ((((1, 1), 0),),)
    assert direct(translate(eta, pp))[0] == "return"
    b = ("x", ("x", ("y", "y")))
    assert Atom(b).normalizes(pp) and not Atom(b).normalizes(stack(2))
    assert direct(translate(b, pp))[0] == "normal"
    assert direct(translate(b, stack(2)))[0] == "return"
    # P P (P z) contracts to P ((P z) P) and then to P (z (P z)).
    c = Atom(("x", ("y", "x")))
    assert c._product(closed(1), variable(1), ()) == Value(
        Record(False, 1), frozenset({Record(False, 1)}))
    for invalid in [lambda: Atom("x"), lambda: Atom(("x", "z")),
                    lambda: Atom(("x", "y", "x")), lambda: c.normalizes((P, 1))]:
        try:
            invalid()
        except ValueError:
            continue
        raise AssertionError("accepted malformed input")


def summarize(t):
    """Project a literal weak normal form after direct reduction."""
    i = 0
    while isinstance(t, tuple) and t[0] == P:
        i += 1
        t = t[1]
    if t == P:
        return Value(Record(True, i))
    extra = set()
    while isinstance(t, tuple):
        t, arg = t
        a = summarize(arg)
        extra.add(a.root)
        extra.update(a.arguments)
    assert t in (0, 1)
    return Value(Record(False, i), frozenset(extra))


def test_products(atom, counts):
    # Open heads include repeated names, unused names and different arguments.
    terms = [stack(i, tail) for i in range(3) for tail in
             [P, 0, (1, (P, P)), ((0, (P, 1)), (0, P))]]
    for x, y in product(terms, repeat=2):
        a, b = summarize(x), summarize(y)
        both_closed = a.root.closed and b.root.closed
        if atom.xx and not both_closed:
            continue
        value = atom._product(a, b, ())
        result, actual = direct((x, y), atom.body)
        counts["products"] += 1
        kind = "closed" if both_closed else "open"
        counts[kind + "_" + result] += 1
        if result == "normal":
            assert value == summarize(actual), (atom.body, x, y, value, actual)
        if result == "return":
            assert value is None, (atom.body, x, y, value)


def test():
    if not __debug__:
        raise RuntimeError("assertions required")
    examples()
    words = [t for i in range(1, 5) for t in trees(i, P)]
    counts = Counter()
    for n in range(2, 6):
        for body in trees(n, "xy"):
            if not (uses(body, "x") and uses(body, "y")):
                continue
            counts["bodies"] += 1
            atom = Atom(body)
            if n <= 4:
                test_products(atom, counts)
            for word in words:
                counts["inputs"] += 1
                k = atom.weak(word)
                wk, actual = direct(word, body)
                counts["weak_" + wk] += 1
                counts["weak_yes" if k is not None else "weak_no"] += 1
                if wk == "normal":
                    assert k is not None and actual == stack(k), (body, word, k, actual)
                if wk == "return":
                    assert k is None, (body, word, k)
                answer = atom.normalizes(word)
                result, _ = direct(translate(body, word))
                counts["beta_" + result] += 1
                counts["lambda_yes" if answer else "lambda_no"] += 1
                if result != "unknown":
                    assert answer == (result == "normal"), (body, word, answer, result)
                else:
                    counts["unknown_yes" if answer else "unknown_no"] += 1
    assert counts["inputs"] == 4536 and counts["products"] == 9396
    return dict(status="PASS", summary="Finite checks only", words=len(words),
                max_contractions=LIMIT, max_visits=VISITS, **counts)


if __name__ == "__main__":
    print(json.dumps(test(), sort_keys=True))
