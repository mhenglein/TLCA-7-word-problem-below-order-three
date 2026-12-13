"""Direct beta/eta contractions with no letter table or value interpretation."""
from functools import cache
from itertools import product
import json

from compare_binders import equal_closed, equivalent, specialize


def occurs(t, index=0):
    if isinstance(t, int):
        return t == index
    return any(occurs(child, index + (len(t) == 1)) for child in t)


def shift(t, n, depth=0):
    if isinstance(t, int):
        return t + n if t >= depth else t
    return tuple(shift(u, n, depth + (len(t) == 1)) for u in t)


def subst(t, arg, depth=0):
    if isinstance(t, int):
        if t == depth:
            return shift(arg, depth)
        return t - int(t > depth)
    return tuple(subst(u, arg, depth + (len(t) == 1)) for u in t)


def steps(t):
    if isinstance(t, int):
        return
    if len(t) == 1:
        b, = t
        if isinstance(b, tuple) and len(b) == 2 and b[1] == 0 and not occurs(b[0]):
            yield "eta", shift(b[0], -1)
        for rule, r in steps(b):
            yield rule, (r,)
    else:
        f, x = t
        if isinstance(f, tuple) and len(f) == 1:
            yield "beta", subst(f[0], x)
        for rule, r in steps(f):
            yield rule, (r, x)
        for rule, r in steps(x):
            yield rule, (f, r)


@cache
def abstractions(size, inside=False):
    """Terms of exactly size nodes. Every lambda may use only its own binder."""
    if size == 1:
        return (0,) if inside else ()
    terms = [(body,) for body in abstractions(size - 1, True)]
    for n in range(1, size - 1):
        terms.extend(product(abstractions(n, inside), abstractions(size - 1 - n, inside)))
    return tuple(terms)


@cache
def binary_bodies(n):
    if n == 1:
        return (0, 1)
    return tuple((l, r) for k in range(1, n)
                 for l in binary_bodies(k) for r in binary_bodies(n-k))


def test():
    if not __debug__:
        raise RuntimeError("assertions required")
    stats = dict(beta=0, eta=0, terms=0, normal_pairs=0, first_arguments=0)

    def check(t):
        stats["terms"] += 1
        for rule, u in steps(t):
            assert equal_closed(t, u), (rule, t, u)
            stats[rule] += 1

    normals = []
    for n in range(2, 9):
        for t in abstractions(n):
            check(t)
            if not list(steps(t)):
                normals.append(t)
    for t, u in product(normals, repeat=2):
        assert equal_closed(t, u) == (t == u), (t, u)
        stats["normal_pairs"] += 1

    identity = (0,)
    m = ((0, 0),)
    omega = m, m
    k = ((1,),)
    a = (((1, 0),),)
    w = ((((1, 0), 0),),)
    for n in range(1, 5):
        for b in binary_bodies(n):
            atom = ((b,),)
            for arg in [identity, m, omega, (k, identity), (w, m), (a, omega)]:
                t = atom, arg
                v = specialize(t)
                # Contract the first argument on the original de Bruijn tree.
                # For nested tests, contract inside that argument first.
                if arg in (identity, m, omega):
                    original = arg
                else:
                    original = next(steps(arg))[1]
                assert v == subst(atom[0], original), (t, v)
                stats["first_arguments"] += 1
                check(v)
                check((v, m))
                check((v, v))

    # Eta to a genuinely inert term, and to a previously named function.
    assert equivalent((a, omega), omega)
    assert equivalent((a, m), m)
    assert equivalent(((k, identity), omega), identity)
    assert not equivalent(omega, (omega, omega))
    assert not equivalent((w, omega), omega)
    triple = (((0, 0), 0),)
    loop = triple, triple
    assert equivalent(loop, (loop, triple))
    assert not equivalent(loop, omega)
    assert not equal_closed((omega,), omega)
    # Distinct definitions whose bodies agree only by a ground equation.
    assert equal_closed(((0, loop),), ((0, (loop, triple)),))
    for compare, invalid in [(equal_closed, k), (equivalent, k), (equivalent, (m, k))]:
        try:
            compare(invalid, identity)
        except ValueError:
            continue
        raise AssertionError(("out-of-scope input accepted", invalid))
    return stats


if __name__ == "__main__":
    print(json.dumps(dict(status="PASS", summary="Finite checks only", **test()),
                     sort_keys=True))
