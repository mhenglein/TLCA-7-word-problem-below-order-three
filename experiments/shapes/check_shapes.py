"""E009. Compare graph decisions with witnesses from direct weak steps."""

from itertools import product
import json

from compare import Atom, I, compare, equal, rank


def substitute(shape, word):
    if shape is None:
        return word
    return tuple(substitute(child, word) for child in shape)


def contract(tree):
    (head, x), y = tree
    return (((x, x), substitute(head.update, y)), x)


def reductions(w):
    """Each legal position, including beneath an unsaturated head."""
    if isinstance(w, Atom):
        return
    l, r = w
    if isinstance(l, tuple) and isinstance(l[0], Atom):
        yield contract(w)
    for t in reductions(l):
        yield t, r
    for t in reductions(r):
        yield l, t


def reachable(w, bound):
    seen, layer = {w}, {w}
    for _ in range(bound):
        layer = {t for s in layer for t in reductions(s)} - seen
        seen.update(layer)
    return seen


def exposed(w):
    """Count extras by literal head reduction to the first repeated head."""
    if isinstance(w, Atom):
        return 0
    if isinstance(w[0], Atom):
        return 1 + exposed(w[1])
    extras = 0
    while True:
        while not isinstance(w[0][0], Atom):
            extras += isinstance(w[1], tuple)
            w = w[0]
        if w[0][0] == w[0][1]:
            return 1 + extras
        w = contract(w)


def corpus(atoms, max_leaves):
    by_size = {1: atoms}
    for n in range(2, max_leaves+1):
        by_size[n] = [(s, t) for i in range(1, n)
                      for s in by_size[i] for t in by_size[n-i]]
    return [w for layer in by_size.values() for w in layer]


def check(words, bound):
    facts = {}
    steps = rank_cases = yes = shared = cycles = largest = 0
    for w in words:
        facts[w] = reachable(w, bound)
        assert rank(w) == exposed(w)
        rank_cases += 1
        for t in reductions(w):
            assert equal(w, t) and equal(t, w)
            assert rank(t) == exposed(t) == rank(w)
            steps += 1
            rank_cases += 1
    for x, y in product(words, repeat=2):
        result, count, cycle = compare(x, y)
        largest = max(largest, count)
        cycles += cycle
        yes += result
        if not facts[x].isdisjoint(facts[y]):
            shared += 1
            assert result, (x, y)
    return dict(words=len(words), ordered_pairs=len(words)**2, accepted=yes,
                witnessed=shared, accepted_without_witness=yes-shared,
                witness_steps_per_side=bound, contractions=steps, ranks=rank_cases,
                largest_graph=largest, cyclic=cycles)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    d = I, I
    p, q, l, r = map(Atom, [I, d, (d, I), (I, d)])
    # Different heads, identical one-step result. Bare versus partial state.
    u, v = ((p, q), (p, p)), ((q, q), p)
    assert contract(u) == contract(v) and equal(u, v)
    assert not equal(((p, q), p), v)
    # Direct self-state, even though the two different words are equal.
    s = ((l, l), l)
    assert contract(s) == (((l, l), s), l) and equal(s, contract(s))
    # Two distinct bare atoms and two depth-two shapes. Different pure
    # call heads already preclude equality. The second test returns to itself.
    a, b = Atom(((I, (d, I)), I)), Atom(((I, (d, d)), I))
    x, y = substitute(a.update, a), substitute(b.update, b)
    verdict, size, cycle = compare(x, y)
    assert not verdict and cycle
    # Force nontrivial common factors on non-bare bases in the spine loop.
    k = Atom((d, d))
    for h in (l, r):
        z = (h, p)
        left = ((k, p), z)
        right = ((q, p), (z, z))
        assert contract(left) == contract(right) and equal(left, right)
        assert not equal(left, ((q, p), z))
        assert not equal(((l, p), z), ((r, p), z))
    # An empty fork, a foreign leaf and a malformed word are outside the domain.
    for bad in (lambda: Atom(()), lambda: Atom((I, 1)), lambda: equal(p, (p,))):
        try:
            bad()
        except ValueError:
            continue
        raise AssertionError("out-of-grammar input")
    mixed = check(corpus([p, l, r], 4), 2)
    pure = check(corpus([l], 7), 2)
    assert (mixed["words"], mixed["contractions"], mixed["witnessed"]) == (471, 351, 501)
    assert (pure["words"], pure["contractions"], pure["witnessed"]) == (197, 286, 203)
    assert mixed["accepted_without_witness"] == pure["accepted_without_witness"] == 0
    print(json.dumps(dict(status="PASS", summary="Finite contraction and graph checks",
                          mixed=mixed, pure=pure, cycle_vertices=size), sort_keys=True))


if __name__ == "__main__":
    main()
