"""Small, explicitly specified finite tables for unbounded comparisons."""

from blocks import Atom, Table

I = Atom(1, "x")
A = Atom(2, ("x", "y"))
C = Atom(2, ("x", ("x", "y")))
D = Atom(1, ("x", "x"))
P = Atom(1, (("x", "x"), "x"))
K = Atom(2, "x")
J = Atom(2, "y")
G = Atom(2, (("x", "x"), ("y", "y")))
H = Atom(2, (G.body, "x"))


def patterns(atoms, cutoff, terms, extra):
    """Recognize listed subterms with given extra transitions and one default."""
    ids = {}

    def add(t):
        if t not in ids:
            if isinstance(t, tuple):
                add(t[0])
                add(t[1])
            ids[t] = len(ids)

    for t in [*atoms, *range(cutoff+1), *terms]:
        add(t)
    dot = {(ids[t[0]], ids[t[1]]): s for t, s in ids.items() if isinstance(t, tuple)}
    for f, x, y in extra:
        key = ids[f], ids[x]
        assert key not in dot
        dot[key] = ids[y]
    return Table(len(ids)+1, {a: ids[a] for a in atoms},
                 [ids[i] for i in range(cutoff)], [ids[cutoff]],
                 lambda i, j: dot.get((i, j), len(ids)))


def growing():
    words = [(P, P), (D, D), (P, 0), (D, 0), ((0, 0), 0)]
    return patterns([P, D], 0, words, [((P, P), P, (P, P))])


def projections(cutoff):
    # Here identifying all indices loses the distinction between the outputs.
    words = [((a, i), 0) for a in (K, J) for i in range(cutoff+1)]
    return patterns([K, J, A, I], cutoff, words, [])


def obstruction(cutoff):
    words = [(C, K), (K, K)]
    for i in range(cutoff+1):
        words.extend([((C, K), i), ((K, K), i), ((K, i), 0), ((K, (K, i)), 0)])
    return patterns([C, K], cutoff, words, [])


def recursive(synchronized):
    a = H if synchronized else G
    k1 = K, K
    r = a, a
    words = [(r, K), (r, k1), (r, I)]
    rules = [(k1, k1, K), (I, I, I)]
    if synchronized:
        rules.extend([((r, K), H, (r, k1)), ((r, k1), H, (r, K)),
                      ((r, I), H, (r, I))])
    # Pattern leaf 0 here represents every variable.
    for f in [0, K, k1, I]:
        for _ in range(4):
            f = f, 0
            words.append(f)
    if synchronized:
        raw = (H, 0), 0
        expanded = ((0, 0), (0, 0)), 0
        words.extend([(raw, 0), (expanded, 0)])
    return patterns([a, K, I], 0, words, rules)
