"""E007. Check C020 by explicit word witnesses and direct negative conditions."""
from itertools import product
import json
from pathlib import Path
from random import Random
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "closed_binders"))
from check_binders import steps

from blocks import Atom, Table, facts, forbidden
from examples import A, C, D, G, H, I, J, K, P, growing, obstruction, projections, recursive


def spine(w):
    args = []
    while isinstance(w, tuple):
        w, arg = w
        args.append(arg)
    return w, args[::-1]


def move(w):
    """Read one saturated head from the actual word. Keep trailing arguments."""
    head, args = spine(w)
    if not isinstance(head, Atom) or len(args) < head.arity:
        return None

    def replace(body):
        if body == "x":
            return args[0]
        if body == "y":
            return args[1]
        return replace(body[0]), replace(body[1])

    result = replace(head.body)
    for arg in args[head.arity:]:
        result = result, arg
    return result


def raised(t):
    if isinstance(t, tuple):
        return raised(t[0]), raised(t[1])
    return t if isinstance(t, Atom) else t+1


def read(t, table):
    if isinstance(t, tuple):
        return table.rows[read(t[0], table)][read(t[1], table)]
    if isinstance(t, Atom):
        return table.atoms[t]
    if t < len(table.prefix):
        return table.prefix[t]
    j = t - len(table.prefix)
    while j >= len(table.cycle):
        j -= len(table.cycle)
    return table.cycle[j]


def witnesses(table):
    """Materialize word trees. No calls to the verifier or its evaluator."""
    words = {}
    split = {}
    probes = {}
    heads = {}
    moves = {}
    variables = set()

    def add(w):
        h, args = spine(w)
        tag = h.arity-len(args) if isinstance(h, Atom) and len(args) < h.arity else 0
        key = read(w, table), read(raised(w), table), tag
        words.setdefault(key, w)

    for i in range(len(table.prefix) + 2*len(table.cycle) + 1):
        add(i)
        variables.add(read(i, table))
    for a in table.atoms:
        add(a)
    while True:
        before = len(words)
        for x, y in product(words.values(), repeat=2):
            add((x, y))
        if len(words) == before:
            break

    reps = {}
    for (p, _, tag), w in words.items():
        reps.setdefault(p, w)
        target = read((raised(w), 0), table)
        probes.setdefault(p, set()).add((target, tag > 0))
        heads[p] = set()
        split[p] = []
    for (p, x), (q, y) in product(reps.items(), repeat=2):
        split[read((x, y), table)].append((p, q))

    def remember(w):
        result = move(w)
        assert result is not None
        p, q = read(w, table), read(result, table)
        moves.setdefault((p, q), w)
        heads[p].add(q)

    for a in table.atoms:
        for x in reps.values():
            if a.arity == 1:
                remember((a, x))
            else:
                for y in reps.values():
                    remember(((a, x), y))
    while True:
        before = len(moves)
        for w, arg in product(moves.values(), reps.values()):
            remember((w, arg))
        if len(moves) == before:
            break

    def valid(pair, bad):
        x, y = pair
        if x == y and x in variables:
            return False
        for x1, x2 in split[x]:
            for y1, y2 in split[y]:
                if (x1, y1) not in bad and (x2, y2) not in bad:
                    return False
        if any((p, y) not in bad for p in heads[x]):
            return False
        if any((x, q) not in bad for q in heads[y]):
            return False
        for (p, r), (q, s) in product(probes[x], probes[y]):
            if (r or s) and (p, q) not in bad:
                return False
        return True

    pairs = list(product(reps, repeat=2))
    # Start at all pairs and delete violations. For tiny tables also
    # enumerate every possible relation, with no fixed point computation.
    bad = set(pairs)
    while True:
        trimmed = {pair for pair in bad if valid(pair, bad)}
        if trimmed == bad:
            break
        bad = trimmed

    count = 0
    if len(reps) <= 3:
        union = set()
        for bits in product([False, True], repeat=len(pairs)):
            candidate = {p for p, bit in zip(pairs, bits) if bit}
            if all(valid(pair, candidate) for pair in candidate):
                union.update(candidate)
            count += 1
        assert union == bad
    return set(words), set(moves), bad, count


def term(w):
    """Independent ordinary de Bruijn syntax of the lambda translation."""
    if isinstance(w, tuple):
        return term(w[0]), term(w[1])
    if isinstance(w, int):
        return w

    def body(t):
        if isinstance(t, tuple):
            return body(t[0]), body(t[1])
        return w.arity-1 if t == "x" else 0

    b = body(w.body)
    return (b,) if w.arity == 1 else ((b,),)


def check_reducts(table, bad):
    leaves = [*table.atoms, 0, 1]
    words = leaves + list(product(leaves, repeat=2))
    for x, y, z in product(leaves, repeat=3):
        words.extend([((x, y), z), (x, (y, z))])
    ancestors = {}
    counts = dict(words=len(words), beta=0, eta=0, head=0, common=0)
    for w in words:
        color = read(w, table)
        assert table.value(w) == color
        t = term(w)
        reducts = {t}
        for _ in range(2):
            new = set()
            for u in reducts:
                for rule, v in steps(u):
                    counts[rule] += 1
                    new.add(v)
            for v in reducts:
                ancestors.setdefault(v, set()).add(color)
            reducts = new
        for v in reducts:
            ancestors.setdefault(v, set()).add(color)
        if (target := move(w)) is not None:
            # Contract the saturated head. In these examples the body has
            # no lambdas, so the first step on each spine is the head beta.
            for _ in range(spine(w)[0].arity):
                rule, t = next(steps(t))
                assert rule == "beta"
            assert t == term(target)
            counts["head"] += 1
    for group in ancestors.values():
        for p, q in product(group, repeat=2):
            assert (p, q) not in bad
            counts["common"] += 1
    return counts


def check(table, cases):
    triples, moves, bad, _ = witnesses(table)
    assert (triples, moves) == facts(table)
    assert bad == forbidden(table)
    answers = {}
    for name, left, right, verdict in cases:
        answer = (read(left, table), read(right, table)) in bad
        assert answer == verdict, name
        answers[name] = "UNEQUAL" if answer else "UNKNOWN"
    return dict(states=len(table.rows), triples=len(triples), moves=len(moves),
                forbidden=len(bad), queries=answers, direct=check_reducts(table, bad))


def small_tables():
    rng = Random(7)
    stats = dict(tables=0, relations=0, triples=0, moves=0)
    for n, count in [(1, 1), (2, 16), (3, 32)]:
        for k in range(count):
            rows = [(k >> i) & 1 if n == 2 else rng.randrange(n) for i in range(n*n)]
            for j in range(4):
                atoms = {a: rng.randrange(n) for a in (I, P, K, J, G, H)} if j else {}
                prefix = [rng.randrange(n) for _ in range(j)]
                cycle = [rng.randrange(n) for _ in range(1+k%3)]
                t = Table(n, atoms, prefix, cycle, lambda x, y: rows[n*x+y])
                triples, moves, bad, checked = witnesses(t)
                assert (triples, moves) == facts(t) and bad == forbidden(t)
                stats["tables"] += 1
                stats["relations"] += checked
                stats["triples"] += len(triples)
                stats["moves"] += len(moves)
    return stats


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    growth = growing()
    assert read(((P, P), P), growth) == read((P, P), growth)
    output = {
        "small": small_tables(),
        "growing": check(growth, [
            ("P vs D", P, D, True),
            ("P P vs D D", (P, P), (D, D), True),
            ("P P vs P P P", (P, P), ((P, P), P), False),
        ]),
    }
    for cutoff in [0, 1]:
        output[f"projection_{cutoff}"] = check(projections(cutoff), [
            ("K vs J", K, J, bool(cutoff)),
            ("A vs I by eta", A, I, False),
        ])
    for cutoff in [0, 2]:
        output[f"obstruction_{cutoff}"] = check(obstruction(cutoff), [
            ("C K vs K K", (C, K), (K, K), False),
        ])
    for a in [G, H]:
        r = (a, a)
        t = recursive(a == H)
        k1 = (K, K)
        assert read((k1, k1), t) == read(K, t)
        output["synchronized" if a == H else "asynchronous"] = check(t, [
            ("K vs K K", K, k1, True),
            ("R K vs R I", (r, K), (r, I), True),
            ("R K vs R (K K)", (r, K), (r, k1), a == H),
            ("R K vs R ((K K) (K K))", (r, K), (r, (k1, k1)), False),
            ("R K vs its head step", (r, K), move((r, K)), False),
        ])
    output.update(status="PASS", summary="Finite checks only")
    print(json.dumps(output, sort_keys=True))


if __name__ == "__main__":
    main()
