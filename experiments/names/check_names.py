"""E008. Test the symbolic verifier by expanding small finite pools of names."""

from collections import defaultdict
from functools import cache
from itertools import product
import json

from names import Atom, Program, facts, forbidden, pattern
from controls import constant_names, projections
from examples import C, D, G, H, I, K, P, growing, recursive
from check_states import move, spine


def canonical(x, y):
    """Independent pair numbering in order of first appearance."""
    letters = list(dict.fromkeys(x[1]+y[1]))
    return tuple((tag, tuple(letters.index(i) for i in xs)) for tag, xs in (x, y))


def concrete(program):
    """Read actual word witnesses on 4b symbols. Delete invalid negative pairs."""
    pool = range(4*max(program.widths.values()))

    @cache
    def read(w):
        if isinstance(w, Atom):
            return program.atoms[w], ()
        if isinstance(w, int):
            return "v", (w,)
        x, y = map(read, w)
        label, slots = program.rules[canonical(x, y)]
        letters = list(dict.fromkeys(x[1]+y[1]))
        return label, tuple(letters[k] for k in slots)

    words, evidence = {}, {}

    def remember(w):
        s = read(w)
        head, args = spine(w)
        d = max(0, head.arity-len(args)) if isinstance(head, Atom) else 0
        evidence.setdefault((s, d), w)
        words.setdefault(s, w)

    for w in [*pool, *program.atoms]:
        remember(w)
    while True:
        # The same state can have both a bare binary and an unready
        # witness. Keep each readiness class when forming applications.
        size = len(evidence)
        for x, y in product(evidence.values(), words.values()):
            remember((x, y))
        if len(evidence) == size:
            break

    split, heads = defaultdict(list), defaultdict(set)
    for (s, x), (t, y) in product(words.items(), repeat=2):
        split[read((x, y))].append((s, t))
        assert read((x, y)) == program.apply(s, t)
    moves = {}

    def record(w):
        target = move(w)
        assert target is not None
        x, y = read(w), read(target)
        moves.setdefault((x, y), w)
        heads[x].add(y)

    for a in program.atoms:
        for w in words.values():
            if a.arity == 1:
                record((a, w))
            else:
                for u in words.values():
                    record(((a, w), u))
    while True:
        size = len(moves)
        for w, u in product(moves.values(), words.values()):
            record((w, u))
        if len(moves) == size:
            break

    ready = {s for s, d in evidence if d}
    probes = defaultdict(set)
    for x, y in product(words, repeat=2):
        if x not in ready and y not in ready:
            continue
        for i in pool:
            if i not in x[1]+y[1]:
                # This name is fresh for the stored slots. The resulting
                # pattern must agree with a name fresh for both entire words.
                u, v = read((words[x], i)), read((words[y], i))
                z = len(pool)
                assert canonical(u, v) == canonical(read((words[x], z)), read((words[y], z)))
                probes[x, y].add((u, v))

    def valid(x, y, bad):
        if x == y and x[0] == "v":
            return False
        if any((z, y) not in bad for z in heads[x]):
            return False
        if any((x, z) not in bad for z in heads[y]):
            return False
        if not probes[x, y] <= bad:
            return False
        for p, q in split[x]:
            for u, v in split[y]:
                if (p, u) not in bad and (q, v) not in bad:
                    return False
        return True

    bad = set(product(words, repeat=2))
    while True:
        keep = {(x, y) for x, y in bad if valid(x, y, bad)}
        if keep == bad:
            break
        bad = keep

    symbolic = forbidden(program)
    tags, steps = facts(program)
    assert {(s[0], d) for s, d in evidence} == tags
    assert {canonical(x, y) for x, y in moves} == steps
    assert {canonical(x, y) for x, y in bad} == symbolic
    for x, y in product(words, repeat=2):
        assert ((x, y) in bad) == (canonical(x, y) in symbolic)
    return symbolic, dict(width=len(pool)//4, tags=len(program.widths),
                          states=len(words), steps=len(steps), forbidden=len(symbolic),
                          concrete_pairs=len(words)**2, concrete_moves=len(moves))


def check(program, cases):
    bad, stats = concrete(program)
    for s, t, expected in cases:
        x, y = program.read(s), program.read(t)
        assert (pattern(x, y) in bad) == expected, (s, t)
    stats["queries"] = len(cases)
    return stats


def two_slots():
    """Distinguish coincidences. A K step can expose the second stored name."""
    def rule(p, q):
        if p[0] == q[0] == "v":
            if p == q:
                return "equal", p[1]
            return "both", p[1]+q[1]
        if p[0] == "both" and q[0] == "both":
            if p[1][0] == q[1][1]:
                return "equal", q[1][:1]
            return "both", (q[1][1], p[1][0])
        if p[0] == "K" and q[0] == "both":
            return "partial", q[1][:1]
        if p[0] == "partial" and q[0] == "v":
            return "applied", p[1]
        return "other", ()
    return Program({"v": 1, "equal": 1, "both": 2, "other": 0, "K": 0,
                    "partial": 1, "applied": 1}, {K: "K", I: "other"}, rule)


def main():
    if not __debug__:
        raise RuntimeError("assertions required")
    out = {}
    cases = [((C, K), (K, K), True), (C, K, True)]
    for i, j in product([0, 1, 3, 83, 10**6], repeat=2):
        cases.extend([((K, i), (K, j), i != j),
                      (((C, K), i), (K, (K, i)), False),
                      (((K, i), j), i, False),
                      (((K, K), i), K, False)])
    out["projections"] = check(projections(), cases)
    out["growing"] = check(constant_names(growing()), [
        ((P, P), (D, D), True), (((P, P), P), (D, D), True),
        ((P, P), ((P, P), P), False)])
    for a in (G, H):
        r, k = (a, a), (K, K)
        out["synchronized" if a == H else "asynchronous"] = check(
            constant_names(recursive(a == H)), [
                ((r, K), (r, I), True),
                ((r, K), (r, k), a == H),
                ((r, K), (r, (k, k)), False),
                ((r, K), move((r, K)), False)])
    out["two_slots"] = check(two_slots(), [
        ((0, 1), (1, 0), True), ((5, 5), (5, 7), True),
        ((2, 9), (2, 9), False), (((K, (0, 1)), 2), (0, 1), False)])
    assert (("applied", (0,)), ("both", (0, 1))) in facts(two_slots())[1]
    # Some reachable tags have all three readiness classes. A discarded
    # slot can reappear on the target side of a head step.
    collapsed = Program({"v": 1, "t": 0}, {I: "t", K: "t", C: "t"},
                        lambda p, q: ("t", ()))
    out["collisions"] = check(collapsed, [(((K, 4), 5), 4, False)])
    assert {d for tag, d in facts(collapsed)[0] if tag == "t"} == {0, 1, 2}
    assert (("t", ()), ("v", (0,))) in facts(collapsed)[1]
    for outputs in [(0, 0), (0, 2)]:
        try:
            Program({"v": 1, "out": 2}, {}, lambda p, q: ("out", outputs))
        except ValueError:
            continue
        raise AssertionError("invalid assignment accepted")
    out.update(status="PASS", summary="Finite checks only")
    print(json.dumps(out, sort_keys=True))


if __name__ == "__main__":
    main()
