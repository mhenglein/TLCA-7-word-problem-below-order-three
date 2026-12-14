"""Check forced direction words, first terminals and cases of exact agreement."""
from collections import Counter
from pathlib import Path
import hashlib
import json
import sys
from both import jumps, offsets
from check import power, require
from spacing import Lazy, enter, entries, examples, spaces


def blocks(d, n, ops):
    row = [0]
    for k, t in ops:
        if k == 1:
            row.append(d*(n+t))
        else:
            row[-1] += 1 if k == 2 else d*t
    return row


def lists(i, d, c, r, ex, fx):
    head, *E = blocks(d, i+r-c, ex)
    fst, *rest = blocks(d, i-1, fx)
    return head, E, [d*i-2, d*i+fst, *rest]


def coincident():
    x, y = "xy"
    for q in (1, 2, 3):
        for r in (1, 2):
            a, b, g, t = jumps(q+r, q, r, 0)
            for m in range(3):
                inside, slot = b, t
                for _ in range(m):
                    inside = power(x, q-1, y), (inside, x)
                    slot = x, (slot, y)
                for k in (0, 1):
                    if k:
                        inside, slot = (inside, x), (slot, y)
                    def build(operand):
                        w = power(x, q, y), operand
                        return power(x, q-1, y), (((w, x), x), x)
                    yield (slot, a, g, build(inside)), True
                    yield (slot, a, g, (y, build(inside))), True
                    yield (slot, a, g, build((inside, x))), False


def directions(seq, unary):
    return "".join(("R" if unary else "") + "L"*n for n in seq)


def path(e, start, seq, unary, z, counts, source=False):
    w = start
    log = []
    for ch in directions(seq, unary):
        tag = e.nodes[w][0]
        require(tag not in ("s", "n") and w != z, tag, seq, unary)
        require(tag != "K" or (source and not log and not unary))
        if unary:
            require((ch == "R") == (e.walk(w, "L") == z), e.tails, e.nodes[w])
        w = e.walk(w, ch)
        log.append(e.log[-1])
    counts["unary_choices" if unary else "ground_choices"] += len(log)
    return w, log


def check(e, i, c, r, ex, fx, same, counts):
    d, j = e.d, i+r-c
    head, E, D = lists(i, d, c, r, ex[1], fx[1])
    require((E[-len(D):] == D) == same)
    z = e.node("K", 53, 59)
    for unary in (False, True):
        k = e.node("Z", i-1, z) if unary else e.node("K", i, 0)
        goal = e.node("Z", i+r-1, z) if unary else e.node("K", i+r, 0)
        f_end, f_log = path(e, k, D, unary, z, counts, True)
        require(f_end == goal, e.tails, D, i, e.nodes[f_end])
        a = enter(e, i, j, ex[0], unary, False, z, counts)
        a = e.walk(a, "L"*head)
        a_end, a_log = path(e, a, E, unary, z, counts)
        require(a_end == goal, e.tails, E, i, e.nodes[a_end])
        counts["walk_pairs"] += 1
        if same:
            tail = a_log[-len(f_log):]
            require([s[0] for s in tail] == [s[0] for s in f_log])
            offset = d*(i-1)+int(unary)
            require(tail[offset][2] == (0, "n", (0,)), tail[offset])
            p, tag, _ = f_log[offset][2]
            require(tag != "n", e.tails, f_log[offset])
            if e.tails[-1][0] == "y":
                require(p > 0)
            counts["rigid_siblings"] += int(p == 0)
            counts["same_word_distinct_children"] += 1
        e.log.clear()


def main():
    counts = Counter()
    cases = [(args, False) for args, old in examples() if old not in ("syntax", "terminal")]
    cases.extend(coincident())
    for args, same in cases:
        e = Lazy(args)
        eps, c, a, r, g = offsets(e)
        if not c:
            continue
        require(eps and r > 0 and a == c+g-r > 0, args, c, a, r, g)
        ex, = entries(args, r, c, False)
        fx, = entries(args, r, c, True)
        prev = all(spaces(e.d, f, ops, c, r, F) == "pass"
                   for F, (f, ops) in enumerate((ex, fx)))
        counts["letters"] += 1
        if fx[0] != 2:
            require(not same)
            counts["no_second_selection"] += 1
            for i in (5, 15, 22):
                w = e.node("K", i, 0)
                w = e.walk(w, "L")
                for _ in range(5_000):
                    if e.nodes[w][0] == "K":
                        break
                    w = e.walk(w, "L")
                else:
                    raise RuntimeError("first literal unknown within 5,000 steps")
                require(w != e.node("K", i+r, 0), args, i)
                counts["other_first_literals"] += 1
        else:
            head, E, D = lists(0, e.d, c, r, ex[1], fx[1])
            require((E[-len(D):] == D) == same, args, E, D)
            counts["list_agrees" if same else "list_differs"] += 1
            for i in (5, 15, 22):
                check(e, i, c, r, ex, fx, same, counts)
        require(not same or not prev)
        if not same:
            counts["pass"] += 1
            if not prev:
                counts["new_pass"] += 1
        counts["peak_DAG"] = max(counts["peak_DAG"], len(e.nodes))
        e.clear()
    src = (Path(__file__).with_name(n) for n in ("suffix.py", "spacing.py", "both.py",
                                                "nested.py", "diagonal.py", "check.py", "local.py"))
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest() for p in src},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
