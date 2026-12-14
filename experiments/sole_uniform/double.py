"""Finite controls on the two periodic stream tests, with no stack operands."""
from collections import Counter
from functools import cache
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from layer import Node, check, j, node, pref, strip


def case(chain, alpha, w, stats):
    m = len(chain)
    N = m + 2
    pure = alpha == w == "y" and "x" not in chain
    stats["pure" if pure else alpha] += 1

    def o(i):
        return node("o", i % N)

    def E(i, h):
        return node("E", i % N, h % N)

    def free(i, k, r):
        return node("label", i % N, k, r)

    def square(v):
        if v.kind == "o":
            return E(v.args[0], v.args[0])
        k, r = strip(v)
        return node("S", k, r) if k else j(v, v)

    # Actual applications. Compute all chain products, including inner
    # stream calls, without using any information about their position.
    def V(x, y):
        t = j(square(x if alpha == "x" else y), x if w == "x" else y)
        for l in reversed(chain):
            t = mul(x if l == "x" else y, t)
        return t

    def A(x, y):
        return mul(y, V(x, y))

    @cache
    def mul(x, y):
        if x.kind == "o":
            i, = x.args
            if y.kind == "o":
                return E(i, y.args[0])
            k, r = strip(y)
            return free(i, k, r) if k else W(i, r)
        p, u = strip(x)
        for l in reversed(range(p)):
            y = A(pref(u, l), y)
        return j(u, y)

    @cache
    def expose(v):
        if v.kind == "E":
            i, h = v.args
            return mul(o(i-1), A(o(i-1), o(h)))
        if v.kind == "S":
            k, r = v.args
            return mul(pref(r, k), pref(r, k))
        return v

    @cache
    def eq(x, y):
        if x == y:
            return True
        l, r = expose(x), expose(y)
        if l.kind != r.kind:
            return False
        return all(eq(a, b) if isinstance(a, Node) else a == b
                   for a, b in zip(l.args, r.args))

    @cache
    def marked(v):
        return v.kind in ("E", "o", "label") or any(
            marked(a) for a in v.args if isinstance(a, Node))

    @cache
    def rank(v):
        if not marked(v):
            return 0
        t = expose(v)
        return 1 + rank(t.args[0]) if t.kind == "J" else 0

    @cache
    def bound(v):
        own = v.args[0] if v.kind in ("s", "S") else 0
        return max([own] + [bound(a) for a in v.args if isinstance(a, Node)])

    def c(r):
        if chain:
            return 0 if chain[0] == "x" else 1 + rank(r)
        return 1 + rank(E(0, 0) if alpha == "x" else square(r))

    # The proposed template uses raw labels and a single special test.
    @cache
    def C(i, k, r, raw=False):
        e = E(i, i)
        v = pref(r, k)
        t = j(e if alpha == "x" else square(v), o(i) if w == "x" else v)
        for d, l in enumerate(reversed(chain)):
            if l == "y":
                t = mul(v, t)
                continue
            if not raw and d == 0 and alpha == "x" and w == "y" and k == 0:
                h = rank(r) - c(e)
                if h >= 0 and marked(r) and eq(r, U(i, h, e, True)):
                    t = free(i+1, h, e)
                    continue
            t = free(i, 0, t)
        return t

    @cache
    def U(i, k, r, raw=False):
        return mul(pref(r, k), C(i, k, r, raw)).args[1]

    @cache
    def W(i, v):
        t = expose(v)
        if t.kind == "J":
            r, u = t.args
            if u.kind not in ("s", "o") and (pure or marked(u)):
                ks = range(bound(v)+1) if pure else [rank(u)-c(r)]
                matches = [k for k in ks if k >= 0 and eq(u, U(i, k, r))]
                if matches:
                    check(len(matches) == 1)
                    k, = matches
                    return free(i+1, k, r) if k else W((i+1) % N, r)
        return free(i, 0, v)

    def delta(s):
        for d in range(500):
            if s.kind == "s":
                return d, s.args[0]
            t = expose(s)
            check(t.kind == "J")
            s = t.args[1]
        raise AssertionError("unresolved right path")

    z = node("z")
    for i in range(N):
        e = E(i, i)
        for h in range(N):
            t = E(i, h)
            p = expose(t)
            check(p.kind == "label" and p.args[:2] == ((i-1) % N, 0))
            for _ in range(N):
                check(p.kind == "label" and p.args[1] == 0)
                p = p.args[2]
            b = i-1 if alpha == "x" else h
            check(p.kind == "J" and p.args[0] == E(b, b))
            stats["E_paths"] += 1
        bases = [z, j(z, z), e, expose(e), j(e, z), j(z, e),
                 j(e, o(i)), square(pref(e)), square(pref(z, 2))]
        if alpha == "x" and w == "y" and chain and chain[-1] == "x":
            for h in range(3):
                r = U(i, h, e, True)
                check(eq(W(i, j(e, r)), free(i+1, h, e)))
                check(not eq(C(i, 0, r), C(i, 0, r, True)))
                bases.append(r)
                stats["forced_corrections"] += 1
        for r, k in product(bases, range(3)):
            v = pref(r, k)
            check(eq(C(i, k, r), V(o(i), v)), chain, alpha, w, i, k)
            check(eq(mul(o(i+1), v), mul(o(i), A(o(i), v))))
            stats["stream_laws"] += 1
            if pure:
                if k:
                    check(delta(A(z, v)) == (N*(1+(m+1)*k), k))
                    stats["delta_paths"] += 1
            else:
                check(rank(U(i, k, r)) == k+c(r))
                stats["marked_ranks"] += 1
            if k == 0:
                t = A(o(i), v)
                check(eq(mul(o(i-1), A(o(i-1), t)), mul(o(i+1), v)))
                stats["successive_trims"] += 1
    stats["max_nodes"] = max(stats["max_nodes"], node.cache_info().currsize)
    node.cache_clear()


def main():
    stats = Counter()
    for m in range(4):
        for chain in product("xy", repeat=m):
            for alpha, w in product("xy", repeat=2):
                case(chain, alpha, w, stats)
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("double.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
