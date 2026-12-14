"""Cost search in a larger graph, without using the score formulas."""
from functools import cache
from heapq import heappop, heappush

from address import cost
from brief import shape
from exits import marked, source
from layer import check, evaluate, j, n, node, pref, strip


def search(b, ground, table, f, stats):
    """Rebuild one layer at a time, retaining literal applications and calls."""
    z = node("parameter")

    def mul(x, y):
        (s, p), (t, q) = shape(x), shape(y)
        if s and not p:
            return pref(y)
        if s and t:
            k = (b.special if p == 1 and not q else
                 2 if p == 1 and b.d == 1 else 1)
            return pref(node("K", p, q), k)
        if s:
            return pref(node("U", p-1, q, strip(y)[1]))
        if p and t:
            return node("C", p, q, strip(x)[1])
        # In the two-nonstack product only keep the operand spine.
        return j(strip(x)[1], node("delay", p, strip(y)[1]))

    @cache
    def layer(x, y, outer=False):
        v = evaluate(b.a, x, y, mul, lambda _: z)
        if outer:
            v = mul(x, v)
        found = set()
        todo = [("", v)]
        while todo:
            w, term = todo.pop()
            u = strip(term)[1]
            k, a = u.kind, u.args
            if k in ("K", "U", "C"):
                found.add((w, (k, a[0], a[1])))
                if k == "U":
                    todo.append((w+"L"*(b.d*(a[0]+1)), a[2]))
                if k == "C":
                    todo.append((w+"L", a[2]))
            elif k == "J":
                todo.extend(((w+"L", a[0]), (w+"R", a[1])))
            elif k == "delay":
                todo.append((w+"L"*(b.d*a[0]), a[1]))
        return found

    def edges(key):
        k, p, q = key
        if k == "K":
            yield from layer(n(p-1), n(q), True)
        elif k == "C":
            for w, dest in layer(pref(z, p-1), n(q)):
                yield "R"+"L"*((p-1)*b.d)+w, dest
        else:
            check(k == "U")
            for i in range(p+1):
                for w, dest in layer(n(i), pref(z, q) if i == p else z):
                    yield "L"*(i*b.d)+w, dest

    def weight(key):
        k, p, q = key
        if ground:
            return {"K": max(p-1, q), "U": p, "C": q}[k]
        return {"K": 0, "U": q, "C": p}[k]

    def paths(start, dest):
        queue = [((0, 0), "", start)]
        seen = {}
        words = set()
        while queue:
            d, w, key = heappop(queue)
            if dest in seen and d > seen[dest][0]:
                break
            best, found = seen.setdefault(key, (d, set()))
            if best < d or w in found:
                continue
            found.add(w)
            if key == dest:
                words.add(w)
                continue
            check(len(seen) <= 20000, "graph cap", b.a)
            stats["expanded"] += 1
            for label, u in edges(key):
                if marked(u, ground) and u != dest:
                    continue
                if weight(u) < weight(dest):
                    continue
                heappush(queue, (cost(w+label), w+label, u))
        check(words, b.a, dest)
        return words

    (a, _), (c, _) = table
    target = source(ground, 0, f+c)
    result = [paths(source(ground, i, level), target)
              for i, level in enumerate((f+c-a, f))]
    layer.cache_clear()
    node.cache_clear()
    return result
