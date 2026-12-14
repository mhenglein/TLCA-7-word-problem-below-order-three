"""Find an explicit mismatch address, then replay it in the other presentation."""
from collections import Counter, deque
from hashlib import sha256
import json
from pathlib import Path
import sys

from duo import cases, minimum, placements
from final_y import eligible
from layer import check, evaluate, j, n, node, pref, product, spine, strip
from second_run import calc, system
from spaced import whole


def signature(t):
    if t.kind == "n":
        return "stack", t.args[0]
    i, u = strip(t)
    return ("inert" if u.kind == "z" else "value"), i


def advance(expose, v, c):
    children = expose(strip(v)[1])
    check(children is not None)
    return children[c == "F"]


def traverse(expose, t, u, word):
    for i, edge in enumerate(word):
        if signature(t) != signature(u):
            return word[:i]
        if signature(t)[0] != "value":
            return None
        t = advance(expose, t, edge)
        u = advance(expose, u, edge)
    return word if signature(t) != signature(u) else None


def probes(v, idx):
    for i in idx:
        if not i:
            continue
        _, ys = minimum(list(placements(v, "y", i, None)))
        for y, _ in ys:
            yield "FL"+"F"*i+y
            yield "L"+"F"*i+y
            yield "FFF"+"L"+"F"*i+y


def has_x(t):
    return t == "x" or (t != "y" and (has_x(t[0]) or has_x(t[1])))


def first_x(t, x, k):
    # Part 5. Follow the first x from a stack end to a high action.
    # Syntactic high chains are y^s x when k=0, just x otherwise.
    def high(u):
        while not k and isinstance(u, tuple) and u[0] == "y":
            u = u[1]
        return u == "x"

    path = "L"*(2*k+1)
    while not high(t):
        a, b = t
        if high(a):
            break
        if has_x(a):
            path += "L"
            t = a
            continue
        op = calc(a, x, n(k))
        if op.kind == "n":
            s = op.args[0]
        else:
            s = strip(op)[0]
            path += "F"
        if high(b):
            return path+"L"*max(0, 2*s-1)
        path += "L"*(2*s)
        t = b
    return path


def signals(v, i, x, indices):
    ground = x.kind == "n"
    paths = list(dict.fromkeys(first_x(v, x, k) for k in indices))
    for path in paths:
        yield path
    for b in (i-2, 2, 1, i//2):
        if ground:
            _, ys = minimum(list(placements(v, "y", b, None)))
            _, xs = minimum(list(placements(v, "x", b, ys[0][0])))
            ends = [w for w, _ in xs]
        else:
            ends = list(eligible(v, b, False))
        for path in paths:
            for w in ends:
                yield path+("" if ground else "F")+"L"*(2*b+1)+"F"+w


def search(expose, a, b, words, traces, stats):
    # Right-orbit tests first, then scan down long left walks.
    for word in words:
        witness = traverse(expose, a, b, word)
        if witness is not None:
            stats["orbit"] += 1
            return witness
    for word in traces:
        witness = traverse(expose, a, b, word)
        if witness is not None:
            stats["first_x"] += 1
            return witness
    queue = deque([(a, b, "")])
    seen = set()
    while queue and len(seen) < 8000:
        t, u, path = queue.popleft()
        for _ in range(180):
            if signature(t) != signature(u):
                stats["spine"] += 1
                return path
            if t is u or signature(t)[0] != "value" or (t, u) in seen:
                break
            seen.add((t, u))
            l, r = expose(strip(t)[1])
            x, y = expose(strip(u)[1])
            queue.append((r, y, path+"F"))
            t, u, path = l, x, path+"L"
    return None


def run(v, i, stats, digest):
    a = spine((v, "y"))
    z = node("z")
    idx = (0, 1, 2, i-1, i, i+1)
    for x in (n(i), pref(z, i), pref(j(z, pref(z, i+1)), i)):
        expose = system(a, 100000, 100000, True)
        actual = whole(a)
        p = [calc(a, x, n(k)) for k in idx]
        q = [evaluate(a, x, n(k), product) for k in idx]
        for left in range(len(idx)):
            for right in range(left, len(idx)):
                u, w = p[right], q[right]
                if left == right:
                    u = calc(a, x, expose(u)[1])
                    w = evaluate(a, x, actual(w)[1], product)
                tests = probes(v, (idx[left], idx[right]))
                traces = signals(v, i, x, (idx[left], idx[right]))
                word = search(expose, p[left], u, tests, traces, stats)
                stats["pairs"] += 1
                if word is None:
                    stats["unknown"] += 1
                    if stats["unknown"] <= 12:
                        print(v,i,x.kind,idx[left],idx[right],file=sys.stderr)
                    continue
                check(traverse(actual, q[left], w, word) == word)
                stats["replayed"] += 1
                stats["max_depth"] = max(stats["max_depth"], len(word))
                digest.update((word+"\n").encode())
        expose.cache_clear()
        actual.cache_clear()
    node.cache_clear()


def main():
    stats = Counter()
    digest = sha256()
    for v in dict.fromkeys(cases()):
        for i in (11, 18):
            run(v, i, stats, digest)
    files = ("duo_paths.py", "duo.py", "final_y.py", "terminal.py", "spaced.py", "second_run.py",
             "layer.py", "first_returns.py", "exits.py", "brief.py")
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in files}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "words_sha256": digest.hexdigest(), "counts": stats},
                     indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
