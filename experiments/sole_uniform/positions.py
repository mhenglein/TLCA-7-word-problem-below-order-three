"""Check large indices without constructing the product DAG.

Use substring search on left observations independently of the closed
formula for high positions. Only finite intervals are tested.
"""
from collections import Counter
import hashlib
import json
from pathlib import Path
import sys
from check import block, examples, group, h, records, require, rises


def encode(items):
    return "".join(chr(0 if i is None else i+1) for i in items)


def occurrences(stream, word):
    start = 0
    while (n := stream.find(word, start)) >= 0:
        yield n
        start = n+1


def allowed(pair, a, s):
    i, j = pair
    return not j or max(i,j) < s or min(i,j) >= a


def check_bounds(second, tails, counts):
    height = max(map(h, tails))
    m, c = 3, height+3
    L = c+2
    a = 4*(m+height+L+10)
    s = 4*a
    k = s+2*height+10
    R = rises(tails)[-1]
    b = k+R+height+2
    for i, j in [(i,0) for i in range(1,k)] + [(1,j) for j in range(1,s)]:
        out, _ = records(tails, i-1, j)
        out.add(group(second, tails, i, j)[1])
        require(all(allowed(z, a, s) for z in out), tails, i, j)
        require(all(max(z) <= b and (z[1] or z[0] < k+R) for z in out), tails, i, j)
        counts["active_F_E"] += 1
    for i in range(2,b+1):
        for j in range(1,b+1):
            if not allowed((i,j),a,s):
                continue
            if i == a and j >= s:
                require(not allowed((j,i-1),a,s), i,j)
                counts["positive_stops"] += 1
                continue
            require(allowed((i-1,j),a,s) and allowed((j,i-1),a,s), i,j)
            counts["other_positive"] += 1

    for H in (s, b, b+19):
        for r in (a, a-L):
            states, starts, pieces = [], [], []
            total = 0
            pair = r,H
            for _ in range(2*r+3):
                i, j = pair
                states.append(pair)
                starts.append(total)
                g, pair = group(second, tails, i, j)
                pieces.append(encode(g))
                total += len(g)
            stream = "".join(pieces)
            word = encode(x for t in range(H-c-1) for x in block(second, tails, t))
            actual = list(occurrences(stream, word))
            expected = [starts[2*u+1] for u in range(c+1)]
            require(actual == expected, second, tails, r, H)
            for u in range(c+1):
                i, j = states[2*u+1]
                require((i,j) == (H-u,r-u-1), r,H,u)
                require(states[2*u] == (j+1,i), r,H,u)
                for q in (0,1,j-1,j+1,H):
                    g, nxt = group(second, tails, i, q)
                    g2, after = group(second, tails, *nxt)
                    # q=1 may agree up to the start of the following F.
                    piece = encode(g + g2 + group(second, tails, *after)[0])
                    require(not stream.startswith(piece, actual[u]), i,j,q)
                    counts["wrong_second_indices"] += 1
                if r == a:
                    require(allowed((i,j),a,s) == (u>H-s), i,j,a,s)
                    if u:
                        require(i < H and j > a-L, i,j)
                else:
                    require(j+1 <= a-L, i,j)
                counts["aligned_positions"] += 1
            counts["trace_symbols"] += total


def main():
    counts = Counter()
    for second in ("x","y"):
        for ts in examples():
            check_bounds(second, ts, counts)
            counts["lists"] += 1
    return {"python": sys.version.split()[0],
            "sources": {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in (Path(__file__), Path(__file__).with_name("check.py"))},
            "checks": counts}


if __name__ == "__main__":
    print(json.dumps(main(), indent=2, sort_keys=True))
