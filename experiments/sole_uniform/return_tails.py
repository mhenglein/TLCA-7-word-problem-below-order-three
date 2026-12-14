"""Target the rare bottom combinations and asymmetric returns."""
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import sys

from exits import Body, tie
from first_returns import high, direct
from layer import check


def main():
    stats = Counter()
    examples = {}
    # Use a single slot for each pair of a left segment and a right
    # segment. Each segment is a core or a jump to a zero operand.
    pieces = []
    for x, y in (("x", "y"), ("y", "x")):
        for k in (1, 2, 3):
            t = high(x, y, k)
            pieces.extend([((x, x), t), (t, x), (t, (x, x)), (x, (y, y))])
        pieces.extend([(x, t) for t in (x, y)])
    pieces = list(dict.fromkeys(pieces))
    for left, right in product(pieces, repeat=2):
        try:
            b = Body(((left, right),))
        except ValueError:
            continue
        bits = "".join("1" if x else "0" for x in (b.xx, b.xy, b.yx, b.yy))
        stats["bottoms_" + bits] += 1
        result = b.tables()
        check(result == direct(b, stats), b.a, result)
        stats["letters"] += 1
        stats["rows"] += 4
        key = "ties_" + "".join("1" if tie(t) else "0" for t in result)
        stats[key] += 1
        if result[0] != result[1]:
            stats["different_tables"] += 1
            examples.setdefault(bits, {"A": b.a, "tables": result})
    hashes = {p: sha256(Path(__file__).with_name(p).read_bytes()).hexdigest()
              for p in ("return_tails.py", "first_returns.py", "exits.py",
                        "brief.py", "layer.py")}
    print(json.dumps({"python": sys.version.split()[0], "sha256": hashes,
                      "counts": stats, "examples": examples}, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
