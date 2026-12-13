"""Direct word evaluation for a small instance of the proposed two-letter switch.

Run with Python 3.12. No table of tower products is used to evaluate the words.
The test circuit implements the increment table and a conditional quotient.
Interning avoids printing or expanding the very large syntax tree.
"""
import json
from functools import cache


T, X = 0, 1
nodes = [None, None]


@cache
def node(a, b):
    nodes.append((a, b))
    return len(nodes) - 1


G = node(X, T)


def repeat(x, n, y):
    for _ in range(n):
        y = app(x, y)
    return y


def drop(x, n, one):
    for _ in range(n):
        x = app(x, one)
    return x


@cache
def app(f, y):
    # Each pass contracts precisely T a (T b) -> T b a -> a b.
    while f > X and y > X and nodes[f][0] == nodes[y][0] == T:
        f, y = nodes[f][1], nodes[y][1]
    if f in (T, X):
        return node(f, y)
    z, x = nodes[f]
    if z == T:
        return app(y, x)
    assert z == X and x != X  # no attempt to normalize the recursive call
    return repeat(x, 7, app(app(x, x), update(x, y)))


@cache
def constants(y):
    top = app(y, y)
    one = app(top, top)
    c = app(app(y, drop(top, 14, one)), y)
    return one, drop(top, 24, one), c


def grow(y):
    one, _, c = constants(y)
    # Use the digit tests on every input, including the new heights.
    top = app(y, y)

    def g(i):
        return drop(c, 15-i, one)

    def flag(i):
        u, v = app(g(i), y), app(g(i+6), y)
        return drop(app(app(app(u, v), top), drop(top, 6, one)), 3, one)
    w = y
    for i in range(1, 6):
        w = repeat(flag(i), i, w)
    return app(g(6), w), drop(app(g(4), w), 30, one)


def ref(y):
    high, low = grow(y)
    for _ in range(17):
        high, low = grow(high)
    return high, low


@cache
def circuit(y, bit):
    # Test only: first compute 6 * (y + 185) on the G stack.
    one, _, _ = constants(y)
    high, low = ref(y)

    def inc(a):
        return app(app(a, low), high)

    def add(a, b):
        return app(app(drop(app(b, app(a, low)), 7, one), high), one)
    a = y
    for _ in range(185):
        a = inc(a)
    z = a
    for _ in range(5):
        z = add(a, z)
    # z has height divisible by 6. Select its quotient or zero, plus one.
    one, two, c = constants(z)
    high, low = grow(z)
    v = inc(z)
    copy = app(low, app(v, low))
    sel = app(app(bit, two), drop(c, 14, one))
    return repeat(bit, 7, app(copy, app(sel, v)))


def height(z):
    i = 0
    while z not in (T, G):
        assert nodes[z][0] == T
        z = nodes[z][1]
        i += 1
    return i if z == G else -i


@cache
def update(x, y):
    c = app(app(y, x), y)
    top = app(c, c)
    one = app(top, top)

    def d(j):
        return drop(c, j, one)
    a = d(25)
    u = drop(app(app(y, d(29)), y), 26, one)
    bit = drop(app(a, u), 93, one)
    z = app(app(app(app(y, d(20)), y), d(24)), y)
    v = app(a, z)
    m = circuit(a, bit)
    if x == T:
        assert a == u == bit == m == one == node(T, T)
    else:
        n = height(y)
        if x == X:
            expected = [n-75, n-100, n-171, -2, n-35, -85, n+86]
        else:
            assert x == repeat(T, n-1, G)
            expected = [n-25, n-50, n-96, -1, n-35, -35, 1]
        got = list(map(height, [c, a, u, bit, z, v, m]))
        assert got == expected, (n, got, expected)
    return app(m, v)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for i in range(200):
        j = height(app(G, repeat(T, i, G)))
        if i <= 6:
            assert j == [-26, -27, -24, -21, -18, -15, 8][i], (i, j)
        else:
            k = height(app(G, repeat(T, i-6, G)))
            assert j == k + (7 if k > 0 else -7), (i, j, k)
        assert height(app(G, repeat(T, i, T))) == -(max(1, i)+7)
    # Visit smaller products first so Python's recursion limit is irrelevant.
    word = G
    for _ in range(3900):
        app(G, word)
        word = app(T, word)
    for n in range(340, 346):
        assert height(update(X, repeat(T, n, G))) == n+1
    print(json.dumps(dict(status="PASS", stack_heights=200, update_heights=6,
                          summary="Both bases at 0..199 and both rows for increment at 340..345")))
