"""An index-sensitive certificate and other controls for C022."""

from names import Program
from examples import C, K


def projections():
    # c1, c2, c3 are C K with 1 to 3 variables. Keep the first name.
    # r1, r2, r3 are K K with 1 to 3 variables. Keep only the second.
    # k1 and k2 are K with 1 or 2 variables. d0 is K (K a).
    widths = {t: 0 for t in ["other", "C", "K", "c0", "r0", "r1", "C1", "C2", "app"]}
    widths.update({t: 1 for t in ["v", "c1", "c2", "c3", "r2", "r3",
                                   "k1", "k2", "d0", "d1", "d2"]})

    def rule(p, q):
        t, xs = p
        u, ys = q
        if t in ("v", "app") and u in ("v", "app"):
            return "app", ()
        if t in ("C", "C1") and u == "v":
            return ("C1" if t == "C" else "C2"), ()
        if u == "K" and t in ("C", "K"):
            return ("c0" if t == "C" else "r0"), ()
        if t == "K" and u == "k1":
            return "d0", ys
        if u == "v":
            if t == "r0":
                return "r1", ()
            if t in ("c0", "r1", "K"):
                return {"c0": "c1", "r1": "r2", "K": "k1"}[t], ys
            if t in ("c1", "c2", "r2", "k1", "d0", "d1"):
                return t[0]+str(int(t[1])+1), xs
        return "other", ()

    return Program(widths, {K: "K", C: "C"}, rule)


def constant_names(old):
    """Lift an E007 example that used one state for all variables."""
    v = old.variable(0)
    assert not old.prefix and old.cycle == (v,)
    widths = dict.fromkeys(range(len(old.rows)), 0)
    widths["v"] = 1

    def rule(x, y):
        p, q = [v if k == "v" else k for k in (x[0], y[0])]
        return old.apply(p, q), ()

    return Program(widths, old.atoms, rule)
