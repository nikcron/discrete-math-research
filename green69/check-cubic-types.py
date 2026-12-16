"""Topology and singularities of the listed maximizing projective cubics.

Use a pencil through a smooth rational point. All polynomial
coefficients are in increasing order. The table counts curves up to
nonzero scaling, in the order of the finite orchard catalogue.
"""
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy

ROOT = Path(__file__).resolve().parent
check = runpy.run_path(ROOT / "verify-orchards.py")
mon = check["mon"]
dot = check["dot"]
primitive = check["primitive"]
basis = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]


def combine(u, v, a=1, b=1):
    return tuple(a*x + b*y for x, y in zip(u, v, strict=True))


def directions(p):
    i = next(i for i, t in enumerate(p) if t)
    return basis[i-1], basis[i-2]


def coefficients(c, p, d):
    # F(d + w p) = A w^2 + B w + C
    f = dot(c, mon(d))
    x = dot(c, mon(combine(d, p)))
    y = dot(c, mon(combine(d, p, 1, -1)))
    assert (x-y) % 2 == 0
    return (x+y)//2-f, (x-y)//2, f


def disc(c, p, d):
    a, b, f = coefficients(c, p, d)
    return b*b - 4*a*f


def derivative(f):
    return [i*x for i, x in enumerate(f) if i]


def quartic(c, p, u, v):
    # t -> D(t*u + v). Interpolate exactly at 0,1,-1,2
    # using the leading coefficient D(u).
    e = disc(c, p, u)
    a, s, t, z = [disc(c, p, combine(u, v, k)) for k in (0, 1, -1, 2)]
    assert e and (s+t) % 2 == 0
    g = (s+t)//2 - a - e
    bd = (s-t)//2
    d6 = z - a - 2*bd - 4*g - 16*e
    assert d6 % 6 == 0
    f = [a, bd - d6//6, g, d6//6, e]
    assert sum(x*3**i for i, x in enumerate(f)) == disc(c, p, combine(u, v, 3))
    return f


def discriminant(f):
    # Sylvester determinant of f and f', divided by the leading
    # coefficient. Bareiss elimination, including row interchanges.
    assert len(f) == 5 and f[-1]
    h = derivative(f)
    M = [[0]*i + f + [0]*(2-i) for i in range(3)]
    M.extend([0]*i + h + [0]*(3-i) for i in range(4))
    prev = sign = 1
    for i in range(6):
        j = next((j for j in range(i, 7) if M[j][i]), None)
        if j is None:
            return 0
        if j != i:
            M[i], M[j] = M[j], M[i]
            sign *= -1
        for r in range(i+1, 7):
            for k in range(i+1, 7):
                x = M[i][i]*M[r][k] - M[r][i]*M[i][k]
                assert x % prev == 0
                M[r][k] = x // prev
        prev = M[i][i]
    assert M[6][6] % f[-1] == 0
    return sign*M[6][6] // f[-1]


def classify(c, hit):
    if check["reducible"](c, hit):
        return "line"
    p = next(p for p in hit if any(coefficients(c, p, u)[0] for u in directions(p)))
    u0, v = directions(p)
    u = next(w for i in range(5) if disc(c, p, w := combine(u0, v, 1, i)))
    f = quartic(c, p, u, v)
    z = discriminant(f)
    # Independent check of the determinant by the quartic formula.
    a, b, d, e, g = f
    I = 12*a*g - 3*b*e + d*d
    J = 72*a*d*g + 9*b*d*e - 27*a*e*e - 27*g*b*b - 2*d**3
    assert 27*z == 4*I**3 - J**2
    assert z, "A singular maximizing cubic would require a separate check."
    return "two" if z > 0 else "one"


def survey(records, eqs, reports=None):
    if reports is not None:
        assert len(records) == len(reports)
    for ix, (rec, (n, k, r, M, curves)) in enumerate(zip(records, eqs, strict=True)):
        assert [rec[key] for key in ("n", "cap", "pairs", "maximum")] == [n, k, r, M]
        assert list(map(tuple, curves)) == sorted(set(map(primitive, curves)))
        H = Counter()
        for c in curves:
            assert len(c) == 10 and all(type(x) is int for x in c)
            hit = [p for p in rec["points"] if dot(c, mon(p)) == 0]
            assert len(hit) == M
            H[classify(c, hit)] += 1
        assert primitive(rec["cubic"]) in set(map(tuple, curves))
        if reports is not None:
            cols = dict(s.split('=', 1) for s in reports[ix].split())
            assert [int(cols[x]) for x in ('n','k','R','M')] == [n,k,r,M]
            assert int(cols["cubics"]) == len(curves)
            assert int(cols["irreducible"]) == len(curves) - H["line"]
            assert cols["lines"] == ','.join(map(str, rec["counts"]))
            assert cols["sha256"] == sha256(json.dumps(curves, separators=(',',':')).encode()).hexdigest()
        print(f"n={n} k={k} R={r} M={M} total={len(curves)}",
              " ".join(f"{key}={H[key]}" for key in ("line", "one", "two")))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Use Python with assertions enabled.")
    survey(check["read_data"]()["records"],
           json.loads((ROOT / "largest-cubics.json").read_text()),
           (ROOT / "orchard-check.log").read_text().splitlines())
