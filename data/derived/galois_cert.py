"""Certificates for the exclusions (Link.lean):

* Galois (18A, h = 1): for each excluded block J = {b0, o} at (18, 1), an element g = gamma1 * U of
  the block group (g b0 = O[o]), d prime to L = 4 n^2, and gamma1' in SL2(Z) with
  gamma1' = D_d gamma1 D_d^-1 mod L, such that g' = gamma1' * D_d U D_d^-1 maps b0 outside J.
* identification of the other excluded groups as <Gamma_0(m), x> (conjugated coordinates): the
  matrix x with x b0 = O[o].
Prints Lean literals; returns a dict for link_check / link_emit.
"""
import os as _os
def _find_root():
    d = _os.path.dirname(_os.path.abspath(__file__))
    while not _os.path.exists(_os.path.join(d, 'lakefile.toml')):
        nd = _os.path.dirname(d)
        if nd == d:
            raise RuntimeError('repository root (lakefile.toml) not found')
        d = nd
    return d
ROOT = _find_root()
import sys, math, pickle
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import tree_int as TI
import link_mirror as LM
import galois_test as GT
import shape_classify as S


def intmat(g):
    (a, b), (c, d) = g
    den = math.lcm(*(F(x).denominator for x in (a, b, c, d)))
    return tuple(int(F(x) * den) for x in (a, b, c, d))


def member(Sp, base, pairs, g):
    return LM.in_X(Sp, base, pairs, intmat(g))


def AL(m, e):
    q = m // e
    if q == 1:
        return S.M(0, -1, e, 0)
    w = pow(e, -1, q)
    return S.M(e, (e * w - 1) // q, m, e * w)


def find_x(n, h, Sp, base, pairs):
    """an element x with x b0 = the second point of J, of the form T^a W_e T^b."""
    m = n // h
    pool = [S.M(1, F(j, 24), 0, 1) for j in range(0, 24)]
    ALs = [AL(m, e) for e in range(1, m + 1) if m % e == 0 and math.gcd(e, m // e) == 1]
    for A in ALs:
        for Tq in pool:
            for Tr in pool:
                g = S.mul2(S.mul2(Tq, A), Tr)
                if member(Sp, base, pairs[1:], g):
                    return g
    return None


def galois_witness(n, Sp, base, pairs, g):
    L = 4 * n * n
    for d in range(2, L):
        if math.gcd(d, L) != 1:
            continue
        g2 = GT.twist(g, d, L)
        if not member(Sp, base, pairs, g2):
            gamma1, U = GT.hermite(g)
            (p, x), (r, y) = gamma1
            dinv = pow(d, -1, L)
            g1p = GT.lift_sl2(int(p), int(x) * d, int(r) * dinv, int(y), L)
            (u1, u2), (_, u3) = U
            den = math.lcm(F(u1).denominator, F(u2).denominator, F(u3).denominator)
            A, B, Cc = int(F(u1) * den), int(F(u2) * den), int(F(u3) * den)
            G1 = tuple(int(v) for v in (p, x, r, y))
            G2 = tuple(int(v) for row in g1p for v in row)
            return (G1, (A, B, Cc, den), d, dinv, G2)
    return None


def run():
    C = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))
    sys.argv = [sys.argv[0]]
    import full_csp2 as FC
    gz = lambda n, h, W: (n, h, tuple(W)) in FC.GZ
    EXC = {(n, h, tuple(sorted(k for k in LM.divisorsN(n) if FC._pole((n, h, frozenset(W)), k))))
           for (n, h), W in FC.EXCL_PATTERNS.items()}
    out = {}
    xs = {}
    for (n, h) in FC.EXCL_PATTERNS:
        for ci, c in enumerate(C[(n, h)][1]):
            centre, gens, loc, lperm, O, operm, Fl, Fw, A_, L, outA, joins, k, j, al, alf = c
            Sp = [p for p in LM.divisorsN(n) if p > 1 and all(p % q for q in range(2, p))]
            base = [loc[jj][0] for jj in range(len(Sp))]
            for bi, J in enumerate(L):
                r = LM.label(n, h, Sp, [k[p] for p in Sp], loc, O, J, al, gz)
                if not (r[0] == 'lab' and r[1][3] and (n, h, r[1][4]) in EXC):
                    continue
                assert len(J) == 2 and J[0] == 0
                pairs = [[loc[jj][O[o][jj]] for jj in range(len(Sp))] for o in J]
                x = find_x(n, h, Sp, base, pairs)
                assert x is not None, (n, h, ci, bi)
                X = intmat(x)
                xs.setdefault((n, h), set()).add(X)
                w = galois_witness(n, Sp, base, pairs, x) if (n, h) == (18, 1) else None
                if (n, h) == (18, 1):
                    assert w is not None, ('galois', ci, bi)
                out[(n, h, ci, bi)] = (X, w)
    return out, xs


if __name__ == '__main__':
    out, xs = run()
    for kk, v in sorted(out.items()):
        print(kk, v)
    print('x per (n,h):', {k: sorted(v) for k, v in xs.items()})
    pickle.dump(out, open((ROOT + '/data/derived/excl_certs.pkl'), 'wb'))
