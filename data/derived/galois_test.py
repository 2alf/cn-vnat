"""Galois stability (Shimura reciprocity) of candidate groups, h = 1.

T_g has rational coefficients (input Q), so its invariance group Gamma_g is stable under
    gamma = gamma_1 U  ->  gamma^[d] = lift(D_d gamma_1 D_d^-1 mod L) * (D_d U D_d^-1),
D_d = diag(d, 1), gamma_1 in SL2(Z), U upper triangular, d prime to the level L.
(Proof: (f o gamma_1 o U)^{sigma_d} = f^{sigma_d} o gamma_1^{(d)} o U_d, Shimura, and f^{sigma_d} = f.)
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
import sys, math
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import shape_classify as S
from phase_test import member


def hermite(g):
    """write g (rational) = gamma_1 * U with gamma_1 in SL2(Z), U upper triangular rational."""
    (a, b), (c, d) = g
    den = math.lcm(a.denominator, b.denominator, c.denominator, d.denominator)
    A, B, C, Dd = (int(x * den) for x in (a, b, c, d))
    gg = math.gcd(A, C)
    p, r = A // gg, C // gg
    # find x, y with p*y - r*x = 1
    g2, s, t = egcd(p, r)          # s*p + t*r = 1
    y, x = s, -t
    gamma1 = S.M(p, x, r, y)
    U = S.mul2(S.inv2(gamma1), g)
    assert U[1][0] == 0
    return gamma1, U


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def lift_sl2(a, b, c, d, L):
    """lift a matrix in SL2(Z/L) to SL2(Z)."""
    a, b, c, d = a % L, b % L, c % L, d % L
    # make gcd(c, d) = 1 by adjusting d with multiples of L
    while math.gcd(c, d) != 1:
        d += L
        if d > 50 * L * L:
            # also try moving c
            c += L
            d = d % L
    g, s, t = egcd(c, d)                 # s c + t d = 1
    # want (a' b'; c d) with a' d - b' c = 1, a' ≡ a, b' ≡ b mod L
    # particular solution a0 = t, b0 = -s ; general a' = a0 + k c, b' = b0 + k d
    a0, b0 = t, -s
    # choose k with a0 + k c ≡ a, b0 + k d ≡ b (mod L): solvable since det ≡ 1
    for k in range(L):
        if (a0 + k * c - a) % L == 0 and (b0 + k * d - b) % L == 0:
            return S.M(a0 + k * c, b0 + k * d, c, d)
    raise ValueError('no lift')


def twist(g, d, L):
    gamma1, U = hermite(g)
    (p, x), (r, y) = gamma1
    dinv = pow(d, -1, L)
    a1, b1, c1, d1 = int(p), int(x) * d, int(r) * dinv, int(y)      # D_d gamma_1 D_d^-1
    g1 = lift_sl2(a1, b1, c1, d1, L)
    Dd = S.M(d, 0, 0, 1)
    Ud = S.mul2(S.mul2(Dd, U), S.inv2(Dd))
    return S.mul2(g1, Ud)


def stable(gk, Sp, n, h, gens, L):
    units = [d for d in range(2, L) if math.gcd(d, L) == 1]
    for g in gens:
        for d in units:
            if not member(gk, Sp, n, h, twist(g, d, L)):
                return False, (g, d)
    return True, None


if __name__ == '__main__':
    import itertools
    for (n, h), cnW in [((12, 1), (1, 3)), ((18, 1), (1, 2)), ((28, 1), (1, 7)), ((24, 2), (1, 3))]:
        C, res = S.classify(n, h)
        seen = {}
        for c, r in res:
            for gk, W, g in r['groups']:
                seen[gk] = W
        cnk = [x for x, W in seen.items() if W == cnW][0]
        pp = S.pole_pattern(cnk, C.S, n, h)
        cands = [('CN', cnk)] + [('X%d' % i, x) for i, x in enumerate(
            [x for x, W in seen.items() if W is None and S.pole_pattern(x, C.S, n, h) == pp])]
        L = 4 * n * n
        # generators: an element of each candidate outside Gamma_0(n): search short normaliser words
        N = n * h
        H = max(x for x in [1, 2, 3, 4, 6, 8, 12, 24] if N % (x * x) == 0)

        def AL(m, e):
            q = m // e
            if q == 1:
                return S.M(0, -1, e, 0)
            w = pow(e, -1, q)
            return S.M(e, (e * w - 1) // q, m, e * w)
        pool = [S.M(1, F(j, 3 * H), 0, 1) for j in range(1, 3 * H)]
        ALs = [AL(N, e) for e in range(2, N + 1) if N % e == 0 and math.gcd(e, N // e) == 1]
        for name, gk in cands:
            gens = []
            for A in ALs:
                for Tq in [S.M(1, 0, 0, 1)] + pool:
                    for Tr in [S.M(1, 0, 0, 1)] + pool:
                        g = S.mul2(S.mul2(Tq, A), Tr)
                        if member(gk, C.S, n, h, g):
                            gens.append(g)
                            break
                    if gens:
                        break
                if gens:
                    break
            ok, why = stable(gk, C.S, n, h, gens, L)
            print(n, name, 'extra generator', gens[0] if gens else None, '-> Galois-stable:', ok,
                  '' if ok else f'(fails for d={why[1]})')
