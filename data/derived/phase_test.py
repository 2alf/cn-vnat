"""Leading-phase test at pole cusps (h = 1 classes).

Group side: delta = gamma_s (u v; 0 1) in G maps oo to s = 1/k; T_g o gamma_s = T_g o beta^{-1} has leading
coefficient e(v/u) (chi(delta) = 1 since h = 1).
VOA side (EMS Weil representation, t = 0): ch(gamma_s tau) = A_S A_T^{-k} A_S ch(tau),
T_g = sum_j e(j/n) ch_{(0,j)}; the q^{rho-1} coefficient is c(eps) * 1 for the unique eps = (i, j0)
holding the one-dimensional lowest-weight space.  Admissible: e(v/u) = c(eps) for some eps with
q(eps) = rho mod 1 and |c(eps)| = 1.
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
import sys, cmath
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import numpy as np
import shape_classify as S


def e(x):
    return cmath.exp(2j * cmath.pi * float(x))


def weil_t0(n):
    pts = [(i, j) for i in range(n) for j in range(n)]
    q = {(i, j): F(i * j, n) % 1 for i, j in pts}
    AT = np.diag([e(q[x]) for x in pts])
    AS = np.array([[e(-F(a[0] * b[1] + a[1] * b[0], n)) / n for b in pts] for a in pts])
    return pts, q, AS, AT


def primitive_det_ok(g, Sp):
    """g must fix v0 at every prime outside Sp: its primitive integral form has det supported on Sp."""
    import math
    (a, b), (c, d) = g
    den = math.lcm(a.denominator, b.denominator, c.denominator, d.denominator)
    A, B, C, D = (int(x * den) for x in (a, b, c, d))
    gg = math.gcd(math.gcd(A, B), math.gcd(C, D))
    det = abs(A * D - B * C) // (gg * gg)
    for p in Sp:
        while det % p == 0:
            det //= p
    return det == 1


def member(gk, Sp, n, h, g):
    if not primitive_det_ok(g, Sp):
        return False
    m = n // h
    base = tuple(((0, F(0)), (-(S.vp(m, p) or 0), F(0))) for p in Sp)
    Dm = S.M(h, 0, 0, 1)
    gp = S.mul2(S.mul2(Dm, g), S.inv2(Dm))
    try:
        img = tuple((S.act(gp, base[i][0], p), S.act(gp, base[i][1], p)) for i, p in enumerate(Sp))
    except ValueError:
        return False
    return img in gk


def group_phase(gk, Sp, n, h, k):
    w = S.cusp_width(gk, Sp, n, h, k)
    u = h * w
    gs = S.M(1, 0, k, 1)
    L = n * n * k * 4
    for a in range(0, int(u * L) + 1):
        v = F(a, L)
        d = S.mul2(gs, S.M(u, v, 0, 1))
        if member(gk, Sp, n, h, d):
            return u, v
    return u, None


def voa_phases(n, k, rho):
    pts, q, AS, AT = weil_t0(n)
    Mx = AS @ np.linalg.matrix_power(np.linalg.inv(AT), k) @ AS
    idx = {x: i for i, x in enumerate(pts)}
    out = []
    for eps in pts:
        if q[eps] != rho % 1:
            continue
        c = sum(e(F(j, n)) * Mx[idx[(0, j)], idx[eps]] for j in range(n))
        if abs(abs(c) - 1) < 1e-9:
            out.append((eps, c))
    return out


if __name__ == '__main__':
    for (n, h), cnW in [((12, 1), (1, 3)), ((18, 1), (1, 2)), ((28, 1), (1, 7))]:
        C, res = S.classify(n, h)
        seen = {}
        for c, r in res:
            for gk, W, g in r['groups']:
                seen[gk] = W
        cnk = [x for x, W in seen.items() if W == cnW][0]
        pp = S.pole_pattern(cnk, C.S, n, h)
        cands = [('CN', cnk)] + [('X%d' % i, x) for i, x in enumerate(
            [x for x, W in seen.items() if W is None and S.pole_pattern(x, C.S, n, h) == pp])]
        for k in [k for k in pp if pp[k] and k < n]:
            for name, gk in cands:
                u, v = group_phase(gk, C.S, n, h, k)
                rho = 1 - 1 / u
                gph = e(v / u)
                vph = voa_phases(n, k, rho)
                match = [eps for eps, c in vph if abs(c - gph) < 1e-9]
                print(f'{n} k={k} {name}: u={u} v={v} rho={rho}  group phase arg/2pi={(cmath.phase(gph) / (2 * cmath.pi)) % 1:.4f}'
                      f'  VOA-admissible eps={len(vph)}  matching={match}')
