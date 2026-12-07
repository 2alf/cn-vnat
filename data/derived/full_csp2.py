"""Derived propagation with anomaly types and rho-consistency.

Domain of a class: pairs (L, t), L an admissible group (S2 classification + filters), t an anomaly
type in Z/n of order h(L) compatible with the cusp widths of L.
Constraints (all derived, see paper/derivation.tex):
  * vanishing of a1, a2 (from tau -> tau + 1/h);
  * type propagation: t(g^p) = t mod n/p (p | n), = p^2 t mod n (p ∤ n)    [EMS Prop 5.12];
  * cusp rule: pole(L, k) = Fricke(L(g^k)) for k | n, k < n;
  * rho-consistency: if pole(L, k): rho_k(L) = rho_1(L(g^k))               [same twisted module];
  * coherence for h = 1.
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
import sys, pickle
from fractions import Fraction as F
from math import gcd
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import derived_emulate as E
from cusp_rule import pole as pole_AL

CL = pickle.load(open((ROOT + '/data/derived/shape_all.pkl'), 'rb'))
k_ = E.k_
GZ = {E.canon(L) for L in E.U}
INFO = {}
by_n = {}
# Extra groups excluded in Section 8 of the paper (Lean: Vnat.Model.excl):
#  (18,1): T^{1/3}-, T^{2/3}-conjugates of 18+2 are not Galois-stable (galois_test.py)  -> T_g rational (Q)
#  (12,1), (24,2), (28,1): <Gamma0(m), T^{1/2} W_e>, excluded by the branch value F_K(P) = -2 kappa
# Each excluded extra group is identified as the extra group with the same pole pattern as the CN label.
EXCL_PATTERNS = {(18, 1): (1, 2), (12, 1): (1, 3), (24, 2): (1, 3), (28, 1): (1, 7)}
import sys as _s
_s.path.insert(0, (ROOT + '/verify2'))
from cusp_rule import pole as _pole


def EXCLUDE(n, h, pp):
    if '--noexclude' in _s.argv or (n, h) not in EXCL_PATTERNS:
        return False
    W = frozenset(EXCL_PATTERNS[(n, h)])
    return all(pp[k] == _pole((n, h, W), k) for k in pp)
for (n, h), groups in CL.items():
    xi = 0
    for W, pp, g, ts, rh in groups:
        if not ts:
            continue
        if W is not None:
            L = (n, h, tuple(sorted(W)))
            if L not in GZ:
                continue
        else:
            # no genus filter for non-Atkin-Lehner groups (paper II: not needed; the Lean link
            # MonsterCN/Link.lean does not compute their genus)
            L = (n, h, ('X', xi))
            xi += 1
        if W is None and EXCLUDE(n, h, pp):
            continue
        INFO[L] = (pp, ts, rh)
        by_n.setdefault(n, []).append(L)


def pole(L, k):
    return INFO[L][0][k]


def rho(L, k):
    return INFO[L][2].get(k)


def van_ok(c, L):
    h = L[1]
    return (2 % h == 0 or E.a1[c] == 0) and (3 % h == 0 or E.a2[c] == 0)


def type_ok(n, p, t, t2):
    if n % p == 0:
        return (t - t2) % (n // p) == 0
    return (t2 - p * p * t) % n == 0


def compat_power(c, x, y, p):
    """x = (L, t) at class c, y = (L2, t2) at class pw[p][c]"""
    return y[0][1] == x[0][1] // gcd(x[0][1], p) and type_ok(E.orders[c], p, x[1], y[1])


def compat_cusp(c, x, y, k):
    """x at class c, y at class powK(c, k), k | n, k < n"""
    L, L2 = x[0], y[0]
    if pole(L, k) != pole(L2, 1):
        return False
    if pole(L, k):
        return rho(L, k) == rho(L2, 1)
    return True


def step(D):
    out = []
    for c in range(k_):
        n = E.orders[c]
        keep = []
        for x in D[c]:
            ok = all(any(compat_power(c, x, y, p) for y in D[E.pm[p][c]]) for p in E.P)
            ok = ok and all(any(compat_power(d, z, x, p) for z in D[d]) for d, p in E.parents[c])
            ok = ok and all(any(compat_cusp(c, x, y, k) for y in D[E.powK(c, k)])
                            for k in E.divisorsN(n) if k < n)
            ok = ok and all(any(compat_cusp(d, z, x, k) for z in D[d])
                            for d, k in E.crpar[c] if k < E.orders[d])
            if ok and x[0][1] == 1:
                ok = all(not (len({z[0] for z in D[d]}) == 1 and D[d][0][0] == x[0]) or E.a1[c] == E.a1[d]
                         for d in range(k_))
            if ok:
                keep.append(x)
        out.append(keep)
    return out


D = [[(L, t) for L in by_n.get(E.orders[c], []) if van_ok(c, L) for t in sorted(INFO[L][1])]
     for c in range(k_)]
# sanity: the CN labels must be admissible
bad = [E.T['names'][c] for c in range(k_) if not any(x[0] == E.canon(E.CN[c]) for x in D[c])]
print('CN labels missing from initial domains:', bad)
sizes = [sum(map(len, D))]
for r in range(40):
    D2 = step(D)
    sizes.append(sum(map(len, D2)))
    if D2 == D:
        break
    D = D2
print('rounds:', sizes)
labs = [sorted({x[0] for x in D[c]}, key=str) for c in range(k_)]
amb = [(E.T['names'][c], labs[c]) for c in range(k_) if len(labs[c]) != 1]
if not amb and all(labs[c][0] == E.canon(E.CN[c]) for c in range(k_)):
    print('RESULT: unique labels, = Conway-Norton table')
else:
    print('RESULT: not unique / not CN:', amb)
types = {E.T['names'][c]: sorted({x[1] for x in D[c]}) for c in range(k_)}
print('classes with undetermined type t:', sum(1 for v in types.values() if len(v) > 1))
pickle.dump(D, open((ROOT + '/data/derived/full_csp2_final.pkl'), 'wb'))
