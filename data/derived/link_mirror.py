"""Integer mirror of `MonsterCN/Link.lean`: the data of the group of each certified block.

For a centre certificate (from certs.pkl) and a block J (a listed class through the base point):
  * cusp list cs(n) = [(k, a) : k | n, 0 <= a < k, gcd(a, k) = 1]; cusp (h a : k) in conjugated
    coordinates is the cusp a/k of G_g;
  * onRay p kp A A' x y : A' is the vertex at distance kp from A on the ray toward the end (x : y);
    a point (A_p, A'_p)_p of the orbit "points to" the cusp iff onRay holds at every prime;
  * cusp in G'.oo  <=>  some point of J points to it (paper: block-subgroup correspondence);
  * pole status at k: all a agree (else the group is filtered: pole status depends on a);
  * width at a pole cusp 1/k (k < n): w = wN / r with wN = n h / gcd(k^2, n h); witnesses: the
    conjugated translation for r = 1 and for r map the base point into J, and for r p (p in S) not;
  * rho_k = 1 - r / (h wN); lattice ((n/k)/w integral) and positivity (0 < rho < 1) filters;
  * anomaly types t in [0, n) of order h with (rho - k^2 t / n^2) / (k / n) integral;
  * Atkin-Lehner blocks (J inside the W_e-images of the base point): W = {e : W_e b0 in J},
    genus-zero filter (paper I formula);
  * label (n, h, W or [], extra, poles, rho, ts).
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
import sys
from math import gcd
sys.path.insert(0, (ROOT + '/data/derived'))
import tree_int as TI


def divisorsN(n):
    return [d for d in range(1, n + 1) if n % d == 0]


def vpN(p, x):
    v = 0
    while x and x % p == 0:
        x //= p
        v += 1
    return v


def cusp_list(n):
    return [(k, a) for k in divisorsN(n) for a in range(k) if gcd(a, k) == 1]


def on_ray(p, kp, A, A2, x, y):
    if kp == 0:
        return True
    (c1x, c1y), (c2x, c2y) = TI.cols(p, A)
    al = c2y * x - c2x * y
    be = c1x * y - c1y * x
    if al == 0 and be == 0:
        return False
    va = 100000 if al == 0 else TI.vpI(p, al)
    vb = 100000 if be == 0 else TI.vpI(p, be)
    v = min(va, vb)
    q = p ** v
    al2 = _tdiv(al, q)
    be2 = _tdiv(be, q)
    wx = c1x * al2 + c2x * be2
    wy = c1y * al2 + c2y * be2
    u = (c2x, c2y) if al2 % p != 0 else (c1x, c1y)
    P = p ** kp
    return TI.canon(p, wx, wy, P * u[0], P * u[1]) == A2


def _tdiv(a, q):
    # exact division (the rounding convention of Lean's `Int` division is irrelevant)
    assert a % q == 0
    return a // q


def mask_of(p, kp, cs, h, pr):
    m = 0
    for i, (k, a) in enumerate(cs):
        if on_ray(p, kp, pr[0], pr[1], h * a, k):
            m |= 1 << i
    return m


def gmat(k, h, wN, r):
    return (h * (r - k * wN), h * h * wN, -(k * k * wN), h * (r + k * wN))


def in_X(S, base, pairs, g):
    imgs = [(TI.act(p, g, base[j][0]), TI.act(p, g, base[j][1])) for j, p in enumerate(S)]
    return any(all(pt[j] == imgs[j] for j in range(len(S))) for pt in pairs)


def smooth(S, r):
    for p in S:
        while r % p == 0:
            r //= p
    return r == 1


def find_r(S, base, pairs, n, h, k):
    wN = n * h // gcd(k * k, n * h)
    assert in_X(S, base, pairs, gmat(k, h, wN, 1))
    r = 1
    while True:
        for p in S:
            if in_X(S, base, pairs, gmat(k, h, wN, r * p)):
                r *= p
                break
        else:
            return r


def label(n, h, S, kp, loc, O, J, al, gz, want_r=True):
    """returns ('filtered', reason) or ('lab', lab, rs); lab = (n, h, W, extra, poles, rho, ts)."""
    cs = cusp_list(n)
    base = [loc[j][0] for j in range(len(S))]
    pairs = [[loc[j][O[o][j]] for j in range(len(S))] for o in J]
    full = (1 << len(cs)) - 1
    M = 0
    for pt in pairs:
        m = full
        for j, p in enumerate(S):
            if kp[j] > 0:
                m &= mask_of(p, kp[j], cs, h, pt[j])
        M |= m
    poles = []
    for k in divisorsN(n):
        bs = [(M >> i) & 1 for i, c in enumerate(cs) if c[0] == k]
        if all(bs):
            poles.append(k)
        elif any(bs):
            return ('filtered', 'pole depends on a')
    alpts = {w[2] for w in al}
    isal = all(o in alpts for o in J)
    W = [w[0] for w in al if w[2] in J] if isal else []
    if isal and not gz(n, h, W):
        return ('filtered', 'AL genus')
    rs, rho = [], []
    for k in poles:
        if k >= n:
            continue
        r = find_r(S, base, pairs, n, h, k)
        rs.append((k, r))
        wN = n * h // gcd(k * k, n * h)
        if ((n // k) * r) % wN != 0:
            return ('filtered', 'lattice', rs)
        if not r < h * wN:
            return ('filtered', 'positivity', rs)
        num, den = h * wN - r, h * wN
        g = gcd(num, den)
        rho.append((k, num // g, den // g))
    ts = [t for t in range(n) if n // gcd(n, t) == h and
          all((a * n * n - b * k * k * t) % (b * n * k) == 0 for k, a, b in rho)]
    if not ts:
        return ('filtered', 'no type', rs)
    return ('lab', (n, h, tuple(W), not isal, tuple(poles), tuple(rho), tuple(ts)), rs)


def mat_mul(x, y):
    a, b, c, d = x
    e, f, g, h = y
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def det_m(x):
    return x[0] * x[3] - x[1] * x[2]


def gal_ok(n, h, S, base, pairs, w):
    """mirror of Link.galOK"""
    L = 4 * n * n
    g1, (A, B, Cc, den), d, di, g2 = w
    return (h == 1 and det_m(g1) == 1 and det_m(g2) == 1 and gcd(d, L) == 1 and (d * di) % L == 1 % L
            and (g2[0] - g1[0]) % L == 0 and (g2[1] - g1[1] * d) % L == 0
            and (g2[2] - g1[2] * di) % L == 0 and (g2[3] - g1[3]) % L == 0
            and A != 0 and Cc != 0 and smooth(S, den) and smooth(S, abs(A)) and smooth(S, abs(Cc))
            and in_X(S, base, pairs, mat_mul(g1, (A, B, 0, Cc)))
            and not in_X(S, base, pairs, mat_mul(g2, (A, d * B, 0, Cc))))


X12, X28 = (18, 13, 24, 18), (42, 31, 56, 42)
EXCL_X = [(12, 1, X12), (24, 2, X12), (28, 1, X28)]


def excl_ok(n, h, S, base, pairs, J):
    """mirror of Link.exclOK"""
    return len(J) == 2 and any(e[0] == n and e[1] == h and not in_X(S, base, [base], e[2])
                               and in_X(S, base, pairs, e[2]) for e in EXCL_X)
