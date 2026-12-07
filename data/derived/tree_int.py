"""Integer-only mirror of MonsterCN/Tree.lean (canon, cols, act), cross-checked against shape_classify."""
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
import sys, random
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/data/derived'))


def vpI(p, x):
    x = abs(x)
    if x == 0:
        return 0
    v = 0
    while x % p == 0:
        x //= p
        v += 1
    return v


def canon(p, x1, y1, x2, y2):
    v1 = 100000 if y1 == 0 else vpI(p, y1)
    v2 = 100000 if y2 == 0 else vpI(p, y2)
    first = v1 <= v2
    xw, yw, xo, yo = (x1, y1, x2, y2) if first else (x2, y2, x1, y1)
    v = v1 if first else v2
    D = xo * yw - yo * xw
    a = vpI(p, D) - 2 * v
    u = abs(yw) // p ** v
    k = a + v
    if k <= 0:
        return (a, 0, 0)
    M = p ** k
    xwm = xw % M
    ui = pow(u % M, p ** (k - 1) * (p - 1) - 1, M)
    B0 = (M - xwm * ui % M) % M if yw < 0 else xwm * ui % M
    B, e = B0, v
    while e > 0 and B % p == 0:
        B //= p
        e -= 1
    return (a, B, e)


def cols(p, x):
    a, B, e = x
    s = e + (-a if a < 0 else 0)
    return (p ** (a + s), 0), (B * p ** (s - e), p ** s)


def act(p, g, x):
    (c1, d1), (c2, d2) = cols(p, x)
    A, B, C, D = g
    return canon(p, A * c1 + B * d1, C * c1 + D * d1, A * c2 + B * d2, C * c2 + D * d2)


def from_frac_vertex(p, v):
    a, b = v
    b = F(b)
    e = 0
    d = b.denominator
    while d % p == 0:
        d //= p
        e += 1
    assert d == 1
    return (a, b.numerator, e)


def int_matrix(g):
    """scale a Fraction matrix to a primitive-ish integer matrix (same projective class)."""
    import math
    (a, b), (c, d) = g
    den = math.lcm(F(a).denominator, F(b).denominator, F(c).denominator, F(d).denominator)
    A, B, C, D = (int(F(x) * den) for x in (a, b, c, d))
    g0 = math.gcd(math.gcd(A, B), math.gcd(C, D))
    return (A // g0, B // g0, C // g0, D // g0)


if __name__ == '__main__':
    import shape_classify as S
    random.seed(1)
    bad = 0
    for trial in range(20000):
        p = random.choice([2, 3, 5, 7, 13])
        a = random.randint(-4, 4)
        e = random.randint(0, 3)
        b = F(random.randint(0, 50), p ** e)
        v = (a, S.red(b, a, p))
        g = S.M(*[F(random.randint(-30, 30), random.choice([1, p, p * p])) for _ in range(4)])
        if g[0][0] * g[1][1] - g[0][1] * g[1][0] == 0:
            continue
        ref = from_frac_vertex(p, S.act(g, v, p))
        got = act(p, int_matrix(g), from_frac_vertex(p, v))
        if ref != got:
            bad += 1
            if bad < 5:
                print('MISMATCH', p, v, g, ref, got)
    print('cross-check mismatches:', bad)
