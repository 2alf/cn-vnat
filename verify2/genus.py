"""Genus of X0(N)/W, W a group of Atkin-Lehner involutions, computed by brute force.

Method (no class-number formula is used):
  * g(X0(N)) from the permutation action of S, ST, T on the right cosets
    Gamma0(N)\\PSL2(Z) = P^1(Z/N):  g = 1 + mu/12 - e2/4 - e3/3 - c/2.
  * For each w_Q (Q || N, Q > 1) the fixed points on X0(N) are counted directly:
      - cusps: cusps = <T>-orbits on P^1(Z/N); w_Q is applied to a
        representative cusp g(oo) and the image orbit compared;
      - points of Y0(N): a fixed point tau satisfies M tau = tau for some
        M in Gamma0(N) W_Q (det Q, trace t = 0 mod Q, t^2 < 4Q), hence is a CM
        point whose primitive form has discriminant (t^2-4Q)/f^2.  For each
        such discriminant we enumerate ALL points of Y0(N) with that CM type
        as pairs (reduced form, coset in P^1(Z/N)) modulo the stabiliser of the
        reduced point, apply W_Q with exact integer arithmetic, re-reduce and
        test equality of points.
  * Riemann-Hurwitz:  2g(X)-2 = |W|(2g(X/W)-2) + sum_{w != 1} #Fix(w).
"""
from fractions import Fraction
from math import gcd, isqrt
from functools import lru_cache


def egcd(a, b):
    if b == 0:
        return (a, 1, 0)
    g, x, y = egcd(b, a % b)
    return (g, y, x - (a // b) * y)


def matmul(A, B):
    return ((A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]),
            (A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]))


def inv_sl2(A):
    (a, b), (c, d) = A
    assert a * d - b * c == 1
    return ((d, -b), (-c, a))


S = ((0, -1), (1, 0))
I2 = ((1, 0), (0, 1))


def T(k):
    return ((1, k), (0, 1))


class P1:
    """P^1(Z/N) = Gamma0(N)\\SL2(Z) via bottom rows modulo units."""

    def __init__(self, N):
        self.N = N
        units = [u for u in range(N) if gcd(u, N) == 1] if N > 1 else [0]
        canon = {}
        for c in range(N):
            for d in range(N):
                if gcd(gcd(c, d), N) != 1 and N > 1:
                    continue
                if (c, d) in canon:
                    continue
                orb = {((u * c) % N, (u * d) % N) for u in units} if N > 1 else {(0, 0)}
                rep = min(orb)
                for x in orb:
                    canon[x] = rep
        self.canon = canon
        self.elems = sorted(set(canon.values()))

    def cls(self, c, d):
        N = self.N
        return self.canon[(c % N, d % N)] if N > 1 else (0, 0)

    def act(self, x, M):
        c, d = x
        return self.cls(c * M[0][0] + d * M[1][0], c * M[0][1] + d * M[1][1])

    def lift(self, x):
        """an element of SL2(Z) whose coset is x"""
        N = self.N
        c, d = x
        if N == 1 or c % N == 0:
            # class with c = 0 must have d a unit -> equals class of (0,1)
            assert self.cls(0, 1) == x
            return I2
        cc = c
        k = 0
        while gcd(cc, d + k * N) != 1:
            k += 1
        dd = d + k * N
        g, x1, y1 = egcd(dd, cc)  # x1*dd + y1*cc = 1
        assert g == 1
        a, b = x1, -y1  # a*dd - b*cc = 1
        M = ((a, b), (cc, dd))
        assert a * dd - b * cc == 1
        assert self.cls(cc, dd) == x
        return M


def genus_X0(N, P=None):
    P = P or P1(N)
    mu = len(P.elems)
    ST = matmul(S, T(1))
    e2 = sum(1 for x in P.elems if P.act(x, S) == x)
    e3 = sum(1 for x in P.elems if P.act(x, ST) == x)
    cusps = cusp_orbits(P)
    c = len(set(cusps.values()))
    g = 1 + Fraction(mu, 12) - Fraction(e2, 4) - Fraction(e3, 3) - Fraction(c, 2)
    assert g.denominator == 1 and g >= 0
    return int(g)


def cusp_orbits(P):
    orb = {}
    nid = 0
    for x in P.elems:
        if x in orb:
            continue
        y = x
        while y not in orb:
            orb[y] = nid
            y = P.act(y, T(1))
        nid += 1
    return orb


# ---------------- binary quadratic forms (positive definite) -----------------

def transform(f, M):
    """f is the form whose root in H is tau; return form whose root in H is M tau (det M > 0)."""
    a_, b_, c_ = f
    (a, b), (c, d) = M
    p, q, r, s = d, -b, -c, a   # adj(M)
    A = a_ * p * p + b_ * p * r + c_ * r * r
    B = 2 * a_ * p * q + b_ * (p * s + q * r) + 2 * c_ * r * s
    C = a_ * q * q + b_ * q * s + c_ * s * s
    g = gcd(gcd(A, B), C)
    return (A // g, B // g, C // g)


def is_reduced(f):
    a, b, c = f
    return -a < b <= a <= c and not (a == c and b < 0)


def reduce_form(f):
    """return (f_r, h) with h in SL2(Z), root(f_r) = h root(f)."""
    h = I2
    for _ in range(10000):
        a, b, c = f
        # translate so that -a < b <= a ; tau -> tau + k shifts b by -2ak
        k = 0
        if not (-a < b <= a):
            # want b - 2ak in (-a, a]
            k = (b + a - 1) // (2 * a) if b > 0 else -((-b + a) // (2 * a))
            # fix up robustly
            while b - 2 * a * k > a:
                k += 1
            while b - 2 * a * k <= -a:
                k -= 1
            f = transform(f, T(k))
            h = matmul(T(k), h)
            a, b, c = f
            assert b == f[1] and -a < b <= a
        if a > c or (a == c and b < 0):
            f = transform(f, S)
            h = matmul(S, h)
            continue
        assert is_reduced(f)
        return f, h
    raise RuntimeError


def reduced_forms(D):
    """primitive reduced positive definite forms of discriminant D < 0"""
    out = []
    a = 1
    while 3 * a * a <= -D:
        for b in range(-a + 1, a + 1):
            if (b * b - D) % (4 * a):
                continue
            c = (b * b - D) // (4 * a)
            if c < a:
                continue
            f = (a, b, c)
            if is_reduced(f) and gcd(gcd(a, b), c) == 1:
                out.append(f)
        a += 1
    return out


@lru_cache(None)
def stabiliser(f):
    """matrices in SL2(Z) fixing root of reduced form f (brute force, entries |.|<=2)."""
    st = []
    R = range(-2, 3)
    for a in R:
        for b in R:
            for c in R:
                for d in R:
                    if a * d - b * c == 1:
                        M = ((a, b), (c, d))
                        if transform(f, M) == f:
                            st.append(M)
    return st


def hall_divisors(N):
    return [e for e in range(1, N + 1) if N % e == 0 and gcd(e, N // e) == 1]


def AL_matrix(N, Q):
    """W_Q = [[Q, y],[N, Q w]] with det Q."""
    R = N // Q
    if Q == 1:
        return I2
    # Q*w - R*y = 1
    g, x1, y1 = egcd(Q, R)
    assert g == 1
    w, y = x1, -y1
    M = ((Q, y), (N, Q * w))
    assert Q * Q * w - y * N == Q
    return M


class X0:
    def __init__(self, N):
        self.N = N
        self.P = P1(N)
        self.g = genus_X0(N, self.P)
        self.cusp = cusp_orbits(self.P)

    def point_key(self, f, g):
        """canonical key of the point Gamma0(N) g root(f), f reduced."""
        best = None
        for s in stabiliser(f):
            gs = matmul(g, s)
            x = self.P.cls(gs[1][0], gs[1][1])
            if best is None or x < best:
                best = x
        return (f, best)

    def image_key(self, f, g, M):
        tau_form = transform(f, matmul(M, g))      # root = M g root(f)
        fr, h = reduce_form(tau_form)               # root(fr) = h * root
        return self.point_key(fr, inv_sl2(h))

    @lru_cache(None)
    def fixed_points(self, Q):
        N = self.N
        assert N % Q == 0 and gcd(Q, N // Q) == 1 and Q > 1
        W = AL_matrix(N, Q)
        # candidate discriminants
        Ds = set()
        t = 0
        while t * t < 4 * Q:
            disc0 = t * t - 4 * Q
            f = 1
            while f * f <= -disc0:
                if disc0 % (f * f) == 0 and (disc0 // (f * f)) % 4 in (0, 1):
                    Ds.add(disc0 // (f * f))
                f += 1
            t += Q
        fixed = set()
        for D in sorted(Ds):
            for f in reduced_forms(D):
                for x in self.P.elems:
                    g = self.P.lift(x)
                    k = self.point_key(f, g)
                    if self.image_key(f, g, W) == k:
                        fixed.add(k)
        # cusps
        fc = set()
        for x in self.P.elems:
            g = self.P.lift(x)
            a, c = g[0][0], g[1][0]
            X = W[0][0] * a + W[0][1] * c
            Y = W[1][0] * a + W[1][1] * c
            d = gcd(X, Y)
            X //= d
            Y //= d
            gg, u1, v1 = egcd(X, Y)   # u1*X + v1*Y = 1  -> h = [[X, -v1],[Y, u1]]
            if gg < 0:
                gg, u1, v1 = -gg, -u1, -v1
            h = ((X, -v1), (Y, u1))
            assert X * u1 + v1 * Y == 1
            y = self.P.cls(h[1][0], h[1][1])
            if self.cusp[y] == self.cusp[x]:
                fc.add(self.cusp[x])
        return len(fixed), len(fc)

    def nu(self, Q):
        a, b = self.fixed_points(Q)
        return a + b


_X0 = {}


def get_X0(N):
    if N not in _X0:
        _X0[N] = X0(N)
    return _X0[N]


def genus_quotient(N, W):
    """W: iterable of Hall divisors of N forming a group (contains 1)."""
    W = sorted(set(W))
    if N == 1:
        return 0
    X = get_X0(N)
    tot = 2 * X.g - 2 - sum(X.nu(Q) for Q in W if Q != 1)
    val = Fraction(tot, 2 * len(W)) + 1
    assert val.denominator == 1 and val >= 0, (N, W, val)
    return int(val)
