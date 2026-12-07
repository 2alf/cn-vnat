"""Global realisation of the local certificate generators (paper II, orbit argument).

For each centre and each generator: a GLOBAL integer matrix G with det G > 0 and S-smooth (so G
fixes the root at every prime outside S), fixing the centre at every p in S, whose action on every
local table loc_p is the generator's permutation (identity at the other primes).

Local generator M at p:  G = gsig . gamma . gsig^-1  (scaled to a primitive integer matrix), where
gsig is a global upper-triangular matrix acting like the local sigma at every prime, and
gamma in SL2(Z) with gamma = gsig^-1 M gsig / sqrt(det M) (mod p^R) and gamma = I (mod q^R), q != p.
Global generators (Atkin-Lehner type) are their own witnesses.
Output: realise.pkl : (n, h, ci) -> list of integer matrices (one per generator).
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
import sys, math, pickle, time
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import tree_int as TI
import shape_classify as S
import cert_gen as CG


def egcd(a, b):
    if b == 0:
        return (a, 1, 0) if a >= 0 else (-a, -1, 0)
    g, x, y = egcd(b, a % b)
    return g, y, x - (a // b) * y


def lift_sl2_fast(a, b, c, d, L):
    """lift (a b; c d) in SL2(Z/L) to SL2(Z)."""
    a, b, c, d = a % L, b % L, c % L, d % L
    if c == 0:
        c = L
    j = 0
    while math.gcd(c, d + j * L) != 1:
        j += 1
    d = d + j * L
    g, s, t = egcd(c, d)                 # s c + t d = 1
    a0, b0 = t, -s                       # a0 d - b0 c = 1
    k = s * (a - a0) + t * (b - b0)
    A, B = a0 + k * c, b0 + k * d
    assert A * d - B * c == 1
    assert (A - a) % L == 0 and (B - b) % L == 0
    return (A, B, c, d)


def gsig_of(n, h, S_, centre):
    sig = {p: CG.sigma_local(p, centre[p]) for p in S_}
    X = F(1)
    Y = F(0)
    for p in S_:
        sp = sig[p]
        ap = TI.vpI(p, sp[0]) - TI.vpI(p, sp[3])
        X *= F(p) ** ap
    for p in S_:
        sp = sig[p]
        y = F(sp[1], sp[3])
        ap = TI.vpI(p, sp[0]) - TI.vpI(p, sp[3])
        need = ap + 1 if centre[p][0] == 'e' else ap
        N = max(1, need - (S.vp(y, p) or 0) + 2)
        others = 1
        for q in S_:
            if q != p:
                others *= q ** (N + 4 + max(0, -(S.vp(y, q) or 0)))
        E = others * pow(others, -1, p ** N)
        Y += y * E
    return (X, Y, F(0), F(1))


def qmul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def qinv(A):
    a, b, c, d = A
    det = a * d - b * c
    return (d / det, -b / det, -c / det, a / det)


def to_int_prim(A):
    den = math.lcm(*(F(x).denominator for x in A))
    M = tuple(int(F(x) * den) for x in A)
    g = math.gcd(math.gcd(M[0], M[1]), math.gcd(M[2], M[3]))
    return tuple(x // g for x in M)


def sqrt_frac(q):
    q = F(q)
    a, b = math.isqrt(q.numerator), math.isqrt(q.denominator)
    if a * a == q.numerator and b * b == q.denominator:
        return F(a, b)
    return None


def smooth(S_, n):
    n = abs(n)
    for p in S_:
        while n % p == 0 and n > 0:
            n //= p
    return n == 1


def acts_ok(S_, centre, loc, lperm_gi, G):
    for j, p in enumerate(S_):
        tab = loc[j]
        P = lperm_gi[j]
        for i, (A, B) in enumerate(tab):
            exp = tab[i] if P is None else tab[P[i]]
            if (TI.act(p, G, A), TI.act(p, G, B)) != exp:
                return False
        kind, x = centre[p]
        cen = [x] if kind == 'v' else list(x)
        if set(TI.act(p, G, v) for v in cen) != set(cen):
            return False
    return True


def witness(n, h, S_, centre, loc, lperm, gens, gi):
    kind, p, M = gens[gi]
    if kind == 'g':
        G = M
        assert acts_ok(S_, centre, loc, lperm[gi], G)
        return G
    gs = gsig_of(n, h, S_, centre)
    detM = M[0] * M[3] - M[1] * M[2]
    rt = sqrt_frac(detM)
    assert rt is not None, ('det not a square', M)
    Mq = tuple(F(x) / rt for x in M)
    t = qmul(qmul(qinv(gs), Mq), gs)
    for R in (4, 8, 16, 32, 64):
        mods = {q: q ** R for q in S_}
        N = 1
        for q in S_:
            N *= mods[q]
        ent = []
        for x in t:
            x = F(x)
            assert x.denominator % p != 0, ('target not p-integral', t)
            xp = x.numerator * pow(x.denominator, -1, mods[p]) % mods[p]
            ent.append(xp)
        # CRT: = ent mod p^R, = identity mod q^R
        res = []
        for idx, xp in enumerate(ent):
            target_q = 1 if idx in (0, 3) else 0
            Np = mods[p]
            Nq = N // Np
            val = (xp * Nq * pow(Nq, -1, Np) + target_q * Np * pow(Np, -1, Nq)) % N if Nq > 1 else xp
            res.append(val)
        gam = lift_sl2_fast(*res, N)
        G = to_int_prim(qmul(qmul(gs, tuple(F(x) for x in gam)), qinv(gs)))
        detG = G[0] * G[3] - G[1] * G[2]
        if detG > 0 and smooth(S_, detG) and acts_ok(S_, centre, loc, lperm[gi], G):
            return G
    raise RuntimeError(('no witness', n, h, gi))


def run():
    C = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))
    out = {}
    t0 = time.time()
    for (n, h), (fixed, certs) in sorted(C.items()):
        S_ = CG.primes_of(n)
        for ci, c in enumerate(certs):
            centre, gens, loc, lperm = c[0], c[1], c[2], c[3]
            out[(n, h, ci)] = [witness(n, h, S_, centre, loc, lperm, gens, gi) for gi in range(len(gens))]
        print(n, h, f'{time.time() - t0:.0f}s', flush=True)
    pickle.dump(out, open((ROOT + '/data/derived/realise.pkl'), 'wb'))
    print('centres', len(out), 'witnesses', sum(map(len, out.values())),
          'max digits', max(len(str(abs(x))) for ws in out.values() for G in ws for x in G))


if __name__ == '__main__':
    run()
