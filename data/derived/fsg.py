"""Global Γ₀(m) generators for the fixed-set certificates.

For each Monster (n, h) and each prime p | n (in the order of `fss`): [T, λ_p, γ_p] with
λ_p = (1 0; m j 1), m j ≡ p^k (mod p^R), and γ_p = (a b; m p^R d) ∈ Γ₀(m), a ≡ u (mod p^R),
b ≡ 0 (mod p^R), so that on the fixed-set region they act like the local generators.
Checks (mirror of `Classify.chkFSg`): every listed vertex is fixed by all three, every neighbour of
a listed vertex outside the list is moved by one of them.  Output fsg.pkl: (n, h) -> [[T, λ, γ], ...].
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
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import tree_int as TI
import shape_classify as S
import cert_gen as CG


def lam(m, p, k, R):
    mp = m // p ** k                      # p-free part of m (p^k || m)
    j = pow(mp, -1, p ** R)
    return (1, 0, m * j, 1)


def gam(m, p, u, R):
    N = p ** R
    others = m // p ** (S.vp(m, p) or 0)
    # a ≡ u (mod p^R), a ≡ 1 (mod others), so gcd(a, m) = 1
    if others > 1:
        a = (u * others * pow(others, -1, N) + 1 * N * pow(N, -1, others)) % (N * others)
    else:
        a = u % N
    if a == 0:
        a = N
    M = m * N * N
    d = pow(a, -1, M)
    b = (a * d - 1) // (m * N)
    G = (a, b, m * N, d)
    assert G[0] * G[3] - G[1] * G[2] == 1 and G[2] % m == 0 and b % N == 0
    return G


def check(p, verts, gens):
    vs = set(verts)
    for v in verts:
        for g in gens:
            if TI.act(p, g, v) != v:
                return False
        for w in CG.neighbours(p, v):
            if w not in vs and all(TI.act(p, g, w) == w for g in gens):
                return False
    return True


def run():
    C = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))
    out = {}
    for (n, h), (fixed, certs) in sorted(C.items()):
        m = n // h
        gss = []
        for p in CG.primes_of(n):
            k = S.vp(m, p) or 0
            verts = fixed[p][1] if p in fixed else [CG.V(p, 0)]
            u = CG.unit_gen(p)
            for R in (6, 10, 16, 24):
                gs = [(1, 1, 0, 1), lam(m, p, k, R), gam(m, p, u, R)]
                if check(p, verts, gs):
                    break
            else:
                raise RuntimeError(('fsg', n, h, p))
            gss.append(gs)
        out[(n, h)] = gss
    pickle.dump(out, open((ROOT + '/data/derived/fsg.pkl'), 'wb'))
    print('pairs', len(out), 'max digits', max(len(str(abs(x))) for g in out.values() for gs in g for G in gs for x in G))


if __name__ == '__main__':
    run()
