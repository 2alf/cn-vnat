"""σ data and global forbidden-point witnesses for every centre.

sig[(n,h,ci)] : per prime, the integer matrix σ_p = sigma_local(p, centre_p).
kws[(n,h,ci)] : per entry of the forbidden list Fw: for word entries, K = product of the global
               realisation witnesses along the word (fixes D L1, maps b0 to O[o]); else identity.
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
import cert_gen as CG


def mm(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def prim(M):
    g = math.gcd(math.gcd(M[0], M[1]), math.gcd(M[2], M[3]))
    return tuple(x // g for x in M)


def run():
    C = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))
    RW = pickle.load(open((ROOT + '/data/derived/realise.pkl'), 'rb'))
    sig, kws = {}, {}
    bad = 0
    for (n, h), (fixed, certs) in sorted(C.items()):
        S_ = CG.primes_of(n)
        m = n // h
        for ci, c in enumerate(certs):
            centre, gens, loc, lperm, O, operm, F, Fwit = c[:8]
            sig[(n, h, ci)] = [CG.sigma_local(p, centre[p]) for p in S_]
            ws = RW[(n, h, ci)]
            base = [loc[j][0] for j in range(len(S_))]
            dl1 = [CG.V(p, CG.S.vp(h, p) or 0) for p in S_]
            ks = []
            for o, wit in zip(F, Fwit):
                if wit[0] != 'Y':
                    ks.append((1, 0, 0, 1))
                    continue
                K = (1, 0, 0, 1)
                for gi in wit[1]:
                    K = prim(mm(ws[gi], K))
                ok = True
                for j, p in enumerate(S_):
                    if TI.act(p, K, dl1[j]) != dl1[j]:
                        ok = False
                    if (TI.act(p, K, base[j][0]), TI.act(p, K, base[j][1])) != loc[j][O[o][j]]:
                        ok = False
                if not ok:
                    bad += 1
                ks.append(K)
            kws[(n, h, ci)] = ks
    print('centres', len(sig), 'bad K', bad,
          'max K digits', max((len(str(abs(x))) for v in kws.values() for K in v for x in K), default=0))
    pickle.dump((sig, kws), open((ROOT + '/data/derived/centre_data.pkl'), 'wb'))


if __name__ == '__main__':
    run()
