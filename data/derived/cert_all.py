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
import sys, time, itertools, pickle
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import ctbl, shape_classify as S
import cert_gen as CG
T = ctbl.table(); orders = sorted(set(T['orders']))
allc = {}
tot = dict(centres=0, pts=0, steps=0, acts=0, L=0, words=0)
t0 = time.time()
for n in orders:
    for h in [1, 2, 3, 4, 6, 8, 12, 24]:
        if n % h: continue
        S_ = CG.primes_of(n); m = n // h
        per = []
        fixed = {}
        for p in S_:
            k = S.vp(m, p) or 0
            if k == 0:
                per.append([('v', CG.V(p, 0))])
            else:
                Vs, E, moved = CG.fixed_set(p, k)
                fixed[p] = (k, Vs, E)
                per.append([('v', v) for v in Vs] + [('e', e) for e in E])
        certs = []
        for combo in itertools.product(*per):
            cc = CG.CentreCert(n, h, dict(zip(S_, combo)))
            certs.append(cc)
            tot['centres'] += 1; tot['pts'] += len(cc.O); tot['L'] += len(cc.L)
            tot['steps'] += sum(len(s) for _, s in cc.outA) + sum(len(j[3]) for j in cc.joins)
            tot['words'] += sum(len(e[1]) for _, s in cc.outA for e in s) + sum(len(e[1]) for j in cc.joins for e in j[3])
            tot['acts'] += sum(len(t) * 2 * sum(1 for g in cc.gens if CG.gen_at(g, p) is not None) for t, p in zip(cc.loc, cc.S))
        allc[(n, h)] = (fixed, certs)
        print(n, h, len(certs), f'{time.time() - t0:.0f}s', flush=True)
print(tot)
pickle.dump({k: (v[0], [(c.centre, c.gens, c.loc, c.lperm, c.O, c.operm, c.F, c.Fwit, c.A, c.L, c.outA, c.joins, c.k, c.j, c.al, c.alflags) for c in v[1]]) for k, v in allc.items()},
            open((ROOT + '/data/derived/certs.pkl'), 'wb'))
