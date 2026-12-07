"""Classify every admissible group G for every Monster element order n and h | gcd(n, 24).
Output (pickle): (n, h) -> list of (W or None, pole pattern or None) for distinct groups."""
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
import sys, time, pickle
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import ctbl
import shape_classify as S

T = ctbl.table()
orders = sorted(set(T['orders']))
out = {}
for n in orders:
    for h in [1, 2, 3, 4, 6, 8, 12, 24]:
        if n % h:
            continue
        t0 = time.time()
        C, res = S.classify(n, h)
        seen, gen = {}, {}
        for c, r in res:
            for gk, W, g in r['groups']:
                seen[gk] = W
                if g is not None:
                    assert gen.get(gk, g) == g
                    gen[gk] = g
        groups = []
        for gk, W in seen.items():
            pp = S.pole_pattern(gk, C.S, n, h)
            ts, rh = S.anomaly_types(gk, C.S, n, h, pp) if pp is not None else (None, None)
            groups.append((W, pp, gen.get(gk), ts, rh))
        out[(n, h)] = groups
        nal = sum(1 for W, pp, g, ts, rh in groups if W is not None)
        nxc = [g for W, pp, g, ts, rh in groups if W is None and pp is not None and ts]
        print(f'{n:4d} {h:3d}  AL {nal:3d}  extra a-consistent {len(nxc):3d}  genus0 {nxc.count(0):3d}  unknown {nxc.count(None):3d}  {time.time() - t0:.1f}s', flush=True)
pickle.dump(out, open((ROOT + '/data/derived/shape_all.pkl'), 'wb'))
print('done')
