"""Cross-check link_mirror.label on every certified block against the universe of full_csp2.py."""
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
import sys, pickle, time
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
sys.argv = [sys.argv[0]]
import full_csp2 as FC
import link_mirror as LM
E = FC.E
GZ = FC.GZ
gz = lambda n, h, W: (n, h, tuple(W)) in GZ
C = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))


def ulab(L):
    n, h, W = L
    extra = isinstance(W, tuple) and W and W[0] == 'X'
    pp, ts, rh = FC.INFO[L]
    return (n, h, () if extra else tuple(W), bool(extra), tuple(sorted(k for k, v in pp.items() if v)),
            tuple(sorted((k, r.numerator, r.denominator) for k, r in rh.items())), tuple(sorted(ts)))


U = {ulab(L) for n in FC.by_n for L in FC.by_n[n]}
EXC = {(n, h, tuple(sorted(k for k in LM.divisorsN(n) if FC._pole((n, h, frozenset(W)), k))))
       for (n, h), W in FC.EXCL_PATTERNS.items()}
print('universe', len(U), 'excluded patterns', sorted(EXC))
got, reasons, bad, RS, GW = set(), {}, [], {}, {}
EC = pickle.load(open((ROOT + '/data/derived/excl_certs.pkl'), 'rb'))
t0 = time.time()
for (n, h), (fixed, certs) in sorted(C.items()):
    for ci, c in enumerate(certs):
        centre, gens, loc, lperm, O, operm, Fl, Fw, A, L, outA, joins, k, j, al, alf = c
        S = LM.divisorsN(n)
        S = [p for p in S if p > 1 and all(p % q for q in range(2, p))]
        kp = [k[p] for p in S]
        rows, grows = [], []
        base = [loc[jj][0] for jj in range(len(S))]
        for bi, J in enumerate(L):
            pairs = [[loc[jj][O[o][jj]] for jj in range(len(S))] for o in J]
            w = EC.get((n, h, ci, bi), (None, None))[1]
            grows.append(w)
            if w is not None:
                assert LM.gal_ok(n, h, S, base, pairs, w), ('galois cert', n, h, ci, bi)
                reasons['galois'] = reasons.get('galois', 0) + 1
                rows.append(None)
                continue
            if LM.excl_ok(n, h, S, base, pairs, J):
                reasons['excluded (identified)'] = reasons.get('excluded (identified)', 0) + 1
                rows.append(None)
                continue
            res = LM.label(n, h, S, kp, loc, O, J, al, gz)
            if res[0] == 'filtered':
                reasons[res[1]] = reasons.get(res[1], 0) + 1
                if res[1] == 'AL genus':      # witnesses anyway (robust to the genus formula used)
                    res2 = LM.label(n, h, S, kp, loc, O, J, al, lambda *a: True)
                    rows.append(res2[2])
                else:
                    rows.append(res[2] if len(res) > 2 else None)
                continue
            lab, rs = res[1], res[2]
            rows.append(rs)
            if lab in U:
                got.add(lab)
            else:
                bad.append(((n, h), ci, lab))
        RS[(n, h, ci)] = rows
        GW[(n, h, ci)] = grows
    print(n, h, f'{time.time() - t0:.0f}s', flush=True) if n % 10 == 0 else None
print('reasons', reasons)
print('labels hit', len(got), 'of', len(U), 'missing from hits:', sorted(U - got)[:10])
print('NOT IN UNIVERSE:', len(bad), bad[:10])
pickle.dump(RS, open((ROOT + '/data/derived/link_rs.pkl'), 'wb'))
pickle.dump(GW, open((ROOT + '/data/derived/link_gw.pkl'), 'wb'))
