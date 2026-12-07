"""Emulate the Lean propagation step for MAR-18 (derived rules) exactly, synchronously.

keepD D c l :=
   Hrule fwd : for all p in monsterPrimes, some l' in D[pw p c] with l'.h == l.h / gcd(l.h, p)
   Hrule bwd : for all (d, p) parents of c, some l' in D[d] with l.h == l'.h / gcd(l'.h, p)
   CR fwd    : for all k in divisorsN(ord c), some l' in D[powK c k] with pole l k == fricke l'
   CR bwd    : for all (d, k) in crParents[c], some l' in D[d] with pole l' k == fricke l
   Coh       : for all d, D[d] == [l] -> a1(c) == a1(d)
Writes the round literals for the Lean data file.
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
import sys, json
from math import gcd
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import ctbl
import rigidity as R
from cusp_rule import pole, fricke, cn_labels

T = ctbl.table()
k_, orders, pm, chi = T['k'], T['orders'], T['powermaps'], T['chi']
P = ctbl.MONSTER_PRIMES
a1 = [1 + chi[1][c] for c in range(k_)]
a2 = [1 + chi[1][c] + chi[2][c] for c in range(k_)]
CN = cn_labels(T)
U = R.universe(orders, genus0=True)


def vp(p, n):
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def factor_list(k):
    return [p for p in P for _ in range(vp(p, k))]


def powK(c, k):
    for p in factor_list(k):
        c = pm[p][c]
    return c


def divisorsN(n):
    return [d for d in range(n + 1) if d != 0 and n % d == 0]


parents = [[(d, p) for d in range(k_) for p in P if pm[p][d] == c and d != c] for c in range(k_)]
crpar = [[(d, k) for d in range(k_) for k in divisorsN(orders[d]) if powK(d, k) == c] for c in range(k_)]


def van_ok(c, L):
    n, h, W = L
    return (2 % h == 0 or a1[c] == 0) and (3 % h == 0 or a2[c] == 0)


def step(D, bwd=True):
    out = []
    for c in range(k_):
        keep = []
        for L in D[c]:
            ok = all(any(L2[1] == L[1] // gcd(L[1], p) for L2 in D[pm[p][c]]) for p in P)
            ok = ok and all(any(pole(L, k) == fricke(L2) for L2 in D[powK(c, k)]) for k in divisorsN(orders[c]))
            if bwd:
                ok = ok and all(any(L[1] == L2[1] // gcd(L2[1], p) for L2 in D[d]) for d, p in parents[c])
                ok = ok and all(any(pole(L2, k) == fricke(L) for L2 in D[d]) for d, k in crpar[c])
            ok = ok and all(not (D[d] == [L]) or a1[c] == a1[d] for d in range(k_))
            if ok:
                keep.append(L)
        out.append(keep)
    return out


def canon(L):
    return (L[0], L[1], tuple(sorted(L[2])))


if __name__ == '__main__':
    bwd = '--nobwd' not in sys.argv
    gz = {}
    for L in U:
        gz.setdefault(L[0], []).append(canon(L))
    for n in gz:
        gz[n].sort(key=lambda L: (L[1], L[2]))    # Lean gzTable order: by h, then W lexicographic
    D = [[L for L in gz[orders[c]] if van_ok(c, L)] for c in range(k_)]
    rounds = [D]
    print('round 0 total', sum(map(len, D)))
    for r in range(1, 30):
        D2 = step(D, bwd)
        print(f'round {r} total', sum(map(len, D2)), flush=True)
        rounds.append(D2)
        if D2 == D:
            break
        D = D2
    final_ok = all(len(D[c]) == 1 and D[c][0] == canon(CN[c]) for c in range(k_))
    print('fixpoint singletons = CN:', final_ok)
    json.dump({'rounds': rounds, 'crpar': crpar},
              open((ROOT + '/data/derived/derived_rounds.json'), 'w'))
