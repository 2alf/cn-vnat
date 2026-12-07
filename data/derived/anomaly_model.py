"""Find anomaly representatives anom(c) in Z/n (n = o(c)) for the CN table such that
  * anom(c) has additive order h(cn c),
  * p | n:  anom(c^p) = anom(c)            in Z/(n/p),
  * p ∤ n:  anom(c^p) = p^2 * anom(c)      in Z/n.
This is a model of the `Moonshine` anomaly hypotheses (non-vacuity), not a computation of the
true anomaly of V♮.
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
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import ctbl
from cusp_rule import cn_labels

T = ctbl.table()
k_, orders, pm = T['k'], T['orders'], T['powermaps']
CN = cn_labels(T)
P = ctbl.MONSTER_PRIMES


def order(a, n):
    return n // gcd(n, a)


cands = [[a for a in range(orders[c]) if order(a, orders[c]) == CN[c][1]] for c in range(k_)]


def ok_pair(c, a, d, b):
    """constraints between c (value a) and d = pm[p][c] (value b), for all p with pm[p][c] == d"""
    n = orders[c]
    for p in P:
        if pm[p][c] != d:
            continue
        if n % p == 0:
            if (b - a) % (n // p):
                return False
        elif (b - p * p * a) % n:
            return False
    return True


# simple backtracking in order of increasing element order (powers have smaller order)
order_idx = sorted(range(k_), key=lambda c: orders[c])
val = {}


def consistent(c, a):
    for p in P:
        d = pm[p][c]
        if d == c:
            if not ok_pair(c, a, c, a):
                return False
        elif d in val and not ok_pair(c, a, d, val[d]):
            return False
    for d in val:
        for p in P:
            if pm[p][d] == c and not ok_pair(d, val[d], c, a):
                return False
    return True


def solve(i):
    if i == len(order_idx):
        return True
    c = order_idx[i]
    for a in cands[c]:
        if consistent(c, a):
            val[c] = a
            if solve(i + 1):
                return True
            del val[c]
    return False


if __name__ == '__main__':
    found = solve(0)
    print('model found:', found)
    if found:
        print('anomTbl := [' + ', '.join(str(val[c]) for c in range(k_)) + ']')
