"""Does the derivable cusp rule (CR) replace the Conway-Norton power rule in MAR-9?

Constraints (all over the 385-label genus-zero universe):
  (C)   n(L(g)) = o(g)
  (V)   a_m(g) = 0 unless h | m+1, for m = 1, 2 (and optionally 3)
  (H)   same order, different a_m  =>  different labels
  (Hrule) h(L(g^p)) = h(L(g)) / gcd(h, p)        [anomaly restriction]
  (CR)  Pole_{L(g)}(k) == Fricke(L(g^k)) for all k
  (PR)  full Conway-Norton power rule (baseline only)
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
import sys, time
from math import gcd
sys.path.insert(0, (ROOT + '/verify2'))
sys.path.insert(0, (ROOT + '/data/derived'))
import ctbl
import rigidity as R
from cusp_rule import pole, fricke, power_class, cn_labels


class RelCSP(R.CSP):
    def add_rel(self, u, v, allowed):
        self.adj[u].setdefault(v, []).append(('rel', allowed))
        self.adj[v].setdefault(u, []).append(('relinv', allowed))

    @staticmethod
    def ok(kind, f, x_self, x_other):
        if kind == 'rel':
            return (x_self, x_other) in f
        if kind == 'relinv':
            return (x_other, x_self) in f
        return R.CSP.ok(kind, f, x_self, x_other)


def build(T, U, coeffs, use_h, use_cr, use_pr, kset='all'):
    k, orders, pm, chi = T['k'], T['orders'], T['powermaps'], T['chi']
    a = {1: [1 + chi[1][c] for c in range(k)],
         2: [1 + chi[1][c] + chi[2][c] for c in range(k)],
         3: [2 + 2 * chi[1][c] + chi[2][c] + chi[3][c] for c in range(k)]}
    doms = [[i for i, (n, h, W) in enumerate(U)
             if n == orders[c] and not any((m + 1) % h and a[m][c] != 0 for m in coeffs)]
            for c in range(k)]
    rels = {}   # (c0, c1) -> allowed pair set (intersected)

    def restrict(c0, c1, pred):
        allowed = frozenset((i, j) for i in doms[c0] for j in doms[c1] if pred(U[i], U[j]))
        key = (c0, c1)
        rels[key] = allowed if key not in rels else rels[key] & allowed

    for c in range(k):
        n = orders[c]
        for p in ctbl.MONSTER_PRIMES:
            c2 = pm[p][c]
            if use_pr:
                restrict(c, c2, lambda x, y, p=p: y == R.power_label(x, p))
            if use_h:
                restrict(c, c2, lambda x, y, p=p: y[1] == x[1] // gcd(x[1], p))
        if use_cr:
            ks = range(n) if kset == 'all' else [d for d in range(1, n + 1) if n % d == 0] if kset == 'div' else [d for d in range(1, n) if n % d == 0 and all(d % q for q in range(2, d) if d % q == 0 and q > 1) and d > 1] if kset == 'prime' else [d for d in range(1, n) if n % d == 0 and d > 1]
            for e in ks:
                c2 = power_class(pm, c, e, n)
                if use_cr == 1:
                    restrict(c, c2, lambda x, y, e=e: pole(x, e) == fricke(y))
                elif use_cr == 2:   # one-way: pole => Fricke
                    restrict(c, c2, lambda x, y, e=e: (not pole(x, e)) or fricke(y))
                else:               # one-way: Fricke => pole
                    restrict(c, c2, lambda x, y, e=e: pole(x, e) or not fricke(y))
    csp = RelCSP(k, doms)
    for (c0, c1), allowed in rels.items():
        if c0 == c1:
            csp.dom0[c0] = frozenset(i for i in csp.dom0[c0] if (i, i) in allowed)
        else:
            csp.add_rel(c0, c1, allowed)
    for c in range(k):
        for c2 in range(c + 1, k):
            if orders[c] == orders[c2] and any(a[m][c] != a[m][c2] for m in coeffs):
                csp.add_neq(c, c2)
    return csp


def ambiguous(csp):
    dom = {v: csp.dom0[v] for v in range(csp.n)}
    dom = csp.ac3(dom, list(dom))
    if dom is None:
        return None
    out, saved = [], list(csp.dom0)
    for c in range(csp.n):
        if len(dom[c]) > 1:
            good = []
            for v in dom[c]:
                csp.dom0 = list(saved)
                csp.dom0[c] = frozenset([v])
                if csp.enumerate(limit=1):
                    good.append(v)
            csp.dom0 = list(saved)
            if len(good) > 1:
                out.append((c, good))
    return out


def main():
    T = ctbl.table()
    T['chi'] = T['chi'] + [ctbl.load()[2][3]]
    assert T['chi'][3][0] == 842609326
    U = R.universe(T['orders'], genus0=True)
    idx = {L: i for i, L in enumerate(U)}
    CN = cn_labels(T)
    for coeffs in [(1, 2)]:
        for name, h, cr, pr, ks in [('Hrule+CR k|n', 1, 1, 0, 'div'), ('Hrule+CR k|n,1<k<n', 1, 1, 0, 'proper'), ('Hrule+CR k=p|n', 1, 1, 0, 'prime')]:
            t0 = time.time()
            csp = build(T, U, coeffs, h, cr, pr, ks)
            sols = csp.enumerate(limit=2)
            is_cn = len(sols) >= 1 and all(U[sols[0][c]] == CN[c] for c in range(T['k']))
            if len(sols) == 1:
                verdict = 'UNIQUE, = CN table' if is_cn else 'UNIQUE but NOT CN (!)'
            elif not sols:
                verdict = 'NO solution (!)'
            else:
                amb = ambiguous(csp)
                verdict = f'not unique; {len(amb)} ambiguous classes: ' + ', '.join(
                    T['names'][c] + ':' + '/'.join(sorted(R.label_str(U[i]) for i in vs)) for c, vs in amb)
            print(f'a{coeffs} {name:14s} -> {verdict}  ({time.time() - t0:.1f}s)', flush=True)


if __name__ == '__main__':
    main()
