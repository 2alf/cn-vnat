"""Cusp rule (CR): a derivable replacement for the W-part of the power rule.

For a label L = (n, h, W), Gamma_L = D^-1 (Gamma0(m) + W) D, m = n/h, D = diag(h, 1).
Pole_L(c) := the SL2(Z)-cusp a/c is Gamma_L-equivalent to infinity
          <=> exists e in W with gcd(c / gcd(h, c), m) = m / e        (c = 0: infinity itself)
Fricke(L) := Pole_L(1)  <=>  m in W.

Generalized moonshine: T_g(gamma tau) ~ Z(g^c, g^d)(tau), whose leading exponent is rho(V(g^c)) - 1.
A Hauptmodul has poles exactly on the Gamma_g-orbit of infinity, so (given nonvanishing leading
coefficients) Pole_{L(g)}(c) = [rho(V(g^c)) < 1] = Pole_{L(g^c)}(1) = Fricke(L(g^c)).

CR:  for every class g and every c:  Pole_{L(g)}(c) == Fricke(L(g^c)).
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
import ctbl
import rigidity as R


def pole(L, c):
    n, h, W = L
    m = n // h
    y = c // gcd(h, c) if c else 0
    return any(gcd(y, m) == m // e for e in W)


def fricke(L):
    return pole(L, 1)


def smooth(k, primes):
    for q in primes:
        while k % q == 0:
            k //= q
    return k == 1


def power_class(pm, c, k, n):
    """class of g^k for g in class c of order n; k is replaced by a Monster-prime-smooth k' = k mod n."""
    k = k % n or n
    while not smooth(k, pm):
        k += n
    x = c
    for q in sorted(pm):
        while k % q == 0:
            x = pm[q][x]
            k //= q
    return x


def check_table(T, Lab):
    bad = []
    for c in range(T['k']):
        n = T['orders'][c]
        for k in range(n):
            ck = power_class(T['powermaps'], c, k, n)
            if pole(Lab[c], k) != fricke(Lab[ck]):
                bad.append((T['names'][c], k, T['names'][ck]))
    return bad


def cn_labels(T):
    cn = {}
    for line in open(R.LABELS_TSV, encoding='utf-8').read().splitlines()[1:]:
        if line.strip():
            a, b = line.split('	')
            cn[a] = R.parse_label(b.strip())
    return [cn[T['names'][c]] for c in range(T['k'])]


if __name__ == '__main__':
    T = ctbl.table()
    CN = cn_labels(T)
    print('example labels:', CN[1], CN[2], CN[T['names'].index('3C')])
    bad = check_table(T, CN)
    print('CR violations on the CN table:', len(bad))
    for b in bad[:40]:
        print('  ', b)
