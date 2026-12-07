"""Independent minimal parser for the GAP ctbllib table "M" (ctomonst.tbl).

Extracts: centralizer orders, p-power maps, irreducible characters (integer
entries only; non-integer cyclotomic expressions are kept as raw strings),
derives element orders from the power maps alone and ATLAS-style class names.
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
from fractions import Fraction
import re

TBL = (ROOT + '/data/ctomonst.tbl')
MONSTER_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 41, 47, 59, 71]


def _split_top(text):
    """Split the body of a GAP list (without outer brackets) at depth-0 commas."""
    parts, depth, cur, instr = [], 0, [], False
    for ch in text:
        if instr:
            cur.append(ch)
            if ch == '"':
                instr = False
            continue
        if ch == '"':
            instr = True
            cur.append(ch)
        elif ch in '[(':
            depth += 1
            cur.append(ch)
        elif ch in '])':
            depth -= 1
            cur.append(ch)
        elif ch == ',' and depth == 0:
            parts.append(''.join(cur).strip())
            cur = []
        else:
            cur.append(ch)
    parts.append(''.join(cur).strip())
    return parts


def _match_close(text, i):
    """text[i] == '[' ; return index of matching ']'."""
    depth, instr = 0, False
    for j in range(i, len(text)):
        ch = text[j]
        if instr:
            if ch == '"':
                instr = False
            continue
        if ch == '"':
            instr = True
        elif ch in '[(':
            depth += 1
        elif ch in '])':
            depth -= 1
            if depth == 0:
                return j
    raise ValueError("unbalanced")


def parse_value(s):
    s = s.strip()
    if s == '':
        return None  # hole
    if s.startswith('['):
        j = _match_close(s, 0)
        assert j == len(s) - 1, s[:80]
        body = s[1:-1]
        if body.strip() == '':
            return []
        items = _split_top(body)
        # GAP: trailing comma does not create a hole at the end; '[,x]' has hole at pos 1
        return [parse_value(x) for x in items]
    if re.fullmatch(r'-?\d+', s):
        return int(s)
    return ('RAW', s)


def load():
    raw = open(TBL, encoding='latin-1').read()
    raw = raw.replace('\\\n', '')
    start = raw.index('MOT("M",')
    i = start + len('MOT("M",')
    fields = []
    # parse the first 5 list arguments: text, centralizers, powermaps, irreducibles, automorphisms
    while len(fields) < 4:
        while raw[i] in ' \n\r\t,':
            i += 1
        assert raw[i] == '[', raw[i:i + 40]
        j = _match_close(raw, i)
        fields.append(raw[i:j + 1])
        i = j + 1
    text, cent_s, pm_s, irr_s = fields
    cent = parse_value(cent_s)
    pm = parse_value(pm_s)
    irr = parse_value(irr_s)
    k = len(cent)
    powermaps = {}
    for idx, v in enumerate(pm, start=1):
        if v is not None:
            assert len(v) == k
            powermaps[idx] = [x - 1 for x in v]  # 0-based class indices
    return cent, powermaps, irr


def power(powermaps, c, n):
    """class of g^n for g in class c, n with prime factors among powermap primes."""
    m = n
    for p in sorted(powermaps):
        while m % p == 0:
            c = powermaps[p][c]
            m //= p
    assert m == 1
    return c


def smooth(n):
    m = n
    for p in MONSTER_PRIMES:
        while m % p == 0:
            m //= p
    return m == 1


def element_orders(powermaps, k):
    orders = []
    for c in range(k):
        n = 1
        while True:
            if smooth(n) and power(powermaps, c, n) == 0:
                break
            n += 1
            assert n < 10000
        orders.append(n)
    return orders


def class_names(orders):
    letters = 'ABCDEFGHIJKLMNOPQRSTUVWXYZ'
    seen, names = {}, []
    for o in orders:
        t = seen.get(o, 0)
        seen[o] = t + 1
        names.append(f"{o}{letters[t]}")
    return names


def table():
    cent, powermaps, irr = load()
    k = len(cent)
    assert sorted(powermaps) == MONSTER_PRIMES, sorted(powermaps)
    orders = element_orders(powermaps, k)
    names = class_names(orders)
    chi = []
    for r in range(3):
        row = irr[r]
        assert all(isinstance(x, int) for x in row), f"char {r} not integral"
        chi.append(row)
    assert chi[0][0] == 1 and chi[1][0] == 196883 and chi[2][0] == 21296876
    # sanity: centralizer divisible by element order, |C(1)| = group order
    for c in range(k):
        assert cent[c] % orders[c] == 0
    # orthonormality of chi_1..chi_3 (exact rational arithmetic)
    for a in range(3):
        for b in range(3):
            ip = sum(Fraction(chi[a][c] * chi[b][c], cent[c]) for c in range(k))
            assert ip == (1 if a == b else 0), (a, b, ip)
    # column orthogonality-style check: sum_chi |class| ... use class equation
    G = cent[0]
    assert sum(Fraction(G, cent[c]) for c in range(k)) == G
    # power maps: p-power of class c has order n/gcd(n,p)
    from math import gcd
    for p, mp in powermaps.items():
        for c in range(k):
            assert orders[mp[c]] == orders[c] // gcd(orders[c], p)
    return dict(k=k, cent=cent, powermaps=powermaps, orders=orders,
                names=names, chi=chi)


if __name__ == '__main__':
    T = table()
    print("classes", T['k'])
    print("orders", sorted(set(T['orders'])))
    print(T['names'][:20])
