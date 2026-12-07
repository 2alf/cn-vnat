"""Catalogue-free assignment rigidity: independent re-check.

Usage: python -I rigidity.py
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
import os, sys, time, re, itertools
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from math import gcd
import ctbl
import genus as G

LABELS_TSV = (ROOT + '/data/monster_cn_labels.tsv')
PRIMES = ctbl.MONSTER_PRIMES


# ------------------------------------------------------------------ labels --

def subgroups(m):
    """all subsets of Hall divisors of m containing 1 closed under e*f/gcd(e,f)^2"""
    H = G.hall_divisors(m)
    others = [e for e in H if e != 1]
    out = []
    for r in range(len(others) + 1):
        for sub in itertools.combinations(others, r):
            W = {1, *sub}
            if all((e * f) // gcd(e, f) ** 2 in W for e in W for f in W):
                out.append(frozenset(W))
    return out


def closure(gens):
    W = {1, *gens}
    while True:
        new = {(e * f) // gcd(e, f) ** 2 for e in W for f in W} | W
        if new == W:
            return frozenset(W)
        W = new


def label_str(L):
    n, h, W = L
    m = n // h
    s = str(n) + (f"|{h}" if h > 1 else "")
    allW = frozenset(G.hall_divisors(m))
    if n == 1:
        return "1"
    if len(W) == 1:
        return s + "-"
    if W == allW:
        return s + "+"
    return s + "+" + ",".join(str(e) for e in sorted(W) if e != 1)


def parse_label(s):
    mt = re.fullmatch(r'(\d+)(?:\|(\d+))?([+-]?)([\d,]*)', s)
    assert mt, s
    n = int(mt.group(1))
    h = int(mt.group(2) or 1)
    sign, rest = mt.group(3), mt.group(4)
    m = n // h
    assert n % h == 0
    if sign == '+' and rest == '':
        W = frozenset(G.hall_divisors(m))
    elif sign == '+':
        gens = [int(x) for x in rest.split(',')]
        for e in gens:
            assert m % e == 0 and gcd(e, m // e) == 1, (s, e)
        W = closure(gens)
    else:
        assert rest == ''
        W = frozenset([1])
    return (n, h, W)


def power_label(L, p):
    n, h, W = L
    n2, h2 = n // gcd(n, p), h // gcd(h, p)
    m2 = n2 // h2
    return (n2, h2, frozenset(e for e in W if m2 % e == 0))


def universe(orders, genus0=True):
    U = []
    for n in sorted(set(orders)):
        for h in range(1, n + 1):
            if gcd(n, 24) % h:
                continue
            m = n // h
            for W in subgroups(m):
                if genus0 and G.genus_quotient(m, W) != 0:
                    continue
                U.append((n, h, W))
    return U


# ------------------------------------------------------- #CSP counter ---------

class CSP:
    """binary CSP; constraints: ('fun', f) meaning val[v] = f[val[u]] (u->v),
    or ('neq',) meaning val[u] != val[v]."""

    def __init__(self, nvars, domains):
        self.n = nvars
        self.dom0 = [frozenset(d) for d in domains]
        self.adj = [dict() for _ in range(nvars)]  # v -> list of checks

    def add_fun(self, u, v, f):
        # store compatibility as predicate on (x_u, x_v)
        self.adj[u].setdefault(v, []).append(('f', f))      # from u: x_v == f[x_u]
        self.adj[v].setdefault(u, []).append(('finv', f))   # from v: f[x_u] == x_v

    def add_neq(self, u, v):
        self.adj[u].setdefault(v, []).append(('neq', None))
        self.adj[v].setdefault(u, []).append(('neq', None))

    @staticmethod
    def ok(kind, f, x_self, x_other):
        if kind == 'f':
            return f.get(x_self) == x_other
        if kind == 'finv':
            return f.get(x_other) == x_self
        return x_self != x_other

    def supported(self, u, x, v, dv):
        for kind, f in self.adj[u][v]:
            pass
        checks = self.adj[u][v]
        for y in dv:
            if all(self.ok(k, f, x, y) for k, f in checks):
                return True
        return False

    def ac3(self, dom, queue_vars):
        dom = dict(dom)
        queue = list(queue_vars)
        inq = set(queue)
        while queue:
            v = queue.pop()
            inq.discard(v)
            dv = dom[v]
            for u in self.adj[v]:
                if u not in dom:
                    continue
                du = dom[u]
                nd = frozenset(x for x in du if self.supported(u, x, v, dv))
                if nd != du:
                    if not nd:
                        return None
                    dom[u] = nd
                    if u not in inq:
                        queue.append(u)
                        inq.add(u)
        return dom

    def count(self, extra_unary=None):
        dom = {v: self.dom0[v] for v in range(self.n)}
        if any(not d for d in dom.values()):
            return 0
        dom = self.ac3(dom, list(dom))
        if dom is None:
            return 0
        self.cache = {}
        self.nodes = 0
        return self._count(dom)

    def _components(self, dom):
        free = [v for v in dom if len(dom[v]) > 1]
        fs = set(free)
        seen, comps = set(), []
        for v in free:
            if v in seen:
                continue
            comp, stack = [], [v]
            seen.add(v)
            while stack:
                x = stack.pop()
                comp.append(x)
                for y in self.adj[x]:
                    if y in fs and y not in seen:
                        seen.add(y)
                        stack.append(y)
            comps.append(comp)
        return comps

    def _count(self, dom):
        self.nodes += 1
        total = 1
        for comp in self._components(dom):
            key = frozenset((v, dom[v]) for v in comp)
            if key in self.cache:
                c = self.cache[key]
            else:
                c = self._count_comp({v: dom[v] for v in comp})
                self.cache[key] = c
            if c == 0:
                return 0
            total *= c
        return total

    def _count_comp(self, dom):
        # branch on smallest domain, tie -> most neighbours
        v = min(dom, key=lambda x: (len(dom[x]), -len(self.adj[x])))
        c = 0
        for x in sorted(dom[v], key=repr):
            d2 = dict(dom)
            d2[v] = frozenset([x])
            d2 = self.ac3(d2, [v])
            if d2 is None:
                continue
            c += self._count(d2)
        return c

    def enumerate(self, limit=1000):
        dom = {v: self.dom0[v] for v in range(self.n)}
        dom = self.ac3(dom, list(dom))
        out = []
        if dom is None:
            return out

        def rec(dom):
            if len(out) >= limit:
                return
            free = [v for v in dom if len(dom[v]) > 1]
            if not free:
                out.append({v: next(iter(d)) for v, d in dom.items()})
                return
            v = min(free, key=lambda x: (len(dom[x]), -len(self.adj[x])))
            for x in sorted(dom[v], key=repr):
                d2 = dict(dom)
                d2[v] = frozenset([x])
                d2 = self.ac3(d2, [v])
                if d2 is not None:
                    rec(d2)
        rec(dom)
        return out


# --------------------------------------------------------------- setup -------

def build(T, U, use_V, use_H):
    k = T['k']
    orders, pm, chi = T['orders'], T['powermaps'], T['chi']
    a1 = [1 + chi[1][c] for c in range(k)]
    a2 = [1 + chi[1][c] + chi[2][c] for c in range(k)]
    idx = {L: i for i, L in enumerate(U)}
    doms = []
    for c in range(k):
        d = []
        for i, L in enumerate(U):
            n, h, W = L
            if n != orders[c]:
                continue
            if use_V:
                if (1 + 1) % h and a1[c] != 0:
                    continue
                if (2 + 1) % h and a2[c] != 0:
                    continue
            d.append(i)
        doms.append(d)
    csp = CSP(k, doms)
    # power-rule maps
    fmaps = {}
    for p in PRIMES:
        f = {}
        for i, L in enumerate(U):
            L2 = power_label(L, p)
            if L2 in idx:
                f[i] = idx[L2]
        fmaps[p] = f
    for c in range(k):
        for p in PRIMES:
            c2 = pm[p][c]
            if c2 == c and gcd(orders[c], p) == 1:
                # constraint L(c) = L(c): satisfied iff f_p fixes the label (it does
                # for p not dividing n); still restrict domain to be safe
                csp.dom0[c] = frozenset(x for x in csp.dom0[c] if fmaps[p].get(x) == x)
                continue
            assert c2 != c
            csp.add_fun(c, c2, fmaps[p])
    if use_H:
        for c in range(k):
            for c2 in range(c + 1, k):
                if orders[c] == orders[c2] and a1[c] != a1[c2]:
                    csp.add_neq(c, c2)
    return csp


def check_assignment(T, Lab, U, use_V=True, use_H=True):
    """direct check of (C),(V),(H) for a given assignment class -> label"""
    k = T['k']
    orders, pm, chi = T['orders'], T['powermaps'], T['chi']
    a1 = [1 + chi[1][c] for c in range(k)]
    a2 = [1 + chi[1][c] + chi[2][c] for c in range(k)]
    errs = []
    Uset = set(U)
    for c in range(k):
        L = Lab[c]
        if L not in Uset:
            errs.append(('notinU', c, label_str(L)))
        if L[0] != orders[c]:
            errs.append(('order', c))
        for p in PRIMES:
            if Lab[pm[p][c]] != power_label(L, p):
                errs.append(('power', c, p, label_str(Lab[pm[p][c]]), label_str(power_label(L, p))))
        h = L[1]
        if use_V:
            if 2 % h and a1[c] != 0:
                errs.append(('V1', c))
            if 3 % h and a2[c] != 0:
                errs.append(('V2', c))
    if use_H:
        for c in range(k):
            for c2 in range(k):
                if Lab[c] == Lab[c2] and a1[c] != a1[c2]:
                    errs.append(('H', c, c2))
    return errs


def main():
    t0 = time.time()
    T = ctbl.table()
    k, names, orders = T['k'], T['names'], T['orders']
    out = []
    P = lambda *a: (print(*a), out.append(' '.join(str(x) for x in a)))

    # CN labels
    cn = {}
    for line in open(LABELS_TSV, encoding='utf-8').read().splitlines()[1:]:
        if not line.strip():
            continue
        cname, lab = line.split('\t')
        cn[cname] = parse_label(lab.strip())
    assert set(cn) == set(names), set(cn) ^ set(names)
    CN = [cn[names[c]] for c in range(k)]
    assert all(CN[c][0] == orders[c] for c in range(k))

    U = universe(orders, genus0=True)
    U_all = universe(orders, genus0=False)
    P("|U| (genus 0) =", len(U))
    P("|U_all| (no genus filter) =", len(U_all))
    distinctCN = set(CN)
    P("distinct CN labels among 194 classes:", len(distinctCN))
    notin = [names[c] + ':' + label_str(CN[c]) for c in range(k) if CN[c] not in set(U)]
    P("CN labels not in U:", notin if notin else "none")
    # CN groups all genus zero
    P("all CN groups genus 0:", all(G.genus_quotient(L[0] // L[1], L[2]) == 0 for L in distinctCN))
    errs = check_assignment(T, CN, U)
    P("CN assignment satisfies (C),(V),(H) directly:", not errs, errs[:5])

    results = {}
    for name, UU, V, H in [("(C)+(V)+(H), genus-0 U", U, True, True),
                           ("(C)+(V), genus-0 U", U, True, False),
                           ("(C)+(H), genus-0 U", U, False, True),
                           ("(C) alone, genus-0 U", U, False, False),
                           ("(C)+(V)+(H), all well-formed labels", U_all, True, True),
                           ("(C)+(V), all well-formed labels", U_all, True, False),
                           ]:
        t1 = time.time()
        csp = build(T, UU, V, H)
        cnt = csp.count()
        P(f"#solutions {name}: {cnt}   [{time.time() - t1:.1f}s, {csp.nodes} nodes]")
        results[name] = (cnt, csp, UU)

    # details for small counts
    for name in ["(C)+(V)+(H), genus-0 U", "(C)+(V), genus-0 U"]:
        cnt, csp, UU = results[name]
        if cnt <= 200:
            sols = csp.enumerate(limit=1000)
            assert len(sols) == cnt
            P(f"\n{name}: {cnt} solution(s)")
            for si, s in enumerate(sols):
                Lab = [UU[s[c]] for c in range(k)]
                e = check_assignment(T, Lab, UU, use_H=('(H)' in name))
                assert not e, e[:3]
                diff = [f"{names[c]}: {label_str(Lab[c])} (CN {label_str(CN[c])})"
                        for c in range(k) if Lab[c] != CN[c]]
                P(f"  sol {si}: {'== Conway-Norton' if not diff else 'differs at ' + str(len(diff)) + ' classes: ' + '; '.join(diff)}")
    # all-labels universe: show which labels the non-CN solutions use (sample)
    cnt, csp, UU = results["(C)+(V)+(H), all well-formed labels"]
    sols = csp.enumerate(limit=5)
    P("\nsample solutions over all well-formed labels (first 5):")
    for si, s in enumerate(sols):
        Lab = [UU[s[c]] for c in range(k)]
        diff = [f"{names[c]}: {label_str(Lab[c])} (g={G.genus_quotient(Lab[c][0] // Lab[c][1], Lab[c][2])}; CN {label_str(CN[c])})"
                for c in range(k) if Lab[c] != CN[c]]
        P(f"  sol {si}: differs at {len(diff)}: " + '; '.join(diff[:8]) + (' ...' if len(diff) > 8 else ''))
    P("\ntotal time %.1fs" % (time.time() - t0))
    open(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'rigidity_output.txt'), 'w').write('\n'.join(out) + '\n')


if __name__ == '__main__':
    main()
