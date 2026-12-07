"""Certificate generator for the S2 classification (integer arithmetic only, mirrors Tree.lean).

For each Monster element order n and h | gcd(n,24), each candidate fixed point c of Gamma_0(m)
(m = n/h) on the product of Bruhat-Tits trees, it produces:
  * generators of the image of Stab(c) (local SL2 generators at each prime, global Atkin-Lehner-type
    elements at edge primes), as integer matrices;
  * local pair tables (orbit of (v0, v_{-k}) at each prime), global orbit O with permutations;
  * forbidden points F: images of the base pair under T^{1/q} (when T^{1/q} fixes c), and points of
    Stab(D L1)·b0 other than b0 (each with a generator word as witness);
  * admissible region A, admissible rule-closed sets L, derivations (BlockCert.Cert).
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
import sys, math, json
from fractions import Fraction as F
sys.path.insert(0, (ROOT + '/data/derived'))
sys.path.insert(0, (ROOT + '/verify2'))
import tree_int as TI
import shape_classify as S


def V(p, a, b=F(0)):
    return TI.from_frac_vertex(p, (a, S.red(F(b), a, p)))


def act(p, g, v):
    return TI.act(p, g, v)


def neighbours(p, v):
    a, B, e = v
    b = F(B, p ** e)
    out = [V(p, a + 1, b + i * F(p) ** a) for i in range(p)]
    out.append(V(p, a - 1, b))
    return out


def primes_of(n):
    return [p for p in range(2, n + 1) if n % p == 0 and all(p % q for q in range(2, p))]


def unit_gen(p):
    if p == 2:
        return 5
    for x in range(2, p * p):
        if all(pow(x, (p * (p - 1)) // q, p * p) != 1 for q in primes_of(p * (p - 1))):
            return x


def gamma0_local_gens(p, k):
    u = unit_gen(p)
    # diag(u, 1/u) scaled: (u^2, 0; 0, 1) is NOT the same class; use the integer matrix (u, 0; 0, u^-1 mod)?
    # keep projective class exactly: diag(u, 1/u) ~ diag(u^2, 1)
    return [(1, 1, 0, 1), (1, 0, p ** k, 1), (u * u, 0, 0, 1)]


def fixed_set(p, k):
    gens = gamma0_local_gens(p, k)
    root = V(p, 0)
    Vs, seen, frontier, moved = [root], {root}, [root], []
    while frontier:
        nxt = []
        for v in frontier:
            for w in neighbours(p, v):
                if w in seen:
                    continue
                seen.add(w)
                if all(act(p, g, w) == w for g in gens):
                    Vs.append(w)
                    nxt.append(w)
                else:
                    moved.append(w)
        frontier = nxt
    Vset = set(Vs)
    E = sorted({tuple(sorted([v, w])) for v in Vs for w in neighbours(p, v) if w in Vset})
    return Vs, E, moved


def mat_mul(A, B):
    a, b, c, d = A
    e, f, g, h = B
    return (a * e + b * g, a * f + b * h, c * e + d * g, c * f + d * h)


def mat_inv_scaled(A):
    a, b, c, d = A
    return (d, -b, -c, a)          # inverse up to the scalar det: same projective class


def prim(M):
    g = math.gcd(math.gcd(M[0], M[1]), math.gcd(M[2], M[3]))
    return tuple(x // g for x in M)


def sigma_local(p, centre):
    """integer matrix s with s·v0 = centre vertex (or lower end), s·v1 = upper end for an edge."""
    kind, x = centre
    if kind == 'v':
        a, B, e = x
        lo, hi = x, None
    else:
        lo, hi = x
        if hi[0] < lo[0]:
            lo, hi = hi, lo
        a, B, e = lo
    b = F(B, p ** e)
    if kind == 'e':
        bh = F(hi[1], p ** hi[2])
        i = (bh - b) / F(p) ** a
        b = b + i * F(p) ** a
    s = TI.int_matrix(S.M(F(p) ** a, b, 0, 1))
    assert act(p, s, V(p, 0)) == lo
    if kind == 'e':
        assert act(p, s, V(p, 1)) == hi
    return s


def centre_gens(n, h, S_, centre):
    """generators (as dict p -> integer matrix, or ('g', matrix) global)"""
    gens = []
    sig = {}
    for p in S_:
        s = sigma_local(p, centre[p])
        sig[p] = s
        si = mat_inv_scaled(s)
        if centre[p][0] == 'v':
            loc = [(1, 1, 0, 1), (1, 0, 1, 1)]
        else:
            u = unit_gen(p)
            loc = [(1, p, 0, 1), (1, 0, 1, 1), (u * u, 0, 0, 1)]
        for g in loc:
            gens.append(('l', p, prim(mat_mul(mat_mul(s, g), si))))
    edge = [p for p in S_ if centre[p][0] == 'e']
    if edge:
        # global sigma (X, Y; 0, 1) acting like sig[p] at every prime (CRT), as in shape_classify
        X = F(1)
        Y = F(0)
        for p in S_:
            sp = sig[p]
            ap = TI.vpI(p, sp[0]) - TI.vpI(p, sp[3])
            X *= F(p) ** ap
        for p in S_:
            sp = sig[p]
            y = F(sp[1], sp[3])
            ap = TI.vpI(p, sp[0]) - TI.vpI(p, sp[3])
            need = ap + 1 if centre[p][0] == 'e' else ap
            N = max(1, need - (S.vp(y, p) or 0) + 2)
            others = 1
            for q in S_:
                if q != p:
                    others *= q ** (N + 4 + max(0, -(S.vp(y, q) or 0)))
            E = others * pow(others, -1, p ** N)
            Y += y * E
        gsig = TI.int_matrix(S.M(X, Y, 0, 1))
        for p in S_:
            assert act(p, gsig, V(p, 0)) == act(p, sig[p], V(p, 0))
            if centre[p][0] == 'e':
                assert act(p, gsig, V(p, 1)) == act(p, sig[p], V(p, 1))
        Mstd = 1
        for p in edge:
            Mstd *= p
        for p in edge:
            q = Mstd // p
            if q == 1:
                W = (0, -1, p, 0)
            else:
                w = pow(p, -1, q)
                y = (p * w - 1) // q
                W = (p, y, Mstd, p * w)
            W = (W[0], W[2], W[1], W[3])          # transpose: normalises Gamma^0(Mstd)
            gens.append(('g', None, prim(mat_mul(mat_mul(gsig, W), mat_inv_scaled(gsig)))))
    return gens


def gen_at(g, p):
    kind, q, M = g
    if kind == 'g' or q == p:
        return M
    return None


class CentreCert:
    def __init__(self, n, h, centre):
        self.n, self.h, self.m = n, h, n // h
        self.S = primes_of(n)
        self.centre = centre
        self.k = {p: S.vp(self.m, p) or 0 for p in self.S}
        self.j = {p: S.vp(h, p) or 0 for p in self.S}
        self.gens = centre_gens(n, h, self.S, centre)
        self.build()

    def build(self):
        S_ = self.S
        base = tuple((V(p, 0), V(p, -self.k[p])) for p in S_)
        # local pair tables: orbit of base pair at each prime under the local components
        self.loc = []
        for jdx, p in enumerate(S_):
            tab = [base[jdx]]
            pos = {base[jdx]: 0}
            i = 0
            while i < len(tab):
                pr = tab[i]
                for g in self.gens:
                    M = gen_at(g, p)
                    if M is None:
                        continue
                    im = (act(p, M, pr[0]), act(p, M, pr[1]))
                    if im not in pos:
                        pos[im] = len(tab)
                        tab.append(im)
                i += 1
            self.loc.append(tab)
        lpos = [{pr: i for i, pr in enumerate(tab)} for tab in self.loc]
        # local perms
        self.lperm = []
        for g in self.gens:
            row = []
            for jdx, p in enumerate(S_):
                M = gen_at(g, p)
                if M is None:
                    row.append(None)
                else:
                    row.append([lpos[jdx][(act(p, M, pr[0]), act(p, M, pr[1]))] for pr in self.loc[jdx]])
            self.lperm.append(row)
        # global orbit
        b = tuple(0 for _ in S_)
        O, opos = [b], {b: 0}
        i = 0
        while i < len(O):
            t = O[i]
            for gi in range(len(self.gens)):
                im = tuple(t[jdx] if self.lperm[gi][jdx] is None else self.lperm[gi][jdx][t[jdx]] for jdx in range(len(S_)))
                if im not in opos:
                    opos[im] = len(O)
                    O.append(im)
            i += 1
        self.O, self.opos = O, opos
        self.operm = [[opos[tuple(t[jdx] if self.lperm[gi][jdx] is None else self.lperm[gi][jdx][t[jdx]]
                                   for jdx in range(len(S_)))] for t in O] for gi in range(len(self.gens))]
        # forbidden points
        self.F, self.Fwit = [], []
        for q in S_:
            Tq = (1, 1, 0, q) if False else (q, 1, 0, q)       # T^{1/q} = (1 1/q; 0 1) ~ (q 1; 0 q)
            if all(self.fixes_centre(p, Tq) for p in S_):
                img = tuple(lpos[jdx].get((act(p, Tq, base[jdx][0]), act(p, Tq, base[jdx][1])))
                            for jdx, p in enumerate(S_))
                assert None not in img and img in opos
                self.F.append(opos[img])
                self.Fwit.append(('T', q, Tq))
        # Stab(D L1)·b0 via the triple orbit (BFS with words)
        dl1 = tuple(V(p, self.j[p]) for p in S_)
        start = tuple((base[jdx][0], base[jdx][1], dl1[jdx]) for jdx in range(len(S_)))
        seen = {start: []}
        frontier = [start]
        Y = {}
        while frontier:
            nxt = []
            for t in frontier:
                for gi, g in enumerate(self.gens):
                    im = tuple(tuple(act(p, gen_at(g, p), v) for v in t[jdx]) if gen_at(g, p) is not None else t[jdx]
                               for jdx, p in enumerate(S_))
                    if im in seen:
                        continue
                    seen[im] = seen[t] + [gi]
                    nxt.append(im)
                    if len(seen) > 400000:
                        raise RuntimeError('triple orbit too large')
            frontier = nxt
        for t, word in seen.items():
            if all(t[jdx][2] == dl1[jdx] for jdx in range(len(S_))):
                pt = tuple(lpos[jdx][(t[jdx][0], t[jdx][1])] for jdx in range(len(S_)))
                o = opos[pt]
                if o != 0 and o not in Y:
                    Y[o] = word
        for o, word in sorted(Y.items()):
            if o not in self.F:
                self.F.append(o)
                self.Fwit.append(('Y', word))
        self.blocks()
        # Atkin-Lehner witnesses: W_e (L1, L_m) for Hall divisors e of m, when it lies in O
        m = self.m
        self.al = []
        for e in [d for d in range(1, m + 1) if m % d == 0 and math.gcd(d, m // d) == 1]:
            q = m // e
            if q == 1:
                W = (0, -1, e, 0) if e > 1 else (1, 0, 0, 1)
            else:
                w = pow(e, -1, q) if e > 1 else 1
                y = (e * w - 1) // q
                W = (e, y, m, e * w)
            img = tuple(lpos[jdx].get((act(p, W, base[jdx][0]), act(p, W, base[jdx][1])))
                        for jdx, p in enumerate(S_))
            if None not in img and img in opos:
                self.al.append((e, W, opos[img]))
        alpts = {o for _, _, o in self.al}
        self.alflags = [all(x in alpts for x in J) for J in self.L]

    def fixes_centre(self, p, M):
        kind, x = self.centre[p]
        if kind == 'v':
            return act(p, M, x) == x
        return {act(p, M, v) for v in x} == set(x)

    # ---------------------------------------------------------------- edge certificates
    def closure(self, Z, stop_at_F=True):
        """finest generator-invariant equivalence containing (0, z), z in Z.
        Returns (component of 0, BFS-ordered edges (z, word, a, b), hit_F)."""
        nO = len(self.O)
        Fs = set(self.F)
        parent = list(range(nO))

        def find(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        adj = {}
        seen = set()
        queue = []
        for z in Z:
            key = (0, z)
            if key not in seen:
                seen.add(key)
                queue.append((0, z, z, ()))
        qi = 0
        hit = None
        while qi < len(queue):
            a, b, z, w = queue[qi]
            qi += 1
            ra, rb = find(a), find(b)
            if ra != rb:
                parent[rb] = ra
                adj.setdefault(a, []).append((b, (z, w, a, b)))
                adj.setdefault(b, []).append((a, (z, w, a, b)))
                if stop_at_F and Fs and find(0) == find(next(iter(Fs))) or (stop_at_F and any(find(f) == find(0) for f in Fs)):
                    hit = True
                    break
            for gi, P in enumerate(self.operm):
                na, nb = P[a], P[b]
                key = (na, nb)
                if key not in seen:
                    seen.add(key)
                    queue.append((na, nb, z, w + (gi,)))
        # BFS from 0 over recorded edges: component and ordered edges
        comp, order, visited = [0], [], {0}
        k = 0
        while k < len(comp):
            x = comp[k]
            k += 1
            for y, e in adj.get(x, []):
                if y not in visited:
                    visited.add(y)
                    comp.append(y)
                    order.append(e)
        hitF = bool(visited & Fs)
        if hitF and stop_at_F:
            # keep only the path to one forbidden point
            f = next(x for x in comp if x in Fs)
            par = {}
            for e in order:
                a, b = e[2], e[3]
                if a in par or a == 0:
                    if b not in par and b != 0:
                        par[b] = (a, e)
                if b in par or b == 0:
                    if a not in par and a != 0:
                        par[a] = (b, e)
            path = []
            x = f
            while x != 0:
                y, e = par[x]
                path.append(e)
                x = y
            order = list(reversed(path))
        return comp, order, hitF

    def blocks(self):
        nO = len(self.O)
        Fs = set(self.F)
        self.A, self.outA = [], []
        for x in range(1, nO):
            comp, edges, hit = self.closure([x])
            if hit:
                self.outA.append((x, edges))
            else:
                self.A.append(x)
        L = [[0]]
        Lpos = {frozenset([0]): 0}
        self.joins = []
        i = 0
        while i < len(L):
            J = L[i]
            Js = set(J)
            for y in self.A:
                if y in Js:
                    continue
                comp, edges, hit = self.closure([y] + J)
                if hit:
                    self.joins.append((i, y, None, edges))
                else:
                    key = frozenset(comp)
                    if key not in Lpos:
                        Lpos[key] = len(L)
                        L.append(sorted(comp))
                    self.joins.append((i, y, Lpos[key], edges))
            i += 1
        self.L = L


if __name__ == '__main__':
    import time
    n, h = int(sys.argv[1]), int(sys.argv[2])
    t0 = time.time()
    S_ = primes_of(n)
    m = n // h
    per = []
    for p in S_:
        k = S.vp(m, p) or 0
        if k == 0:
            per.append([('v', V(p, 0))])
        else:
            Vs, E, moved = fixed_set(p, k)
            per.append([('v', v) for v in Vs] + [('e', e) for e in E])
    import itertools
    tot = 0
    for combo in itertools.product(*per):
        cc = CentreCert(n, h, dict(zip(S_, combo)))
        tot += 1
        print(len(cc.O), 'pts', len(cc.F), 'F', len(cc.A), 'A', len(cc.L), 'L',
              sum(len(s) for _, s in cc.outA) + sum(len(j[3]) for j in cc.joins), 'steps')
    print('centres', tot, f'{time.time() - t0:.1f}s')
