"""Emit the S2 classification certificates as Lean files.

* `ClassData/ChunkNNN.lean` (about 0.8 MB each): whole centres — `d_i`, Atkin–Lehner witnesses
  `al_i`, and one `decide +kernel` theorem per centre (base data, `chkCentre`, `chkAL`, flags).
* `ClassData/Summary.lean`: imports all chunks; for each (n, h) the fixed-set certificates `fss`,
  the centre list `ds`, and `fss_ok` (fixed sets correct, centres = product of candidates).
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
import sys, os, pickle
sys.path.insert(0, (ROOT + '/data/derived'))
import cert_gen as CG

OUT = (ROOT + '/MonsterCN/ClassData')
os.makedirs(OUT, exist_ok=True)
NL = '\n'
CHUNK = 800_000


def lV(v):
    return '⟨%d, %d, %d⟩' % v


def lM(M):
    return '(%d, %d, %d, %d)' % M


def lL(xs):
    return '[' + ', '.join(xs) + ']'


def lNat(xs):
    return lL(str(x) for x in xs)


def lEdge(e):
    z, w, a, b = e
    return '(%d, %s, %d, %d)' % (z, lNat(w), a, b)


def lcentre(c, S_):
    out = []
    for p in S_:
        kind, x = c[p]
        out.append(lL([lV(x)]) if kind == 'v' else lL([lV(x[0]), lV(x[1])]))
    return lL(out)


def emit_cd(cd, S_):
    centre, gens, loc, lperm, O, operm, F, Fwit, A, L, outA, joins, k, j = cd[:14]
    gl = []
    for g in gens:
        kind, q, M = g
        gl.append(lL(('some ' + lM(M)) if (kind == 'g' or q == p) else 'none' for p in S_))
    locl = lL(lL('(%s, %s)' % (lV(a), lV(b)) for a, b in tab) for tab in loc)
    lpl = lL(lL(lNat(P) if P is not None else '[]' for P in row) for row in lperm)
    base = lL('(%s, %s)' % (lV(CG.V(p, 0)), lV(CG.V(p, -k[p]))) for p in S_)
    dl1 = lL(lV(CG.V(p, j[p])) for p in S_)
    fw = []
    for o, w in zip(F, Fwit):
        if w[0] == 'T':
            fw.append('(%d, some %s, [])' % (o, lM(w[2])))
        else:
            fw.append('(%d, none, %s)' % (o, lNat(w[1])))
    outl = lL('(%d, %s)' % (x, lL(lEdge(e) for e in st)) for x, st in outA)
    jl = lL('(%d, %d, %s, %s)' % (i, y, 'none' if t is None else 'some %d' % t, lL(lEdge(e) for e in st))
            for i, y, t, st in joins)
    fields = [lNat(S_), lcentre(centre, S_), lL(gl), locl, lpl, lL(lNat(t) for t in O),
              lL(lNat(P) for P in operm), base, dl1, lL(fw), lNat(A), lL(lNat(J) for J in L), outl, jl]
    return '⟨' + (',' + NL + '    ').join(fields) + '⟩'


PIECE = 40_000      # target characters of certificate data per kernel check


def cuts_by_cost(costs, budget):
    """cut points 0 < a1 < ... < n so that each range has total cost <= budget (or one item)."""
    cuts, acc = [], 0
    for idx, c in enumerate(costs):
        if acc and acc + c > budget:
            cuts.append(idx)
            acc = 0
        acc += c
    cuts.append(len(costs))
    return cuts


def glue_term(name, cuts):
    """proof of (List.range' 0 (n - 0)).all f from piece theorems name_k on [a_k, a_{k+1})."""
    pts = [0] + cuts
    term = '%s_0' % name
    for k in range(1, len(cuts)):
        term = "range'_glue (a := 0) (b := %d) (c := %d) (by decide) (by decide) (%s) %s_%d" % (
            pts[k], pts[k + 1], term, name, k)
    return term


def unit_text(n, h, i, cd):
    S_ = CG.primes_of(n)
    al, flags = cd[14], cd[15]
    centre, gens, loc, lperm, O, operm, F, Fwit, A, L, outA, joins, k, j = cd[:14]
    flagl = lL('true' if f else 'false' for f in flags)
    head = ['namespace MonsterCN.ClassData.N%dH%d' % (n, h), 'open MonsterCN.Classify MonsterCN.BlockCert', '']
    tail = ['end MonsterCN.ClassData.N%dH%d' % (n, h), '']
    full = emit_cd(cd, S_)
    al_def = 'noncomputable def al%d : List (Nat × MonsterCN.Tree.Mat × Nat) := %s' % (
        i, lL('(%d, %s, %d)' % (e, lM(W), o) for e, W, o in al))
    if len(full) <= PIECE:
        return NL.join(head + [
            'noncomputable def d%d : CD := %s' % (i, full), '', al_def, '',
            'theorem c%d : (baseOK %d %d d%d && chkCentre d%d && chkAL %d d%d al%d && alFlags d%d al%d == %s) = true := by'
            % (i, n, h, i, i, n // h, i, i, i, i, flagl), '  decide +kernel', ''] + tail)
    # ---- split mode: big fields as separate definitions, checks in pieces
    out = list(head)
    pre = 'd%d_' % i

    def listdefs(fname, typ, items, render):
        names, cur, size = [], [], 0
        for it in items:
            t = render(it)
            if cur and size + len(t) > PIECE:
                names.append(cur); cur, size = [], 0
            cur.append(t); size += len(t)
        names.append(cur)
        refs = []
        for q, grp in enumerate(names):
            nm = '%s%s%d' % (pre, fname, q)
            out.append('set_option maxHeartbeats 0 in')
            out.append('noncomputable def %s : %s := %s' % (nm, typ, lL(grp)))
            out.append('')
            refs.append(nm)
        return ' ++ '.join(refs) if refs else '[]'
    outA_ref = listdefs('outA', 'List (Nat × List Edge)', outA,
                        lambda c: '(%d, %s)' % (c[0], lL(lEdge(e) for e in c[1])))
    joins_ref = listdefs('joins', 'List (Nat × Nat × Option Nat × List Edge)', joins,
                         lambda c: '(%d, %d, %s, %s)' % (c[0], c[1], 'none' if c[2] is None else 'some %d' % c[2],
                                                          lL(lEdge(e) for e in c[3])))
    operm_ref = listdefs('operm', 'List (List Nat)', operm, lNat)
    O_ref = listdefs('O', 'List (List Nat)', O, lNat)
    gl = []
    for g in gens:
        kind, q, M = g
        gl.append(lL(('some ' + lM(M)) if (kind == 'g' or q == p) else 'none' for p in S_))
    locl = lL(lL('(%s, %s)' % (lV(a), lV(b)) for a, b in tab) for tab in loc)
    lpl = lL(lL(lNat(P) if P is not None else '[]' for P in row) for row in lperm)
    base = lL('(%s, %s)' % (lV(CG.V(p, 0)), lV(CG.V(p, -k[p]))) for p in S_)
    dl1 = lL(lV(CG.V(p, j[p])) for p in S_)
    fw = []
    for o, w in zip(F, Fwit):
        fw.append('(%d, some %s, [])' % (o, lM(w[2])) if w[0] == 'T' else '(%d, none, %s)' % (o, lNat(w[1])))
    fields = [lNat(S_), lcentre(centre, S_), lL(gl), locl, lpl, O_ref, operm_ref, base, dl1, lL(fw),
              lNat(A), lL(lNat(J) for J in L), outA_ref, joins_ref]
    out.append('set_option maxHeartbeats 0 in')
    out.append('noncomputable def d%d : CD := ⟨' % i + (',' + NL + '    ').join(fields) + '⟩')
    out.append('')
    out.append(al_def)
    out.append('')
    out.append('theorem c%d_al : (baseOK %d %d d%d && chkAL %d d%d al%d && alFlags d%d al%d == %s) = true := by decide +kernel'
               % (i, n, h, i, n // h, i, i, i, i, flagl))
    out.append('theorem c%d_fix : chkFix d%d = true := by decide +kernel' % (i, i))
    out.append(('theorem c%d_small : (d%d.lperm.length == d%d.gens.length && chkB d%d && d%d.operm.length == d%d.gens.length && '
                'd%d.Fw.all (chkFwOne d%d) && checkHead d%d.cert) = true := by decide +kernel') % ((i,) * 9))
    out.append('theorem c%d_loc : (List.range d%d.gens.length).all (chkLocG d%d) = true := by decide +kernel' % (i, i, i))
    # perm pieces (one generator per piece if the orbit is large)
    gcost = [len(lNat(P)) for P in operm]
    gcuts = cuts_by_cost(gcost, PIECE)
    for q, (a, b) in enumerate(zip([0] + gcuts, gcuts)):
        out.append("theorem c%d_perm_%d : (List.range' %d (%d - %d)).all (chkPermG d%d) = true := by decide +kernel"
                   % (i, q, a, b, a, i))
    # outOK pieces by cost of the outA certificate of each point
    ocost = [1] * len(O)
    for x, st in outA:
        ocost[x] += len(lL(lEdge(e) for e in st))
    ocuts = cuts_by_cost(ocost, PIECE)
    for q, (a, b) in enumerate(zip([0] + ocuts, ocuts)):
        out.append("theorem c%d_out_%d : (List.range' %d (%d - %d)).all (outOK d%d.cert) = true := by decide +kernel"
                   % (i, q, a, b, a, i))
    jcost = [1] * len(L)
    for c in joins:
        jcost[c[0]] += len(lL(lEdge(e) for e in c[3]))
    jcuts = cuts_by_cost(jcost, PIECE)
    for q, (a, b) in enumerate(zip([0] + jcuts, jcuts)):
        out.append("theorem c%d_join_%d : (List.range' %d (%d - %d)).all (joinOK d%d.cert) = true := by decide +kernel"
                   % (i, q, a, b, a, i))
    out.append('')
    out.append('theorem c%d : chkCentre d%d = true :=' % (i, i))
    out.append(("  chkCentre_intro' d%d %d %d %d (by decide +kernel) (by decide +kernel) (by decide +kernel) c%d_fix c%d_small c%d_loc"
                % (i, len(gens), len(O), len(L), i, i, i)))
    out.append('    (%s)' % glue_term('c%d_perm' % i, gcuts))
    out.append('    (%s)' % glue_term('c%d_out' % i, ocuts))
    out.append('    (%s)' % glue_term('c%d_join' % i, jcuts))
    out.append('')
    return NL.join(out + tail)


def fss_text(n, h, fixed, ncent):
    S_ = CG.primes_of(n)
    fss = []
    for p in S_:
        if p in fixed:
            k, Vs, E = fixed[p]
        else:
            k, Vs, E = 0, [CG.V(p, 0)], []
        fss.append('⟨%d, %d, %d, %s, %s⟩' % (p, k, CG.unit_gen(p), lL(lV(v) for v in Vs),
                                              lL('(%s, %s)' % (lV(a), lV(b)) for a, b in E)))
    return NL.join([
        'namespace MonsterCN.ClassData.N%dH%d' % (n, h), 'open MonsterCN.Classify', '',
        'noncomputable def fss : List FS := %s' % lL(fss), '',
        'noncomputable def ds : List CD := %s' % lL('d%d' % i for i in range(ncent)), '',
        'theorem fss_ok : (fss.all chkFS && centresOK fss ds) = true := by decide +kernel', '',
        'end MonsterCN.ClassData.N%dH%d' % (n, h), ''])


if __name__ == '__main__':
    allc = pickle.load(open((ROOT + '/data/derived/certs.pkl'), 'rb'))
    for f in os.listdir(OUT):
        os.remove(os.path.join(OUT, f))
    chunks, cur, size = [], [], 0
    for (n, h), (fixed, cds) in sorted(allc.items()):
        for i, cd in enumerate(cds):
            t = unit_text(n, h, i, cd)
            if cur and size + len(t) > CHUNK:
                chunks.append(cur)
                cur, size = [], 0
            cur.append(t)
            size += len(t)
    if cur:
        chunks.append(cur)
    names = []
    for ci, units in enumerate(chunks):
        name = 'Chunk%03d' % ci
        names.append(name)
        body = ['import MonsterCN.Classify', '',
                '/-! AUTO-GENERATED by `data/derived/emit_class.py`: S2 classification certificates. -/', '']
        open(os.path.join(OUT, name + '.lean'), 'w', encoding='utf-8', newline=NL).write(NL.join(body + units))
    summ = ['import MonsterCN.ClassData.%s' % nm for nm in names] + ['',
            '/-! AUTO-GENERATED: fixed sets and centre lists for every Monster `(n, h)`. -/', '']
    for (n, h), (fixed, cds) in sorted(allc.items()):
        summ.append(fss_text(n, h, fixed, len(cds)))
    open(os.path.join(OUT, 'Summary.lean'), 'w', encoding='utf-8', newline=NL).write(NL.join(summ))
    print(len(names), 'chunks; summary', os.path.getsize(os.path.join(OUT, 'Summary.lean')))
