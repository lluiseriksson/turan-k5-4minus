"""
Cycle 20 Fast Total-Edge + Exact MILP tau3^-(H) + Real Wedderburn N=7 Engine for pi(K_5^(4)-)!
Uses lean active-set cutting-plane (seed=500, add=350) so each Clarabel iteration takes ~15-25s!
Tests (13, 7), (12, 7), and (11, 7) to find the sharpest possible bound below 1/2 toward 3/7 = 0.42857143.
"""
import itertools, time, collections
import numpy as np
import scipy.sparse as sp
from scipy.optimize import milp, LinearConstraint, Bounds
import cvxpy as cp

t0 = time.time()
e6 = list(itertools.combinations(range(6), 4))
e6_id = {e: i for i, e in enumerate(e6)}
k5_masks6 = [sum(1 << e6_id[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
valid6 = [m for m in range(32768) if not any((m & km).bit_count() >= 4 for km in k5_masks6)]
perms6 = list(itertools.permutations(range(6)))
canon6 = {}
reps6 = []
for m in valid6:
    if m in canon6: continue
    cid = len(reps6); reps6.append(m)
    for p in perms6:
        nm = 0
        for j, (a, b, c, d) in enumerate(e6):
            if (m >> j) & 1:
                nm |= 1 << e6_id[tuple(sorted((p[a], p[b], p[c], p[d])))]
        canon6[nm] = cid
N6 = len(reps6)
ec6 = [m.bit_count() for m in reps6]
rank6 = {cid: r for r, cid in enumerate(sorted(range(N6), key=lambda c: (ec6[c], c)))}

t6 = list(itertools.combinations(range(6), 3))
t6_id = {t: i for i, t in enumerate(t6)}
A_inc = np.zeros((15, 20), dtype=float)
for qi, Q in enumerate(e6):
    for t in itertools.combinations(Q, 3):
        A_inc[qi, t6_id[t]] = 1.0
tau3_m = []
for cid, m in enumerate(reps6):
    lb = np.array([2.0 if ((m >> qi) & 1) else 1.0 for qi in range(15)])
    res = milp(c=np.ones(20), integrality=np.ones(20), bounds=Bounds(0, 1), constraints=LinearConstraint(A_inc, lb, np.inf))
    assert res.success
    tau3_m.append(int(round(res.fun)))
Emax = [ec6[i] + 20 - tau3_m[i] for i in range(N6)]

# (4,5) and (2,4) N=6 blocks
f45_t0 = [m for m in range(16) if m.bit_count() <= 3]
f45_t1 = [m for m in range(16) if m.bit_count() <= 2]
f45_t0_id = {m: i for i, m in enumerate(f45_t0)}
f45_t1_id = {m: i for i, m in enumerate(f45_t1)}
NF45_0, NF45_1 = len(f45_t0), len(f45_t1)
M6_0 = np.zeros((N6, NF45_0 * NF45_0))
M6_1 = np.zeros((N6, NF45_1 * NF45_1))
M6_24 = np.zeros((N6, 4))
d6 = np.array([ec6[i] / 15.0 for i in range(N6)])
for cid, m in enumerate(reps6):
    for p in perms6:
        r = p[:4]; u, v = p[4], p[5]
        t = (m >> e6_id[tuple(sorted(r))]) & 1
        fa = sum(((m >> e6_id[tuple(sorted(r[:j] + r[j+1:] + (u,)))]) & 1) << j for j in range(4))
        fb = sum(((m >> e6_id[tuple(sorted(r[:j] + r[j+1:] + (v,)))]) & 1) << j for j in range(4))
        if t == 0: M6_0[cid, f45_t0_id[fa] * NF45_0 + f45_t0_id[fb]] += 1.0 / 720.0
        else: M6_1[cid, f45_t1_id[fa] * NF45_1 + f45_t1_id[fb]] += 1.0 / 720.0
        eA = (m >> e6_id[tuple(sorted((p[0], p[1], p[2], p[3])))]) & 1
        eB = (m >> e6_id[tuple(sorted((p[0], p[1], p[4], p[5])))]) & 1
        M6_24[cid, eA * 2 + eB] += 1.0 / 720.0

# (3,5) flags (NF35 = 19)
f35_can = {}; f35_reps = []
for m in range(32):
    if m.bit_count() > 3: continue
    sw = (m & 28) | ((m & 1) << 1) | ((m & 2) >> 1)
    cm = min(m, sw)
    if cm not in f35_can:
        f35_can[cm] = len(f35_reps); f35_reps.append(cm)
    f35_can[m] = f35_can[cm]
NF35 = len(f35_reps)
f35_ec = [cm.bit_count() for cm in f35_reps]
pairs3 = [(0, 1), (0, 2), (1, 2)]
p3_id = {pr: i for i, pr in enumerate(pairs3)}
s3_acts = []
for p in itertools.permutations(range(3)):
    pm = [p3_id[tuple(sorted((p[a], p[b])))] for (a, b) in pairs3]
    s3_acts.append([f35_can[(cm & 3) | sum((1 << (2 + pm[j])) for j in range(3) if (cm >> (2 + j)) & 1)] for cm in f35_reps])
sub5_cnt = np.zeros((N6, 4))
for cid, m in enumerate(reps6):
    for drop in range(6):
        rem = [v for v in range(6) if v != drop]
        ec5 = sum((m >> e6_id[e]) & 1 for e in itertools.combinations(rem, 4))
        sub5_cnt[cid, ec5] += 1.0 / 6.0

# (5,6) types (4 types: e5 = 0..3)
e5 = list(itertools.combinations(range(5), 4))
e5_id = {e: i for i, e in enumerate(e5)}
t5 = list(itertools.combinations(range(5), 3))
t5_id = {t: i for i, t in enumerate(t5)}
perms5 = list(itertools.permutations(range(5)))
q5_reps = []; q5_to_rep = {}
for m in range(32):
    if m.bit_count() > 3 or m in q5_to_rep: continue
    tid = len(q5_reps); q5_reps.append(m)
    for p in perms5:
        nm = sum((1 << e5_id[tuple(sorted((p[a], p[b], p[c], p[d])))]) for j, (a, b, c, d) in enumerate(e5) if (m >> j) & 1)
        if nm not in q5_to_rep:
            inv = [0] * 5
            for v in range(5): inv[p[v]] = v
            q5_to_rep[nm] = (tid, tuple(inv))
q5_stabs = [[p for p in perms5 if sum((1 << e5_id[tuple(sorted((p[a], p[b], p[c], p[d])))]) for j, (a, b, c, d) in enumerate(e5) if (rep >> j) & 1) == rep] for rep in q5_reps]
m5_to_6 = [e6_id[e] for e in e5]
t5_to_6 = [e6_id[t + (5,)] for t in t5]

def wedderburn_from_group(n, acts):
    rng = np.random.default_rng(42)
    A = rng.standard_normal((n, n)); A = 0.5 * (A + A.T)
    B = sum(A[np.ix_(ap, ap)] for ap in acts) / len(acts)
    vals, vecs = np.linalg.eigh(B)
    groups = []; i = 0
    while i < n:
        j = i + 1
        while j < n and abs(vals[j] - vals[i]) < 1e-7: j += 1
        groups.append((i, j)); i = j
    X = rng.standard_normal((n, n))
    Xbar = sum(X[np.ix_(ap, ap)] for ap in acts) / len(acts)
    used = [False] * len(groups); res = []
    for gi, (a, b) in enumerate(groups):
        if used[gi]: continue
        d = b - a; U0 = vecs[:, a:b]; aligned = [U0]; used[gi] = True
        for gj in range(gi + 1, len(groups)):
            if used[gj]: continue
            a2, b2 = groups[gj]
            if b2 - a2 != d: continue
            U2 = vecs[:, a2:b2]; T = U2.T @ Xbar @ U0
            if np.linalg.norm(T) > 1e-6:
                u_s, _, vt_s = np.linalg.svd(T)
                aligned.append(U2 @ (u_s @ vt_s)); used[gj] = True
        res.append((len(aligned), d, np.stack(aligned, axis=0)))
    return res

e7 = list(itertools.combinations(range(7), 4))
e7_id = {e: i for i, e in enumerate(e7)}
new20 = [e for e in e7 if 6 in e]
n20_id = {e: i for i, e in enumerate(new20)}
e6_to_7 = [e7_id[e] for e in e6]
n20_to_7 = [e7_id[e] for e in new20]
sub6_idx = [[e7_id[(rem_v[a], rem_v[b], rem_v[c], rem_v[d])] for (a, b, c, d) in e6] for rem_v in ([u for u in range(7) if u != v] for v in range(7))]

def enumerate_case1(E_cut):
    out = []
    for cid in range(N6):
        e0 = ec6[cid]
        if 7 * e0 < 3 * E_cut: continue
        m0 = reps6[cid]
        forbs_by_bit = [[] for _ in range(20)]
        for qi, Q in enumerate(e6):
            ts = [n20_id[t + (6,)] for t in itertools.combinations(Q, 3)]
            if (m0 >> qi) & 1:
                for sub3 in itertools.combinations(ts, 3):
                    forbs_by_bit[max(sub3)].append(sum(1 << b for b in sub3))
            else:
                forbs_by_bit[max(ts)].append(sum(1 << b for b in ts))
        auts = []
        for p in perms6:
            nm = sum((1 << e6_id[tuple(sorted((p[a], p[b], p[c], p[d])))]) for j, (a, b, c, d) in enumerate(e6) if (m0 >> j) & 1)
            if nm == m0:
                auts.append([n20_id[tuple(sorted((p[a], p[b], p[c]))) + (6,)] for (a, b, c, _) in new20])
        min_d = max(0, E_cut - e0)
        base7 = sum((1 << e6_to_7[j]) for j in range(15) if (m0 >> j) & 1)
        seen = set()
        def dfs(idx, mask20, wt):
            if wt + (20 - idx) < min_d: return
            if idx == 20:
                cm = mask20
                for am in auts:
                    nm = 0
                    for j in range(20):
                        if (mask20 >> j) & 1: nm |= 1 << am[j]
                    if nm < cm: cm = nm
                if cm in seen: return
                seen.add(cm)
                full7 = base7 | sum((1 << n20_to_7[j]) for j in range(20) if (cm >> j) & 1)
                cids = [0] * 7; cids[6] = cid; rk0 = rank6[cid]
                for v in range(6):
                    sm = 0; idxs = sub6_idx[v]
                    for j6 in range(15):
                        if (full7 >> idxs[j6]) & 1: sm |= 1 << j6
                    cv = canon6[sm]
                    if rank6[cv] > rk0: return
                    cids[v] = cv
                out.append((m0, cm, tuple(cids)))
                return
            nm20 = mask20 | (1 << idx)
            if not any((nm20 & fm) == fm for fm in forbs_by_bit[idx]):
                dfs(idx + 1, nm20, wt + 1)
            dfs(idx + 1, mask20, wt)
        dfs(0, 0, 0)
    return out

triples7 = []
for R in itertools.combinations(range(7), 3):
    rem = [u for u in range(7) if u not in R]
    for A, B in [((rem[0], rem[1]), (rem[2], rem[3])), ((rem[0], rem[2]), (rem[1], rem[3])), ((rem[0], rem[3]), (rem[1], rem[2]))]:
        def enc_5(P):
            es = [tuple(sorted(R + (P[0],))), tuple(sorted(R + (P[1],))),
                  tuple(sorted((R[0], R[1], P[0], P[1]))), tuple(sorted((R[0], R[2], P[0], P[1]))),
                  tuple(sorted((R[1], R[2], P[0], P[1])))]
            return [(0, e6_id[e]) if 6 not in e else (1, n20_id[e]) for e in es]
        triples7.append((enc_5(A), enc_5(B)))
f35_can_np = np.array([f35_can.get(m, -1) for m in range(32)], dtype=np.int32)
s3_acts_np = [np.array(a, dtype=np.int32) for a in s3_acts]

pairs7 = []
for vA, vB in itertools.combinations(range(7), 2):
    core = [u for u in range(7) if u != vA and u != vB]
    c_e = [(0, e6_id[tuple(sorted(core[u] for u in e))]) if 6 not in tuple(core[u] for u in e) else (1, n20_id[tuple(sorted(core[u] for u in e))]) for e in e5]
    a_e = [(0, e6_id[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vA)))]) if 6 not in (core[t[0]], core[t[1]], core[t[2]], vA) else (1, n20_id[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vA)))]) for t in t5]
    b_e = [(0, e6_id[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vB)))]) if 6 not in (core[t[0]], core[t[1]], core[t[2]], vB) else (1, n20_id[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vB)))]) for t in t5]
    pairs7.append((c_e, a_e, b_e))

def run_fast(E_cut, E_flag_cut, seed_n=500, add_n=350):
    ts = time.time()
    c1_raw = enumerate_case1(E_cut)
    n_c1 = len(c1_raw)
    c1_f = np.array([x[2] for x in c1_raw], dtype=np.int16)
    m6_arr = np.array([x[0] for x in c1_raw], dtype=np.int32)
    mk_arr = np.array([x[1] for x in c1_raw], dtype=np.int32)
    del c1_raw

    S_flag = [i for i in range(N6) if ec6[i] >= E_flag_cut]
    sf_set = set(S_flag); sf_pos = {c: i for i, c in enumerate(S_flag)}
    NonF = [i for i in range(N6) if i not in sf_set]

    active_q5 = []
    for tid, rep in enumerate(q5_reps):
        base6 = sum((1 << m5_to_6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if canon6.get(base6 | sum((1 << t5_to_6[j]) for j in range(10) if (w >> j) & 1), -1) in sf_set]
        if len(wt) < 2: continue
        w2i = {w: i for i, w in enumerate(wt)}
        st_acts = [[w2i[sum((1 << t5_id[tuple(sorted((p[a], p[b], p[c])))]) for j, (a, b, c) in enumerate(t5) if (w >> j) & 1)] for w in wt] for p in q5_stabs[tid]]
        wc = [sf_pos[canon6[base6 | sum((1 << t5_to_6[j]) for j in range(10) if (w >> j) & 1)]] for w in wt]
        wblks = wedderburn_from_group(len(wt), st_acts)
        nf = len(wt); seen_p = set(); pair_reps = []
        for i in range(nf):
            for j in range(i, nf):
                if (i, j) in seen_p: continue
                pair_reps.append((i, j))
                for ap in st_acts:
                    a, b = ap[i], ap[j]
                    if a > b: a, b = b, a
                    seen_p.add((a, b))
        active_q5.append((tid, rep, wt, w2i, st_acts, wc, wblks, pair_reps))

    blk_by_tid = {entry[0]: bi for bi, entry in enumerate(active_q5)}
    m5_tbl = [None] * 32
    for m5, (tid, inv) in q5_to_rep.items():
        bi = blk_by_tid.get(tid)
        if bi is None: continue
        w2i = active_q5[bi][3]
        tmap = [t5_id[tuple(sorted((inv[a], inv[b], inv[c])))] for (a, b, c) in t5]
        comp = np.full(1024, -1, dtype=np.int32)
        for w in range(1024):
            nw = sum((1 << tmap[j]) for j in range(10) if (w >> j) & 1)
            if nw in w2i: comp[w] = w2i[nw]
        m5_tbl[m5] = (bi, comp)

    hits_r = [[] for _ in range(len(active_q5))]
    hits_a = [[] for _ in range(len(active_q5))]
    hits_b = [[] for _ in range(len(active_q5))]
    for c_e, a_e, b_e in pairs7:
        m5 = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(c_e): m5 |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        wA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(a_e): wA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        wB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(b_e): wB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        for m5_val in np.unique(m5):
            ent = m5_tbl[int(m5_val)]
            if ent is None: continue
            bi, comp = ent
            idx_m = np.where(m5 == m5_val)[0]
            ia = comp[wA[idx_m]]; ib = comp[wB[idx_m]]
            ok = (ia >= 0) & (ib >= 0)
            if np.any(ok):
                hits_r[bi].append(idx_m[ok]); hits_a[bi].append(ia[ok]); hits_b[bi].append(ib[ok])
    hits_cat = [(np.concatenate(hits_r[bi]), np.concatenate(hits_a[bi]), np.concatenate(hits_b[bi])) if hits_r[bi] else (np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32)) for bi in range(len(active_q5))]

    c2_tuples = []; fe_by_E = {}
    for E in range(E_cut):
        fe_nonF = sorted({ec6[c] for c in NonF if ec6[c] <= E <= Emax[c]})
        fe_F = sorted({ec6[c] for c in S_flag if ec6[c] <= E <= Emax[c]})
        fe_all = sorted(set(fe_nonF) | set(fe_F))
        fe_by_E[E] = (fe_nonF, fe_F)
        def gen(idx, mn, rem, cur):
            if idx == 7:
                if rem == 0 and cur[-1] - cur[0] <= 10:
                    c2_tuples.append((E, tuple(cur)))
                return
            left = 7 - idx
            for e in fe_all:
                if e < mn: continue
                if e * left > rem: break
                if cur and e - cur[0] > 10: break
                gen(idx + 1, e, rem - e, cur + [e])
        gen(0, 0, 3 * E, [])

    x_dims, x_map = [], []
    for bi, entry in enumerate(active_q5):
        for ri, (m_rho, d_rho, Us) in enumerate(entry[6]):
            x_map.append((bi, ri, m_rho, d_rho, Us)); x_dims.append(m_rho)
    s_dims = [m * (m + 1) // 2 for m in x_dims]
    s_offs = np.cumsum([0] + s_dims); tot_s = int(s_offs[-1])
    triu_maps = [np.triu_indices(m) for m in x_dims]

    pair_rows_info = [(bi, i, j, entry[5][i], entry[5][j]) for bi, entry in enumerate(active_q5) for (i, j) in entry[7]]
    E_env = np.zeros((len(pair_rows_info), tot_s))
    for pr_i, (bi, i, j, ci, cj) in enumerate(pair_rows_info):
        for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if xbi != bi: continue
            dot_mat = Us[:, i, :] @ Us[:, j, :].T
            ri_t, cj_t = triu_maps[xi]
            E_env[pr_i, s_offs[xi]:s_offs[xi+1]] = np.where(ri_t == cj_t, dot_mat[ri_t, cj_t], dot_mat[ri_t, cj_t] + dot_mat[cj_t, ri_t])

    print(f"Config ({E_cut},{E_flag_cut}): C1={n_c1:,d}, C2={len(c2_tuples):,d}, |W|={[len(e[2]) for e in active_q5]}, max_dim={max(x_dims)}, tot_s={tot_s} (prep {time.time()-ts:.1f}s)", flush=True)

    def build_M35(ar):
        nr = len(ar); m6_s = m6_arr[ar]; mk_s = mk_arr[ar]
        M = np.zeros((nr, NF35 * NF35)); ridx = np.arange(nr); w = 1.0 / (105.0 * 6.0)
        for fA_e, fB_e in triples7:
            mA = np.zeros(nr, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e): mA |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
            mB = np.zeros(nr, dtype=np.int32)
            for j, (src, b) in enumerate(fB_e): mB |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
            ia = f35_can_np[mA]; ib = f35_can_np[mB]
            for ap in s3_acts_np: np.add.at(M, (ridx, ap[ia] * NF35 + ap[ib]), w)
        return M

    def build_Mx(ar):
        ar_map = np.full(n_c1, -1, dtype=np.int32); ar_map[ar] = np.arange(len(ar), dtype=np.int32)
        Mx = np.zeros((len(ar), tot_s))
        for bi in range(len(active_q5)):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all) == 0: continue
            loc = ar_map[r_all]; ok = loc >= 0
            if not np.any(ok): continue
            loc = loc[ok]; ia = a_all[ok]; ib = b_all[ok]
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi != bi: continue
                Ua = Us[:, ia, :]; Ub = Us[:, ib, :]
                dots = np.einsum("phk,qhk->hpq", Ua, Ub) / 21.0
                ri_t, cj_t = triu_maps[xi]
                vals = np.where(ri_t == cj_t, dots[:, ri_t, cj_t], dots[:, ri_t, cj_t] + dots[:, cj_t, ri_t])
                np.add.at(Mx[:, s_offs[xi]:s_offs[xi+1]], loc, vals)
        return Mx

    edges_c1 = np.array([ec6[c1_f[r, 6]] + int(mk_arr[r]).bit_count() for r in range(n_c1)])
    active_c1 = np.argsort(-edges_c1)[:min(seed_n, n_c1)]
    ci_arr_all = np.array([x[3] for x in pair_rows_info])
    cj_arr_all = np.array([x[4] for x in pair_rows_info])
    active_pr = np.array([idx_p for idx_p, x in enumerate(pair_rows_info) if x[1] == x[2]], dtype=np.int32)
    # Also make Case-2 tuples lazy (start with top 400 highest-E tuples!)
    c2_E_arr = np.array([x[0] for x in c2_tuples])
    active_c2 = np.argsort(-c2_E_arr)[:min(400, len(c2_tuples))]

    for it in range(1, 12):
        Q0 = cp.Variable((NF45_0, NF45_0), PSD=True)
        Q1 = cp.Variable((NF45_1, NF45_1), PSD=True)
        Q24 = cp.Variable((2, 2), PSD=True)
        Q35 = cp.Variable((NF35, NF35), PSD=True)
        X_vars = [cp.Variable((m, m), PSD=True) for m in x_dims]
        s_vec = cp.hstack([X_vars[xi][triu_maps[xi]] for xi in range(len(x_dims))])
        v5 = cp.Variable(4, nonneg=True)
        uF = cp.Variable(len(S_flag), nonneg=True)
        t = cp.Variable()

        B6 = d6 + M6_0 @ cp.vec(Q0, order="C") + M6_1 @ cp.vec(Q1, order="C") + M6_24 @ cp.vec(Q24, order="C")
        B6_c2 = B6 + sub5_cnt @ v5

        A_b6 = sp.csr_matrix((np.full(len(active_c1) * 7, 1.0 / 7.0), (np.repeat(np.arange(len(active_c1)), 7), c1_f[active_c1].ravel())), shape=(len(active_c1), N6))
        cons = [A_b6 @ B6 + build_M35(active_c1) @ cp.vec(Q35, order="C") + build_Mx(active_c1) @ s_vec <= t]

        Q35_bar = sum(Q35[ap][:, ap] for ap in s3_acts) / 6.0
        for i in range(NF35):
            for j in range(i, NF35):
                cons.append(2 * Q35_bar[i, j] <= v5[f35_ec[i]] + v5[f35_ec[j]])

        cons.append(2 * (E_env[active_pr] @ s_vec) <= uF[ci_arr_all[active_pr]] + uF[cj_arr_all[active_pr]])

        M_nonF = {}; M_flag = {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF:
                var = cp.Variable(); M_nonF[(E, e)] = var
                cids_sl = [c for c in NonF if ec6[c] == e and e <= E <= Emax[c]]
                cons.append(B6_c2[cids_sl] <= var)
            for e in fe_F:
                for kf in range(1, 8):
                    var = cp.Variable(); M_flag[(E, kf, e)] = var
                    cids_sl = [c for c in S_flag if ec6[c] == e and e <= E <= Emax[c]]
                    cons.append(B6_c2[cids_sl] + ((kf - 1.0) / 6.0) * uF[[sf_pos[c] for c in cids_sl]] <= var)

        sl_vars = []; sl_map_nF = {}; sl_map_F = {}
        for k, v in M_nonF.items(): sl_map_nF[k] = len(sl_vars); sl_vars.append(v)
        for k, v in M_flag.items(): sl_map_F[k] = len(sl_vars); sl_vars.append(v)
        sl_vec = cp.hstack(sl_vars)
        rows_c2, cols_c2, vals_c2 = [], [], []
        for loc_i, ti in enumerate(active_c2):
            E, tup = c2_tuples[int(ti)]
            kf = sum(1 for e in tup if e >= E_flag_cut)
            for e in tup:
                rows_c2.append(loc_i)
                cols_c2.append(sl_map_F[(E, kf, e)] if e >= E_flag_cut else sl_map_nF[(E, e)])
                vals_c2.append(1.0 / 7.0)
        cons.append(sp.csr_matrix((vals_c2, (rows_c2, cols_c2)), shape=(len(active_c2), len(sl_vars))) @ sl_vec <= t)

        prob = cp.Problem(cp.Minimize(t), cons)
        prob.solve(solver=cp.CLARABEL)
        t_val = float(t.value)

        s_val = s_vec.value; uF_val = uF.value; B6_v = B6.value; B6_c2_v = B6_c2.value
        env_res = 2.0 * (E_env @ s_val) - (uF_val[ci_arr_all] + uF_val[cj_arr_all])
        viol_pr = np.where(env_res > 1e-6)[0]

        # Check ALL Case-2 tuples!
        m_nF_v = {}
        m_F_v = {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF:
                m_nF_v[(E, e)] = max(B6_c2_v[c] for c in NonF if ec6[c] == e and e <= E <= Emax[c])
            for e in fe_F:
                cids_sl = [c for c in S_flag if ec6[c] == e and e <= E <= Emax[c]]
                for kf in range(1, 8):
                    m_F_v[(E, kf, e)] = max(B6_c2_v[c] + ((kf - 1.0) / 6.0) * uF_val[sf_pos[c]] for c in cids_sl)
        c2_vals = np.array([sum(m_F_v[(E, sum(1 for x in tup if x >= E_flag_cut), e)] if e >= E_flag_cut else m_nF_v[(E, e)] for e in tup) / 7.0 for (E, tup) in c2_tuples])
        viol_c2 = np.where(c2_vals > t_val + 1e-6)[0]

        Q35b_v = sum(Q35.value[ap][:, ap] for ap in s3_acts) / 6.0
        Q5b_v = []
        for bi, entry in enumerate(active_q5):
            Qb = np.zeros((len(entry[2]), len(entry[2])))
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi == bi:
                    Qb += np.einsum("pq,pik,qjk->ij", X_vars[xi].value, Us, Us)
            Q5b_v.append(Qb)

        psi_all = B6_v[c1_f].mean(axis=1)
        w35 = 1.0 / 105.0
        for fA_e, fB_e in triples7:
            mA = np.zeros(n_c1, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e): mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            mB = np.zeros(n_c1, dtype=np.int32)
            for j, (src, b) in enumerate(fB_e): mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            psi_all += w35 * Q35b_v[f35_can_np[mA], f35_can_np[mB]]
        for bi, Qb in enumerate(Q5b_v):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all): np.add.at(psi_all, r_all, Qb[a_all, b_all] / 21.0)
        max_c1 = float(psi_all.max()); max_c2 = float(c2_vals.max())
        viol_c1 = np.where(psi_all > t_val + 1e-6)[0]
        print(f"  iter {it}: t={t_val:.8f}, maxC1={max_c1:.8f}, maxC2={max_c2:.8f}, vC1={len(viol_c1)}, vC2={len(viol_c2)}, vEnv={len(viol_pr)} (act={len(active_c1)}/{len(active_c2)}/{len(active_pr)}) ({time.time()-ts:.1f}s)", flush=True)
        if len(viol_c1) == 0 and len(viol_c2) == 0 and len(viol_pr) == 0:
            worst = max(max_c1, max_c2)
            print(f"==> CONVERGED ({E_cut},{E_flag_cut}): pi(K_5^(4)-) <= {worst:.8f} (gain vs 1/2: {worst-0.5:+.8f}, gap to 3/7 closed: {(0.5-worst)/(0.5-3/7)*100:.2f}%)!!", flush=True)
            break
        if len(viol_c1): active_c1 = np.unique(np.concatenate([active_c1, viol_c1[np.argsort(-psi_all[viol_c1])[:add_n]]]))
        if len(viol_c2): active_c2 = np.unique(np.concatenate([active_c2, viol_c2[np.argsort(-c2_vals[viol_c2])[:250]]]))
        if len(viol_pr): active_pr = np.unique(np.concatenate([active_pr, viol_pr[np.argsort(-env_res[viol_pr])[:150]]]))

if __name__ == "__main__":
    run_fast(12, 7)
    run_fast(11, 7)
