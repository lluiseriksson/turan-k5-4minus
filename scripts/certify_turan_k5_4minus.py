"""
Portable Discovery & Exact Zero-Float Certification Script for Cycle 20:
  pi(K_5^(4)-) upper bound and finite-n Double Covering Designs C_2(n, n-4, n-5).

Solves the N=7 Total-Edge + Generalized (1,2)-Transversal + Real Wedderburn SDP,
rounds all PSD blocks via exact integer Cholesky factorization (Q = L L^T at scale D_g),
tightens exact integer pairwise envelopes (v5_int, uF_int at scale D_u), and emits a
zero-float JSON certificate certs/cert_turan_k5_4minus.json for independent pure-stdlib
verification by verify/verify_zero_float.py and verify/verify_cross_and_invariance.py.
"""
import argparse
import json
import math
import pathlib
import sys
import time
from fractions import Fraction

import cvxpy as cp
import numpy as np
import scipy.sparse as sp

SCRIPTS_DIR = pathlib.Path(__file__).resolve().parent
REPO_ROOT = SCRIPTS_DIR.parent
if str(SCRIPTS_DIR) not in sys.path:
    sys.path.insert(0, str(SCRIPTS_DIR))

import probe_k5_4minus_fast as eng


def round_psd_cholesky(M, D_g, jitter=1e-11):
    """Project symmetric matrix M to PSD and return exact integer lower-triangular Cholesky L
    such that (L @ L.T) / D_g^2 is PSD and closely approximates M."""
    Ms = 0.5 * (M + M.T)
    vals, vecs = np.linalg.eigh(Ms)
    vals = np.maximum(vals, 0.0)
    Mp = (vecs * vals) @ vecs.T
    Mp = 0.5 * (Mp + Mp.T)
    n = Mp.shape[0]
    eps = jitter
    while True:
        try:
            Lf = np.linalg.cholesky(Mp + eps * np.eye(n))
            break
        except np.linalg.LinAlgError:
            eps *= 10.0
    Li = np.rint(Lf * D_g).astype(np.int64)
    L_tri = [[int(Li[i, j]) for j in range(i + 1)] for i in range(n)]
    Q_int = Li @ Li.T
    return L_tri, Q_int


def solve_and_certify(E_cut=10, E_flag_cut=7, D_g=100_000, D_u=100_000_000, K_den=10_000, seed_n=550, add_n=350):
    ts = time.time()
    print(f"=== Cycle 20 Exact Certifier: (E_cut={E_cut}, E_flag_cut={E_flag_cut}, D_g={D_g}, D_u={D_u}) ===", flush=True)

    c1_raw = eng.enumerate_case1(E_cut)
    n_c1 = len(c1_raw)
    c1_f = np.array([x[2] for x in c1_raw], dtype=np.int16)
    m6_arr = np.array([x[0] for x in c1_raw], dtype=np.int32)
    mk_arr = np.array([x[1] for x in c1_raw], dtype=np.int32)
    del c1_raw

    S_flag = [i for i in range(eng.N6) if eng.ec6[i] >= E_flag_cut]
    sf_set = set(S_flag)
    sf_pos = {c: i for i, c in enumerate(S_flag)}
    NonF = [i for i in range(eng.N6) if i not in sf_set]

    active_q5 = []
    for tid, rep in enumerate(eng.q5_reps):
        base6 = sum((1 << eng.m5_to_6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if eng.canon6.get(base6 | sum((1 << eng.t5_to_6[j]) for j in range(10) if (w >> j) & 1), -1) in sf_set]
        if len(wt) < 2:
            continue
        w2i = {w: i for i, w in enumerate(wt)}
        st_acts = [[w2i[sum((1 << eng.t5_id[tuple(sorted((p[a], p[b], p[c])))]) for j, (a, b, c) in enumerate(eng.t5) if (w >> j) & 1)] for w in wt] for p in eng.q5_stabs[tid]]
        wc = [sf_pos[eng.canon6[base6 | sum((1 << eng.t5_to_6[j]) for j in range(10) if (w >> j) & 1)]] for w in wt]
        wblks = eng.wedderburn_from_group(len(wt), st_acts)
        nf = len(wt)
        seen_p = set()
        pair_reps = []
        for i in range(nf):
            for j in range(i, nf):
                if (i, j) in seen_p:
                    continue
                pair_reps.append((i, j))
                for ap in st_acts:
                    a, b = ap[i], ap[j]
                    if a > b:
                        a, b = b, a
                    seen_p.add((a, b))
        active_q5.append((tid, rep, wt, w2i, st_acts, wc, wblks, pair_reps))

    blk_by_tid = {entry[0]: bi for bi, entry in enumerate(active_q5)}
    m5_tbl = [None] * 32
    for m5, (tid, inv) in eng.q5_to_rep.items():
        bi = blk_by_tid.get(tid)
        if bi is None:
            continue
        w2i = active_q5[bi][3]
        tmap = [eng.t5_id[tuple(sorted((inv[a], inv[b], inv[c])))] for (a, b, c) in eng.t5]
        comp = np.full(1024, -1, dtype=np.int32)
        for w in range(1024):
            nw = sum((1 << tmap[j]) for j in range(10) if (w >> j) & 1)
            if nw in w2i:
                comp[w] = w2i[nw]
        m5_tbl[m5] = (bi, comp)

    hits_r = [[] for _ in range(len(active_q5))]
    hits_a = [[] for _ in range(len(active_q5))]
    hits_b = [[] for _ in range(len(active_q5))]
    for c_e, a_e, b_e in eng.pairs7:
        m5 = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(c_e):
            m5 |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        wA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(a_e):
            wA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        wB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(b_e):
            wB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        for m5_val in np.unique(m5):
            ent = m5_tbl[int(m5_val)]
            if ent is None:
                continue
            bi, comp = ent
            idx_m = np.where(m5 == m5_val)[0]
            ia = comp[wA[idx_m]]
            ib = comp[wB[idx_m]]
            ok = (ia >= 0) & (ib >= 0)
            if np.any(ok):
                hits_r[bi].append(idx_m[ok])
                hits_a[bi].append(ia[ok])
                hits_b[bi].append(ib[ok])
    hits_cat = [
        (np.concatenate(hits_r[bi]), np.concatenate(hits_a[bi]), np.concatenate(hits_b[bi]))
        if hits_r[bi]
        else (np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32), np.empty(0, dtype=np.int32))
        for bi in range(len(active_q5))
    ]

    c2_tuples = []
    fe_by_E = {}
    for E in range(E_cut):
        fe_nonF = sorted({eng.ec6[c] for c in NonF if eng.ec6[c] <= E <= eng.Emax[c]})
        fe_F = sorted({eng.ec6[c] for c in S_flag if eng.ec6[c] <= E <= eng.Emax[c]})
        fe_all = sorted(set(fe_nonF) | set(fe_F))
        fe_by_E[E] = (fe_nonF, fe_F)

        def gen(idx, mn, rem, cur):
            if idx == 7:
                if rem == 0 and cur[-1] - cur[0] <= 10:
                    c2_tuples.append((E, tuple(cur)))
                return
            left = 7 - idx
            for e in fe_all:
                if e < mn:
                    continue
                if e * left > rem:
                    break
                if cur and e - cur[0] > 10:
                    break
                gen(idx + 1, e, rem - e, cur + [e])

        gen(0, 0, 3 * E, [])

    x_dims, x_map = [], []
    for bi, entry in enumerate(active_q5):
        for ri, (m_rho, d_rho, Us) in enumerate(entry[6]):
            x_map.append((bi, ri, m_rho, d_rho, Us))
            x_dims.append(m_rho)
    s_dims = [m * (m + 1) // 2 for m in x_dims]
    s_offs = np.cumsum([0] + s_dims)
    tot_s = int(s_offs[-1])
    triu_maps = [np.triu_indices(m) for m in x_dims]

    pair_rows_info = [(bi, i, j, entry[5][i], entry[5][j]) for bi, entry in enumerate(active_q5) for (i, j) in entry[7]]
    E_env = np.zeros((len(pair_rows_info), tot_s))
    for pr_i, (bi, i, j, ci, cj) in enumerate(pair_rows_info):
        for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
            if xbi != bi:
                continue
            dot_mat = Us[:, i, :] @ Us[:, j, :].T
            ri_t, cj_t = triu_maps[xi]
            E_env[pr_i, s_offs[xi]:s_offs[xi + 1]] = np.where(
                ri_t == cj_t, dot_mat[ri_t, cj_t], dot_mat[ri_t, cj_t] + dot_mat[cj_t, ri_t]
            )

    print(
        f"Prep ({E_cut},{E_flag_cut}): C1={n_c1:,d}, C2={len(c2_tuples):,d}, "
        f"|W|={[len(e[2]) for e in active_q5]}, max_dim={max(x_dims)}, tot_s={tot_s} ({time.time()-ts:.1f}s)",
        flush=True,
    )

    def build_M35(ar):
        nr = len(ar)
        m6_s = m6_arr[ar]
        mk_s = mk_arr[ar]
        M = np.zeros((nr, eng.NF35 * eng.NF35))
        ridx = np.arange(nr)
        w = 1.0 / (105.0 * 6.0)
        for fA_e, fB_e in eng.triples7:
            mA = np.zeros(nr, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e):
                mA |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
            mB = np.zeros(nr, dtype=np.int32)
            for j, (src, b) in enumerate(fB_e):
                mB |= (((m6_s if src == 0 else mk_s) >> b) & 1) << j
            ia = eng.f35_can_np[mA]
            ib = eng.f35_can_np[mB]
            for ap in eng.s3_acts_np:
                np.add.at(M, (ridx, ap[ia] * eng.NF35 + ap[ib]), w)
        return M

    def build_Mx(ar):
        ar_map = np.full(n_c1, -1, dtype=np.int32)
        ar_map[ar] = np.arange(len(ar), dtype=np.int32)
        Mx = np.zeros((len(ar), tot_s))
        for bi in range(len(active_q5)):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all) == 0:
                continue
            loc = ar_map[r_all]
            ok = loc >= 0
            if not np.any(ok):
                continue
            loc = loc[ok]
            ia = a_all[ok]
            ib = b_all[ok]
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi != bi:
                    continue
                Ua = Us[:, ia, :]
                Ub = Us[:, ib, :]
                dots = np.einsum("phk,qhk->hpq", Ua, Ub) / 21.0
                ri_t, cj_t = triu_maps[xi]
                vals = np.where(ri_t == cj_t, dots[:, ri_t, cj_t], dots[:, ri_t, cj_t] + dots[:, cj_t, ri_t])
                np.add.at(Mx[:, s_offs[xi]:s_offs[xi + 1]], loc, vals)
        return Mx

    edges_c1 = np.array([eng.ec6[c1_f[r, 6]] + int(mk_arr[r]).bit_count() for r in range(n_c1)])
    active_c1 = np.argsort(-edges_c1)[:min(seed_n, n_c1)]
    ci_arr_all = np.array([x[3] for x in pair_rows_info])
    cj_arr_all = np.array([x[4] for x in pair_rows_info])
    active_pr = np.array([idx_p for idx_p, x in enumerate(pair_rows_info) if x[1] == x[2]], dtype=np.int32)
    c2_E_arr = np.array([x[0] for x in c2_tuples])
    active_c2 = np.argsort(-c2_E_arr)[:min(400, len(c2_tuples))]

    sol = None
    for it in range(1, 15):
        Q0 = cp.Variable((eng.NF45_0, eng.NF45_0), PSD=True)
        Q1 = cp.Variable((eng.NF45_1, eng.NF45_1), PSD=True)
        Q24 = cp.Variable((2, 2), PSD=True)
        Q35 = cp.Variable((eng.NF35, eng.NF35), PSD=True)
        X_vars = [cp.Variable((m, m), PSD=True) for m in x_dims]
        s_vec = cp.hstack([X_vars[xi][triu_maps[xi]] for xi in range(len(x_dims))])
        v5 = cp.Variable(4, nonneg=True)
        uF = cp.Variable(len(S_flag), nonneg=True)
        t = cp.Variable()

        B6 = eng.d6 + eng.M6_0 @ cp.vec(Q0, order="C") + eng.M6_1 @ cp.vec(Q1, order="C") + eng.M6_24 @ cp.vec(Q24, order="C")
        B6_c2 = B6 + eng.sub5_cnt @ v5

        A_b6 = sp.csr_matrix(
            (np.full(len(active_c1) * 7, 1.0 / 7.0), (np.repeat(np.arange(len(active_c1)), 7), c1_f[active_c1].ravel())),
            shape=(len(active_c1), eng.N6),
        )
        cons = [A_b6 @ B6 + build_M35(active_c1) @ cp.vec(Q35, order="C") + build_Mx(active_c1) @ s_vec <= t]

        Q35_bar = sum(Q35[ap][:, ap] for ap in eng.s3_acts) / 6.0
        for i in range(eng.NF35):
            for j in range(i, eng.NF35):
                cons.append(2 * Q35_bar[i, j] <= v5[eng.f35_ec[i]] + v5[eng.f35_ec[j]])

        cons.append(2 * (E_env[active_pr] @ s_vec) <= uF[ci_arr_all[active_pr]] + uF[cj_arr_all[active_pr]])

        M_nonF = {}
        M_flag = {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF:
                var = cp.Variable()
                M_nonF[(E, e)] = var
                cids_sl = [c for c in NonF if eng.ec6[c] == e and e <= E <= eng.Emax[c]]
                cons.append(B6_c2[cids_sl] <= var)
            for e in fe_F:
                for kf in range(1, 8):
                    var = cp.Variable()
                    M_flag[(E, kf, e)] = var
                    cids_sl = [c for c in S_flag if eng.ec6[c] == e and e <= E <= eng.Emax[c]]
                    cons.append(B6_c2[cids_sl] + ((kf - 1.0) / 6.0) * uF[[sf_pos[c] for c in cids_sl]] <= var)

        sl_vars = []
        sl_map_nF = {}
        sl_map_F = {}
        for k, v in M_nonF.items():
            sl_map_nF[k] = len(sl_vars)
            sl_vars.append(v)
        for k, v in M_flag.items():
            sl_map_F[k] = len(sl_vars)
            sl_vars.append(v)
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

        s_val = s_vec.value
        uF_val = uF.value
        v5_val = v5.value
        B6_v = B6.value
        B6_c2_v = B6_c2.value
        env_res = 2.0 * (E_env @ s_val) - (uF_val[ci_arr_all] + uF_val[cj_arr_all])
        viol_pr = np.where(env_res > 1e-6)[0]

        m_nF_v = {}
        m_F_v = {}
        for E in range(E_cut):
            fe_nF, fe_F = fe_by_E[E]
            for e in fe_nF:
                m_nF_v[(E, e)] = max(B6_c2_v[c] for c in NonF if eng.ec6[c] == e and e <= E <= eng.Emax[c])
            for e in fe_F:
                cids_sl = [c for c in S_flag if eng.ec6[c] == e and e <= E <= eng.Emax[c]]
                for kf in range(1, 8):
                    m_F_v[(E, kf, e)] = max(B6_c2_v[c] + ((kf - 1.0) / 6.0) * uF_val[sf_pos[c]] for c in cids_sl)
        c2_vals = np.array([
            sum(
                m_F_v[(E, sum(1 for x in tup if x >= E_flag_cut), e)] if e >= E_flag_cut else m_nF_v[(E, e)]
                for e in tup
            ) / 7.0
            for (E, tup) in c2_tuples
        ])
        viol_c2 = np.where(c2_vals > t_val + 1e-6)[0]

        Q35b_v = sum(Q35.value[ap][:, ap] for ap in eng.s3_acts) / 6.0
        Q5b_v = []
        for bi, entry in enumerate(active_q5):
            Qb = np.zeros((len(entry[2]), len(entry[2])))
            for xi, (xbi, ri, m_rho, d_rho, Us) in enumerate(x_map):
                if xbi == bi:
                    Qb += np.einsum("pq,pik,qjk->ij", X_vars[xi].value, Us, Us)
            Q5b_v.append(Qb)

        psi_all = B6_v[c1_f].mean(axis=1)
        w35 = 1.0 / 105.0
        for fA_e, fB_e in eng.triples7:
            mA = np.zeros(n_c1, dtype=np.int32)
            for j, (src, b) in enumerate(fA_e):
                mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            mB = np.zeros(n_c1, dtype=np.int32)
            for j, (src, b) in enumerate(fB_e):
                mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
            psi_all += w35 * Q35b_v[eng.f35_can_np[mA], eng.f35_can_np[mB]]
        for bi, Qb in enumerate(Q5b_v):
            r_all, a_all, b_all = hits_cat[bi]
            if len(r_all):
                np.add.at(psi_all, r_all, Qb[a_all, b_all] / 21.0)
        max_c1 = float(psi_all.max())
        max_c2 = float(c2_vals.max())
        viol_c1 = np.where(psi_all > t_val + 1e-6)[0]
        print(
            f"  iter {it}: t={t_val:.8f}, maxC1={max_c1:.8f}, maxC2={max_c2:.8f}, "
            f"vC1={len(viol_c1)}, vC2={len(viol_c2)}, vEnv={len(viol_pr)} "
            f"(act={len(active_c1)}/{len(active_c2)}/{len(active_pr)}) ({time.time()-ts:.1f}s)",
            flush=True,
        )
        if len(viol_c1) == 0 and len(viol_c2) == 0 and len(viol_pr) == 0:
            sol = (Q0.value, Q1.value, Q24.value, Q35.value, Q5b_v, v5_val, uF_val)
            break
        if len(viol_c1):
            active_c1 = np.unique(np.concatenate([active_c1, viol_c1[np.argsort(-psi_all[viol_c1])[:add_n]]]))
        if len(viol_c2):
            active_c2 = np.unique(np.concatenate([active_c2, viol_c2[np.argsort(-c2_vals[viol_c2])[:250]]]))
        if len(viol_pr):
            active_pr = np.unique(np.concatenate([active_pr, viol_pr[np.argsort(-env_res[viol_pr])[:150]]]))

    assert sol is not None, "SDP cutting-plane loop did not converge!"
    Q0_v, Q1_v, Q24_v, Q35_v, Q5b_v, v5_v, uF_v = sol
    print(f"SDP converged! Rounding all PSD blocks via exact integer Cholesky at D_g={D_g}...", flush=True)

    D_g2 = D_g * D_g
    L45_0, Q0_i = round_psd_cholesky(Q0_v, D_g)
    L45_1, Q1_i = round_psd_cholesky(Q1_v, D_g)
    L24, Q24_i = round_psd_cholesky(Q24_v, D_g)
    L35, Q35_i = round_psd_cholesky(Q35_v, D_g)

    L5_tids = []
    L5_lower = []
    Q5_bars = []
    for bi, entry in enumerate(active_q5):
        tid, rep, wt, w2i, st_acts, wc, wblks, pair_reps = entry
        L_bi, Q_bi_raw = round_psd_cholesky(Q5b_v[bi], D_g)
        L5_tids.append(tid)
        L5_lower.append(L_bi)
        nf = len(wt)
        Qb = np.zeros((nf, nf), dtype=object)
        for ap in st_acts:
            ap_arr = np.array(ap, dtype=np.int32)
            Qb = Qb + Q_bi_raw[np.ix_(ap_arr, ap_arr)].astype(object)
        Q5_bars.append((len(st_acts), Qb, wc))

    # Exact integer Q35_bar
    Q35_bar = np.zeros((eng.NF35, eng.NF35), dtype=object)
    for ap in eng.s3_acts:
        ap_arr = np.array(ap, dtype=np.int32)
        Q35_bar = Q35_bar + Q35_i[np.ix_(ap_arr, ap_arr)].astype(object)

    # Exact integer ceiling of v5_int and uF_int so ALL pairwise envelopes hold with ZERO error!
    v5_int = [max(0, int(math.ceil(float(x) * D_u))) for x in v5_v]
    # Enforce exact pairwise envelope 2 * Q35_bar[i,j] * D_u <= (v5[e_i] + v5[e_j]) * 6 * D_g^2
    for _ in range(10):
        changed = False
        for i in range(eng.NF35):
            ei = eng.f35_ec[i]
            for j in range(i, eng.NF35):
                ej = eng.f35_ec[j]
                lhs = 2 * int(Q35_bar[i, j]) * D_u
                rhs = (v5_int[ei] + v5_int[ej]) * 6 * D_g2
                if lhs > rhs:
                    def_need = (lhs - rhs + (6 * D_g2) - 1) // (6 * D_g2)
                    if ei == ej:
                        v5_int[ei] += (def_need + 1) // 2
                    else:
                        v5_int[ei] += (def_need + 1) // 2
                        v5_int[ej] += def_need // 2
                    changed = True
        if not changed:
            break

    uF_int = [max(0, int(math.ceil(float(x) * D_u))) for x in uF_v]
    for _ in range(10):
        changed = False
        for bi, (g_sz, Qb, wc) in enumerate(Q5_bars):
            nf = Qb.shape[0]
            denom = g_sz * D_g2
            for i in range(nf):
                ci = wc[i]
                for j in range(i, nf):
                    cj = wc[j]
                    lhs = 2 * int(Qb[i, j]) * D_u
                    rhs = (uF_int[ci] + uF_int[cj]) * denom
                    if lhs > rhs:
                        def_need = (lhs - rhs + denom - 1) // denom
                        if ci == cj:
                            uF_int[ci] += (def_need + 1) // 2
                        else:
                            uF_int[ci] += (def_need + 1) // 2
                            uF_int[cj] += def_need // 2
                        changed = True
        if not changed:
            break

    # Exact diagonal bounds K45, K24, K35, K56 at denominator K_den
    max_d45 = max(max(int(Q0_i[i, i]) for i in range(eng.NF45_0)), max(int(Q1_i[i, i]) for i in range(eng.NF45_1)))
    K45_num = (max_d45 * K_den + D_g2 - 1) // D_g2
    max_d24 = max(int(Q24_i[i, i]) for i in range(2))
    K24_num = (max_d24 * K_den + D_g2 - 1) // D_g2
    max_d35 = max(int(Q35_bar[i, i]) for i in range(eng.NF35))
    K35_num = (max_d35 * K_den + 6 * D_g2 - 1) // (6 * D_g2)
    K56_num = 0
    for g_sz, Qb, _ in Q5_bars:
        md = max(int(Qb[i, i]) for i in range(Qb.shape[0]))
        K56_num = max(K56_num, (md * K_den + g_sz * D_g2 - 1) // (g_sz * D_g2))

    # Exact integer evaluation of Case 1 and Case 2 at common denominator 5040 * D_g^2
    # B6_num[cid] = B6 * (720 * D_g^2)
    B6_num = [0] * eng.N6
    for cid, m in enumerate(eng.reps6):
        qsum = 0
        for p in eng.perms6:
            r = p[:4]
            u, v = p[4], p[5]
            t_e = (m >> eng.e6_id[tuple(sorted(r))]) & 1
            fa = sum(((m >> eng.e6_id[tuple(sorted(r[:j] + r[j + 1:] + (u,)))]) & 1) << j for j in range(4))
            fb = sum(((m >> eng.e6_id[tuple(sorted(r[:j] + r[j + 1:] + (v,)))]) & 1) << j for j in range(4))
            if t_e == 0:
                qsum += int(Q0_i[eng.f45_t0_id[fa], eng.f45_t0_id[fb]])
            else:
                qsum += int(Q1_i[eng.f45_t1_id[fa], eng.f45_t1_id[fb]])
            eA = (m >> eng.e6_id[tuple(sorted((p[0], p[1], p[2], p[3])))]) & 1
            eB = (m >> eng.e6_id[tuple(sorted((p[0], p[1], p[4], p[5])))]) & 1
            qsum += int(Q24_i[eA, eB])
        B6_num[cid] = eng.ec6[cid] * 48 * D_g2 + qsum

    # Exact Case-1 max at scale 5040 * D_g^2 (using float-free int64/object numpy!)
    B6_np = np.array(B6_num, dtype=np.int64)
    # Wait: 5040 * D_g^2 = 5.04e13, fits easily in int64 (max 9.22e18)! Check range!
    psi_int = B6_np[c1_f].sum(axis=1, dtype=np.int64)
    Q35b_i64 = Q35_bar.astype(np.int64)
    for fA_e, fB_e in eng.triples7:
        mA = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fA_e):
            mA |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        mB = np.zeros(n_c1, dtype=np.int32)
        for j, (src, b) in enumerate(fB_e):
            mB |= (((m6_arr if src == 0 else mk_arr) >> b) & 1) << j
        psi_int += 8 * Q35b_i64[eng.f35_can_np[mA], eng.f35_can_np[mB]]
    for bi, (g_sz, Qb, _) in enumerate(Q5_bars):
        scale = 5040 // (21 * g_sz)
        Qb_i64 = Qb.astype(np.int64)
        r_all, a_all, b_all = hits_cat[bi]
        if len(r_all):
            np.add.at(psi_int, r_all, scale * Qb_i64[a_all, b_all])
    max_c1_int = int(psi_int.max())
    c1_frac = Fraction(max_c1_int, 5040 * D_g2)

    # Exact Case-2 max using Fractions
    B6_c2_frac = []
    for cid in range(eng.N6):
        m = eng.reps6[cid]
        v5_sum = Fraction(0)
        for drop in range(6):
            rem = [v for v in range(6) if v != drop]
            ec5 = sum((m >> eng.e6_id[e]) & 1 for e in eng.itertools.combinations(rem, 4))
            v5_sum += Fraction(v5_int[ec5], 6 * D_u)
        B6_c2_frac.append(Fraction(B6_num[cid], 720 * D_g2) + v5_sum)

    m_nF_f = {}
    m_F_f = {}
    for E in range(E_cut):
        fe_nF, fe_F = fe_by_E[E]
        for e in fe_nF:
            m_nF_f[(E, e)] = max(B6_c2_frac[c] for c in NonF if eng.ec6[c] == e and e <= E <= eng.Emax[c])
        for e in fe_F:
            cids_sl = [c for c in S_flag if eng.ec6[c] == e and e <= E <= eng.Emax[c]]
            for kf in range(1, 8):
                m_F_f[(E, kf, e)] = max(B6_c2_frac[c] + Fraction((kf - 1) * uF_int[sf_pos[c]], 6 * D_u) for c in cids_sl)

    c2_frac = Fraction(0)
    for E, tup in c2_tuples:
        kf = sum(1 for x in tup if x >= E_flag_cut)
        val = sum(m_F_f[(E, kf, e)] if e >= E_flag_cut else m_nF_f[(E, e)] for e in tup) / 7
        if val > c2_frac:
            c2_frac = val

    worst_exact = max(c1_frac, c2_frac)
    U_den_base = 100_000_000
    U_num_ceil = (worst_exact.numerator * U_den_base + worst_exact.denominator - 1) // worst_exact.denominator
    U_frac = Fraction(U_num_ceil, U_den_base)

    cert = {
        "schema": "turan-k5-4minus-n7-v1",
        "target": "pi(K_5^(4)-)",
        "E_cut": int(E_cut),
        "E_flag_cut": int(E_flag_cut),
        "n_case1_reps": int(n_c1),
        "n_case2_tuples": int(len(c2_tuples)),
        "D_g": int(D_g),
        "D_u": int(D_u),
        "U_num": int(U_frac.numerator),
        "U_den": int(U_frac.denominator),
        "K_den": int(K_den),
        "K45_num": int(K45_num),
        "K24_num": int(K24_num),
        "K35_num": int(K35_num),
        "K56_num": int(K56_num),
        "tau3_minus": [int(x) for x in eng.tau3_m],
        "v5_int": [int(x) for x in v5_int],
        "uF_int": [int(x) for x in uF_int],
        "L6_lower_tri": [L45_0, L45_1, L24],
        "L35_lower_tri": L35,
        "L5_tids": [int(x) for x in L5_tids],
        "L5_lower_tri": L5_lower,
    }
    out_path = REPO_ROOT / "certs" / "cert_turan_k5_4minus.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text(json.dumps(cert, separators=(",", ":")), encoding="utf-8")

    gap_closed = (Fraction(1, 2) - U_frac) / (Fraction(1, 2) - Fraction(3, 7))
    print(f"=== EXACT CERTIFIED RESULT ({E_cut},{E_flag_cut}) ===", flush=True)
    print(f"  Case-1 exact max = {float(c1_frac):.10f}", flush=True)
    print(f"  Case-2 exact max = {float(c2_frac):.10f}", flush=True)
    print(f"  Certified U      = {U_frac.numerator}/{U_frac.denominator} = {float(U_frac):.8f}", flush=True)
    print(f"  Gap to 3/7 closed: {float(gap_closed)*100:.2f}% (gain vs 1/2: {float(U_frac - Fraction(1,2)):+.8f})", flush=True)
    print(f"  K45={K45_num}/{K_den}, K24={K24_num}/{K_den}, K35={K35_num}/{K_den}, K56={K56_num}/{K_den}", flush=True)
    print(f"  Written {out_path} ({out_path.stat().st_size:,d} bytes) in {time.time()-ts:.1f}s!", flush=True)


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--ecut", type=int, default=10)
    ap.add_argument("--eflag", type=int, default=7)
    args = ap.parse_args()
    solve_and_certify(E_cut=args.ecut, E_flag_cut=args.eflag)
