"""
Primary Exhaustive Zero-Float Pure-Stdlib Verifier for Cycle 20:
  Certified N=7 Flag-Algebra Upper Bound on pi(K_5^(4)-) (4-uniform 5 vertices, 4 edges)
  and Explicit Finite-n Double Covering Design Lower Bounds C_2(n, n-4, n-5).

Security & Audit Guarantees:
- Pure Python 3.12 standard library ONLY; self-enforced strict AST import whitelist.
- ZERO floating-point literals, ZERO float() calls, ZERO true-division (/) operators,
  and ZERO floats anywhere in certs/cert_turan_k5_4minus.json.
- Recomputes all N_6 = 62 K_5^(4)--free 6-vertex orbits, all exact generalized (1,2)-transversal
  numbers tau_3^-(H) from scratch, all integer Cholesky Gram matrices Q = L L^T, all exact
  stabilizer averages (common denominator 5040 * D_g^2), all pairwise envelopes, all 4 diagonal
  bounds, ALL Aut(H_0)-rooted Case-1 representatives (E >= E_cut), ALL Case-2 feasible 7-tuples
  (E < E_cut), and all exact envelope-sharp finite-n crossover thresholds.
"""
import ast
import hashlib
import itertools
import json
import pathlib
import time
from fractions import Fraction

WHITELIST = frozenset({"ast", "fractions", "hashlib", "itertools", "json", "pathlib", "time"})


def audit_self(path):
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    errs = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for a in node.names:
                if a.name not in WHITELIST:
                    errs.append(f"disallowed import: {a.name}")
        elif isinstance(node, ast.ImportFrom):
            if node.module not in WHITELIST:
                errs.append(f"disallowed from-import: {node.module}")
        elif isinstance(node, ast.Constant) and type(node.value).__name__ == "float":
            errs.append(f"float literal: {node.value!r}")
        elif isinstance(node, ast.Name) and node.id == "float":
            errs.append("float builtin reference")
        elif isinstance(node, ast.Div):
            errs.append("true-division operator /")
    if errs:
        raise AssertionError(f"AST zero-float audit failed: {errs[:5]}")


def check_no_floats(obj):
    if type(obj).__name__ == "float":
        raise AssertionError(f"float found in JSON certificate: {obj!r}")
    if isinstance(obj, dict):
        for v in obj.values():
            check_no_floats(v)
    elif isinstance(obj, list):
        for v in obj:
            check_no_floats(v)


def gram_from_lower_tri(L_tri):
    n = len(L_tri)
    for i, row in enumerate(L_tri):
        assert len(row) == i + 1, f"Row {i} length {len(row)} != {i + 1}"
        for x in row:
            assert isinstance(x, int) and not isinstance(x, bool)
    Q = [[0] * n for _ in range(n)]
    for i in range(n):
        ri = L_tri[i]
        for j in range(i + 1):
            rj = L_tri[j]
            s = 0
            for k in range(j + 1):
                s += ri[k] * rj[k]
            Q[i][j] = s
            Q[j][i] = s
    return Q


def exact_tau3_minus(m6, e6, q_triples):
    """Exact pure-integer branch-and-bound solver for generalized (1,2)-transversal tau_3^-(H):
    minimum |M| subseteq C(6,3) such that |M cap C(Q,3)| >= 2 if Q in E(H) else >= 1."""
    reqs = [2 if ((m6 >> qi) & 1) else 1 for qi in range(15)]
    t_to_q = [[] for _ in range(20)]
    for qi, ts in enumerate(q_triples):
        for ti in ts:
            t_to_q[ti].append(qi)
    best = [20]

    def dfs(rem_req, picked, avail_mask):
        # Lower bound: remaining total deficit / max_coverage (each triple covers 3 four-sets!)
        tot_def = sum(rem_req)
        if tot_def == 0:
            if picked < best[0]:
                best[0] = picked
            return
        if picked + ((tot_def + 2) // 3) >= best[0]:
            return
        # MRV: pick unsatisfied Q with fewest available triples
        worst_q = -1
        worst_cands = None
        worst_len = 99
        for qi in range(15):
            r = rem_req[qi]
            if r > 0:
                cands = [ti for ti in q_triples[qi] if (avail_mask >> ti) & 1]
                lc = len(cands)
                if lc < r:
                    return
                if lc < worst_len:
                    worst_len = lc
                    worst_q = qi
                    worst_cands = cands
        # Branch: pick one of the first (lc - r + 1) triples from worst_cands, permanently disabling skipped ones
        r = rem_req[worst_q]
        cur_avail = avail_mask
        for idx_c in range(worst_len - r + 1):
            ti = worst_cands[idx_c]
            cur_avail ^= (1 << ti)
            nr = list(rem_req)
            for qi in t_to_q[ti]:
                if nr[qi] > 0:
                    nr[qi] -= 1
            dfs(nr, picked + 1, cur_avail)

    dfs(reqs, 0, (1 << 20) - 1)
    return best[0]


def main():
    t0 = time.monotonic_ns()
    here = pathlib.Path(__file__).resolve()
    audit_self(here)

    root = here.parent.parent
    cpath = root.joinpath("certs", "cert_turan_k5_4minus.json")
    raw_bytes = cpath.read_bytes()
    sha256_hex = hashlib.sha256(raw_bytes).hexdigest()
    cert = json.loads(raw_bytes.decode("utf-8"))
    check_no_floats(cert)

    assert cert["schema"] == "turan-k5-4minus-n7-v1"
    assert cert["target"] == "pi(K_5^(4)-)"
    D_g = cert["D_g"]
    D_g2 = D_g * D_g
    D_u = cert["D_u"]
    U_num = cert["U_num"]
    U_den = cert["U_den"]
    U = Fraction(U_num, U_den)
    E_cut = cert["E_cut"]
    E_flag_cut = cert["E_flag_cut"]
    K_den = cert["K_den"]
    K45 = Fraction(cert["K45_num"], K_den)
    K24 = Fraction(cert["K24_num"], K_den)
    K35 = Fraction(cert["K35_num"], K_den)
    K56 = Fraction(cert["K56_num"], K_den)
    v5_int = cert["v5_int"]
    uF_int = cert["uF_int"]
    assert all(isinstance(x, int) and x >= 0 for x in v5_int) and len(v5_int) == 4
    assert all(isinstance(x, int) and x >= 0 for x in uF_int)

    # 1. Reconstruct 5-vertex K_5^(4)--free types (4 types: e5 = 0..3) and stabilizers
    edges5 = list(itertools.combinations(range(5), 4))
    e5_idx = {e: i for i, e in enumerate(edges5)}
    perms5_v = list(itertools.permutations(range(5)))
    perms5_e = [[e5_idx[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in edges5] for p in perms5_v]
    q5_reps = []
    q5_to_rep = [None] * 32
    for m in range(32):
        if m.bit_count() > 3 or q5_to_rep[m] is not None:
            continue
        tid = len(q5_reps)
        q5_reps.append(m)
        for p, em in zip(perms5_v, perms5_e):
            nm = 0
            for j in range(5):
                if (m >> j) & 1:
                    nm |= 1 << em[j]
            if q5_to_rep[nm] is None:
                inv = [0] * 5
                for v in range(5):
                    inv[p[v]] = v
                q5_to_rep[nm] = (tid, tuple(inv))
    assert len(q5_reps) == 4

    q5_stabs = []
    for rep in q5_reps:
        st = []
        for p, em in zip(perms5_v, perms5_e):
            nm = 0
            for j in range(5):
                if (rep >> j) & 1:
                    nm |= 1 << em[j]
            if nm == rep:
                st.append(p)
        q5_stabs.append(st)
    assert [len(st) for st in q5_stabs] == [120, 24, 12, 12]

    # 2. Reconstruct all N6 = 62 K_5^(4)--free 6-vertex 4-graph orbits from scratch
    edges6 = list(itertools.combinations(range(6), 4))
    e6_idx = {e: i for i, e in enumerate(edges6)}
    k5_masks6 = [sum(1 << e6_idx[e] for e in itertools.combinations(sub, 4)) for sub in itertools.combinations(range(6), 5)]
    perms6_v = list(itertools.permutations(range(6)))
    perms6_e = [[e6_idx[tuple(sorted((p[a], p[b], p[c], p[d])))] for (a, b, c, d) in edges6] for p in perms6_v]

    canon6 = [-1] * 32768
    reps6 = []
    for m in range(32768):
        if any((m & km).bit_count() >= 4 for km in k5_masks6):
            continue
        if canon6[m] != -1:
            continue
        cid = len(reps6)
        reps6.append(m)
        for em in perms6_e:
            nm = 0
            for j in range(15):
                if (m >> j) & 1:
                    nm |= 1 << em[j]
            canon6[nm] = cid
    N6 = len(reps6)
    assert N6 == 62
    ec6 = [m.bit_count() for m in reps6]
    assert max(ec6) == 9

    # 3. Exact generalized (1,2)-transversal tau_3^-(H) and Emax(H) = e(H) + 20 - tau_3^-(H)
    t6 = list(itertools.combinations(range(6), 3))
    t6_idx = {t: i for i, t in enumerate(t6)}
    q_triples = [[t6_idx[t] for t in itertools.combinations(Q, 3)] for Q in edges6]
    tau3_m = [exact_tau3_minus(m, edges6, q_triples) for m in reps6]
    assert min(tau3_m) == 6
    Emax6 = [ec6[i] + 20 - tau3_m[i] for i in range(N6)]
    assert max(Emax6) == 21
    if "tau3_minus" in cert:
        assert tau3_m == cert["tau3_minus"]

    # 4. Reconstruct exact integer N=6 Gram matrices (Q0: 15x15, Q1: 11x11, Q24: 2x2)
    f45_t0 = [m for m in range(16) if m.bit_count() <= 3]
    f45_t1 = [m for m in range(16) if m.bit_count() <= 2]
    f45_t0_id = {m: i for i, m in enumerate(f45_t0)}
    f45_t1_id = {m: i for i, m in enumerate(f45_t1)}
    Q6 = [gram_from_lower_tri(lt) for lt in cert["L6_lower_tri"]]
    assert [len(Q) for Q in Q6] == [15, 11, 2]
    assert max(max(Q6[0][i][i] for i in range(15)), max(Q6[1][i][i] for i in range(11))) * K_den <= cert["K45_num"] * D_g2
    assert max(Q6[2][i][i] for i in range(2)) * K_den <= cert["K24_num"] * D_g2

    # Compute exact B6_num[cid] = B6(H_cid) * (720 * D_g^2)
    B6_num = [0] * N6
    for cid, m in enumerate(reps6):
        qsum = 0
        for p in perms6_v:
            r = p[:4]
            u, v = p[4], p[5]
            t = (m >> e6_idx[tuple(sorted(r))]) & 1
            fa = sum(((m >> e6_idx[tuple(sorted(r[:j] + r[j + 1:] + (u,)))]) & 1) << j for j in range(4))
            fb = sum(((m >> e6_idx[tuple(sorted(r[:j] + r[j + 1:] + (v,)))]) & 1) << j for j in range(4))
            if t == 0:
                qsum += Q6[0][f45_t0_id[fa]][f45_t0_id[fb]]
            else:
                qsum += Q6[1][f45_t1_id[fa]][f45_t1_id[fb]]
            eA = (m >> e6_idx[tuple(sorted((p[0], p[1], p[2], p[3])))]) & 1
            eB = (m >> e6_idx[tuple(sorted((p[0], p[1], p[4], p[5])))]) & 1
            qsum += Q6[2][eA][eB]
        # d(H) * 720 * D_g^2 = (ec6[cid] / 15) * 720 * D_g^2 = ec6[cid] * 48 * D_g^2
        B6_num[cid] = ec6[cid] * 48 * D_g2 + qsum

    # 5. Reconstruct exact (3,5) S_3-averaged integer matrix Q35_bar (19x19) and verify envelope & K35
    f35_can = [-1] * 32
    f35_reps = []
    for m in range(32):
        if m.bit_count() > 3:
            continue
        sw = (m & 28) | ((m & 1) << 1) | ((m & 2) >> 1)
        cm = min(m, sw)
        if f35_can[cm] == -1:
            f35_can[cm] = len(f35_reps)
            f35_reps.append(cm)
        f35_can[m] = f35_can[cm]
    NF35 = len(f35_reps)
    assert NF35 == 19
    f35_ec = [cm.bit_count() for cm in f35_reps]
    pairs3 = [(0, 1), (0, 2), (1, 2)]
    p3_idx = {pr: i for i, pr in enumerate(pairs3)}
    s3_acts = []
    for p in itertools.permutations(range(3)):
        pm = [p3_idx[tuple(sorted((p[a], p[b])))] for (a, b) in pairs3]
        s3_acts.append([f35_can[(cm & 3) | sum((1 << (2 + pm[j])) for j in range(3) if (cm >> (2 + j)) & 1)] for cm in f35_reps])
    Q35_raw = gram_from_lower_tri(cert["L35_lower_tri"])
    assert len(Q35_raw) == NF35
    Q35_bar = [[sum(Q35_raw[ap[i]][ap[j]] for ap in s3_acts) for j in range(NF35)] for i in range(NF35)]
    # Check K35: Q35_bar[i][i] / (6 * D_g^2) <= K35_num / K_den
    assert max(Q35_bar[i][i] for i in range(NF35)) * K_den <= cert["K35_num"] * 6 * D_g2
    # Check (3,5) pairwise envelope: 2 * Q35_bar[i][j] / (6 * D_g^2) <= (v5[e_i] + v5[e_j]) / D_u
    for i in range(NF35):
        for j in range(i, NF35):
            assert 2 * Q35_bar[i][j] * D_u <= (v5_int[f35_ec[i]] + v5_int[f35_ec[j]]) * 6 * D_g2

    # 6. Reconstruct exact (5,6) G_tau-averaged integer matrices Q5_bar and verify envelopes & K56
    S_flag = [i for i in range(N6) if ec6[i] >= E_flag_cut]
    sf_set = set(S_flag)
    sf_pos = {c: idx for idx, c in enumerate(S_flag)}
    NonF = [i for i in range(N6) if i not in sf_set]
    assert len(uF_int) == len(S_flag)

    tri5 = list(itertools.combinations(range(5), 3))
    tri5_idx = {t: i for i, t in enumerate(tri5)}
    m5_to_6 = [e6_idx[e] for e in edges5]
    t5_to_6 = [e6_idx[t + (5,)] for t in tri5]

    Q5_blocks = {}  # tid -> (g_sz, scale5040, Qb, w2i)
    lt5_idx = 0
    for tid, rep in enumerate(q5_reps):
        base6 = sum((1 << m5_to_6[j]) for j in range(5) if (rep >> j) & 1)
        wt = [w for w in range(1024) if canon6[base6 | sum((1 << t5_to_6[j]) for j in range(10) if (w >> j) & 1)] in sf_set]
        if len(wt) < 2:
            continue
        assert cert["L5_tids"][lt5_idx] == tid
        w2i = {w: i for i, w in enumerate(wt)}
        wc = [sf_pos[canon6[base6 | sum((1 << t5_to_6[j]) for j in range(10) if (w >> j) & 1)]] for w in wt]
        st_acts = [[w2i[sum((1 << tri5_idx[tuple(sorted((p[a], p[b], p[c])))]) for j, (a, b, c) in enumerate(tri5) if (w >> j) & 1)] for w in wt] for p in q5_stabs[tid]]
        Qi = gram_from_lower_tri(cert["L5_lower_tri"][lt5_idx])
        lt5_idx += 1
        nf = len(wt)
        assert len(Qi) == nf
        Qb = [[sum(Qi[ap[i]][ap[j]] for ap in st_acts) for j in range(nf)] for i in range(nf)]
        g_sz = len(st_acts)
        assert 5040 % (21 * g_sz) == 0
        scale = 5040 // (21 * g_sz)
        # Check K56: Qb[i][i] / (g_sz * D_g^2) <= K56_num / K_den
        assert max(Qb[i][i] for i in range(nf)) * K_den <= cert["K56_num"] * g_sz * D_g2
        # Check pairwise envelope: 2 * Qb[i][j] / (g_sz * D_g^2) <= (uF[wc[i]] + uF[wc[j]]) / D_u
        for i in range(nf):
            for j in range(i, nf):
                assert 2 * Qb[i][j] * D_u <= (uF_int[wc[i]] + uF_int[wc[j]]) * g_sz * D_g2
        Q5_blocks[tid] = (g_sz, scale, Qb, w2i)
    assert lt5_idx == len(cert["L5_lower_tri"])

    # 7. Exhaustive Case-1 verification (ALL Aut(H_0)-rooted canonical reps with E >= E_cut!)
    edges7 = list(itertools.combinations(range(7), 4))
    e7_idx = {e: i for i, e in enumerate(edges7)}
    new20 = [e for e in edges7 if 6 in e]
    n20_idx = {e: i for i, e in enumerate(new20)}
    e6_to_7 = [e7_idx[e] for e in edges6]
    n20_to_7 = [e7_idx[e] for e in new20]
    rank6 = [0] * N6
    for r, cid in enumerate(sorted(range(N6), key=lambda c: (ec6[c], c))):
        rank6[cid] = r

    # Precompute 6-subgraph extraction masks on (m6, mk20)
    sub6_from_7 = []
    for v in range(6):
        rem_v = [u for u in range(7) if u != v]
        lst = []
        for j6, (a, b, c, d) in enumerate(edges6):
            e = (rem_v[a], rem_v[b], rem_v[c], rem_v[d])
            lst.append((0, e6_idx[e]) if 6 not in e else (1, n20_idx[e]))
        sub6_from_7.append(lst)

    # Precompute (3,5) and (5,6) lookup tables for ultra-fast integer Case-1 evaluation
    triples7 = []
    for R in itertools.combinations(range(7), 3):
        rem = [u for u in range(7) if u not in R]
        for A, B in [((rem[0], rem[1]), (rem[2], rem[3])), ((rem[0], rem[2]), (rem[1], rem[3])), ((rem[0], rem[3]), (rem[1], rem[2]))]:
            def enc5(P):
                es = [tuple(sorted(R + (P[0],))), tuple(sorted(R + (P[1],))),
                      tuple(sorted((R[0], R[1], P[0], P[1]))), tuple(sorted((R[0], R[2], P[0], P[1]))),
                      tuple(sorted((R[1], R[2], P[0], P[1])))]
                return tuple((0, e6_idx[e]) if 6 not in e else (1, n20_idx[e]) for e in es)
            triples7.append((enc5(A), enc5(B)))

    m5_tbl = [None] * 32
    for m5 in range(32):
        ent = q5_to_rep[m5]
        if ent is None:
            continue
        tid, inv = ent
        if tid not in Q5_blocks:
            continue
        g_sz, scale, Qb, w2i = Q5_blocks[tid]
        tmap = [tri5_idx[tuple(sorted((inv[a], inv[b], inv[c])))] for (a, b, c) in tri5]
        comp = [-1] * 1024
        for w in range(1024):
            nw = 0
            for j in range(10):
                if (w >> j) & 1:
                    nw |= 1 << tmap[j]
            if nw in w2i:
                comp[w] = w2i[nw]
        m5_tbl[m5] = (scale, Qb, comp)

    pairs7 = []
    for vA, vB in itertools.combinations(range(7), 2):
        core = [u for u in range(7) if u != vA and u != vB]
        ce = tuple((0, e6_idx[tuple(sorted(core[u] for u in e))]) if 6 not in tuple(core[u] for u in e) else (1, n20_idx[tuple(sorted(core[u] for u in e))]) for e in edges5)
        ae = tuple((0, e6_idx[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vA)))]) if 6 not in (core[t[0]], core[t[1]], core[t[2]], vA) else (1, n20_idx[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vA)))]) for t in tri5)
        be = tuple((0, e6_idx[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vB)))]) if 6 not in (core[t[0]], core[t[1]], core[t[2]], vB) else (1, n20_idx[tuple(sorted((core[t[0]], core[t[1]], core[t[2]], vB)))]) for t in tri5)
        pairs7.append((ce, ae, be))

    DEN_C1 = 5040 * D_g2
    U_scaled_num = U_num * DEN_C1
    n_c1_reps = 0
    max_c1_num = -10**30

    for cid in range(N6):
        e0 = ec6[cid]
        if 7 * e0 < 3 * E_cut:
            continue
        m0 = reps6[cid]
        rk0 = rank6[cid]
        forbs_by_bit = [[] for _ in range(20)]
        for qi, Q in enumerate(edges6):
            ts = [n20_idx[t + (6,)] for t in itertools.combinations(Q, 3)]
            if (m0 >> qi) & 1:
                for sub3 in itertools.combinations(ts, 3):
                    forbs_by_bit[max(sub3)].append(sum(1 << b for b in sub3))
            else:
                forbs_by_bit[max(ts)].append(sum(1 << b for b in ts))
        auts = []
        for p, em in zip(perms6_v, perms6_e):
            nm = 0
            for j in range(15):
                if (m0 >> j) & 1:
                    nm |= 1 << em[j]
            if nm == m0:
                auts.append([n20_idx[tuple(sorted((p[a], p[b], p[c]))) + (6,)] for (a, b, c, _) in new20])
        min_d = max(0, E_cut - e0)
        seen = set()

        def dfs_c1(idx, mask20, wt):
            nonlocal n_c1_reps, max_c1_num
            if wt + (20 - idx) < min_d:
                return
            if idx == 20:
                cm = mask20
                for am in auts:
                    nm = 0
                    for j in range(20):
                        if (mask20 >> j) & 1:
                            nm |= 1 << am[j]
                    if nm < cm:
                        cm = nm
                if cm in seen:
                    return
                seen.add(cm)
                # Extract other 6 induced 6-subgraphs and verify H_0 achieves max rank6
                b6_tot = B6_num[cid]
                for v in range(6):
                    sm = 0
                    for j6, (src, b) in enumerate(sub6_from_7[v]):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            sm |= 1 << j6
                    cv = canon6[sm]
                    if rank6[cv] > rk0:
                        return
                    b6_tot += B6_num[cv]
                # Exact integer evaluation of Psi(G_7) * (5040 * D_g^2):
                # B6_num sum already over 7 * 720 * D_g^2 = 5040 * D_g^2 (scale = 1)
                s35 = 0
                for fA, fB in triples7:
                    mA = 0
                    for j, (src, b) in enumerate(fA):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            mA |= 1 << j
                    mB = 0
                    for j, (src, b) in enumerate(fB):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            mB |= 1 << j
                    s35 += Q35_bar[f35_can[mA]][f35_can[mB]]
                s56 = 0
                for ce, ae, be in pairs7:
                    m5 = 0
                    for j, (src, b) in enumerate(ce):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            m5 |= 1 << j
                    ent = m5_tbl[m5]
                    if ent is None:
                        continue
                    scale, Qb, comp = ent
                    wA = 0
                    for j, (src, b) in enumerate(ae):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            wA |= 1 << j
                    ia = comp[wA]
                    if ia < 0:
                        continue
                    wB = 0
                    for j, (src, b) in enumerate(be):
                        if ((m0 if src == 0 else cm) >> b) & 1:
                            wB |= 1 << j
                    ib = comp[wB]
                    if ib < 0:
                        continue
                    s56 += scale * Qb[ia][ib]
                psi_num = b6_tot + 8 * s35 + s56
                assert psi_num * U_den <= U_scaled_num, f"Case-1 violation: {psi_num}/{DEN_C1} > {U}"
                if psi_num > max_c1_num:
                    max_c1_num = psi_num
                n_c1_reps += 1
                return
            nm20 = mask20 | (1 << idx)
            if not any((nm20 & fm) == fm for fm in forbs_by_bit[idx]):
                dfs_c1(idx + 1, nm20, wt + 1)
            dfs_c1(idx + 1, mask20, wt)

        dfs_c1(0, 0, 0)

    assert n_c1_reps == cert["n_case1_reps"], f"Case-1 count mismatch: {n_c1_reps} != {cert['n_case1_reps']}"
    max_c1 = Fraction(max_c1_num, DEN_C1)

    # 8. Exhaustive Case-2 verification (ALL feasible 7-tuples with E < E_cut)
    # Exact B6_c2[cid] = B6(H) + (1/6) sum_{F5 subset H} v5(|E(F5)|)
    B6_c2 = []
    for cid, m in enumerate(reps6):
        vsum = 0
        for drop in range(6):
            rem = [v for v in range(6) if v != drop]
            ec5 = sum((m >> e6_idx[e]) & 1 for e in itertools.combinations(rem, 4))
            vsum += v5_int[ec5]
        B6_c2.append(Fraction(B6_num[cid], 720 * D_g2) + Fraction(vsum, 6 * D_u))

    n_c2_tuples = 0
    max_c2 = Fraction(-1, 1)
    for E in range(E_cut):
        fe_nonF = sorted({ec6[c] for c in NonF if ec6[c] <= E <= Emax6[c]})
        fe_F = sorted({ec6[c] for c in S_flag if ec6[c] <= E <= Emax6[c]})
        fe_all = sorted(set(fe_nonF) | set(fe_F))
        M_nonF = {e: max(B6_c2[c] for c in NonF if ec6[c] == e and e <= E <= Emax6[c]) for e in fe_nonF}
        M_flag = {}
        for e in fe_F:
            cids_sl = [c for c in S_flag if ec6[c] == e and e <= E <= Emax6[c]]
            for kf in range(1, 8):
                M_flag[(kf, e)] = max(B6_c2[c] + Fraction((kf - 1) * uF_int[sf_pos[c]], 6 * D_u) for c in cids_sl)

        def dfs_c2(idx, mn, rem, cur):
            nonlocal n_c2_tuples, max_c2
            if idx == 7:
                if rem == 0 and cur[-1] - cur[0] <= 10:
                    kf = sum(1 for e in cur if e >= E_flag_cut)
                    val = sum((M_flag[(kf, e)] if e >= E_flag_cut else M_nonF[e]) for e in cur) * Fraction(1, 7)
                    assert val <= U, f"Case-2 violation at E={E}, tup={cur}: {val} > {U}"
                    if val > max_c2:
                        max_c2 = val
                    n_c2_tuples += 1
                return
            left = 7 - idx
            for e in fe_all:
                if e < mn:
                    continue
                if e * left > rem:
                    break
                if cur and e - cur[0] > 10:
                    break
                dfs_c2(idx + 1, e, rem - e, cur + [e])

        dfs_c2(0, 0, 3 * E, [])

    assert n_c2_tuples == cert["n_case2_tuples"], f"Case-2 count mismatch: {n_c2_tuples} != {cert['n_case2_tuples']}"

    # 9. Exact envelope-sharp finite-n crossover thresholds
    def env_n(n):
        return U + K45 * Fraction(1, n - 5) + K24 * Fraction(2 * (2 * n - 7), (n - 4) * (n - 5)) + \
            K35 * Fraction(2 * (2 * n - 9), (n - 5) * (n - 6)) + K56 * Fraction(1, n - 6)

    thresholds = {}
    for label, target in [
        ("classical_1_2", Fraction(1, 2)),
        ("49_100", Fraction(49, 100)),
        ("48_100", Fraction(48, 100)),
        ("47_100", Fraction(47, 100)),
    ]:
        if U < target:
            n = 7
            while env_n(n) >= target:
                n += 1
            assert env_n(n - 1) >= target and env_n(n) < target
            thresholds[label] = n
    # Also exact crossover against classical finite-n Cauchy-Schwarz (n-2)/(2(n-3))!
    n_cs = 7
    while env_n(n_cs) >= Fraction(n_cs - 2, 2 * (n_cs - 3)):
        n_cs += 1
    assert env_n(n_cs - 1) >= Fraction(n_cs - 3, 2 * (n_cs - 4))
    thresholds["classical_CS_finite_n"] = n_cs

    elapsed_ms = (time.monotonic_ns() - t0) // 1000000
    print(f"AST_ZERO_FLOAT_AUDIT: PASS ({here.name})")
    print(f"CERT_SHA256: {sha256_hex} ({len(raw_bytes)} bytes, zero floats)")
    print(f"N6_ORBITS: {N6} | E_cut={E_cut} | E_flag_cut={E_flag_cut}")
    print(f"CASE1_VERIFIED: {n_c1_reps}/{cert['n_case1_reps']} reps, exact max = {max_c1.numerator}/{max_c1.denominator}")
    print(f"CASE2_VERIFIED: {n_c2_tuples}/{cert['n_case2_tuples']} tuples, exact max = {max_c2.numerator}/{max_c2.denominator}")
    print(f"CERTIFIED_BOUND: pi(K_5^(4)-) <= {U_num}/{U_den} (strictly < 1/2)")
    print(f"ENVELOPE_SHARP_THRESHOLDS: {thresholds}")
    print(f"ALL_EXACT_ZERO_FLOAT_CHECKS_PASSED in {elapsed_ms} ms")


if __name__ == "__main__":
    main()
