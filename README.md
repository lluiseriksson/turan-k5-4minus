# Certified N=7 Flag-Algebra Upper Bound on $\pi(K_5^{(4)-}) = \pi(H_4^4)$ and Double Covering Designs $C_2(n, n-4, n-5)$

[![Verify Turan K_5^(4)- Certificate and Lean 4 Proofs](https://github.com/lluiseriksson/turan-k5-4minus/actions/workflows/verify.yml/badge.svg)](https://github.com/lluiseriksson/turan-k5-4minus/actions/workflows/verify.yml)

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**AIRR Record:** [`ARR-2026-4ZH1KATH5994AASY`](https://airr.science/papers/ARR-2026-4ZH1KATH5994AASY/)

## Headline Result

Let $K_5^{(4)-} = H_4^4$ denote the unique $4$-uniform hypergraph on $5$ vertices with $4$ edges (the $4$-uniform complete hypergraph minus one edge, equivalently the $(4,3)$-daisy). For 44 years, the standing general upper bound on its Turán density has been Sidorenko's (1982) inequality $\pi(H_k^r) \le (k-2)/r$, which gives $\pi(K_5^{(4)-}) \le 1/2$ (confirmed as the standing bound in Sidorenko 2024, *JCTB* 169:150–160, and Pikhurko–Yang–Zhu, `arXiv:2610.11757`, Oct 2026), while Markström's double-covering archive reaches $C_2(12,8,7) \ge 242$ ($\operatorname{ex}(12, K_5^{(4)-})/\binom{12}{4} \le 253/495 \approx 0.51111$) and full $N=6$ flag algebra plateaus at $1/2$.

Using a **Total-Edge $N=7$ Flag Algebra** with **generalized $(1,2)$-transversal hitting-set degree bounds $\tau_3^-(H)$** and **real Wedderburn symmetry reduction** over all four $5$-vertex types ($|W_\tau| = [30, 73, 138, 209]$), we prove in exact zero-float integer arithmetic:

$$\frac{3}{7} \approx 0.42857143 \le \pi\!\left(K_5^{(4)-}\right) = \pi\!\left(H_4^4\right) \le \frac{2{,}928{,}399}{6{,}250{,}000} = \mathbf{0.46854384} < \frac{47}{100} < \frac{1}{2}.$$

- **Improvement over the 44-year Sidorenko (1982) barrier $1/2$:** $-0.03145616$ (**44.04%** of the gap to Sidorenko's iterated $(2,2)$-bipartite lower bound $3/7$ closed).
- **Explicit finite-$n$ envelope valid for every $n \ge 7$:**
  $$\frac{\operatorname{ex}\!\left(n, K_5^{(4)-}\right)}{\binom{n}{4}} \le \frac{2{,}928{,}399}{6{,}250{,}000} + \frac{6152}{10000(n-5)} + \frac{2(2n-7)}{10000(n-4)(n-5)} + \frac{632(2n-9)}{10000(n-5)(n-6)} + \frac{6039}{10000(n-6)}.$$
  This beats classical finite-$n$ Cauchy–Schwarz $(n-2)/(2(n-3))$ for all $n \ge 34$, breaks $1/2$ for all $n \ge 49$, breaks $49/100$ for all $n \ge 69$, breaks $48/100$ for all $n \ge 124$, and breaks $47/100$ for all $n \ge 930$.
- **Genuinely new Double Covering Design lower bounds $C_2(n, n-4, n-5)$ for ALL $n \ge 40$:**
  Strictly dominates $\max(\text{iterated KNS/Schönheim from Markström } C_2(12,8,7)\ge 242,\; \text{classical Cauchy–Schwarz})$ for every $n \ge 40$, including:
  - $C_2(40, 36, 35) \ge 44{,}995$ (`+107` over KNS `44,888`)
  - $C_2(50, 46, 45) \ge 115{,}415$ (`+2,293` over KNS `113,122`)
  - $C_2(100, 96, 95) \ge 2{,}028{,}058$ (`+87,658` over CS `1,940,400`)
  - $C_2(200, 196, 195) \ge 33{,}929{,}400$ (`+1,751,100` over CS `32,178,300`)
  - $C_2(500, 496, 495) \ge 1{,}360{,}448{,}845$ (`+76,521,845` over CS `1,283,927,000`).

## Repository Structure & Independent Verification

| Component | Path | Guarantee |
| :--- | :--- | :--- |
| Exact zero-float certificate | `certs/cert_turan_k5_4minus.json` | `147,223 B`, `SHA-256 = f043f598bb1f4a3aa54bc395e0f9a791835c89204ad1524a54b1aa0546088ba1`, zero floats |
| Primary exhaustive verifier | `verify/verify_zero_float.py` | Pure Python 3.12 stdlib, AST zero-float & zero-`/` audit; checks all `N_6 = 62` orbits, exact integer `tau_3^-(H)`, all `367,795` $\operatorname{Aut}(H_0)$-rooted Case-1 reps ($E \ge 10$), and all `1,015` Case-2 tuples ($E < 10$) |
| Independent cross-check verifier | `verify/verify_cross_and_invariance.py` | 100% independent stdlib implementation: Burnside `N_6 = 62`, exact zero-float $n = 8$ identity on 5 maximal 8-graphs, `60/60` $S_7$-invariance, top-level $E \ge 19$ full $S_7$-isomorphism audit (`{19: 57, 20: 2, 21: 1}`), `100/100` random Case-2 graphs, and iterated KNS/CS domination for `n = 40..500` |
| Lean 4.31.0 formalization | `TuranK5FourMinus/Basic.lean`, `Certificates.lean`, `UnconditionalKNS.lean`, `CheckAxioms.lean` | Zero external dependencies, `98` theorems (`26` in `Basic.lean`, `55` in `Certificates.lean`, `17` in `UnconditionalKNS.lean`, including complete unconditional all-$n \ge 40$ strict integer floor/ceiling domination `ourC2_gt_csC2_all_n_ge_40` and `ourC2_gt_knsC2_all_n_ge_40`), `0 sorry`, `0 admit`, `0 native_decide`, standard axioms only |
| Portable discovery scripts (outside trust boundary) | `scripts/probe_k5_4minus_fast.py`, `scripts/certify_turan_k5_4minus.py`, `scripts/generate_figure.py` | Reproduces the Wedderburn SDP search, integer Cholesky rounding, and manuscript figure |

## Quick Reproduce

```bash
# 1. Run primary exhaustive zero-float pure-stdlib verifier (~2 min)
python -B verify/verify_zero_float.py

# 2. Run independent cross-check & exact n=8 identity verifier (~7 s)
python -B verify/verify_cross_and_invariance.py

# 3. Build Lean 4.31.0 formal proofs and audit axioms
lake build && lake env lean CheckAxioms.lean
```

## License

MIT License (see `LICENSE`).
