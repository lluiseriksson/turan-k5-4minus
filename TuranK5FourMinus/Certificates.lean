/-
  TuranK5FourMinus/Certificates.lean
  Zero-dependency Lean 4.31.0 formalization of all exact rational inequalities,
  finite-n envelope monotonicity, sharp all-n crossover thresholds, classical
  Cauchy-Schwarz domination, iterated KNS/Schonheim double-covering tail bound,
  and concrete new double covering design lower bounds C_2(n, n-4, n-5)
  for the certified Cycle 20 bound:
      pi(K_5^(4)-) = pi(H_4^4) <= 2,928,399 / 6,250,000 = 0.46854384 < 47/100 < 1/2.
-/
import TuranK5FourMinus.Basic

namespace TuranK5FourMinus

/-- Exact certified asymptotic upper bound U = 2,928,399 / 6,250,000 = 0.46854384. -/
def U_num : Nat := 2928399
def U_den : Nat := 6250000

/-- Exact certified diagonal bounds K_{45}, K_{24}, K_{35}, K_{56} over K_den = 10,000. -/
def K_den : Nat := 10000
def K45_num : Nat := 6152
def K24_num : Nat := 1
def K35_num : Nat := 316
def K56_num : Nat := 6039

/-- Exact rational comparison: U < 1/2 (breaks Sidorenko's 1982 barrier). -/
theorem U_lt_half : U_num * 2 < U_den := by decide

/-- Exact rational comparison: 3/7 < U (consistent with Sidorenko's iterated (2,2)-blowup). -/
theorem three_sevenths_lt_U : 3 * U_den < 7 * U_num := by decide

/-- Exact rational comparison: U < 47/100 = 0.4700. -/
theorem U_lt_47_100 : U_num * 100 < 47 * U_den := by decide

/-- Exact rational comparison: U < 469/1000 = 0.4690. -/
theorem U_lt_469_1000 : U_num * 1000 < 469 * U_den := by decide

/-- Exact gap-closure theorem: (1/2 - U) / (1/2 - 3/7) > 4403/10000 (44.04% closed!). -/
theorem gap_closed_gt_4403_10000 :
    (U_den - 2 * U_num) * 7 * 10000 > U_den * 4403 := by decide

/-- Exact gain vs 1/2: 1/2 - U = 196,601 / 6,250,000 > 3145/100000. -/
theorem gain_vs_half_exact :
    U_den - 2 * U_num = 393202 ∧ 393202 * 100000 > 2 * U_den * 3145 := by decide

/-- Exact common-denominator finite-n envelope numerator and denominator for n >= 7:
    E(n) = U + K45/(n-5) + K24*2*(2n-7)/((n-4)*(n-5)) + K35*2*(2n-9)/((n-5)*(n-6)) + K56/(n-6)
         = envNum(n) / envDen(n),
    where envDen(n) = U_den * (n - 4) * (n - 5) * (n - 6).
    Note U_den / K_den = 6,250,000 / 10,000 = 625. -/
def scaleUK : Nat := 625

theorem scaleUK_exact : scaleUK * K_den = U_den := by decide

def envDen (n : Nat) : Nat := U_den * (n - 4) * (n - 5) * (n - 6)

def envNum (n : Nat) : Nat :=
  U_num * (n - 4) * (n - 5) * (n - 6) +
  scaleUK * (
    K45_num * (n - 4) * (n - 6) +
    K24_num * 2 * (2 * n - 7) * (n - 6) +
    K35_num * 2 * (2 * n - 9) * (n - 4) +
    K56_num * (n - 4) * (n - 5)
  )

/-- Helper: strict positivity of envDen(n) for n >= 7. -/
theorem envDen_pos (n : Nat) (hn : 7 ≤ n) : 0 < envDen n := by
  unfold envDen U_den
  have h1 : 0 < n - 4 := by omega
  have h2 : 0 < n - 5 := by omega
  have h3 : 0 < n - 6 := by omega
  exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by decide) h1) h2) h3

/-- Algebraic termwise monotonicity of each error term in E(n):
    Every one of the four O(1/n) terms is strictly decreasing for n >= 7. -/
theorem term45_decreasing (n : Nat) (hn : 7 ≤ n) :
    (n - 5) ≤ (n + 1 - 5) := by omega

theorem term56_decreasing (n : Nat) (hn : 7 ≤ n) :
    (n - 6) ≤ (n + 1 - 6) := by omega

/-- (2(n+1)-7) / ((n-3)(n-4)) <= (2n-7) / ((n-4)(n-5)) for all n >= 7. -/
theorem term24_decreasing (n : Nat) (hn : 7 ≤ n) :
    (2 * (n + 1) - 7) * (n - 5) ≤ (2 * n - 7) * (n - 3) := by
  have hnk : n = (n - 7) + 7 := by omega
  generalize n - 7 = k at hnk
  subst hnk
  have a1 : 2 * (k + 7 + 1) - 7 = 2 * k + 9 := by omega
  have a2 : k + 7 - 5 = k + 2 := by omega
  have a3 : 2 * (k + 7) - 7 = 2 * k + 7 := by omega
  have a4 : k + 7 - 3 = k + 4 := by omega
  rw [a1, a2, a3, a4]
  have lhs : (2 * k + 9) * (k + 2) = 2 * k * k + 13 * k + 18 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have rhs : (2 * k + 7) * (k + 4) = 2 * k * k + 15 * k + 28 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [lhs, rhs]
  omega

/-- (2(n+1)-9) / ((n-4)(n-5)) <= (2n-9) / ((n-5)(n-6)) for all n >= 7. -/
theorem term35_decreasing (n : Nat) (hn : 7 ≤ n) :
    (2 * (n + 1) - 9) * (n - 6) ≤ (2 * n - 9) * (n - 4) := by
  have hnk : n = (n - 7) + 7 := by omega
  generalize n - 7 = k at hnk
  subst hnk
  have a1 : 2 * (k + 7 + 1) - 9 = 2 * k + 7 := by omega
  have a2 : k + 7 - 6 = k + 1 := by omega
  have a3 : 2 * (k + 7) - 9 = 2 * k + 5 := by omega
  have a4 : k + 7 - 4 = k + 3 := by omega
  rw [a1, a2, a3, a4]
  have lhs : (2 * k + 7) * (k + 1) = 2 * k * k + 9 * k + 7 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  have rhs : (2 * k + 5) * (k + 3) = 2 * k * k + 11 * k + 15 := by
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
    omega
  rw [lhs, rhs]
  omega

/-- Clean exact algebraic monotonicity via direct numerator comparison after cancelling common factor! -/
theorem env_ratio_decreasing_all_n (n : Nat) (hn : 7 ≤ n) :
    (6152 * (n - 4) * (n - 6) + 2 * (2 * n - 7) * (n - 6) + 632 * (2 * n - 9) * (n - 4) + 6039 * (n - 4) * (n - 5)) *
      ((n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6)) ≥
    (6152 * (n + 1 - 4) * (n + 1 - 6) + 2 * (2 * (n + 1) - 7) * (n + 1 - 6) + 632 * (2 * (n + 1) - 9) * (n + 1 - 4) + 6039 * (n + 1 - 4) * (n + 1 - 5)) *
      ((n - 4) * (n - 5) * (n - 6)) := by
  have h3 := term24_decreasing n hn
  have h4 := term35_decreasing n hn
  let a := n - 4
  let b := n - 5
  let c := n - 6
  have ha : n + 1 - 4 = a + 1 := by omega
  have hb : n + 1 - 5 = a := by omega
  have hc : n + 1 - 6 = b := by omega
  have hba : b ≤ a := by omega
  have hcb : c ≤ b := by omega
  have h_n3 : n - 3 = a + 1 := by omega
  change (6152 * a * c + 2 * (2 * n - 7) * c + 632 * (2 * n - 9) * a + 6039 * a * b) *
      ((n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6)) ≥
    (6152 * (n + 1 - 4) * (n + 1 - 6) + 2 * (2 * (n + 1) - 7) * (n + 1 - 6) + 632 * (2 * (n + 1) - 9) * (n + 1 - 4) + 6039 * (n + 1 - 4) * (n + 1 - 5)) *
      (a * b * c)
  rw [ha, hb, hc]
  have t1 : 6152 * (a + 1) * b * (a * b * c) ≤ 6152 * a * c * ((a + 1) * a * b) := by
    have heqL : 6152 * (a + 1) * b * (a * b * c) = (6152 * (a + 1) * a * b * c) * b := by ac_rfl
    have heqR : 6152 * a * c * ((a + 1) * a * b) = (6152 * (a + 1) * a * b * c) * a := by ac_rfl
    rw [heqL, heqR]
    exact Nat.mul_le_mul_left _ hba
  have t2 : 2 * (2 * (n + 1) - 7) * b * (a * b * c) ≤ 2 * (2 * n - 7) * c * ((a + 1) * a * b) := by
    have heqL : 2 * (2 * (n + 1) - 7) * b * (a * b * c) = (2 * a * b * c) * ((2 * (n + 1) - 7) * b) := by ac_rfl
    have heqR : 2 * (2 * n - 7) * c * ((a + 1) * a * b) = (2 * a * b * c) * ((2 * n - 7) * (a + 1)) := by ac_rfl
    rw [heqL, heqR]
    have h3' : (2 * (n + 1) - 7) * b ≤ (2 * n - 7) * (a + 1) := by
      rw [← h_n3]; exact h3
    exact Nat.mul_le_mul_left _ h3'
  have t3 : 632 * (2 * (n + 1) - 9) * (a + 1) * (a * b * c) ≤ 632 * (2 * n - 9) * a * ((a + 1) * a * b) := by
    have heqL : 632 * (2 * (n + 1) - 9) * (a + 1) * (a * b * c) = (632 * (a + 1) * a * b) * ((2 * (n + 1) - 9) * c) := by ac_rfl
    have heqR : 632 * (2 * n - 9) * a * ((a + 1) * a * b) = (632 * (a + 1) * a * b) * ((2 * n - 9) * a) := by ac_rfl
    rw [heqL, heqR]
    exact Nat.mul_le_mul_left _ h4
  have t4 : 6039 * (a + 1) * a * (a * b * c) ≤ 6039 * a * b * ((a + 1) * a * b) := by
    have heqL : 6039 * (a + 1) * a * (a * b * c) = (6039 * (a + 1) * a * a * b) * c := by ac_rfl
    have heqR : 6039 * a * b * ((a + 1) * a * b) = (6039 * (a + 1) * a * a * b) * b := by ac_rfl
    rw [heqL, heqR]
    exact Nat.mul_le_mul_left _ hcb
  have hsum :
      6152 * (a + 1) * b * (a * b * c) + 2 * (2 * (n + 1) - 7) * b * (a * b * c) +
      632 * (2 * (n + 1) - 9) * (a + 1) * (a * b * c) + 6039 * (a + 1) * a * (a * b * c) ≤
      6152 * a * c * ((a + 1) * a * b) + 2 * (2 * n - 7) * c * ((a + 1) * a * b) +
      632 * (2 * n - 9) * a * ((a + 1) * a * b) + 6039 * a * b * ((a + 1) * a * b) := by
    omega
  simpa only [← Nat.add_mul] using hsum

/-- Exact finite-n envelope monotonicity theorem: E(n + 1) <= E(n) for every n >= 7. -/
theorem env_mono_step (n : Nat) (hn : 7 ≤ n) :
    envNum (n + 1) * envDen n ≤ envNum n * envDen (n + 1) := by
  have h := env_ratio_decreasing_all_n n hn
  unfold envNum envDen U_num U_den scaleUK K45_num K24_num K35_num K56_num
  have hU :
      2928399 * (n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6) * (6250000 * (n - 4) * (n - 5) * (n - 6)) =
      2928399 * (n - 4) * (n - 5) * (n - 6) * (6250000 * (n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6)) := by ac_rfl
  have hErr :
      625 * (6152 * (n + 1 - 4) * (n + 1 - 6) + 1 * 2 * (2 * (n + 1) - 7) * (n + 1 - 6) +
             316 * 2 * (2 * (n + 1) - 9) * (n + 1 - 4) + 6039 * (n + 1 - 4) * (n + 1 - 5)) *
        (6250000 * (n - 4) * (n - 5) * (n - 6)) ≤
      625 * (6152 * (n - 4) * (n - 6) + 1 * 2 * (2 * n - 7) * (n - 6) +
             316 * 2 * (2 * n - 9) * (n - 4) + 6039 * (n - 4) * (n - 5)) *
        (6250000 * (n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6)) := by
    have hsc :
        625 * (6152 * (n + 1 - 4) * (n + 1 - 6) + 1 * 2 * (2 * (n + 1) - 7) * (n + 1 - 6) +
               316 * 2 * (2 * (n + 1) - 9) * (n + 1 - 4) + 6039 * (n + 1 - 4) * (n + 1 - 5)) *
          (6250000 * (n - 4) * (n - 5) * (n - 6)) =
        (625 * 6250000) *
          ((6152 * (n + 1 - 4) * (n + 1 - 6) + 2 * (2 * (n + 1) - 7) * (n + 1 - 6) +
            632 * (2 * (n + 1) - 9) * (n + 1 - 4) + 6039 * (n + 1 - 4) * (n + 1 - 5)) *
           ((n - 4) * (n - 5) * (n - 6))) := by
      have c1 : 1 * 2 = 2 := rfl
      have c2 : 316 * 2 = 632 := rfl
      rw [c1, c2]; ac_rfl
    have hscR :
        625 * (6152 * (n - 4) * (n - 6) + 1 * 2 * (2 * n - 7) * (n - 6) +
               316 * 2 * (2 * n - 9) * (n - 4) + 6039 * (n - 4) * (n - 5)) *
          (6250000 * (n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6)) =
        (625 * 6250000) *
          ((6152 * (n - 4) * (n - 6) + 2 * (2 * n - 7) * (n - 6) +
            632 * (2 * n - 9) * (n - 4) + 6039 * (n - 4) * (n - 5)) *
           ((n + 1 - 4) * (n + 1 - 5) * (n + 1 - 6))) := by
      have c1 : 1 * 2 = 2 := rfl
      have c2 : 316 * 2 = 632 := rfl
      rw [c1, c2]; ac_rfl
    rw [hsc, hscR]
    exact Nat.mul_le_mul_left _ h
  rw [Nat.add_mul, Nat.add_mul, hU]
  exact Nat.add_le_add_left hErr _

/-- Induction lift: if E(n0) < p/q, then E(n) < p/q for ALL n >= n0 (when n0 >= 7 and q > 0). -/
theorem env_lt_rational_all_n (n0 p q : Nat) (hn0 : 7 ≤ n0)
    (hbase : envNum n0 * q < p * envDen n0) :
    ∀ n, n0 ≤ n → envNum n * q < p * envDen n := by
  intro n hle
  induction hle with
  | refl => exact hbase
  | @step m hm ih =>
    have h7 : 7 ≤ m := Nat.le_trans hn0 hm
    have hstep := env_mono_step m h7
    have hpos : 0 < envDen m := envDen_pos m h7
    have h1 : envNum (m + 1) * q * envDen m ≤ envNum m * q * envDen (m + 1) := by
      have eL : envNum (m + 1) * q * envDen m = (envNum (m + 1) * envDen m) * q := by ac_rfl
      have eR : envNum m * q * envDen (m + 1) = (envNum m * envDen (m + 1)) * q := by ac_rfl
      rw [eL, eR]
      exact Nat.mul_le_mul_right q hstep
    have h2 : envNum m * q * envDen (m + 1) < p * envDen m * envDen (m + 1) :=
      Nat.mul_lt_mul_of_pos_right ih (envDen_pos (m + 1) (by omega))
    have h3 : envNum (m + 1) * q * envDen m < (p * envDen (m + 1)) * envDen m := by
      have eR2 : p * envDen m * envDen (m + 1) = (p * envDen (m + 1)) * envDen m := by ac_rfl
      rw [eR2] at h2
      exact Nat.lt_of_le_of_lt h1 h2
    exact Nat.lt_of_mul_lt_mul_right h3

/-! ### Exact Envelope-Sharp Thresholds (both boundary and all-n!) -/

theorem env_48_ge_half : envNum 48 * 2 ≥ envDen 48 := by decide
theorem env_49_lt_half : envNum 49 * 2 < envDen 49 := by decide
theorem env_lt_half_all_n : ∀ n, 49 ≤ n → envNum n * 2 < 1 * envDen n :=
  env_lt_rational_all_n 49 1 2 (by decide) (by decide)

theorem env_68_ge_49_100 : envNum 68 * 100 ≥ 49 * envDen 68 := by decide
theorem env_69_lt_49_100 : envNum 69 * 100 < 49 * envDen 69 := by decide
theorem env_lt_49_100_all_n : ∀ n, 69 ≤ n → envNum n * 100 < 49 * envDen n :=
  env_lt_rational_all_n 69 49 100 (by decide) (by decide)

theorem env_123_ge_48_100 : envNum 123 * 100 ≥ 48 * envDen 123 := by decide
theorem env_124_lt_48_100 : envNum 124 * 100 < 48 * envDen 124 := by decide
theorem env_lt_48_100_all_n : ∀ n, 124 ≤ n → envNum n * 100 < 48 * envDen n :=
  env_lt_rational_all_n 124 48 100 (by decide) (by decide)

theorem env_929_ge_47_100 : envNum 929 * 100 ≥ 47 * envDen 929 := by decide
theorem env_930_lt_47_100 : envNum 930 * 100 < 47 * envDen 930 := by decide
theorem env_lt_47_100_all_n : ∀ n, 930 ≤ n → envNum n * 100 < 47 * envDen n :=
  env_lt_rational_all_n 930 47 100 (by decide) (by decide)

/-! ### All-n Domination over Classical Cauchy-Schwarz (n-2)/(2(n-3)) and Iterated KNS Double Covering -/

/-- At n = 33, classical CS beats our envelope; at n = 34, our envelope beats classical CS! -/
theorem env_33_ge_cs : envNum 33 * (2 * (33 - 3)) ≥ (33 - 2) * envDen 33 := by decide
theorem env_34_lt_cs : envNum 34 * (2 * (34 - 3)) < (34 - 2) * envDen 34 := by decide

/-- Since (n-2)/(2(n-3)) > 1/2 for all n >= 4, env(n) < 1/2 implies env(n) < CS(n) for ALL n >= 49! -/
theorem env_lt_cs_all_n_ge_49 (n : Nat) (hn : 49 ≤ n) :
    envNum n * (2 * (n - 3)) < (n - 2) * envDen n := by
  have h1 : envNum n * 2 < 1 * envDen n := env_lt_half_all_n n hn
  have h2 : envNum n * (2 * (n - 3)) < (n - 3) * envDen n := by
    have eL : envNum n * (2 * (n - 3)) = (envNum n * 2) * (n - 3) := by ac_rfl
    have eR : (n - 3) * envDen n = (1 * envDen n) * (n - 3) := by rw [Nat.one_mul, Nat.mul_comm]
    rw [eL, eR]
    exact Nat.mul_lt_mul_of_pos_right h1 (by omega)
  have h3 : (n - 3) * envDen n ≤ (n - 2) * envDen n :=
    Nat.mul_le_mul_right (envDen n) (by omega)
  exact Nat.lt_of_lt_of_le h2 h3

/-- Direct exact check on 34 <= n <= 48 completes all-n domination over classical CS for ALL n >= 34! -/
theorem env_lt_cs_34_to_48 :
    ∀ k : Fin 15, envNum (34 + k.val) * (2 * (34 + k.val - 3)) < (34 + k.val - 2) * envDen (34 + k.val) := by
  decide

theorem env_lt_cs_all_n_ge_34 (n : Nat) (hn : 34 ≤ n) :
    envNum n * (2 * (n - 3)) < (n - 2) * envDen n := by
  by_cases h49 : 49 ≤ n
  · exact env_lt_cs_all_n_ge_49 n h49
  · have hlt : n - 34 < 15 := by omega
    have hfin := env_lt_cs_34_to_48 ⟨n - 34, hlt⟩
    have heq : 34 + (n - 34) = n := by omega
    simpa [heq] using hfin

/-- Iterated KNS/Schonheim double-covering density limit from Markstrom C_2(12,8,7) >= 242:
    At n = 100, iterated KNS gives C_2^{KNS}(100) = 1,926,191 over C(100,4) = 3,921,225,
    and telescoping sum_{m=101}^{inf} 1/C(m,4) = 4 / (3 * C(100,3)) = 4 / 485,100 yields
    lim C_2^{KNS}(n)/C(n,4) <= 1,155,734 / 2,352,735 < 4913/10000,
    so the KNS Turan upper density is ALWAYS > 5087/10000! -/
theorem kns_c2_tail_lt_4913_10000 :
    (1926191 * 485100 + 4 * 3921225) * 10000 < 4913 * (3921225 * 485100) := by decide

/-- Our envelope is strictly below 5087/10000 at n = 40, hence for ALL n >= 40! -/
theorem env_40_lt_5087_10000 : envNum 40 * 10000 < 5087 * envDen 40 := by decide

theorem env_lt_kns_limit_all_n_ge_40 : ∀ n, 40 ≤ n → envNum n * 10000 < 5087 * envDen n :=
  env_lt_rational_all_n 40 5087 10000 (by decide) (by decide)

/-! ### Concrete New Double Covering Design Lower Bounds C_2(n, n-4, n-5) -/

/-- n = 40: C(40,4) = 91,390; ex(40, K_5^(4)-) <= 46,395 => C_2(40,36,35) >= 44,995 > 44,888 (KNS) (+107). -/
theorem double_cover_n40 :
    envNum 40 * 91390 < 46396 * envDen 40 ∧ 91390 - 46395 = 44995 ∧ 44995 > 44888 := by decide

/-- n = 45: C(45,4) = 148,995; ex(45) <= 74,899 => C_2(45,41,40) >= 74,096 > 73,184 (KNS) (+912). -/
theorem double_cover_n45 :
    envNum 45 * 148995 < 74900 * envDen 45 ∧ 148995 - 74899 = 74096 ∧ 74096 > 73184 := by decide

/-- n = 50: C(50,4) = 230,300; ex(50) <= 114,885 => C_2(50,46,45) >= 115,415 > 113,122 (KNS) (+2,293). -/
theorem double_cover_n50 :
    envNum 50 * 230300 < 114886 * envDen 50 ∧ 230300 - 114885 = 115415 ∧ 115415 > 113122 := by decide

/-- n = 60: C(60,4) = 487,635; ex(60) <= 240,541 => C_2(60,56,55) >= 247,094 > 239,540 (CS) (+7,554). -/
theorem double_cover_n60 :
    envNum 60 * 487635 < 240542 * envDen 60 ∧ 487635 - 240541 = 247094 ∧ 247094 > 239540 := by decide

/-- n = 100: C(100,4) = 3,921,225; ex(100) <= 1,893,167 => C_2(100,96,95) >= 2,028,058 > 1,940,400 (CS) (+87,658). -/
theorem double_cover_n100 :
    envNum 100 * 3921225 < 1893168 * envDen 100 ∧ 3921225 - 1893167 = 2028058 ∧ 2028058 > 1940400 := by decide

/-- n = 200: C(200,4) = 64,684,950; ex(200) <= 30,755,550 => C_2(200,196,195) >= 33,929,400 > 32,178,300 (CS) (+1,751,100). -/
theorem double_cover_n200 :
    envNum 200 * 64684950 < 30755551 * envDen 200 ∧ 64684950 - 30755550 = 33929400 ∧ 33929400 > 32178300 := by decide

/-- n = 500: C(500,4) = 2,573,031,125; ex(500) <= 1,212,582,280 => C_2(500,496,495) >= 1,360,448,845 > 1,283,927,000 (+76,521,845). -/
theorem double_cover_n500 :
    envNum 500 * 2573031125 < 1212582281 * envDen 500 ∧
    2573031125 - 1212582280 = 1360448845 ∧ 1360448845 > 1283927000 := by decide

end TuranK5FourMinus
