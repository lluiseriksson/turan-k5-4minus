import TuranK5FourMinus.Certificates

namespace TuranK5FourMinus

/-! ### Unconditional All-n >= 40 Formal Proof: knsC2 n < ourC2 n
    Connects the recursively defined knsC2 sequence directly to the 4913/10000
    density cap for EVERY n >= 100 via the exact monotone telescoping potential
    R(n) = (3 * knsC2 n + (n - 3)) / (3 * comb4 n). -/

private theorem two_dvd_mul_succ (n : Nat) : 2 ∣ (n + 1) * n := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    refine ⟨m + (k + 1), ?_⟩
    have hdiff : (k + 2) * (k + 1) = (k + 1) * k + 2 * (k + 1) := by
      have e1 : (k + 2) * (k + 1) = k * (k + 1) + 2 * (k + 1) := Nat.add_mul k 2 (k + 1)
      rw [e1, Nat.mul_comm k (k + 1)]
    rw [hdiff, hm]
    omega

private theorem six_dvd_three_consec (n : Nat) : 6 ∣ (n + 2) * (n + 1) * n := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    rcases two_dvd_mul_succ (k + 1) with ⟨q, hq⟩
    refine ⟨m + q, ?_⟩
    have hdiff : (k + 3) * (k + 2) * (k + 1) =
        (k + 2) * (k + 1) * k + 3 * ((k + 2) * (k + 1)) := by
      have e1 : (k + 3) * (k + 2) = k * (k + 2) + 3 * (k + 2) := Nat.add_mul k 3 (k + 2)
      rw [e1, Nat.add_mul]
      have e2 : k * (k + 2) * (k + 1) = (k + 2) * (k + 1) * k := by ac_rfl
      have e3 : 3 * (k + 2) * (k + 1) = 3 * ((k + 2) * (k + 1)) := by ac_rfl
      rw [e2, e3]
    rw [hdiff, hm, hq, Nat.mul_add]
    have e6 : 3 * (2 * q) = 6 * q := by ac_rfl
    rw [e6]

private theorem twentyfour_dvd_four_consec (n : Nat) : 24 ∣ (n + 3) * (n + 2) * (n + 1) * n := by
  induction n with
  | zero => exact ⟨0, by decide⟩
  | succ k ih =>
    rcases ih with ⟨m, hm⟩
    rcases six_dvd_three_consec (k + 1) with ⟨q, hq⟩
    refine ⟨m + q, ?_⟩
    have hdiff : (k + 4) * (k + 3) * (k + 2) * (k + 1) =
        (k + 3) * (k + 2) * (k + 1) * k + 4 * ((k + 3) * (k + 2) * (k + 1)) := by
      have e1 : (k + 4) * (k + 3) = k * (k + 3) + 4 * (k + 3) := Nat.add_mul k 4 (k + 3)
      rw [e1, Nat.add_mul, Nat.add_mul]
      have e2 : k * (k + 3) * (k + 2) * (k + 1) = (k + 3) * (k + 2) * (k + 1) * k := by ac_rfl
      have e3 : 4 * (k + 3) * (k + 2) * (k + 1) = 4 * ((k + 3) * (k + 2) * (k + 1)) := by ac_rfl
      rw [e2, e3]
    rw [hdiff, hm, hq, Nat.mul_add]
    have e24 : 4 * (6 * q) = 24 * q := by ac_rfl
    rw [e24]

theorem comb4_mul_24 (n : Nat) : 24 * comb4 n = n * (n - 1) * (n - 2) * (n - 3) := by
  unfold comb4
  by_cases h3 : 3 ≤ n
  · obtain ⟨k, rfl⟩ : ∃ k, n = k + 3 := ⟨n - 3, by omega⟩
    have hEq : (k + 3) * (k + 3 - 1) * (k + 3 - 2) * (k + 3 - 3) =
        (k + 3) * (k + 2) * (k + 1) * k := by
      have c1 : k + 3 - 1 = k + 2 := by omega
      have c2 : k + 3 - 2 = k + 1 := by omega
      have c3 : k + 3 - 3 = k := by omega
      rw [c1, c2, c3]
    rw [hEq]
    rcases twentyfour_dvd_four_consec k with ⟨q, hq⟩
    rw [hq, Nat.mul_div_cancel_left q (by decide : 0 < 24)]
  · have hzero : n * (n - 1) * (n - 2) * (n - 3) = 0 := by
      have h3z : n - 3 = 0 := by omega
      rw [h3z, Nat.mul_zero]
    rw [hzero]

theorem comb4_succ_identity (n : Nat) (hn : 4 ≤ n) :
    (n - 3) * comb4 (n + 1) = (n + 1) * comb4 n := by
  have h24L : 24 * ((n - 3) * comb4 (n + 1)) = (n - 3) * (24 * comb4 (n + 1)) := by ac_rfl
  have h24R : 24 * ((n + 1) * comb4 n) = (n + 1) * (24 * comb4 n) := by ac_rfl
  have hmul : 24 * ((n - 3) * comb4 (n + 1)) = 24 * ((n + 1) * comb4 n) := by
    rw [h24L, h24R, comb4_mul_24 (n + 1), comb4_mul_24 n]
    have c1 : n + 1 - 1 = n := by omega
    have c2 : n + 1 - 2 = n - 1 := by omega
    have c3 : n + 1 - 3 = n - 2 := by omega
    rw [c1, c2, c3]
    ac_rfl
  exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 24) hmul

theorem comb4_pos (n : Nat) (hn : 4 ≤ n) : 0 < comb4 n := by
  have h := comb4_mul_24 n
  have hp : 0 < n * (n - 1) * (n - 2) * (n - 3) := by
    have p1 : 0 < n := by omega
    have p2 : 0 < n - 1 := by omega
    have p3 : 0 < n - 2 := by omega
    have p4 : 0 < n - 3 := by omega
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos p1 p2) p3) p4
  omega

theorem knsLoop_add (cur val a b : Nat) :
    knsLoop cur val (a + b) = knsLoop (cur + a) (knsLoop cur val a) b := by
  induction a generalizing cur val with
  | zero => simp [knsLoop]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1]
    simp only [knsLoop]
    have h2 := ih (cur + 1) (knsStep cur val)
    have h3 : cur + 1 + k = cur + (k + 1) := by omega
    rw [h3] at h2
    exact h2

theorem knsC2_succ (n : Nat) (hn : 12 ≤ n) : knsC2 (n + 1) = knsStep n (knsC2 n) := by
  unfold knsC2
  have h1 : ¬ (n + 1 < 12) := by omega
  have h2 : ¬ (n < 12) := by omega
  simp only [h1, h2, ↓reduceIte]
  have hsub : n + 1 - 12 = (n - 12) + 1 := by omega
  rw [hsub, knsLoop_add]
  have hcur : 12 + (n - 12) = n := by omega
  rw [hcur]
  rfl

theorem knsC2_70_from_12 : knsC2 70 = 450392 := by
  have h : knsC2 70 = knsLoop 12 242 (28 + 30) := rfl
  rw [h, knsLoop_add]
  have h40 : knsLoop 12 242 28 = 44888 := knsC2_40_exact
  rw [h40]
  exact knsC2_70_exact

theorem knsC2_100_exact : knsC2 100 = 1926191 := by
  have h : knsC2 100 = knsLoop 12 242 (58 + 30) := rfl
  rw [h, knsLoop_add]
  have h70 : knsLoop 12 242 58 = 450392 := knsC2_70_from_12
  rw [h70]
  exact knsC2_100_from_70

theorem ourC2_gt_knsC2_40_to_100 (n : Nat) (h40 : 40 ≤ n) (h100 : n ≤ 100) :
    knsC2 n < ourC2 n := by
  unfold knsC2
  have h12 : ¬ (n < 12) := by omega
  simp only [h12, ↓reduceIte]
  by_cases h70 : n < 70
  · have hsub : n - 12 = 28 + (n - 40) := by omega
    rw [hsub, knsLoop_add]
    have h40v : knsLoop 12 242 28 = 44888 := knsC2_40_exact
    rw [h40v]
    have hres := ourC2_gt_knsC2_40_to_69 (n - 40) (by omega)
    have heq : 40 + (n - 40) = n := by omega
    simpa [heq] using hres
  · have hsub : n - 12 = 58 + (n - 70) := by omega
    rw [hsub, knsLoop_add]
    have h70v : knsLoop 12 242 58 = 450392 := knsC2_70_from_12
    rw [h70v]
    have hres := ourC2_gt_knsC2_70_to_100 (n - 70) (by omega)
    have heq : 70 + (n - 70) = n := by omega
    simpa [heq] using hres

/-- Exact integer-scaled telescoping potential numerator:
    (3 * knsC2 n + (n - 3)) / (3 * comb4 n) = knsC2 n / comb4 n + 4 / (3 * comb3 n). -/
def knsPotNum (n : Nat) : Nat := 3 * knsC2 n + (n - 3)

theorem knsStep_mul_le (n val : Nat) (hn : 4 ≤ n) :
    (n - 3) * knsStep n val ≤ (n + 1) * val + (n - 4) := by
  unfold knsStep
  dsimp only
  have hsub : n + 1 - 4 = n - 3 := by omega
  rw [hsub]
  have hdm := Nat.div_mul_le_self ((n + 1) * val + (n - 3) - 1) (n - 3)
  rw [Nat.mul_comm] at hdm
  omega

/-- Exact 1-step monotonicity of the telescoping KNS potential for every n >= 12. -/
theorem knsPot_mono_step (n : Nat) (hn : 12 ≤ n) :
    knsPotNum (n + 1) * comb4 n ≤ knsPotNum n * comb4 (n + 1) := by
  have hpos : 0 < n - 3 := by omega
  have hstep : (n - 3) * knsC2 (n + 1) ≤ (n + 1) * knsC2 n + (n - 4) := by
    rw [knsC2_succ n hn]
    exact knsStep_mul_le n (knsC2 n) (by omega)
  have hpot : (n - 3) * knsPotNum (n + 1) ≤ (n + 1) * knsPotNum n := by
    unfold knsPotNum
    have hsub1 : n + 1 - 3 = n - 2 := by omega
    rw [hsub1]
    have hmul3 : 3 * ((n - 3) * knsC2 (n + 1)) ≤ 3 * ((n + 1) * knsC2 n + (n - 4)) :=
      Nat.mul_le_mul_left 3 hstep
    have hquad : 3 * (n - 4) + (n - 3) * (n - 2) ≤ (n + 1) * (n - 3) := by
      obtain ⟨k, hk⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
      subst hk
      have c1 : k + 4 - 4 = k := by omega
      have c2 : k + 4 - 3 = k + 1 := by omega
      have c3 : k + 4 - 2 = k + 2 := by omega
      have c4 : k + 4 + 1 = k + 5 := by omega
      rw [c1, c2, c3, c4]
      have eL : (k + 1) * (k + 2) = k * k + 3 * k + 2 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      have eR : (k + 5) * (k + 1) = k * k + 6 * k + 5 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]; omega
      rw [eL, eR]; omega
    have eL : (n - 3) * (3 * knsC2 (n + 1) + (n - 2)) =
        3 * ((n - 3) * knsC2 (n + 1)) + (n - 3) * (n - 2) := by
      rw [Nat.mul_add]
      have ea : (n - 3) * (3 * knsC2 (n + 1)) = 3 * ((n - 3) * knsC2 (n + 1)) := by ac_rfl
      rw [ea]
    have eR : (n + 1) * (3 * knsC2 n + (n - 3)) =
        3 * ((n + 1) * knsC2 n) + (n + 1) * (n - 3) := by
      rw [Nat.mul_add]
      have ea : (n + 1) * (3 * knsC2 n) = 3 * ((n + 1) * knsC2 n) := by ac_rfl
      rw [ea]
    rw [eL, eR]
    rw [Nat.mul_add] at hmul3
    exact Nat.le_trans (Nat.add_le_add_right hmul3 _)
      (by rw [Nat.add_assoc]; exact Nat.add_le_add_left hquad _)
  have hmulC : (n - 3) * knsPotNum (n + 1) * comb4 n ≤ (n + 1) * knsPotNum n * comb4 n :=
    Nat.mul_le_mul_right (comb4 n) hpot
  have eL2 : (n - 3) * knsPotNum (n + 1) * comb4 n = (n - 3) * (knsPotNum (n + 1) * comb4 n) := by ac_rfl
  have eR2 : (n + 1) * knsPotNum n * comb4 n = (n - 3) * (knsPotNum n * comb4 (n + 1)) := by
    have hcid := comb4_succ_identity n (by omega)
    have s1 : (n + 1) * knsPotNum n * comb4 n = knsPotNum n * ((n + 1) * comb4 n) := by ac_rfl
    rw [s1, ← hcid]
    ac_rfl
  rw [eL2, eR2] at hmulC
  exact Nat.le_of_mul_le_mul_left hmulC hpos

/-- Base check at n = 100: (3 * knsC2 100 + 97) * 10000 <= 3 * 4913 * comb4 100. -/
theorem knsPot_100_le_4913 : knsPotNum 100 * 10000 ≤ 3 * 4913 * comb4 100 := by
  unfold knsPotNum
  rw [knsC2_100_exact]
  decide

/-- Induction lift: knsPotNum n / (3 * comb4 n) <= 4913 / 10000 for EVERY n >= 100. -/
theorem knsPot_le_4913_all_n_ge_100 (n : Nat) (hn : 100 ≤ n) :
    knsPotNum n * 10000 ≤ 3 * 4913 * comb4 n := by
  induction hn with
  | refl => exact knsPot_100_le_4913
  | @step m hm ih =>
    have h12 : 12 ≤ m := Nat.le_trans (by decide : 12 ≤ 100) hm
    have h4 : 4 ≤ m := Nat.le_trans (by decide : 4 ≤ 12) h12
    have hstep := knsPot_mono_step m h12
    have h1 : knsPotNum (m + 1) * 10000 * comb4 m ≤ knsPotNum m * 10000 * comb4 (m + 1) := by
      have eL : knsPotNum (m + 1) * 10000 * comb4 m = (knsPotNum (m + 1) * comb4 m) * 10000 := by ac_rfl
      have eR : knsPotNum m * 10000 * comb4 (m + 1) = (knsPotNum m * comb4 (m + 1)) * 10000 := by ac_rfl
      rw [eL, eR]
      exact Nat.mul_le_mul_right 10000 hstep
    have h2 : knsPotNum m * 10000 * comb4 (m + 1) ≤ (3 * 4913 * comb4 (m + 1)) * comb4 m := by
      have eR : (3 * 4913 * comb4 (m + 1)) * comb4 m = (3 * 4913 * comb4 m) * comb4 (m + 1) := by ac_rfl
      rw [eR]
      exact Nat.mul_le_mul_right (comb4 (m + 1)) ih
    exact Nat.le_of_mul_le_mul_right (Nat.le_trans h1 h2) (comb4_pos m h4)

/-- Unconditional KNS density cap for the recursively defined knsC2 sequence for ALL n >= 100. -/
theorem knsC2_density_le_4913_10000_all_n_ge_100 (n : Nat) (hn : 100 ≤ n) :
    knsC2 n * 10000 ≤ 4913 * comb4 n := by
  have h := knsPot_le_4913_all_n_ge_100 n hn
  unfold knsPotNum at h
  have h1 : 3 * (knsC2 n * 10000) ≤ (3 * knsC2 n + (n - 3)) * 10000 := by
    rw [Nat.add_mul, Nat.mul_assoc]
    exact Nat.le_add_right _ _
  have h2 : (3 * knsC2 n + (n - 3)) * 10000 ≤ 3 * (4913 * comb4 n) := by
    rw [← Nat.mul_assoc]
    exact h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans h1 h2) (by decide : 0 < 3)

/-- Complete, UNCONDITIONAL all-n >= 40 strict integer domination over iterated KNS/Schonheim
    starting from Markstrom's C_2(12,8,7) >= 242. -/
theorem ourC2_gt_knsC2_all_n_ge_40 (n : Nat) (hn : 40 ≤ n) : knsC2 n < ourC2 n := by
  by_cases h100 : 100 ≤ n
  · exact ourC2_gt_kns_all_n_ge_50 n (knsC2 n) (by omega)
      (knsC2_density_le_4913_10000_all_n_ge_100 n h100)
  · exact ourC2_gt_knsC2_40_to_100 n hn (by omega)

end TuranK5FourMinus
