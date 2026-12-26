/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.TrajectoryJC

/-!
# §8: comparison inequalities between the trajectories and the error thresholds

These are the facts "for `t < τ_cut`, `f_threat = O_{g,C}(f_edge)`, `e_edge ≤ f_edge/2`, …" used
in Steps 1–2 of the proof of Theorem 8.4, with every constant explicit. Under goodness
`0 ≤ J_j ≤ C A0^{j−2}/E0^{j−3}` and `0 ≤ t ≤ E0/3`:

* `rho_le`: `ρ(t) ≤ g² C`; hence `f_edge ≥ 3(A0/E0) e^{−g²C} p²` (`fedge_ge`) and
  `f_edge ≤ 3(A0/E0) p²` (`fedge_le`);
* `fedge_le_fthreat`, **`fthreat_le`**: `f_edge ≤ f_threat ≤ (3 + g³C/3) f_edge`;
* `fjc_nonneg`, **`fjc_le`**: `0 ≤ f_{j,c} ≤ 2^g g C (A0/E0)^m p^{3m}`, `m = j − 3 − c`;
* `ejc_pred`: `e_{j,c−1} = e_{j,c} p² A0/E0`.

The ratio lemmas (`ratio_*`) are stated over plain real variables `P = p(t)`, `a = A0/E0`,
`r = e^{−ρ}` (with `r0 = e^{−g²C} ≤ r ≤ 1`), `e = ε/P^B`, `e_y = e (P² a)^{m−1}`; they give the
abstract hypotheses `h1`–`h6`, `hk3`, `hef`, `hfe`, `hR` of `edge_drift`/`cfg_drift`
(`ProcessDriftState`).
-/

@[expose] public section

namespace KSSS.Traj

open Finset

/-! ### Ratio lemmas over plain variables -/

section Plain

/-- `e_{j,c−1} ≤ (1/(3 r0)) f_edge e_{j,c}` (the hypothesis `h1`). -/
theorem ratio_ez {P a r r0 ey : ℝ} (ha : 0 < a) (hP : 0 < P) (hr : r0 ≤ r) (hr0 : 0 < r0)
    (hey : 0 ≤ ey) :
    ey * (P ^ 2 * a) ≤ 1 / (3 * r0) * (3 * a * P ^ 2 * r) * ey := by
  have h1 : P ^ 2 * a ≤ 1 / (3 * r0) * (3 * a * P ^ 2 * r) := by
    have e1 : 1 / (3 * r0) * (3 * a * P ^ 2 * r) = (a * P ^ 2) * (r / r0) := by
      field_simp
    rw [e1]
    have : 1 ≤ r / r0 := by rw [le_div_iff₀ hr0]; linarith
    have hap : 0 ≤ a * P ^ 2 := by positivity
    nlinarith
  calc ey * (P ^ 2 * a) ≤ ey * (1 / (3 * r0) * (3 * a * P ^ 2 * r)) :=
        mul_le_mul_of_nonneg_left h1 hey
    _ = _ := by ring

/-- `e_edge f_{j,c} ≤ (K1/(3 r0)) f_edge e_{j,c}` if `f_{j,c} ≤ K1 a^m P^{3m}`. -/
theorem ratio_fy {P a r r0 eps fy K1 : ℝ} {B m : ℕ} (ha : 0 < a) (hP : 0 < P) (hP1 : P ≤ 1)
    (hr : r0 ≤ r) (hr0 : 0 < r0) (heps : 0 ≤ eps) (hK1 : 0 ≤ K1) (hm : 1 ≤ m)
    (hfy : fy ≤ K1 * a ^ m * P ^ (3 * m)) :
    eps / P ^ B * fy ≤
      K1 / (3 * r0) * (3 * a * P ^ 2 * r) * (eps / P ^ B * (P ^ 2 * a) ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have he0 : 0 ≤ eps / P ^ B := by positivity
  have hpow : P ^ (3 * (k + 1)) ≤ P ^ (2 * k + 2) :=
    pow_le_pow_of_le_one hP.le hP1 (by omega)
  have hrr : 1 ≤ r / r0 := by rw [le_div_iff₀ hr0]; linarith
  have hX : 0 ≤ K1 * a ^ (k + 1) * P ^ (2 * k + 2) := by positivity
  calc eps / P ^ B * fy ≤ eps / P ^ B * (K1 * a ^ (k + 1) * P ^ (3 * (k + 1))) :=
        mul_le_mul_of_nonneg_left hfy he0
    _ ≤ eps / P ^ B * (K1 * a ^ (k + 1) * P ^ (2 * k + 2)) := by gcongr
    _ ≤ eps / P ^ B * (K1 * a ^ (k + 1) * P ^ (2 * k + 2)) * (r / r0) :=
        le_mul_of_one_le_right (mul_nonneg he0 hX) hrr
    _ = _ := by
        rw [Nat.add_sub_cancel]
        field_simp
        ring

/-- `e_edge f_{j,c−1} ≤ (K1/(9 r0²)) f_edge² e_{j,c}` if `f_{j,c−1} ≤ K1 a^{m+1} P^{3m+3}`. -/
theorem ratio_fz {P a r r0 eps fz K1 : ℝ} {B m : ℕ} (ha : 0 < a) (hP : 0 < P) (hP1 : P ≤ 1)
    (hr : r0 ≤ r) (hr0 : 0 < r0) (heps : 0 ≤ eps) (hK1 : 0 ≤ K1) (hm : 1 ≤ m)
    (hfz : fz ≤ K1 * a ^ (m + 1) * P ^ (3 * (m + 1))) :
    eps / P ^ B * fz ≤
      K1 / (9 * r0 ^ 2) * (3 * a * P ^ 2 * r) ^ 2 * (eps / P ^ B * (P ^ 2 * a) ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have he0 : 0 ≤ eps / P ^ B := by positivity
  have hpow : P ^ (3 * (k + 1 + 1)) ≤ P ^ (2 * k + 4) :=
    pow_le_pow_of_le_one hP.le hP1 (by omega)
  have hrr : 1 ≤ (r / r0) ^ 2 := by
    have : 1 ≤ r / r0 := by rw [le_div_iff₀ hr0]; linarith
    nlinarith
  have hX : 0 ≤ K1 * a ^ (k + 1 + 1) * P ^ (2 * k + 4) := by positivity
  calc eps / P ^ B * fz ≤ eps / P ^ B * (K1 * a ^ (k + 1 + 1) * P ^ (3 * (k + 1 + 1))) :=
        mul_le_mul_of_nonneg_left hfz he0
    _ ≤ eps / P ^ B * (K1 * a ^ (k + 1 + 1) * P ^ (2 * k + 4)) := by gcongr
    _ ≤ eps / P ^ B * (K1 * a ^ (k + 1 + 1) * P ^ (2 * k + 4)) * (r / r0) ^ 2 :=
        le_mul_of_one_le_right (mul_nonneg he0 hX) hrr
    _ = _ := by
        rw [Nat.add_sub_cancel]
        field_simp
        ring

/-- The Taylor remainder of `f_{j,c}` is at most `Kt e_{j,c}` per unit of `|E(t)| = E0 P`
(the hypothesis `h5`), if `A0/E0 ≤ ε E0`. -/
theorem ratio_R5 {P a eps E0 Kt : ℝ} {B m : ℕ} (ha : 0 < a) (hP : 0 < P) (hP1 : P ≤ 1)
    (hE : 0 < E0) (hKt : 0 ≤ Kt) (hm : 1 ≤ m) (haE : a ≤ eps * E0) :
    E0 * P * (Kt * a ^ m * P ^ (3 * m - 2) / E0 ^ 2) ≤
      Kt * (eps / P ^ B * (P ^ 2 * a) ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, show 3 * (k + 1) - 2 = 3 * k + 1 by omega]
  have heps : 0 ≤ eps := by
    have : 0 ≤ eps * E0 := le_trans ha.le haE
    exact nonneg_of_mul_nonneg_left this hE
  have hPB : P ^ B ≤ 1 := pow_le_one₀ hP.le hP1
  have hPk : P ^ (k + 2) ≤ 1 := pow_le_one₀ hP.le hP1
  have hPB0 : 0 < P ^ B := by positivity
  -- core: a P^{k+2} / E0 ≤ ε / P^B
  have core : a * P ^ (k + 2) / E0 ≤ eps / P ^ B := by
    have h1 : a * P ^ (k + 2) ≤ eps * E0 :=
      le_trans (mul_le_of_le_one_right ha.le hPk) haE
    have h2 : eps ≤ eps / P ^ B := by
      rw [le_div_iff₀ hPB0]; exact mul_le_of_le_one_right heps hPB
    calc a * P ^ (k + 2) / E0 ≤ eps * E0 / E0 := by gcongr
      _ = eps := by field_simp
      _ ≤ eps / P ^ B := h2
  have hY : 0 ≤ Kt * a ^ k * P ^ (2 * k) := by positivity
  calc E0 * P * (Kt * a ^ (k + 1) * P ^ (3 * k + 1) / E0 ^ 2) =
      (Kt * a ^ k * P ^ (2 * k)) * (a * P ^ (k + 2) / E0) := by
        field_simp
        ring
    _ ≤ (Kt * a ^ k * P ^ (2 * k)) * (eps / P ^ B) := mul_le_mul_of_nonneg_left core hY
    _ = _ := by
        rw [mul_pow, ← pow_mul]
        ring

/-- The Taylor remainder of `f_edge` is at most `e_edge` per unit of `|E(t)|` (the hypothesis
`hR` of `edge_drift`), if `3 Ke A0 ≤ ε E0²`. -/
theorem ratio_Redge {P A0 eps E0 Ke : ℝ} {B : ℕ} (hA : 0 < A0) (hP : 0 < P) (hP1 : P ≤ 1)
    (hE : 0 < E0) (hKe : 0 ≤ Ke) (hAE : 3 * Ke * A0 ≤ eps * E0 ^ 2) :
    E0 * P * (3 * A0 * Ke / E0 ^ 3) ≤ eps / P ^ B := by
  have heps : 0 ≤ eps := by
    have : 0 ≤ eps * E0 ^ 2 := le_trans (by positivity) hAE
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have hPB : P ^ B ≤ 1 := pow_le_one₀ hP.le hP1
  have hPB0 : 0 < P ^ B := by positivity
  have h2 : eps ≤ eps / P ^ B := by
    rw [le_div_iff₀ hPB0]; exact mul_le_of_le_one_right heps hPB
  have h1 : E0 * P * (3 * A0 * Ke / E0 ^ 3) ≤ eps := by
    have e1 : E0 * P * (3 * A0 * Ke / E0 ^ 3) = P * (3 * Ke * A0) / E0 ^ 2 := by
      field_simp
    rw [e1, div_le_iff₀ (by positivity)]
    have : 0 ≤ 3 * Ke * A0 := by positivity
    nlinarith
  linarith

/-- `2 e_edge ≤ f_edge` (the hypothesis `hef`), if `2ε ≤ 3 a r0 Pmin^{B+2}` and `Pmin ≤ P`. -/
theorem ratio_ef {P Pmin a r r0 eps : ℝ} {B : ℕ} (ha : 0 < a) (hPm : 0 < Pmin) (hPP : Pmin ≤ P)
    (hr : r0 ≤ r) (hr0 : 0 < r0) (h : 2 * eps ≤ 3 * a * r0 * Pmin ^ (B + 2)) :
    2 * (eps / P ^ B) ≤ 3 * a * P ^ 2 * r := by
  have hP : 0 < P := lt_of_lt_of_le hPm hPP
  have hPB0 : 0 < P ^ B := by positivity
  have h1 : Pmin ^ (B + 2) ≤ P ^ (B + 2) := pow_le_pow_left₀ hPm.le hPP _
  have h2 : 2 * eps ≤ 3 * a * r * P ^ (B + 2) := by
    have hr' : 0 ≤ r := le_trans hr0.le hr
    calc 2 * eps ≤ 3 * a * r0 * Pmin ^ (B + 2) := h
      _ ≤ 3 * a * r * P ^ (B + 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hr (by positivity)) h1 (by positivity)
            (by positivity)
  rw [mul_div_assoc', div_le_iff₀ hPB0]
  calc 2 * eps ≤ 3 * a * r * P ^ (B + 2) := h2
    _ = 3 * a * P ^ 2 * r * P ^ B := by ring

/-- `f_edge ≤ |E(t)| e_edge` (the hypothesis `hfe`), if `3a ≤ ε E0`. -/
theorem ratio_fe {P a r eps E0 : ℝ} {B : ℕ} (ha : 0 < a) (hP : 0 < P) (hP1 : P ≤ 1)
    (hr0 : 0 ≤ r) (hr : r ≤ 1) (h : 3 * a ≤ eps * E0) :
    3 * a * P ^ 2 * r ≤ E0 * P * (eps / P ^ B) := by
  have hPB : P ^ B ≤ 1 := pow_le_one₀ hP.le hP1
  have hPB0 : 0 < P ^ B := by positivity
  have heps : 0 ≤ eps * E0 := le_trans (by positivity) h
  have h1 : 3 * a * P ^ 2 * r ≤ eps * E0 * P := by
    have : 3 * a * P ^ 2 * r ≤ 3 * a * P := by
      have : P ^ 2 * r ≤ P := by nlinarith
      nlinarith
    nlinarith
  have h2 : eps * E0 * P ≤ E0 * P * (eps / P ^ B) := by
    rw [show E0 * P * (eps / P ^ B) = eps * E0 * P / P ^ B by ring, le_div_iff₀ hPB0]
    exact mul_le_of_le_one_right (mul_nonneg heps hP.le) hPB
  linarith

/-- `f_edge e_{j,c} ≥ 3 r0 ε a^m` if `2m ≤ B` (gives the hypothesis `h6` from a crude bound). -/
theorem ratio_fey {P a r r0 eps : ℝ} {B m : ℕ} (ha : 0 < a) (hP : 0 < P) (hP1 : P ≤ 1)
    (hr : r0 ≤ r) (hr0 : 0 < r0) (heps : 0 ≤ eps) (hm : 1 ≤ m) (hB : 2 * m ≤ B) :
    3 * r0 * eps * a ^ m ≤ 3 * a * P ^ 2 * r * (eps / P ^ B * (P ^ 2 * a) ^ (m - 1)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel]
  have hPB0 : 0 < P ^ B := by positivity
  have hpow : P ^ B ≤ P ^ (2 * k + 2) := pow_le_pow_of_le_one hP.le hP1 (by omega)
  have e1 : 3 * a * P ^ 2 * r * (eps / P ^ B * (P ^ 2 * a) ^ k) =
      3 * r * eps * a ^ (k + 1) * (P ^ (2 * k + 2) / P ^ B) := by
    rw [mul_pow, ← pow_mul]
    field_simp
    ring
  rw [e1]
  have h1 : 1 ≤ P ^ (2 * k + 2) / P ^ B := by rw [le_div_iff₀ hPB0]; linarith
  have h2 : 3 * r0 * eps * a ^ (k + 1) ≤ 3 * r * eps * a ^ (k + 1) := by gcongr
  have h3 : 0 ≤ 3 * r * eps * a ^ (k + 1) := by
    have : 0 ≤ r := le_trans hr0.le hr
    positivity
  nlinarith

end Plain

/-! ### Facts about the trajectories -/

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

theorem pt_pos (hE : 0 < E0) {t : ℝ} (ht : 3 * t < E0) : 0 < pt E0 t := by
  unfold pt; apply div_pos _ hE; linarith

theorem pt_nonneg (hE : 0 < E0) {t : ℝ} (ht : 3 * t ≤ E0) : 0 ≤ pt E0 t := by
  unfold pt; apply div_nonneg _ hE.le; linarith

theorem pt_le_one (hE : 0 < E0) {t : ℝ} (ht : 0 ≤ t) : pt E0 t ≤ 1 := by
  unfold pt; rw [div_le_one hE]; linarith

/-- One term of `ρ`: `(j−2) t^{j−3} J_j/A0^{j−2} ≤ g C`. -/
theorem rho_term_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C) {j : ℕ} (hj4 : 4 ≤ j)
    (hjg : j ≤ g) (hJ0 : 0 ≤ J j) (hJ : J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3)) {t : ℝ}
    (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    ((j : ℝ) - 2) * t ^ (j - 3) * J j / A0 ^ (j - 2) ≤ (g : ℝ) * C := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj4
  rw [show k + 4 - 3 = k + 1 by omega, show k + 4 - 2 = k + 2 by omega] at *
  have hg : ((k + 4 : ℕ) : ℝ) ≤ g := by exact_mod_cast hjg
  push_cast at hg ⊢
  have htk : t ^ (k + 1) ≤ E0 ^ (k + 1) := pow_le_pow_left₀ ht (by linarith) _
  have hA2 : 0 < A0 ^ (k + 2) := by positivity
  have hEk : 0 < E0 ^ (k + 1) := by positivity
  have hJ' : J (k + 4) / A0 ^ (k + 2) ≤ C / E0 ^ (k + 1) := by
    rw [div_le_iff₀ hA2]
    calc J (k + 4) ≤ C * A0 ^ (k + 2) / E0 ^ (k + 1) := hJ
      _ = C / E0 ^ (k + 1) * A0 ^ (k + 2) := by ring
  have hJ'0 : 0 ≤ J (k + 4) / A0 ^ (k + 2) := by positivity
  calc ((k : ℝ) + 4 - 2) * t ^ (k + 1) * J (k + 4) / A0 ^ (k + 2)
      = ((k : ℝ) + 4 - 2) * t ^ (k + 1) * (J (k + 4) / A0 ^ (k + 2)) := by ring
    _ ≤ (g : ℝ) * E0 ^ (k + 1) * (C / E0 ^ (k + 1)) :=
        mul_le_mul (mul_le_mul (by linarith) htk (by positivity) (by positivity)) hJ' hJ'0
          (by positivity)
    _ = (g : ℝ) * C := by field_simp

/-- **`ρ ≤ g² C`** on `0 ≤ t ≤ E0/3`. -/
theorem rho_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    rho g A0 J t ≤ (g : ℝ) ^ 2 * C := by
  unfold rho
  calc ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * t ^ (j - 3) * J j / A0 ^ (j - 2)
      ≤ ∑ j ∈ Icc 4 g, (g : ℝ) * C := sum_le_sum fun j hj =>
        rho_term_le hE hA hC (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 (hJ0 j hj) (hJ j hj) ht htE
    _ = ((Icc 4 g).card : ℝ) * ((g : ℝ) * C) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (g : ℝ) * ((g : ℝ) * C) := by
        gcongr
        have : (Icc 4 g).card ≤ g := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
    _ = (g : ℝ) ^ 2 * C := by ring

theorem fedge_eq (t : ℝ) :
    fedge g E0 A0 J t = 3 * (A0 / E0) * pt E0 t ^ 2 * Real.exp (-rho g A0 J t) := by
  unfold fedge; ring

theorem exp_neg_rho_ge (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    Real.exp (-((g : ℝ) ^ 2 * C)) ≤ Real.exp (-rho g A0 J t) :=
  Real.exp_le_exp.2 (by linarith [rho_le hE hA hC hJ0 hJ ht htE])

theorem exp_neg_rho_le (hA : 0 < A0) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-rho g A0 J t) ≤ 1 :=
  Real.exp_le_one_iff.2 (by linarith [rho_nonneg hA hJ0 ht])

theorem fedge_nonneg (hE : 0 < E0) (hA : 0 < A0) (t : ℝ) : 0 ≤ fedge g E0 A0 J t := by
  rw [fedge_eq]; positivity

theorem fjc_nonneg (hE : 0 < E0) (hA : 0 < A0) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) {j c : ℕ}
    (hj : j ∈ Icc 4 g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) : 0 ≤ fjc g E0 A0 J j c t := by
  unfold fjc qt
  have hp := pt_nonneg hE htE
  have hJ := hJ0 j hj
  have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have hj2 : 0 ≤ (j : ℝ) - 2 := by linarith
  have : 0 ≤ t / A0 := div_nonneg ht hA.le
  positivity

theorem fedge_le_fthreat (hE : 0 < E0) (hA : 0 < A0) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) {t : ℝ}
    (ht : 0 ≤ t) (htE : 3 * t ≤ E0) : fedge g E0 A0 J t ≤ fthreat g E0 A0 J t := by
  unfold fthreat
  have h1 := fedge_nonneg (g := g) (J := J) hE hA t
  have h2 : 0 ≤ ∑ j ∈ Icc 4 g, fjc g E0 A0 J j (j - 4) t :=
    sum_nonneg fun j hj => fjc_nonneg hE hA hJ0 hj ht htE
  linarith

/-- **`f_threat ≤ (3 + g³C/3) f_edge`** (so `f_threat − f_edge ≤ (2 + g³C/3) f_edge`). -/
theorem fthreat_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t < E0) :
    fthreat g E0 A0 J t ≤ (3 + (g : ℝ) ^ 3 * C / 3) * fedge g E0 A0 J t := by
  have hP := pt_pos hE htE
  have hP1 := pt_le_one hE ht
  have h1 : fthreat g E0 A0 J t = 3 * fedge g E0 A0 J t +
      E0 * pt E0 t * fedge g E0 A0 J t / 3 * rhoD g A0 J t := by
    unfold fthreat; rw [sum_fjc_last hA.ne', ← A0_q_eq hE.ne']
  have hr := rhoD_le hE hA hC hJ0 hJ ht htE.le
  have hr0 := rhoD_nonneg hA hJ0 ht
  have hf0 := fedge_nonneg (g := g) (J := J) hE hA t
  have h2 : E0 * pt E0 t * rhoD g A0 J t ≤ (g : ℝ) ^ 3 * C := by
    calc E0 * pt E0 t * rhoD g A0 J t ≤ E0 * 1 * ((g : ℝ) ^ 3 * C / E0) := by gcongr
      _ = (g : ℝ) ^ 3 * C := by field_simp
  have h3 := mul_le_mul_of_nonneg_right h2 hf0
  rw [h1]
  linarith

/-- **`f_{j,c} ≤ 2^g g C (A0/E0)^m p^{3m}`**, `m = j − 3 − c`. -/
theorem fjc_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hcj : c + 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    fjc g E0 A0 J j c t ≤
      2 ^ g * (g : ℝ) * C * (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c)) := by
  have hj : j ∈ Icc 4 g := mem_Icc.2 ⟨by omega, hjg⟩
  have hp := pt_nonneg hE htE
  have hJj := hJ0 j hj
  obtain ⟨m, hm⟩ : ∃ m, j - 3 = c + m := ⟨j - 3 - c, by omega⟩
  have hm' : j - 3 - c = m := by omega
  rw [hm']
  unfold fjc
  rw [hm', hm]
  -- the pieces
  have hch : ((c + m).choose c : ℝ) ≤ 2 ^ g := by
    have h1 : (c + m).choose c ≤ 2 ^ (c + m) := Nat.choose_le_two_pow _ _
    have h2 : 2 ^ (c + m) ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) (by omega)
    exact_mod_cast h1.trans h2
  have htA : (t / A0) ^ c ≤ (E0 / A0) ^ c := by
    gcongr
    linarith
  have hq : qt g E0 A0 J t ^ m ≤ pt E0 t ^ (3 * m) := by
    unfold qt
    rw [mul_pow, ← pow_mul]
    have : Real.exp (-rho g A0 J t) ^ m ≤ 1 :=
      pow_le_one₀ (Real.exp_pos _).le (exp_neg_rho_le hA hJ0 ht)
    have h0 : 0 ≤ pt E0 t ^ (3 * m) := by positivity
    nlinarith [Real.exp_pos (-rho g A0 J t), pow_pos (Real.exp_pos (-rho g A0 J t)) m]
  have hJA : ((j : ℝ) - 2) * J j / A0 ≤ (g : ℝ) * (C * (A0 / E0) ^ (c + m)) := by
    have hg : (j : ℝ) - 2 ≤ g := by
      have : (j : ℝ) ≤ g := by exact_mod_cast hjg
      linarith
    have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    have hJ' : J j / A0 ≤ C * (A0 / E0) ^ (c + m) := by
      rw [div_le_iff₀ hA]
      calc J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3) := hJ j hj
        _ = C * (A0 / E0) ^ (c + m) * A0 := by
            rw [show j - 2 = (c + m) + 1 by omega, ← hm, div_pow, pow_succ]
            field_simp
    have hJA0 : 0 ≤ J j / A0 := div_nonneg hJj hA.le
    calc ((j : ℝ) - 2) * J j / A0 = ((j : ℝ) - 2) * (J j / A0) := by ring
      _ ≤ (g : ℝ) * (C * (A0 / E0) ^ (c + m)) :=
          mul_le_mul hg hJ' hJA0 (by positivity)
  have e1 : (2 : ℝ) ^ g * (E0 / A0) ^ c * pt E0 t ^ (3 * m) * ((g : ℝ) * (C * (A0 / E0) ^ (c + m))) =
      2 ^ g * (g : ℝ) * C * (A0 / E0) ^ m * pt E0 t ^ (3 * m) := by
    have hone : (E0 / A0) ^ c * (A0 / E0) ^ c = 1 := by
      rw [← mul_pow, div_mul_div_comm, mul_comm E0 A0, div_self (by positivity), one_pow]
    rw [pow_add]
    linear_combination (2 ^ g * pt E0 t ^ (3 * m) * (g : ℝ) * C * (A0 / E0) ^ m) * hone
  rw [← e1]
  have hjj : 0 ≤ ((j : ℝ) - 2) * J j / A0 := by
    have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
    apply div_nonneg (mul_nonneg (by linarith) hJj) hA.le
  have hq0 : 0 ≤ qt g E0 A0 J t ^ m := by unfold qt; positivity
  have htA0 : 0 ≤ (t / A0) ^ c := by have := div_nonneg ht hA.le; positivity
  apply mul_le_mul (mul_le_mul (mul_le_mul hch htA htA0 (by positivity)) hq hq0 (by positivity))
    hJA hjj (by positivity)

/-- `e_{j,c−1} = e_{j,c} · p² A0/E0` (`1 ≤ c ≤ j − 4`). -/
theorem ejc_pred {B : ℕ} {eps : ℝ} {j c : ℕ} (hc : 1 ≤ c) (hcj : c + 4 ≤ j) (t : ℝ) :
    ejc B eps E0 A0 j (c - 1) t = ejc B eps E0 A0 j c t * (pt E0 t ^ 2 * A0 / E0) := by
  unfold ejc
  rw [show j - 4 - (c - 1) = (j - 4 - c) + 1 by omega, pow_succ]
  ring

end KSSS.Traj
