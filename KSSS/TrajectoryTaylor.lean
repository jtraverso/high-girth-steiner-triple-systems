/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Trajectory
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# §8, Step 2: functional differences of `f_edge` with explicit constants

* `taylor_step`: `|f(t+1) − f(t) − f'(t)| ≤ K` if `|f''| ≤ K` on `[t, t+1]` (mean value theorem
  twice).
* `rho_nonneg`, `rhoD_nonneg`, `rhoDD_nonneg`, `rhoD_le`, `rhoDD_le`: for `0 ≤ s ≤ E0/3` and
  `0 ≤ J_j ≤ C A0^{j−2}/E0^{j−3}` (goodness, Definition 8.1), `0 ≤ ρ`, `0 ≤ ρ' ≤ g³C/E0`,
  `0 ≤ ρ'' ≤ g⁴C/E0²` (the paper: `ρ' = O(1/|E(0)|)`, `ρ'' = O(1/|E(0)|²)`).
* `fedge_step`: **`|Δ f_edge(t) − f_edge'(t)| ≤ 3A0 (R1² + 12R1 + 18 + R2)/E0³`** with
  `f_edge'(t) = −3 (f_threat − f_edge)/(E0 p)` and `R1 = g³C`, `R2 = g⁴C`, for
  `0 ≤ t`, `t + 1 ≤ E0/3` (the paper: `|f_edge''| = O(|𝒜(0)|/|E(0)|³)`).
-/

@[expose] public section

namespace KSSS.Traj

open Finset

/-- Second-order Taylor bound on a unit step. -/
theorem taylor_step {f f' f'' : ℝ → ℝ} {t K : ℝ}
    (hf : ∀ s ∈ Set.Icc t (t + 1), HasDerivAt f (f' s) s)
    (hf' : ∀ s ∈ Set.Icc t (t + 1), HasDerivAt f' (f'' s) s)
    (hK : ∀ s ∈ Set.Icc t (t + 1), |f'' s| ≤ K) :
    |f (t + 1) - f t - f' t| ≤ K := by
  have ht : t ∈ Set.Icc t (t + 1) := ⟨le_rfl, by linarith⟩
  have hK0 : 0 ≤ K := le_trans (abs_nonneg _) (hK t ht)
  have h1 : ∀ x ∈ Set.Icc t (t + 1), ‖f' x - f' t‖ ≤ K * (x - t) :=
    norm_image_sub_le_of_norm_deriv_le_segment' (fun x hx => (hf' x hx).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs]
        exact hK x (Set.Ico_subset_Icc_self hx))
  have h2 := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun s => f s - s * f' t)
    (f' := fun s => f' s - f' t) (C := K)
    (fun x hx => (((hf x hx).sub ((hasDerivAt_id' x).mul_const (f' t))).congr_deriv
      (by ring)).hasDerivWithinAt)
    (fun x hx => by
      have := h1 x (Set.Ico_subset_Icc_self hx)
      have hx1 : x - t ≤ 1 := by linarith [hx.2]
      nlinarith [hx.1]) (t + 1) ⟨by linarith, le_rfl⟩
  rw [Real.norm_eq_abs] at h2
  have e : f (t + 1) - (t + 1) * f' t - (f t - t * f' t) = f (t + 1) - f t - f' t := by ring
  rw [e, show t + 1 - t = 1 by ring, mul_one] at h2
  exact h2

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

/-- `ρ''(t) = Σ_j (j−2)(j−3)(j−4) t^{j−5} J_j / A0^{j−2}`. -/
noncomputable def rhoDD (g : ℕ) (A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * ((j - 4 : ℕ) : ℝ) * t ^ (j - 5) * J j /
    A0 ^ (j - 2)

theorem hasDerivAt_rhoD (t : ℝ) : HasDerivAt (rhoD g A0 J) (rhoDD g A0 J t) t := by
  unfold rhoD rhoDD
  refine HasDerivAt.fun_sum fun j hj => ?_
  have h := ((((hasDerivAt_pow (j - 4) t).const_mul (((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ))).mul_const
    (J j)).div_const (A0 ^ (j - 2)))
  convert h using 1
  rw [show j - 4 - 1 = j - 5 by omega]
  ring

/-- `f_edge'` in closed form. -/
noncomputable def fedgeD (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  -(3 * A0 / E0) * Real.exp (-rho g A0 J t) * (6 * pt E0 t / E0 + pt E0 t ^ 2 * rhoD g A0 J t)

/-- `f_edge''` in closed form. -/
noncomputable def fedgeDD (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  -(3 * A0 / E0) * Real.exp (-rho g A0 J t) *
    (-rhoD g A0 J t * (6 * pt E0 t / E0 + pt E0 t ^ 2 * rhoD g A0 J t) - 18 / E0 ^ 2 -
      6 * pt E0 t * rhoD g A0 J t / E0 + pt E0 t ^ 2 * rhoDD g A0 J t)

theorem hasDerivAt_fedge' (hE : E0 ≠ 0) (t : ℝ) :
    HasDerivAt (fedge g E0 A0 J) (fedgeD g E0 A0 J t) t := by
  have h := (((hasDerivAt_pt hE t).fun_pow 2).fun_mul
    (hasDerivAt_rho (g := g) (A0 := A0) (J := J) t).neg.exp).mul_const (3 * A0 / E0)
  unfold fedge fedgeD
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

theorem fedgeD_eq (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) :
    fedgeD g E0 A0 J t = -3 / (E0 * pt E0 t) * (fthreat g E0 A0 J t - fedge g E0 A0 J t) := by
  rw [fthreat_eq hE hA hp]
  unfold fedgeD fedge qt
  field_simp
  ring

theorem hasDerivAt_fedgeD (hE : E0 ≠ 0) (t : ℝ) :
    HasDerivAt (fedgeD g E0 A0 J) (fedgeDD g E0 A0 J t) t := by
  have hp := hasDerivAt_pt hE t
  have hr := hasDerivAt_rho (g := g) (A0 := A0) (J := J) t
  have hrD := hasDerivAt_rhoD (g := g) (A0 := A0) (J := J) t
  have h := ((hr.neg.exp.const_mul (-(3 * A0 / E0))).fun_mul
    ((hp.const_mul 6).div_const E0 |>.fun_add ((hp.fun_pow 2).fun_mul hrD)))
  unfold fedgeD fedgeDD
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-! ### Bounds on `ρ, ρ', ρ''` from goodness -/

theorem rho_nonneg (hA : 0 < A0) (hJ : ∀ j ∈ Icc 4 g, 0 ≤ J j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rho g A0 J t := by
  unfold rho
  refine sum_nonneg fun j hj => ?_
  have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have := hJ j hj
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (mul_nonneg (by linarith) (by positivity)) this

theorem rhoD_nonneg (hA : 0 < A0) (hJ : ∀ j ∈ Icc 4 g, 0 ≤ J j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rhoD g A0 J t := by
  unfold rhoD
  refine sum_nonneg fun j hj => ?_
  have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have := hJ j hj
  apply div_nonneg _ (by positivity)
  apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity)) this

theorem rhoDD_nonneg (hA : 0 < A0) (hJ : ∀ j ∈ Icc 4 g, 0 ≤ J j) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ rhoDD g A0 J t := by
  unfold rhoDD
  refine sum_nonneg fun j hj => ?_
  have h4 : (4 : ℝ) ≤ j := by exact_mod_cast (mem_Icc.1 hj).1
  have := hJ j hj
  apply div_nonneg _ (by positivity)
  apply mul_nonneg _ this
  apply mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) (by positivity))
    (by positivity)

/-- One term of `ρ'`: `(j−2)(j−3) t^{j−4} J_j/A0^{j−2} ≤ g² C/E0`. -/
theorem rhoD_term_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C) {j : ℕ} (hj4 : 4 ≤ j)
    (hjg : j ≤ g) (hJ0 : 0 ≤ J j) (hJ : J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3)) {t : ℝ}
    (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * t ^ (j - 4) * J j / A0 ^ (j - 2) ≤ (g : ℝ) ^ 2 * C / E0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj4
  rw [show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega,
    show k + 4 - 2 = k + 2 by omega] at *
  have hg : ((k + 4 : ℕ) : ℝ) ≤ g := by exact_mod_cast hjg
  push_cast at hg ⊢
  have htk : t ^ k ≤ E0 ^ k := pow_le_pow_left₀ ht (by linarith) k
  have hA2 : 0 < A0 ^ (k + 2) := by positivity
  have hEk : 0 < E0 ^ (k + 1) := by positivity
  have h1 : ((k : ℝ) + 4 - 2) * ((k : ℝ) + 1) ≤ (g : ℝ) ^ 2 := by nlinarith
  have hJ' : J (k + 4) / A0 ^ (k + 2) ≤ C / E0 ^ (k + 1) := by
    rw [div_le_iff₀ hA2]
    calc J (k + 4) ≤ C * A0 ^ (k + 2) / E0 ^ (k + 1) := hJ
      _ = C / E0 ^ (k + 1) * A0 ^ (k + 2) := by ring
  calc ((k : ℝ) + 4 - 2) * ((k : ℝ) + 1) * t ^ k * J (k + 4) / A0 ^ (k + 2)
      = ((k : ℝ) + 4 - 2) * ((k : ℝ) + 1) * t ^ k * (J (k + 4) / A0 ^ (k + 2)) := by ring
    _ ≤ (g : ℝ) ^ 2 * E0 ^ k * (C / E0 ^ (k + 1)) := by
        gcongr
    _ = (g : ℝ) ^ 2 * C / E0 := by
        rw [pow_succ]; first | (field_simp; done) | (field_simp; ring)

/-- **`ρ' ≤ g³ C / E0`** on `0 ≤ t ≤ E0/3`. -/
theorem rhoD_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    rhoD g A0 J t ≤ (g : ℝ) ^ 3 * C / E0 := by
  unfold rhoD
  calc ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * t ^ (j - 4) * J j / A0 ^ (j - 2)
      ≤ ∑ j ∈ Icc 4 g, (g : ℝ) ^ 2 * C / E0 := sum_le_sum fun j hj =>
        rhoD_term_le hE hA hC (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 (hJ0 j hj) (hJ j hj) ht htE
    _ = ((Icc 4 g).card : ℝ) * ((g : ℝ) ^ 2 * C / E0) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (g : ℝ) * ((g : ℝ) ^ 2 * C / E0) := by
        gcongr
        have : (Icc 4 g).card ≤ g := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
    _ = (g : ℝ) ^ 3 * C / E0 := by ring

/-- One term of `ρ''`: `≤ g³ C/E0²`. -/
theorem rhoDD_term_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C) {j : ℕ} (hj4 : 4 ≤ j)
    (hjg : j ≤ g) (hJ0 : 0 ≤ J j) (hJ : J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3)) {t : ℝ}
    (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * ((j - 4 : ℕ) : ℝ) * t ^ (j - 5) * J j / A0 ^ (j - 2) ≤
      (g : ℝ) ^ 3 * C / E0 ^ 2 := by
  rcases Nat.lt_or_ge j 5 with h5 | h5
  · have : j = 4 := by omega
    subst this
    simp only [show (4 : ℕ) - 4 = 0 by rfl, Nat.cast_zero, mul_zero, zero_mul, zero_div]
    positivity
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' h5
  rw [show k + 5 - 3 = k + 2 by omega, show k + 5 - 4 = k + 1 by omega,
    show k + 5 - 5 = k by omega, show k + 5 - 2 = k + 3 by omega] at *
  have hg : ((k + 5 : ℕ) : ℝ) ≤ g := by exact_mod_cast hjg
  push_cast at hg ⊢
  have htk : t ^ k ≤ E0 ^ k := pow_le_pow_left₀ ht (by linarith) k
  have hA2 : 0 < A0 ^ (k + 3) := by positivity
  have h1 : ((k : ℝ) + 5 - 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ (g : ℝ) ^ 3 := by
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : ((k : ℝ) + 5 - 2) ≤ g := by linarith
    have e2 : ((k : ℝ) + 2) ≤ g := by linarith
    have e3 : ((k : ℝ) + 1) ≤ g := by linarith
    calc ((k : ℝ) + 5 - 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) ≤ (g : ℝ) * g * g := by
          gcongr
      _ = (g : ℝ) ^ 3 := by ring
  have hJ' : J (k + 5) / A0 ^ (k + 3) ≤ C / E0 ^ (k + 2) := by
    rw [div_le_iff₀ hA2]
    calc J (k + 5) ≤ C * A0 ^ (k + 3) / E0 ^ (k + 2) := hJ
      _ = C / E0 ^ (k + 2) * A0 ^ (k + 3) := by ring
  calc ((k : ℝ) + 5 - 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k * J (k + 5) / A0 ^ (k + 3)
      = ((k : ℝ) + 5 - 2) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * t ^ k *
          (J (k + 5) / A0 ^ (k + 3)) := by ring
    _ ≤ (g : ℝ) ^ 3 * E0 ^ k * (C / E0 ^ (k + 2)) := by
        gcongr
    _ = (g : ℝ) ^ 3 * C / E0 ^ 2 := by
        rw [pow_add]; first | (field_simp; done) | (field_simp; ring)

/-- **`ρ'' ≤ g⁴ C / E0²`** on `0 ≤ t ≤ E0/3`. -/
theorem rhoDD_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) :
    rhoDD g A0 J t ≤ (g : ℝ) ^ 4 * C / E0 ^ 2 := by
  unfold rhoDD
  calc ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * ((j - 4 : ℕ) : ℝ) * t ^ (j - 5) * J j /
        A0 ^ (j - 2)
      ≤ ∑ j ∈ Icc 4 g, (g : ℝ) ^ 3 * C / E0 ^ 2 := sum_le_sum fun j hj =>
        rhoDD_term_le hE hA hC (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 (hJ0 j hj) (hJ j hj) ht htE
    _ = ((Icc 4 g).card : ℝ) * ((g : ℝ) ^ 3 * C / E0 ^ 2) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (g : ℝ) * ((g : ℝ) ^ 3 * C / E0 ^ 2) := by
        gcongr
        have : (Icc 4 g).card ≤ g := by rw [Nat.card_Icc]; omega
        exact_mod_cast this
    _ = (g : ℝ) ^ 4 * C / E0 ^ 2 := by ring

/-! ### The Taylor step for `f_edge` -/

/-- `|f_edge''| ≤ 3A0 (R1² + 12 R1 + 18 + R2)/E0³` when `0 ≤ p ≤ 1`, `ρ ≥ 0`, `0 ≤ ρ' ≤ R1/E0`,
`0 ≤ ρ'' ≤ R2/E0²`. -/
theorem abs_fedgeDD_le (hE : 0 < E0) (hA : 0 < A0) {t R1 R2 : ℝ} (hp0 : 0 ≤ pt E0 t)
    (hp1 : pt E0 t ≤ 1) (hr : 0 ≤ rho g A0 J t) (hr1 : 0 ≤ rhoD g A0 J t)
    (hr1' : rhoD g A0 J t ≤ R1 / E0) (hr2 : 0 ≤ rhoDD g A0 J t)
    (hr2' : rhoDD g A0 J t ≤ R2 / E0 ^ 2) :
    |fedgeDD g E0 A0 J t| ≤ 3 * A0 * (R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 3 := by
  unfold fedgeDD
  set p := pt E0 t
  set r1 := rhoD g A0 J t
  set r2 := rhoDD g A0 J t
  have hex : 0 < Real.exp (-rho g A0 J t) := Real.exp_pos _
  have hex1 : Real.exp (-rho g A0 J t) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hR1 : 0 ≤ R1 := by
    have := hr1.trans hr1'
    by_contra hneg
    push_neg at hneg
    have : R1 / E0 < 0 := div_neg_of_neg_of_pos hneg hE
    linarith
  -- bound the bracket
  set X := -r1 * (6 * p / E0 + p ^ 2 * r1) - 18 / E0 ^ 2 - 6 * p * r1 / E0 + p ^ 2 * r2
  have hb : |X| ≤ (R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 2 := by
    have hpp : p ^ 2 ≤ 1 := by nlinarith
    have hR1E : 0 ≤ R1 / E0 := by positivity
    have hA' : 6 * p / E0 ≤ 6 / E0 := div_le_div_of_nonneg_right (by linarith) hE.le
    have hB' : p ^ 2 * r1 ≤ R1 / E0 := (mul_le_of_le_one_left hr1 hpp).trans hr1'
    have h1 : r1 * (6 * p / E0 + p ^ 2 * r1) ≤ R1 / E0 * (6 / E0 + R1 / E0) :=
      mul_le_mul hr1' (add_le_add hA' hB') (by positivity) hR1E
    have hpr : p * r1 ≤ R1 / E0 := (mul_le_of_le_one_left hr1 hp1).trans hr1'
    have h2 : 6 * p * r1 / E0 ≤ 6 * (R1 / E0) / E0 :=
      div_le_div_of_nonneg_right (by linarith) hE.le
    have h3 : p ^ 2 * r2 ≤ R2 / E0 ^ 2 := (mul_le_of_le_one_left hr2 hpp).trans hr2'
    have h0 : 0 ≤ r1 * (6 * p / E0 + p ^ 2 * r1) := by positivity
    have h0' : 0 ≤ 6 * p * r1 / E0 := by positivity
    have h0'' : 0 ≤ p ^ 2 * r2 := by positivity
    have e1 : R1 / E0 * (6 / E0 + R1 / E0) = (6 * R1 + R1 ^ 2) / E0 ^ 2 := by field_simp
    have e2 : 6 * (R1 / E0) / E0 = 6 * R1 / E0 ^ 2 := by field_simp
    have hE2 : 0 < E0 ^ 2 := by positivity
    have hR2 : 0 ≤ R2 / E0 ^ 2 := h0''.trans h3
    rw [abs_le]
    constructor
    · have : (R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 2 =
          (6 * R1 + R1 ^ 2) / E0 ^ 2 + 18 / E0 ^ 2 + 6 * R1 / E0 ^ 2 + R2 / E0 ^ 2 := by
        field_simp; ring
      rw [this]
      simp only [X]
      linarith
    · have : (R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 2 =
          (6 * R1 + R1 ^ 2) / E0 ^ 2 + 18 / E0 ^ 2 + 6 * R1 / E0 ^ 2 + R2 / E0 ^ 2 := by
        field_simp; ring
      rw [this]
      simp only [X]
      have : 0 ≤ 18 / E0 ^ 2 := by positivity
      have : 0 ≤ (6 * R1 + R1 ^ 2) / E0 ^ 2 := by positivity
      have : 0 ≤ 6 * R1 / E0 ^ 2 := by positivity
      linarith
  rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 3 * A0 / E0),
    abs_of_pos hex]
  calc 3 * A0 / E0 * Real.exp (-rho g A0 J t) * |X| ≤ 3 * A0 / E0 * 1 *
        ((R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 2) := by
        gcongr
    _ = 3 * A0 * (R1 ^ 2 + 12 * R1 + 18 + R2) / E0 ^ 3 := by
        field_simp

/-- **Step 2 for `f_edge`** (explicit Taylor bound). For `0 ≤ t` and `3(t+1) ≤ E0`, under the
goodness bounds `0 ≤ J_j ≤ C A0^{j−2}/E0^{j−3}`:
`|f_edge(t+1) − f_edge(t) + 3(f_threat(t) − f_edge(t))/(E0 p(t))| ≤ 3A0(R1²+12R1+18+R2)/E0³`
with `R1 = g³C`, `R2 = g⁴C`. -/
theorem fedge_step (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) :
    |fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t -
        (-3 / (E0 * pt E0 t) * (fthreat g E0 A0 J t - fedge g E0 A0 J t))| ≤
      3 * A0 * (((g : ℝ) ^ 3 * C) ^ 2 + 12 * ((g : ℝ) ^ 3 * C) + 18 + (g : ℝ) ^ 4 * C) / E0 ^ 3 := by
  have hpt : 0 < pt E0 t := by unfold pt; apply div_pos _ hE; linarith
  rw [← fedgeD_eq hE.ne' hA.ne' hpt.ne']
  refine taylor_step (fun s _ => hasDerivAt_fedge' hE.ne' s) (fun s _ => hasDerivAt_fedgeD hE.ne' s)
    fun s hs => ?_
  have hs0 : 0 ≤ s := le_trans ht hs.1
  have hsE : 3 * s ≤ E0 := by linarith [hs.2]
  refine abs_fedgeDD_le hE hA ?_ ?_ (rho_nonneg hA hJ0 hs0) (rhoD_nonneg hA hJ0 hs0) ?_
    (rhoDD_nonneg hA hJ0 hs0) ?_
  · unfold pt; apply div_nonneg _ hE.le; linarith
  · unfold pt; rw [div_le_one hE]; linarith
  · rw [show (g : ℝ) ^ 3 * C / E0 = (g : ℝ) ^ 3 * C / E0 from rfl]
    exact rhoD_le hE hA hC hJ0 hJ hs0 hsE
  · exact rhoDD_le hE hA hC hJ0 hJ hs0 hsE

end KSSS.Traj
