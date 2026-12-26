/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QTraj

/-!
# §8.4, Prop. 8.10(2): conditions (A), (B), (C) and the probabilistic core

For `Y_Q` (`YQ`) with `m = |V(Q)|`, `q = |Q|`, trajectory `f(t) = |U| p(t)^m e^{−qρ(t)}` and error
`ẽ(t) = e₀/p(t)^K`:

* `rate_near`: `|(𝒜 ∖ 𝒳_Q) ∩ K_u| = mF + q(F_thr − 3F) ± (δ(mF + q(F_thr + 3F)) + 3q + ovQ)`
  from the conclusion of Theorem 8.4 (`F = f_edge`, `F_thr = f_threat`);
* `drift2_arith`, `ext2_core`: (A), (B), (C) in plain variables;
* **`ext2_state`**: (A), (B), (C) at a good state;
* **`ext2_whp`**: on the conclusion of Theorem 8.4 and the crude bounds `CrudeQ` (pairs of
  configuration threats `≤ W`, one step removes `≤ 3 + qZ` vertices), `||Y_Q(t)| − f(t)| ≤ ẽ(t)` for
  every `t` with `3t ≤ (1 − p_min)|E|` and `Q ⊆ E(t)`, except with probability
  `2(L+1) exp(−λ²/(4C(λ + 2Ls)))`, `λ = e₀/2`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-! ### Arithmetic -/

/-- `x^{−n} − y^{−n} ≤ n(y − x)/x^{n+1}` for `0 < x ≤ y`. -/
theorem inv_pow_sub_le {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    1 / x ^ n - 1 / y ^ n ≤ (n : ℝ) * (y - x) / x ^ (n + 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  set r := x / y with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 := by rw [hr, div_le_one hy]; exact hxy
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 - r) by linarith) n
  rw [show (1 : ℝ) + -(1 - r) = r by ring] at hb
  have hxn : 0 < x ^ n := pow_pos hx n
  have e1 : 1 / x ^ n - 1 / y ^ n = (1 - r ^ n) / x ^ n := by
    rw [hr, div_pow]; field_simp
  rw [e1, div_le_div_iff₀ hxn (pow_pos hx _)]
  have h1 : 1 - r ^ n ≤ (n : ℝ) * (1 - r) := by nlinarith
  have h2 : (n : ℝ) * (1 - r) * x = (n : ℝ) * (y - x) * (x / y) := by
    rw [hr]; field_simp
  have h3 : (n : ℝ) * (y - x) * (x / y) ≤ (n : ℝ) * (y - x) := by
    have : x / y ≤ 1 := hr1
    have h0 : 0 ≤ (n : ℝ) * (y - x) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    nlinarith
  calc (1 - r ^ n) * x ^ (n + 1) = ((1 - r ^ n) * x) * x ^ n := by ring
    _ ≤ ((n : ℝ) * (1 - r) * x) * x ^ n := by
        gcongr
    _ ≤ ((n : ℝ) * (y - x)) * x ^ n := by rw [h2]; gcongr
    _ = (n : ℝ) * (y - x) * x ^ n := by ring

/-- **Condition (A) for `Y_Q`, plain variables.** -/
theorem drift2_arith {F E P δ a xq y u φ φ' et e0 D Λ err1 err2 c Ov Kr dE pmin q s : ℝ}
    (hF : 0 < F) (hE : 0 < E) (hPm : pmin ≤ P) (hpm : 0 < pmin) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (ha1 : (1 - δ) * F * (E * P / 3) ≤ a) (ha2 : a ≤ (1 + δ) * F * (E * P / 3))
    (hxq0 : 0 ≤ xq) (hxq : xq ≤ q * (1 + δ) * F)
    (hy0 : 0 ≤ y) (hyu : y ≤ u) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hyf : |y - u * φ| ≤ et)
    (het : e0 ≤ et) (hD : |D - y * (F * (E * P / 3) * Λ)| ≤ y * err1) (herr0 : 0 ≤ err1)
    (herr1 : err1 ≤ δ * F * c + Ov) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ c / (E * P))
    (hφ' : |φ' - φ * (1 - Λ)| ≤ φ * err2) (herr20 : 0 ≤ err2) (herr2 : err2 ≤ c / (E * P) ^ 2)
    (hc1 : 1 ≤ c) (hqc : q ≤ c) (hq0 : 0 ≤ q) (hK : 20 * c ≤ Kr) (hδu : δ * u ≤ e0)
    (hcu : c * u ≤ E * pmin * e0) (hOvb : 20 * u * Ov ≤ Kr * F * e0) (h15 : 15 * q ≤ E * pmin)
    (hdE : Kr * (3 / (E * P)) * et ≤ dE) (hs : s = 1 ∨ s = -1) :
    -s * D - (a - xq) * (s * (u * (φ' - φ)) + dE) ≤ 0 := by
  have hP : 0 < P := lt_of_lt_of_le hpm hPm
  have hEP : 0 < E * P := mul_pos hE hP
  have hEpm : 0 < E * pmin := mul_pos hE hpm
  have hEPm : E * pmin ≤ E * P := mul_le_mul_of_nonneg_left hPm hE.le
  have hu0 : 0 ≤ u := hy0.trans hyu
  have he00 : 0 ≤ e0 := le_trans (mul_nonneg hδ0 hu0) hδu
  have het0 : 0 ≤ et := he00.trans het
  have hc0 : 0 ≤ c := by linarith
  have hKr0 : 0 ≤ Kr := by linarith
  set Mr := F * (E * P / 3) * Λ with hMr
  have hMr0 : 0 ≤ Mr := by positivity
  have hMrc : Mr ≤ F * c / 3 := by
    have h1 : F * (E * P / 3) * Λ ≤ F * (E * P / 3) * (c / (E * P)) :=
      mul_le_mul_of_nonneg_left hΛ (by positivity)
    have h2 : F * (E * P / 3) * (c / (E * P)) = F * c / 3 := by field_simp
    linarith
  -- `a' ≥ F E P / 6`
  have ha' : F * (E * P) / 6 ≤ a - xq := by
    have h1 : δ * (F * (E * P / 3)) ≤ 1 / 4 * (F * (E * P / 3)) :=
      mul_le_mul_of_nonneg_right hδ (by positivity)
    have h2 : q * (1 + δ) * F ≤ 5 / 4 * q * F := by
      have := mul_le_mul_of_nonneg_left hδ (mul_nonneg hq0 hF.le)
      linarith
    have h3 : 5 / 4 * q * F ≤ F * (E * P) / 12 := by
      have := mul_le_mul_of_nonneg_left (h15.trans hEPm) hF.le
      linarith
    linarith
  have ha'0 : 0 ≤ a - xq := le_trans (by positivity) ha'
  have ha0 : 0 ≤ a := by linarith
  -- the budget
  have hdE0 : 0 ≤ dE := le_trans (by positivity) hdE
  have hbud : F * Kr * et / 2 ≤ (a - xq) * dE := by
    have h1 : F * (E * P) / 6 * (Kr * (3 / (E * P)) * et) ≤ (a - xq) * dE :=
      mul_le_mul ha' hdE (by positivity) ha'0
    have h2 : F * (E * P) / 6 * (Kr * (3 / (E * P)) * et) = F * Kr * et / 2 := by
      field_simp; ring
    linarith
  -- the increment of `f`
  set ρ1 := φ' - φ * (1 - Λ) with hρ1
  have hρ1b : |ρ1| ≤ err2 := hφ'.trans (mul_le_of_le_one_left herr20 hφ1)
  have hfinc : u * (φ' - φ) = -(u * φ * Λ) + u * ρ1 := by rw [hρ1]; ring
  have huρ : |u * ρ1| ≤ u * err2 := by rw [abs_mul, abs_of_nonneg hu0]; exact mul_le_mul_of_nonneg_left hρ1b hu0
  -- the five error terms
  have T1 : Mr * et ≤ F * c / 3 * et := mul_le_mul_of_nonneg_right hMrc het0
  have T2 : δ * Mr * u ≤ F * c / 3 * et := by
    have h1 : δ * Mr * u = Mr * (δ * u) := by ring
    have h2 : Mr * (δ * u) ≤ F * c / 3 * e0 := mul_le_mul hMrc hδu (by positivity) (by positivity)
    have h3 : F * c / 3 * e0 ≤ F * c / 3 * et := mul_le_mul_of_nonneg_left het (by positivity)
    linarith
  have hcuE : c * u / (E * P) ≤ e0 := by
    rw [div_le_iff₀ hEP]
    calc c * u ≤ E * pmin * e0 := hcu
      _ ≤ E * P * e0 := mul_le_mul_of_nonneg_right hEPm he00
      _ = e0 * (E * P) := by ring
  have T3 : 2 * q * F * Λ * u ≤ 2 * c * F * et := by
    have h1 : q * Λ * u ≤ c * (c / (E * P)) * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul hqc hΛ hΛ0 hc0) hu0
    have h2 : c * (c / (E * P)) * u = c * (c * u / (E * P)) := by ring
    have h3 : c * (c * u / (E * P)) ≤ c * e0 := mul_le_mul_of_nonneg_left hcuE hc0
    have h4 : 2 * q * F * Λ * u = 2 * F * (q * Λ * u) := by ring
    have h5 : 2 * F * (q * Λ * u) ≤ 2 * F * (c * e0) := by
      have := h1.trans (le_of_eq h2) |>.trans h3
      exact mul_le_mul_of_nonneg_left this (by positivity)
    have h6 : 2 * F * (c * e0) ≤ 2 * c * F * et := by
      have : 2 * F * (c * e0) = 2 * c * F * e0 := by ring
      rw [this]; exact mul_le_mul_of_nonneg_left het (by positivity)
    linarith
  have T4 : u * err1 ≤ F * c * et + Kr * F * et / 20 := by
    have h1 : u * err1 ≤ u * (δ * F * c + Ov) := mul_le_mul_of_nonneg_left herr1 hu0
    have h2 : u * (δ * F * c) = F * c * (δ * u) := by ring
    have h3 : F * c * (δ * u) ≤ F * c * et :=
      mul_le_mul_of_nonneg_left (hδu.trans het) (by positivity)
    have h4 : u * Ov ≤ Kr * F * e0 / 20 := by linarith
    have h5 : Kr * F * e0 / 20 ≤ Kr * F * et / 20 := by
      have hKr : 0 ≤ Kr := by linarith
      have := mul_le_mul_of_nonneg_left het (show 0 ≤ Kr * F by positivity)
      linarith
    linarith
  have T5 : a * u * err2 ≤ F * et := by
    have h1 : a * u * err2 ≤ ((1 + δ) * F * (E * P / 3)) * u * (c / (E * P) ^ 2) := by
      have := mul_le_mul ha2 (le_refl u) hu0 (by positivity)
      exact mul_le_mul this herr2 herr20 (by positivity)
    have h2 : ((1 + δ) * F * (E * P / 3)) * u * (c / (E * P) ^ 2) =
        (1 + δ) / 3 * F * (c * u / (E * P)) := by field_simp
    have h3 : (1 + δ) / 3 * F * (c * u / (E * P)) ≤ 1 * F * e0 := by
      have : (1 + δ) / 3 ≤ 1 := by linarith
      exact mul_le_mul (mul_le_mul_of_nonneg_right this hF.le) hcuE (by positivity) (by positivity)
    have h4 : F * e0 ≤ F * et := mul_le_mul_of_nonneg_left het hF.le
    linarith
  have hsum : Mr * et + δ * Mr * u + 2 * q * F * Λ * u + u * err1 + a * u * err2 ≤
      F * Kr * et / 2 := by
    have hc5 : 5 * c * (F * et) ≤ Kr / 4 * (F * et) :=
      mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have hc' : F * c * et = c * (F * et) := by ring
    have hFe : F * et ≤ c * (F * et) := le_mul_of_one_le_left (by positivity) hc1
    have hKFe : 0 ≤ Kr * (F * et) := by positivity
    linarith
  -- the two signs
  have hDl := (abs_le.1 hD).1
  have hDu := (abs_le.1 hD).2
  have hyerr : y * err1 ≤ u * err1 := mul_le_mul_of_nonneg_right hyu herr0
  have hyf1 := (abs_le.1 hyf).1
  have hyf2 := (abs_le.1 hyf).2
  have huφΛ : 0 ≤ u * φ * Λ := by positivity
  have hρl := (abs_le.1 huρ).1
  have hρu := (abs_le.1 huρ).2
  rcases hs with rfl | rfl
  · -- `s = 1`
    have k1 : (a - xq) * (u * φ * Λ) ≤ (1 + δ) * Mr * (u * φ) := by
      have h1 : (a - xq) * (u * φ * Λ) ≤ a * (u * φ * Λ) :=
        mul_le_mul_of_nonneg_right (by linarith) huφΛ
      have h2 : a * (u * φ * Λ) ≤ ((1 + δ) * F * (E * P / 3)) * (u * φ * Λ) :=
        mul_le_mul_of_nonneg_right ha2 huφΛ
      have h3 : ((1 + δ) * F * (E * P / 3)) * (u * φ * Λ) = (1 + δ) * Mr * (u * φ) := by
        rw [hMr]; ring
      linarith
    have k2 : (a - xq) * (u * ρ1) ≥ -(a * (u * err2)) := by
      have h1 : -((a - xq) * (u * err2)) ≤ (a - xq) * (u * ρ1) := by
        have := mul_le_mul_of_nonneg_left hρl ha'0; linarith
      have h2 : (a - xq) * (u * err2) ≤ a * (u * err2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have k3 : Mr * (u * φ - y) ≤ Mr * et := mul_le_mul_of_nonneg_left (by linarith) hMr0
    have k4 : δ * Mr * (u * φ) ≤ δ * Mr * u :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu0 hφ1) (by positivity)
    have e1 : -1 * D - (a - xq) * (1 * (u * (φ' - φ)) + dE) =
        -D + (a - xq) * (u * φ * Λ) - (a - xq) * (u * ρ1) - (a - xq) * dE := by
      rw [hfinc]; ring
    rw [e1]
    have e2 : (1 + δ) * Mr * (u * φ) = Mr * (u * φ) + δ * Mr * (u * φ) := by ring
    have hT3 : 0 ≤ 2 * q * F * Λ * u := by positivity
    linarith
  · -- `s = −1`
    have k1 : (1 - δ) * Mr * (u * φ) - 2 * q * F * Λ * u ≤ (a - xq) * (u * φ * Λ) := by
      have h1 : ((1 - δ) * F * (E * P / 3) - q * (1 + δ) * F) * (u * φ * Λ) ≤
          (a - xq) * (u * φ * Λ) := mul_le_mul_of_nonneg_right (by linarith) huφΛ
      have h2 : ((1 - δ) * F * (E * P / 3) - q * (1 + δ) * F) * (u * φ * Λ) =
          (1 - δ) * Mr * (u * φ) - q * (1 + δ) * F * Λ * (u * φ) := by rw [hMr]; ring
      have h3 : q * (1 + δ) * F * Λ * (u * φ) ≤ 2 * q * F * Λ * u := by
        have h4 : (1 + δ) * (u * φ) ≤ 2 * u := by
          have k1 := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith) (mul_nonneg hu0 hφ0)
          have k2 := mul_le_of_le_one_right hu0 hφ1
          linarith
        have h5 : 0 ≤ q * F * Λ := by positivity
        have := mul_le_mul_of_nonneg_left h4 h5
        linarith
      linarith
    have k2 : (a - xq) * (u * ρ1) ≤ a * (u * err2) := by
      have h1 : (a - xq) * (u * ρ1) ≤ (a - xq) * (u * err2) := mul_le_mul_of_nonneg_left hρu ha'0
      have h2 : (a - xq) * (u * err2) ≤ a * (u * err2) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have k3 : Mr * (y - u * φ) ≤ Mr * et := mul_le_mul_of_nonneg_left (by linarith) hMr0
    have k4 : δ * Mr * (u * φ) ≤ δ * Mr * u :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hu0 hφ1) (by positivity)
    have e1 : -(-1) * D - (a - xq) * (-1 * (u * (φ' - φ)) + dE) =
        D - (a - xq) * (u * φ * Λ) + (a - xq) * (u * ρ1) - (a - xq) * dE := by
      rw [hfinc]; ring
    rw [e1]
    have e2 : (1 - δ) * Mr * (u * φ) = Mr * (u * φ) - δ * Mr * (u * φ) := by ring
    linarith

end KSSS.Process
