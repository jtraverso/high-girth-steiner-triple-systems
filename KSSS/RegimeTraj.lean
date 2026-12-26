/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Crude34

/-!
# §8: one-step increments of the trajectories and error thresholds

Explicit bounds for the increments `|Δf| + |Δe|` used as `Δ` in Freedman's inequality
(`theorem_8_4_explicit`, hypotheses `htrE`, `htrC`):

* `inv_pow_sub_le`: `1/y^n − 1/z^n ≤ n (z − y)/y^{n+1}` for `0 < y ≤ z` (tangent line);
* `powinv_inc_le`: `|K/p(t+1)^n − K/p(t)^n| ≤ 3BK/(E0 p_min^{B+1})` (`n ≤ B`, `p_min ≤ p(t+1)`);
* `fedge_inc_le`: `|Δf_edge| ≤ (9K_thr + 3K_edge)(A0/E0)/E0`;
* `fjc_inc_le`: `|Δf_{j,c}| ≤ (gK_1/r_0 + 3gK_1K_thr + K_tay)(A0/E0)^{j−3−c}/E0`.
-/

@[expose] public section

namespace KSSS.Traj

open Finset KSSS.Process

/-- Tangent-line bound for `x ↦ x^{−n}`. -/
theorem inv_pow_sub_le {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) (n : ℕ) :
    1 / y ^ n - 1 / z ^ n ≤ (n : ℝ) * (z - y) / y ^ (n + 1) := by
  have hz : 0 < z := lt_of_lt_of_le hy hyz
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(z - y) / z by
    have : -(z - y) / z ≥ -1 := by
      rw [ge_iff_le, le_div_iff₀ hz]; linarith
    linarith) n
  have h2 : 1 + -(z - y) / z = y / z := by field_simp; ring
  rw [h2, div_pow] at h1
  have hyn := pow_pos hy n
  have hzn := pow_pos hz n
  have e : 1 / z ^ n = (y ^ n / z ^ n) / y ^ n := by field_simp
  rw [e]
  have h3 : (1 + (n : ℝ) * (-(z - y) / z)) / y ^ n ≤ (y ^ n / z ^ n) / y ^ n :=
    div_le_div_of_nonneg_right h1 hyn.le
  have hn0 : 0 ≤ (n : ℝ) * (z - y) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
  have h4 : (n : ℝ) * (z - y) / (z * y ^ n) ≤ (n : ℝ) * (z - y) / y ^ (n + 1) := by
    rw [pow_succ]
    apply div_le_div_of_nonneg_left hn0 (by positivity)
    rw [mul_comm z]
    exact mul_le_mul_of_nonneg_left hyz hyn.le
  have e2 : (1 + (n : ℝ) * (-(z - y) / z)) / y ^ n = 1 / y ^ n - (n : ℝ) * (z - y) / (z * y ^ n) := by
    field_simp
    ring
  linarith

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

theorem pt_succ (hE : 0 < E0) (t : ℝ) : pt E0 (t + 1) = pt E0 t - 3 / E0 := by
  unfold pt; field_simp; ring

/-- **The increment of `K/p(t)^n`.** -/
theorem powinv_inc_le (hE : 0 < E0) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {t Pm : ℝ} (hPm : 0 < Pm)
    (hPm1 : Pm ≤ 1) (hP : Pm ≤ pt E0 (t + 1)) {B : ℕ} (hnB : n ≤ B) :
    |K / pt E0 (t + 1) ^ n - K / pt E0 t ^ n| ≤ 3 * B * K / (E0 * Pm ^ (B + 1)) := by
  have hps := pt_succ hE t
  have h3 : 0 < 3 / E0 := by positivity
  have hp1 : 0 < pt E0 (t + 1) := lt_of_lt_of_le hPm hP
  have hle : pt E0 (t + 1) ≤ pt E0 t := by rw [hps]; linarith
  have h := inv_pow_sub_le hp1 hle n
  have hd0 : 0 ≤ K / pt E0 (t + 1) ^ n - K / pt E0 t ^ n := by
    have : K / pt E0 t ^ n ≤ K / pt E0 (t + 1) ^ n :=
      div_le_div_of_nonneg_left hK (pow_pos hp1 n) (pow_le_pow_left₀ hp1.le hle n)
    linarith
  rw [abs_of_nonneg hd0]
  have e1 : K / pt E0 (t + 1) ^ n - K / pt E0 t ^ n =
      K * (1 / pt E0 (t + 1) ^ n - 1 / pt E0 t ^ n) := by ring
  rw [e1]
  have hdiff : pt E0 t - pt E0 (t + 1) = 3 / E0 := by rw [hps]; ring
  rw [hdiff] at h
  have hPmn : 1 / pt E0 (t + 1) ^ (n + 1) ≤ 1 / Pm ^ (B + 1) := by
    calc 1 / pt E0 (t + 1) ^ (n + 1) ≤ 1 / Pm ^ (n + 1) :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hPm _) (pow_le_pow_left₀ hPm.le hP _)
      _ ≤ 1 / Pm ^ (B + 1) :=
          div_le_div_of_nonneg_left zero_le_one (pow_pos hPm _)
            (pow_le_pow_of_le_one hPm.le hPm1 (by omega))
  have hnB' : (n : ℝ) ≤ B := by exact_mod_cast hnB
  calc K * (1 / pt E0 (t + 1) ^ n - 1 / pt E0 t ^ n)
      ≤ K * ((n : ℝ) * (3 / E0) / pt E0 (t + 1) ^ (n + 1)) := mul_le_mul_of_nonneg_left h hK
    _ = K * (n : ℝ) * (3 / E0) * (1 / pt E0 (t + 1) ^ (n + 1)) := by ring
    _ ≤ K * (B : ℝ) * (3 / E0) * (1 / Pm ^ (B + 1)) := by gcongr
    _ = 3 * B * K / (E0 * Pm ^ (B + 1)) := by field_simp

/-- **The increment of `f_edge`.** -/
theorem fedge_inc_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) (hE1 : 1 ≤ E0) :
    |fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t| ≤
      (9 * KSSS.Process.Kthr g C + 3 * KSSS.Process.Kedge g C) * (A0 / E0) / E0 := by
  have hstep := fedge_step hE hA hC hJ0 hJ ht htE
  have hP := pt_pos hE (show 3 * t < E0 by linarith)
  have hP1 := pt_le_one hE ht
  have hthr := fthreat_le hE hA hC hJ0 hJ ht (show 3 * t < E0 by linarith)
  have hfe := fedge_le_fthreat hE hA hJ0 ht (show 3 * t ≤ E0 by linarith)
  have hfe0 := fedge_nonneg (g := g) (J := J) hE hA t
  have hfup : fedge g E0 A0 J t ≤ 3 * (A0 / E0) * pt E0 t ^ 2 := by
    rw [fedge_eq]
    have := exp_neg_rho_le (g := g) (J := J) hA hJ0 ht
    have : 0 ≤ 3 * (A0 / E0) * pt E0 t ^ 2 := by positivity
    nlinarith
  have hKthr : (3 + (g : ℝ) ^ 3 * C / 3) = KSSS.Process.Kthr g C := rfl
  have hKe : ((g : ℝ) ^ 3 * C) ^ 2 + 12 * ((g : ℝ) ^ 3 * C) + 18 + (g : ℝ) ^ 4 * C =
      KSSS.Process.Kedge g C := rfl
  rw [hKe] at hstep
  rw [hKthr] at hthr
  have hK3 : 3 ≤ KSSS.Process.Kthr g C := KSSS.Process.Kthr_ge hC
  have hKe0 : 0 ≤ KSSS.Process.Kedge g C := by
    have := KSSS.Process.Kedge_ge (g := g) hC; linarith
  set f' := -3 / (E0 * pt E0 t) * (fthreat g E0 A0 J t - fedge g E0 A0 J t)
  have ha0 : 0 ≤ A0 / E0 := by positivity
  -- `|f'| ≤ 9 K_thr a / E0`
  have hf' : |f'| ≤ 9 * KSSS.Process.Kthr g C * (A0 / E0) / E0 := by
    have e : |f'| = 3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) / (E0 * pt E0 t) := by
      have h0 : 0 ≤ 3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) / (E0 * pt E0 t) := by
        apply div_nonneg _ (by positivity); linarith
      rw [show f' = -(3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) / (E0 * pt E0 t)) by
        simp only [f']; ring, abs_neg, abs_of_nonneg h0]
    rw [e, div_le_div_iff₀ (by positivity) hE]
    have h1 : fthreat g E0 A0 J t - fedge g E0 A0 J t ≤
        KSSS.Process.Kthr g C * (3 * (A0 / E0) * pt E0 t ^ 2) := by nlinarith
    have h2 : KSSS.Process.Kthr g C * (3 * (A0 / E0) * pt E0 t ^ 2) ≤
        KSSS.Process.Kthr g C * (3 * (A0 / E0) * pt E0 t) := by
      have : pt E0 t ^ 2 ≤ pt E0 t := by nlinarith
      have : 0 ≤ KSSS.Process.Kthr g C * (3 * (A0 / E0)) := by positivity
      nlinarith
    have h3 : 3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) * E0 ≤
        9 * KSSS.Process.Kthr g C * (A0 / E0) * pt E0 t * E0 := by nlinarith
    nlinarith
  have htay : 3 * A0 * KSSS.Process.Kedge g C / E0 ^ 3 ≤
      3 * KSSS.Process.Kedge g C * (A0 / E0) / E0 := by
    rw [show 3 * A0 * KSSS.Process.Kedge g C / E0 ^ 3 =
      3 * KSSS.Process.Kedge g C * (A0 / E0) / E0 / E0 by field_simp]
    exact div_le_self (by positivity) hE1
  have := abs_sub_abs_le_abs_sub (fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t) f'
  have e2 : (9 * KSSS.Process.Kthr g C + 3 * KSSS.Process.Kedge g C) * (A0 / E0) / E0 =
      9 * KSSS.Process.Kthr g C * (A0 / E0) / E0 + 3 * KSSS.Process.Kedge g C * (A0 / E0) / E0 := by
    ring
  rw [e2]
  linarith


/-- Plain-variable arithmetic of `fjc_inc_le`. -/
theorem fjc_inc_arith {Δ fprev f Fth fe p a E0 rl Kone Kthr Ktay G1 G2 gr T : ℝ} {m : ℕ}
    (hstep : |Δ - 3 * (G1 * fprev - G2 * f * Fth) / (E0 * p * fe)| ≤ T)
    (hT : T ≤ Ktay * a ^ m / E0) (hE : 0 < E0) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 0 < a)
    (hrl : 0 < rl) (hfe : 3 * a * p ^ 2 * rl ≤ fe) (hthr : Fth ≤ Kthr * fe) (hFth0 : 0 ≤ Fth)
    (hf0 : 0 ≤ f) (hfle : f ≤ Kone * a ^ m * p ^ (3 * m)) (hprev0 : 0 ≤ fprev)
    (hprev : fprev ≤ Kone * a ^ (m + 1) * p ^ (3 * (m + 1))) (hG1 : 0 ≤ G1) (hG1g : G1 ≤ gr)
    (hG2 : 0 ≤ G2) (hG2g : G2 ≤ gr) (hm : 1 ≤ m) (hKone : 0 ≤ Kone) (hKthr : 0 ≤ Kthr) :
    |Δ| ≤ (gr * Kone / rl + 3 * gr * Kone * Kthr + Ktay) * a ^ m / E0 := by
  have hg0 : 0 ≤ gr := le_trans hG1 hG1g
  have hfe0 : 0 < fe := lt_of_lt_of_le (by positivity) hfe
  have hden : 0 < E0 * p * fe := by positivity
  have hp3 : p ^ (3 * (m + 1)) ≤ p ^ 3 := pow_le_pow_of_le_one hp.le hp1 (by omega)
  have hp3m : p ^ (3 * m) ≤ p := by
    calc p ^ (3 * m) ≤ p ^ 1 := pow_le_pow_of_le_one hp.le hp1 (by omega)
      _ = p := pow_one p
  have hT1 : 3 * (G1 * fprev) / (E0 * p * fe) ≤ gr * Kone / rl * a ^ m / E0 := by
    rw [div_le_div_iff₀ hden hE]
    have h1 : G1 * fprev ≤ gr * (Kone * a ^ (m + 1) * p ^ 3) := by
      have h2 : fprev ≤ Kone * a ^ (m + 1) * p ^ 3 := by
        have : 0 ≤ Kone * a ^ (m + 1) := by positivity
        nlinarith
      exact mul_le_mul hG1g h2 hprev0 hg0
    have h3 : gr * Kone / rl * a ^ m * (E0 * p * (3 * a * p ^ 2 * rl)) =
        3 * (gr * (Kone * a ^ (m + 1) * p ^ 3)) * E0 := by
      field_simp; ring
    have h4 : gr * Kone / rl * a ^ m * (E0 * p * (3 * a * p ^ 2 * rl)) ≤
        gr * Kone / rl * a ^ m * (E0 * p * fe) := by
      have : 0 ≤ gr * Kone / rl * a ^ m * (E0 * p) := by positivity
      have := mul_le_mul_of_nonneg_left hfe this
      linarith
    nlinarith
  have hT2 : 3 * (G2 * f * Fth) / (E0 * p * fe) ≤ 3 * gr * Kone * Kthr * a ^ m / E0 := by
    rw [div_le_div_iff₀ hden hE]
    have h1 : G2 * f ≤ gr * (Kone * a ^ m * p) := by
      have h2 : f ≤ Kone * a ^ m * p := by
        have : 0 ≤ Kone * a ^ m := by positivity
        nlinarith
      exact mul_le_mul hG2g h2 hf0 hg0
    have h5 : G2 * f * Fth ≤ gr * (Kone * a ^ m * p) * (Kthr * fe) :=
      mul_le_mul h1 hthr hFth0 (by positivity)
    have e : 3 * (gr * (Kone * a ^ m * p) * (Kthr * fe)) * E0 =
        3 * gr * Kone * Kthr * a ^ m * (E0 * p * fe) := by ring
    nlinarith
  have n1 : 0 ≤ 3 * (G1 * fprev) / (E0 * p * fe) := by positivity
  have n2 : 0 ≤ 3 * (G2 * f * Fth) / (E0 * p * fe) := by positivity
  have eD : 3 * (G1 * fprev - G2 * f * Fth) / (E0 * p * fe) =
      3 * (G1 * fprev) / (E0 * p * fe) - 3 * (G2 * f * Fth) / (E0 * p * fe) := by ring
  rw [eD] at hstep
  have := abs_sub_abs_le_abs_sub Δ
    (3 * (G1 * fprev) / (E0 * p * fe) - 3 * (G2 * f * Fth) / (E0 * p * fe))
  have hDabs : |3 * (G1 * fprev) / (E0 * p * fe) - 3 * (G2 * f * Fth) / (E0 * p * fe)| ≤
      gr * Kone / rl * a ^ m / E0 + 3 * gr * Kone * Kthr * a ^ m / E0 := by
    rw [abs_le]; constructor <;> linarith
  have e2 : (gr * Kone / rl + 3 * gr * Kone * Kthr + Ktay) * a ^ m / E0 =
      gr * Kone / rl * a ^ m / E0 + 3 * gr * Kone * Kthr * a ^ m / E0 + Ktay * a ^ m / E0 := by
    ring
  rw [e2]
  linarith

/-- **The increment of `f_{j,c}`.** -/
theorem fjc_inc_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hcj : c + 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0)
    (hE1 : 1 ≤ E0) :
    |fjc g E0 A0 J j c (t + 1) - fjc g E0 A0 J j c t| ≤
      ((g : ℝ) * KSSS.Process.Kone g C / KSSS.Process.rlow g C +
        3 * (g : ℝ) * KSSS.Process.Kone g C * KSSS.Process.Kthr g C +
          KSSS.Process.Ktay g C j c) * (A0 / E0) ^ (j - 3 - c) / E0 := by
  have hstep := fjc_step_unified hE hA hC hJ0 hJ hcj hjg ht htE
  have ht3 : 3 * t < E0 := by linarith
  have hP := pt_pos hE ht3
  have hP1 := pt_le_one hE ht
  have hj : j ∈ Icc 4 g := mem_Icc.2 ⟨by omega, hjg⟩
  have ha0 : 0 < A0 / E0 := by positivity
  have hrl : 0 < KSSS.Process.rlow g C := Real.exp_pos _
  have hfe_lo : 3 * (A0 / E0) * pt E0 t ^ 2 * KSSS.Process.rlow g C ≤ fedge g E0 A0 J t := by
    rw [fedge_eq]
    have hr := exp_neg_rho_ge (g := g) (J := J) hE hA hC hJ0 hJ ht ht3.le
    have h0 : 0 ≤ 3 * (A0 / E0) * pt E0 t ^ 2 := by positivity
    exact mul_le_mul_of_nonneg_left hr h0
  have hthr := fthreat_le hE hA hC hJ0 hJ ht ht3
  have hFth0 : 0 ≤ fthreat g E0 A0 J t :=
    le_trans (fedge_nonneg hE hA t) (fedge_le_fthreat hE hA hJ0 ht ht3.le)
  have hf0 : 0 ≤ fjc g E0 A0 J j c t := fjc_nonneg hE hA hJ0 hj ht ht3.le
  have hfle := fjc_le hE hA hC hJ0 hJ hcj hjg ht ht3.le
  have hKone : 0 ≤ KSSS.Process.Kone g C := by
    unfold KSSS.Process.Kone; exact mul_nonneg (by positivity) hC
  have hKthr : 0 ≤ KSSS.Process.Kthr g C := by
    have := KSSS.Process.Kthr_ge (g := g) hC; linarith
  have hprev0 : 0 ≤ (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0) := by
    split_ifs
    · exact fjc_nonneg hE hA hJ0 hj ht ht3.le
    · exact le_rfl
  have hprev : (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0) ≤
      KSSS.Process.Kone g C * (A0 / E0) ^ (j - 3 - c + 1) * pt E0 t ^ (3 * (j - 3 - c + 1)) := by
    split_ifs with hc
    · have := fjc_le hE hA hC hJ0 hJ (c := c - 1) (by omega) hjg ht ht3.le
      rw [show j - 3 - (c - 1) = j - 3 - c + 1 by omega] at this
      exact this
    · positivity
  have hg1 : ((j - 2 - c : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : j - 2 - c ≤ g)
  have hg2 : ((j - 3 - c : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : j - 3 - c ≤ g)
  have hT : KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) *
      pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2 ≤
      KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) / E0 := by
    have hKtay : 0 ≤ KSSS.Process.Ktay g C j c := by
      unfold KSSS.Process.Ktay
      have : (0 : ℝ) ≤ (j : ℝ) - 2 := by
        have : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
        linarith
      have : 0 ≤ 9 + (g : ℝ) ^ 3 * C := by positivity
      have : 0 ≤ 27 + (g : ℝ) ^ 4 * C := by positivity
      positivity
    have h1 : pt E0 t ^ (3 * (j - 3 - c) - 2) ≤ 1 := pow_le_one₀ hP.le hP1
    calc KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c) - 2) /
          E0 ^ 2 ≤ KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) * 1 / E0 ^ 2 := by gcongr
      _ = KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) / E0 / E0 := by ring
      _ ≤ KSSS.Process.Ktay g C j c * (A0 / E0) ^ (j - 3 - c) / E0 :=
          div_le_self (by positivity) hE1
  exact fjc_inc_arith hstep hT hE hP hP1 ha0 hrl hfe_lo hthr hFth0 hf0 hfle hprev0 hprev
    (Nat.cast_nonneg _) hg1 (Nat.cast_nonneg _) hg2 (by omega) hKone hKthr

end KSSS.Traj
