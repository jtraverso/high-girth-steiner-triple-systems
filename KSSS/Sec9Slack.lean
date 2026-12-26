/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Arith

/-!
# §9, stage B: all numerical conditions, and the `n^β` regime

* `stageB_conds`: from the size facts of stage A (`p n² ≤ 4m`, `p² q n m ≤ 24a`, `a ≤ n³`) and
  nine slack inequalities, the hypotheses `hA1`–`hA3` of every round `r < g − 3` (with
  `D_r = DmB K γ p n r` and `p_{r+4} = B / n^{2(r+4)−6}`) and `hN2`–`hN5` of `out84_stageB`.
* `stageB_slack`: the slack inequalities (and `hN1`) hold in the regime of Prop. 9.6 for
  `n ≥ n₀`: `n^{−ν} ≤ p ≤ n^{−c₀}`, `q ≥ q₀`, `γ = n^ε`, `B = n^β`, `e = n^{−1/C}`, with
  `0 < 2ε ≤ min(β, c₀)`, `β ≤ 1`, `4ν ≤ β`, `16ν ≤ 1`, `C ≥ 8`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset

/-- The constant `δ` of the `hA2` slack. -/
noncomputable def δB (g : ℕ) : ℝ :=
  1 / (((g : ℝ) + 1) * (36 * 2 ^ (g + 1)) * (2 ^ g * (g.factorial : ℝ)))

theorem δB_pos (g : ℕ) : 0 < δB g := by
  unfold δB; have := g.factorial_pos; positivity

theorem δB_spec {g r : ℕ} (hr : r + 1 ≤ g) :
    ((r : ℝ) + 2) * δB g * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ)) ≤ 1 := by
  have h1 : ((r : ℝ) + 2) ≤ (g : ℝ) + 1 := by exact_mod_cast (by omega : r + 2 ≤ g + 1)
  have h2 : (2 : ℝ) ^ (r + 2) ≤ 2 ^ (g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3 : (2 : ℝ) ^ (r + 1) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hr
  have h4 : ((r + 1).factorial : ℝ) ≤ (g.factorial : ℝ) := by exact_mod_cast Nat.factorial_le hr
  have hD : 0 < ((g : ℝ) + 1) * (36 * 2 ^ (g + 1)) * (2 ^ g * (g.factorial : ℝ)) := by
    have := g.factorial_pos; positivity
  have hle : ((r : ℝ) + 2) * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ)) ≤
      ((g : ℝ) + 1) * (36 * 2 ^ (g + 1)) * (2 ^ g * (g.factorial : ℝ)) :=
    mul_le_mul (mul_le_mul h1 (by linarith) (by positivity) (by positivity))
      (mul_le_mul h3 h4 (by positivity) (by positivity)) (by positivity) (by positivity)
  calc ((r : ℝ) + 2) * δB g * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ))
      = (((r : ℝ) + 2) * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ))) /
          (((g : ℝ) + 1) * (36 * 2 ^ (g + 1)) * (2 ^ g * (g.factorial : ℝ))) := by
        unfold δB; ring
    _ ≤ 1 := by rw [div_le_one hD]; exact hle

/-- The second slack of `hA2`: `18 D_{r'} ≤ δ a^{r'+1}`. -/
theorem h2_slack {g r' an : ℕ} (hr : r' + 1 ≤ g) {n p q K γ δ : ℝ} (hn : 1 ≤ n) (hp : 0 < p)
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (ha96 : p ^ 3 * q * n ^ 3 ≤ 96 * an) (S2b : 18 * 96 ^ g * (K * γ) ≤ δ * q ^ g * n ^ 2) :
    18 * DmB K γ p n r' ≤ δ * (an : ℝ) ^ (r' + 1) := by
  have hn0 : 0 < n := by linarith
  have hKγ : 0 ≤ K * γ := mul_nonneg hK hγ
  have e1 : (96 : ℝ) ^ (r' + 1) ≤ 96 ^ g := pow_le_pow_right₀ (by norm_num) hr
  have e2 : q ^ g ≤ q ^ (r' + 1) := pow_le_pow_of_le_one hq0.le hq1 hr
  have e3 : n ^ 2 ≤ n ^ (2 * (r' + 1)) := pow_le_pow_right₀ hn (by omega)
  have hS : 18 * 96 ^ (r' + 1) * (K * γ) ≤ δ * q ^ (r' + 1) * n ^ (2 * (r' + 1)) := by
    calc 18 * 96 ^ (r' + 1) * (K * γ) ≤ 18 * 96 ^ g * (K * γ) := by gcongr
      _ ≤ δ * q ^ g * n ^ 2 := S2b
      _ ≤ δ * q ^ (r' + 1) * n ^ (2 * (r' + 1)) := by gcongr
  have hpow : (p ^ 3 * q * n ^ 3 / 96) ^ (r' + 1) ≤ (an : ℝ) ^ (r' + 1) :=
    pow_le_pow_left₀ (by positivity) (by linarith) _
  have hP : 0 ≤ p ^ (3 * (r' + 1)) * n ^ (r' + 1) := by positivity
  have h96 : (0 : ℝ) < 96 ^ (r' + 1) := by positivity
  refine le_of_mul_le_mul_right ?_ h96
  calc 18 * DmB K γ p n r' * 96 ^ (r' + 1)
      = (18 * 96 ^ (r' + 1) * (K * γ)) * (p ^ (3 * (r' + 1)) * n ^ (r' + 1)) := by
        unfold DmB; ring
    _ ≤ (δ * q ^ (r' + 1) * n ^ (2 * (r' + 1))) * (p ^ (3 * (r' + 1)) * n ^ (r' + 1)) :=
        mul_le_mul_of_nonneg_right hS hP
    _ = δ * (p ^ 3 * q * n ^ 3 / 96) ^ (r' + 1) * 96 ^ (r' + 1) := by
        rw [div_pow]; field_simp; ring
    _ ≤ δ * (an : ℝ) ^ (r' + 1) * 96 ^ (r' + 1) := by gcongr

/-- **All numerical conditions of stage B** from the size facts and nine slack inequalities. -/
theorem stageB_conds {g an : ℕ} (hg : 4 ≤ g) {n p q K γ C B Bm B2 e m : ℝ}
    (hn : 1 ≤ n) (hp0 : 0 < p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K)
    (hγ : 0 ≤ γ) (he : 0 ≤ e) (hm0 : 0 < m) (hm : p * n ^ 2 ≤ 4 * m)
    (h24 : p ^ 2 * q * n * m ≤ 24 * an) (ha3 : (an : ℝ) ≤ n ^ 3)
    (S0 : 72 * 2 ^ g * (g : ℝ) * 96 ≤ p ^ 3 * q * n ^ 3)
    (S2a : 576 ≤ δB g * (p ^ 3 * q * n))
    (S2b : 18 * 96 ^ g * (K * γ) ≤ δB g * q ^ g * n ^ 2)
    (S1 : 2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * (K * γ) ≤ q ^ g * B)
    (S3 : 9 * 24 ^ g * (K * γ) * p ≤ C * q ^ g)
    (S4 : 2 * (3 * Real.log n) ^ 2 * 24 ≤ e * (p ^ 2 * q * n)) (S4' : 24 ≤ p ^ 2 * q * n)
    (S5 : 24 * Bm ≤ p ^ 2 * q * n) (S6 : 4 * B2 ≤ p * n ^ 2) :
    (∀ r < g - 3, 72 * 2 ^ (r + 1) * (r + 1) ≤ an) ∧
    (∀ r < g - 3, (6 * n ^ 2 * (an : ℝ) ^ r +
        ∑ r' ∈ range r, 2 * (9 * DmB K γ p n r') * (an : ℝ) ^ (r - r') + DmB K γ p n r) *
        (36 * 2 ^ (r + 2)) ≤ ((an - 1).choose (r + 1) : ℝ)) ∧
    (∀ r < g - 3, 2 * 2 ^ (r + 2) * DmB K γ p n r / (an.choose (r + 1) : ℝ) ≤
        B / n ^ (2 * (r + 4) - 6)) ∧
    (∀ j ∈ Icc 4 g, 2 * Real.log an ^ 2 ≤ e * (an : ℝ) ^ (j - 3) / m ^ (j - 3)) ∧
    (∀ j ∈ Icc 4 g, (an : ℝ) * (9 * DmB K γ p n (j - 4)) ≤
        C * (an : ℝ) ^ (j - 2) / m ^ (j - 3)) ∧
    Bm * m ≤ an ∧ B2 ≤ m := by
  have hn0 : 0 < n := by linarith
  have hKγ : 0 ≤ K * γ := mul_nonneg hK hγ
  have ha96 : p ^ 3 * q * n ^ 3 ≤ 96 * an := by
    have := mul_le_mul_of_nonneg_left hm (le_of_lt (by positivity : 0 < p * q * n))
    nlinarith
  have hbig : 72 * 2 ^ g * (g : ℝ) ≤ an := by linarith
  have hA1 : ∀ r < g - 3, 72 * 2 ^ (r + 1) * (r + 1) ≤ an := by
    intro r hr
    have h2p : (2 : ℝ) ^ (r + 1) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
    have hr1 : (r : ℝ) + 1 ≤ g := by exact_mod_cast (by omega : r + 1 ≤ g)
    have := mul_le_mul h2p hr1 (by positivity) (by positivity)
    have hR : ((72 * 2 ^ (r + 1) * (r + 1) : ℕ) : ℝ) ≤ (an : ℝ) := by push_cast; nlinarith
    exact_mod_cast hR
  have han : ∀ r < g - 3, 2 * (r + 1) ≤ an := by
    intro r hr
    have h1 := hA1 r hr
    have h2 : 1 ≤ 2 ^ (r + 1) := Nat.one_le_two_pow
    nlinarith
  have hδ := δB_pos g
  refine ⟨hA1, fun r hr => ?_, fun r hr => ?_, fun j hj => ?_, fun j hj => ?_,
    hN4_num hm0.le h24 S5, hN5_num hm S6⟩
  · -- `hA2`
    refine hA2_num (δ := δB g) (fun r' => DmB_nonneg hK hγ hp0.le hn0.le r') (han r hr) ?_ ?_
      (δB_spec (g := g) (r := r) (by omega))
    · have h1 := mul_le_mul_of_nonneg_left ha96 hδ.le
      have h2 := mul_le_mul_of_nonneg_right S2a (sq_nonneg n)
      nlinarith
    · intro r' hr'
      exact h2_slack (g := g) (by omega) hn hp0 hq0 hq1 hK hγ hδ.le ha96 S2b
  · -- `hA3`
    rw [show 2 * (r + 4) - 6 = 2 * r + 2 by omega]
    refine hA3_num hn0 hp0 hq0 hK hγ (han r hr) ha96 ?_
    have hB : 0 ≤ B := by
      have : 0 ≤ q ^ g * B := le_trans (by positivity) S1
      exact nonneg_of_mul_nonneg_right this (by positivity)
    have e1 : (2 : ℝ) ^ (r + 3) ≤ 2 ^ (g + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    have e2 : ((r + 1).factorial : ℝ) ≤ (g.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_le (by omega)
    have e3 : (192 : ℝ) ^ (r + 1) ≤ 192 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
    have e4 : q ^ g ≤ q ^ (r + 1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
    calc 2 ^ (r + 3) * ((r + 1).factorial : ℝ) * 192 ^ (r + 1) * (K * γ)
        ≤ 2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * (K * γ) := by gcongr
      _ ≤ q ^ g * B := S1
      _ ≤ q ^ (r + 1) * B := mul_le_mul_of_nonneg_right e4 hB
  · -- `hN2`
    obtain ⟨h4, hjg⟩ := mem_Icc.1 hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 4 := ⟨j - 4, by omega⟩
    rw [show r + 4 - 3 = r + 1 by omega]
    have ha1 : (1 : ℝ) ≤ an := by
      have : (1 : ℝ) ≤ 72 * 2 ^ g * (g : ℝ) := by
        have : (1 : ℝ) ≤ 2 ^ g := one_le_pow₀ (by norm_num)
        have hg' : (4 : ℝ) ≤ g := by exact_mod_cast hg
        nlinarith
      linarith
    exact hN2_num hn ha1 ha3 hm0 he h24 S4' S4
  · -- `hN3`
    obtain ⟨h4, hjg⟩ := mem_Icc.1 hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 4 := ⟨j - 4, by omega⟩
    rw [show r + 4 - 3 = r + 1 by omega, show r + 4 - 2 = r + 2 by omega,
      show r + 4 - 4 = r by omega]
    refine hN3_num hn0.le hp0.le hp1 hq0 hK hγ (Nat.cast_nonneg _) hm0 h24 ?_
    have hC : 0 ≤ C := by
      have : 0 ≤ C * q ^ g := le_trans (by positivity) S3
      exact nonneg_of_mul_nonneg_left this (by positivity)
    have e1 : (24 : ℝ) ^ (r + 1) ≤ 24 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
    have e4 : q ^ g ≤ q ^ (r + 1) := pow_le_pow_of_le_one hq0.le hq1 (by omega)
    calc 9 * 24 ^ (r + 1) * (K * γ) * p ≤ 9 * 24 ^ g * (K * γ) * p := by gcongr
      _ ≤ C * q ^ g := S3
      _ ≤ C * q ^ (r + 1) := mul_le_mul_of_nonneg_left e4 hC

/-! ### The regime -/

/-- Eventually `M ≤ n^δ`. -/
theorem ev_rpow (M δ : ℝ) (hδ : 0 < δ) : ∃ n₀ : ℕ, ∀ n : ℝ, (n₀ : ℝ) ≤ n → M ≤ n ^ δ := by
  refine ⟨⌈(max M 1) ^ δ⁻¹⌉₊, fun n hn => ?_⟩
  have hM : (0 : ℝ) ≤ max M 1 := zero_le_one.trans (le_max_right _ _)
  have h0 : 0 ≤ (max M 1) ^ δ⁻¹ := Real.rpow_nonneg hM _
  have h1 : (max M 1) ^ δ⁻¹ ≤ n := (Nat.le_ceil _).trans hn
  calc M ≤ max M 1 := le_max_left _ _
    _ = ((max M 1) ^ δ⁻¹) ^ δ := (Real.rpow_inv_rpow hM hδ.ne').symm
    _ ≤ n ^ δ := Real.rpow_le_rpow h0 h1 hδ.le

theorem rpow_pow_eq {n a : ℝ} (hn : 0 ≤ n) (k : ℕ) : (n ^ a) ^ k = n ^ (a * k) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]

/-- `M / c ≤ x → M ≤ c · x` for `c > 0`. -/
theorem le_mul_of_div_le' {M c x : ℝ} (hc : 0 < c) (h : M / c ≤ x) : M ≤ c * x := by
  rw [div_le_iff₀ hc] at h; linarith

set_option maxHeartbeats 1000000 in
/-- **The slack inequalities in the regime of Prop. 9.6**, for `n ≥ n₀`. -/
theorem stageB_slack (g : ℕ) {K q₀ β ν c₀ ε C : ℝ} (hq₀ : 0 < q₀) (hK : 0 ≤ K) (hε : 0 < ε)
    (hεβ : 2 * ε ≤ β) (hβ1 : β ≤ 1) (hεc : 2 * ε ≤ c₀) (hν0 : 0 ≤ ν) (hνβ : 4 * ν ≤ β)
    (hν1 : 16 * ν ≤ 1) (hC : 8 ≤ C) :
    ∃ n₀ : ℕ, ∀ n p q : ℝ, (n₀ : ℝ) ≤ n → n ^ (-ν) ≤ p → p ≤ n ^ (-c₀) → q₀ ≤ q → q ≤ 1 →
      1 ≤ n ∧ 0 < p ∧ p ≤ 1 ∧
      72 * 2 ^ g * (g : ℝ) * 96 ≤ p ^ 3 * q * n ^ 3 ∧
      576 ≤ δB g * (p ^ 3 * q * n) ∧
      18 * 96 ^ g * (K * n ^ ε) ≤ δB g * q ^ g * n ^ 2 ∧
      2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * (K * n ^ ε) ≤ q ^ g * n ^ β ∧
      9 * 24 ^ g * (K * n ^ ε) * p ≤ C * q ^ g ∧
      2 * (3 * Real.log n) ^ 2 * 24 ≤ n ^ (-1 / C) * (p ^ 2 * q * n) ∧
      24 ≤ p ^ 2 * q * n ∧
      24 * n ^ (1 - β) ≤ p ^ 2 * q * n ∧
      4 * n ^ (2 - β) ≤ p * n ^ 2 ∧
      4 * n ^ (-(1 / 4 : ℝ)) ≤ n ^ (-1 / C) ∧
      n ^ (-(1 / 4 : ℝ)) ≤ 1 / 2 := by
  have hδ := δB_pos g
  have hq₀g : 0 < q₀ ^ g := by positivity
  have hC0 : 0 < C := by linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨n1, h1⟩ := ev_rpow (72 * 2 ^ g * (g : ℝ) * 96 / q₀) (1 / 2) (by norm_num)
  obtain ⟨n2, h2⟩ := ev_rpow (576 / (δB g * q₀)) (1 / 2) (by norm_num)
  obtain ⟨n3, h3⟩ := ev_rpow (18 * 96 ^ g * K / (δB g * q₀ ^ g)) (1 / 2) (by norm_num)
  obtain ⟨n4, h4⟩ := ev_rpow (24 / q₀) (1 / 2) (by norm_num)
  obtain ⟨n5, h5⟩ := ev_rpow (2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * K / q₀ ^ g) ε hε
  obtain ⟨n6, h6⟩ := ev_rpow (9 * 24 ^ g * K / (C * q₀ ^ g)) ε hε
  obtain ⟨n7, h7⟩ := ev_rpow (6912 / q₀) (1 / 4) (by norm_num)
  obtain ⟨n8, h8⟩ := ev_rpow 2 (1 / 4) (by norm_num)
  obtain ⟨n9, h9⟩ := ev_rpow (24 / q₀) (β / 2) (by linarith)
  obtain ⟨n10, h10⟩ := ev_rpow 4 (β / 2) (by linarith)
  obtain ⟨n11, h11⟩ := ev_rpow 4 (1 / 8) (by norm_num)
  refine ⟨n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + 1,
    fun n p q hn hpl hpu hq hq1 => ?_⟩
  have hle : ∀ i : ℕ, i ≤ n1 + n2 + n3 + n4 + n5 + n6 + n7 + n8 + n9 + n10 + n11 + 1 →
      (i : ℝ) ≤ n := fun i hi => le_trans (by exact_mod_cast hi) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hle 1 (by omega)
  have hn0 : 0 < n := by linarith
  have rmono : ∀ a b : ℝ, a ≤ b → n ^ a ≤ n ^ b := fun a b h =>
    Real.rpow_le_rpow_of_exponent_le hn1 h
  have rmul : ∀ a b : ℝ, n ^ a * n ^ b = n ^ (a + b) := fun a b => (Real.rpow_add hn0 a b).symm
  have rpos : ∀ a : ℝ, 0 < n ^ a := fun a => Real.rpow_pos_of_pos hn0 a
  have hp0 : 0 < p := lt_of_lt_of_le (rpos _) hpl
  have hp1 : p ≤ 1 := hpu.trans (Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith))
  have hq0 : 0 < q := lt_of_lt_of_le hq₀ hq
  -- `p³ ≥ n^{−3ν}`, `p² ≥ n^{−2ν}`
  have hp3 : n ^ (-(3 * ν)) ≤ p ^ 3 := by
    have := pow_le_pow_left₀ (rpos _).le hpl 3
    rw [rpow_pow_eq hn0.le] at this
    convert this using 2; push_cast; ring
  have hp2 : n ^ (-(2 * ν)) ≤ p ^ 2 := by
    have := pow_le_pow_left₀ (rpos _).le hpl 2
    rw [rpow_pow_eq hn0.le] at this
    convert this using 2; push_cast; ring
  have hn_one : n ^ (1 : ℝ) = n := Real.rpow_one n
  -- `p³ q n ≥ q₀ n^{1/2}`, `p² q n ≥ q₀ n^{1 − 2ν}`
  have P3 : q₀ * n ^ (1 / 2 : ℝ) ≤ p ^ 3 * q * n := by
    have e1 : n ^ (1 / 2 : ℝ) ≤ n ^ (-(3 * ν)) * n := by
      rw [← Real.rpow_add_one hn0.ne']; exact rmono _ _ (by linarith)
    calc q₀ * n ^ (1 / 2 : ℝ) ≤ q * (n ^ (-(3 * ν)) * n) :=
          mul_le_mul hq e1 (rpos _).le hq0.le
      _ ≤ q * (p ^ 3 * n) := by gcongr
      _ = p ^ 3 * q * n := by ring
  have P2 : q₀ * n ^ (1 - 2 * ν) ≤ p ^ 2 * q * n := by
    have e1 : n ^ (1 - 2 * ν) = n ^ (-(2 * ν)) * n := by
      rw [← Real.rpow_add_one hn0.ne']; congr 1; ring
    calc q₀ * n ^ (1 - 2 * ν) ≤ q * (n ^ (-(2 * ν)) * n) := by
          rw [e1]; exact mul_le_mul hq le_rfl (by positivity) hq0.le
      _ ≤ q * (p ^ 2 * n) := by gcongr
      _ = p ^ 2 * q * n := by ring
  have P2' : q₀ * n ^ (1 / 2 : ℝ) ≤ p ^ 2 * q * n :=
    le_trans (mul_le_mul_of_nonneg_left (rmono _ _ (by linarith)) hq₀.le) P2
  have hεn : n ^ ε ≤ n := by
    calc n ^ ε ≤ n ^ (1 : ℝ) := rmono _ _ (by linarith)
      _ = n := hn_one
  have hhalf : n ^ (1 / 2 : ℝ) ≤ n := by
    calc n ^ (1 / 2 : ℝ) ≤ n ^ (1 : ℝ) := rmono _ _ (by norm_num)
      _ = n := hn_one
  have hKe : 0 ≤ K * n ^ ε := mul_nonneg hK (rpos _).le
  refine ⟨hn1, hp0, hp1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- S0
    have a1 := le_mul_of_div_le' hq₀ (h1 n (hle _ (by omega)))
    have a2 : p ^ 3 * q * n ≤ p ^ 3 * q * n ^ 3 := by
      have : n ≤ n ^ 3 := le_self_pow₀ hn1 (by norm_num)
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  · -- S2a
    have a1 := le_mul_of_div_le' (by positivity) (h2 n (hle _ (by omega)))
    have a2 := mul_le_mul_of_nonneg_left P3 hδ.le
    nlinarith
  · -- S2b
    have a1 := le_mul_of_div_le' (by positivity) ((h3 n (hle _ (by omega))).trans hhalf)
    have hqg : q₀ ^ g ≤ q ^ g := pow_le_pow_left₀ hq₀.le hq g
    have b1 : 18 * 96 ^ g * (K * n ^ ε) ≤ 18 * 96 ^ g * K * n := by
      have := mul_le_mul_of_nonneg_left hεn (by positivity : (0 : ℝ) ≤ 18 * 96 ^ g * K)
      linarith
    have b2 : 18 * 96 ^ g * K * n ≤ δB g * q₀ ^ g * n * n :=
      mul_le_mul_of_nonneg_right (by linarith) hn0.le
    have b3 : δB g * q₀ ^ g * n * n ≤ δB g * q ^ g * n ^ 2 := by
      rw [sq, ← mul_assoc]; gcongr
    linarith
  · -- S1
    have a1 := le_mul_of_div_le' hq₀g (h5 n (hle _ (by omega)))
    have hqg : q₀ ^ g ≤ q ^ g := pow_le_pow_left₀ hq₀.le hq g
    have e1 : n ^ β = n ^ ε * n ^ (β - ε) := by rw [rmul]; congr 1; ring
    have e2 : n ^ ε ≤ n ^ (β - ε) := rmono _ _ (by linarith)
    calc 2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * (K * n ^ ε)
        = (2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * K) * n ^ ε := by ring
      _ ≤ (q₀ ^ g * n ^ ε) * n ^ ε := mul_le_mul_of_nonneg_right a1 (rpos _).le
      _ ≤ (q ^ g * n ^ ε) * n ^ (β - ε) := by gcongr
      _ = q ^ g * n ^ β := by rw [e1]; ring
  · -- S3
    have a1 := le_mul_of_div_le' (by positivity) (h6 n (hle _ (by omega)))
    have hqg : q₀ ^ g ≤ q ^ g := pow_le_pow_left₀ hq₀.le hq g
    have e1 : n ^ ε * p * n ^ ε ≤ 1 := by
      calc n ^ ε * p * n ^ ε = p * (n ^ ε * n ^ ε) := by ring
        _ ≤ n ^ (-c₀) * (n ^ ε * n ^ ε) := mul_le_mul_of_nonneg_right hpu (by positivity)
        _ = n ^ (-c₀ + (ε + ε)) := by rw [rmul, rmul]
        _ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith)
    have hM : 0 ≤ 9 * 24 ^ g * K := by positivity
    have b1 : 9 * 24 ^ g * (K * n ^ ε) * p * n ^ ε ≤ C * q₀ ^ g * n ^ ε := by
      calc 9 * 24 ^ g * (K * n ^ ε) * p * n ^ ε = (9 * 24 ^ g * K) * (n ^ ε * p * n ^ ε) := by
            ring
        _ ≤ (9 * 24 ^ g * K) * 1 := mul_le_mul_of_nonneg_left e1 hM
        _ ≤ C * q₀ ^ g * n ^ ε := by linarith
    have b2 : 9 * 24 ^ g * (K * n ^ ε) * p ≤ C * q₀ ^ g :=
      le_of_mul_le_mul_right (by linarith) (rpos ε)
    exact b2.trans (mul_le_mul_of_nonneg_left hqg hC0.le)
  · -- S4
    have a1 := le_mul_of_div_le' hq₀ (h7 n (hle _ (by omega)))
    have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn1
    have hl1 : Real.log n ≤ n ^ (1 / 4 : ℝ) / (1 / 4) := Real.log_le_rpow_div hn0.le (by norm_num)
    have hsq : (n ^ (1 / 4 : ℝ)) ^ 2 = n ^ (1 / 2 : ℝ) := by
      rw [rpow_pow_eq hn0.le]; norm_num
    have hl2 : (3 * Real.log n) ^ 2 ≤ 144 * n ^ (1 / 2 : ℝ) := by
      have : 3 * Real.log n ≤ 12 * n ^ (1 / 4 : ℝ) := by linarith
      have h' := pow_le_pow_left₀ (by positivity) this 2
      rw [mul_pow, mul_pow, hsq] at h'; nlinarith
    have e1 : n ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) ≤ n ^ (-1 / C) * n ^ (1 - 2 * ν) := by
      rw [rmul, rmul]
      refine rmono _ _ ?_
      have : 1 / C ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hC0 (by norm_num)]; linarith
      have h' : -1 / C = -(1 / C) := by ring
      rw [h']; linarith
    have b1 : q₀ * (n ^ (-1 / C) * n ^ (1 - 2 * ν)) ≤ n ^ (-1 / C) * (p ^ 2 * q * n) := by
      have := mul_le_mul_of_nonneg_left P2 (rpos (-1 / C)).le
      linarith
    have b2 : 6912 * n ^ (1 / 2 : ℝ) ≤ q₀ * (n ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ)) := by
      have := mul_le_mul_of_nonneg_left a1 (rpos (1 / 2 : ℝ)).le
      linarith
    have b3 := mul_le_mul_of_nonneg_left e1 hq₀.le
    nlinarith
  · -- S4'
    have a1 := le_mul_of_div_le' hq₀ (h4 n (hle _ (by omega)))
    linarith
  · -- S5
    have a1 := le_mul_of_div_le' hq₀ (h9 n (hle _ (by omega)))
    have e1 : n ^ (1 - 2 * ν) = n ^ (1 - β) * n ^ (β - 2 * ν) := by rw [rmul]; congr 1; ring
    have e2 : n ^ (β / 2) ≤ n ^ (β - 2 * ν) := rmono _ _ (by linarith)
    have b1 : 24 * n ^ (1 - β) ≤ q₀ * n ^ (1 - 2 * ν) := by
      rw [e1]
      have := mul_le_mul_of_nonneg_right (a1.trans (mul_le_mul_of_nonneg_left e2 hq₀.le))
        (rpos (1 - β)).le
      linarith
    linarith
  · -- S6
    have a1 := h10 n (hle _ (by omega))
    have e1 : n ^ (-ν) * n ^ 2 = n ^ (2 - β) * n ^ (β - ν) := by
      rw [← Real.rpow_natCast, rmul, rmul]; congr 1; push_cast; ring
    have e2 : n ^ (β / 2) ≤ n ^ (β - ν) := rmono _ _ (by linarith)
    have b1 : 4 * n ^ (2 - β) ≤ n ^ (-ν) * n ^ 2 := by
      rw [e1]
      have := mul_le_mul_of_nonneg_left (a1.trans e2) (rpos (2 - β)).le
      linarith
    have b2 : n ^ (-ν) * n ^ 2 ≤ p * n ^ 2 := mul_le_mul_of_nonneg_right hpl (by positivity)
    linarith
  · -- hN1
    have a1 := h11 n (hle _ (by omega))
    have e1 : n ^ (-1 / C) = n ^ (-(1 / 4 : ℝ)) * n ^ (1 / 4 - 1 / C) := by
      rw [rmul]; congr 1; ring
    have e2 : n ^ (1 / 8 : ℝ) ≤ n ^ (1 / 4 - 1 / C) := by
      refine rmono _ _ ?_
      have : 1 / C ≤ 1 / 8 := by
        rw [div_le_div_iff₀ hC0 (by norm_num)]; linarith
      linarith
    rw [e1]
    have := mul_le_mul_of_nonneg_left (a1.trans e2) (rpos (-(1 / 4 : ℝ))).le
    linarith
  · -- hN1'
    have a1 := h8 n (hle _ (by omega))
    rw [Real.rpow_neg hn0.le]
    rw [inv_le_comm₀ (rpos _) (by norm_num)]
    linarith

end KSSS.Sec9
