/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9NumA

/-!
# §9: the parameter regime of Prop. 9.6, the numerical hypotheses

**`regN_of`**: `RegN` for `r = n^{−θ}`, `γ_s = n^e`, `γ = 4e`, `ξ' = δ = n^{−e}`, `ξ₁ = 2ξ + 2n^{−e}`,
`w₀ = ⌊rpm/4⌋`, `c = ⌊r²s₀/8⌋`, from the basic inequalities `RegD`, the bounds of the constants by `D`, the lower
bound `n^{3e} ≤ p⁴|U_i|` for the smaller sets of the vortex, and the four conditions on the errors
(`hεW`, `hh`, `hbε`, `hfin`), which are treated in `Sec9NumC`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `2^a D^b x ≤ 1` from `D^{40} x ≤ 1`, `a + b ≤ 40`. -/
theorem dsm {D x : ℝ} (hD : 2 ≤ D) (hx : 0 ≤ x) (h : D ^ 40 * x ≤ 1) {a b : ℕ} (hab : a + b ≤ 40) :
    2 ^ a * D ^ b * x ≤ 1 := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hx) h
  calc (2 : ℝ) ^ a * D ^ b ≤ D ^ a * D ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hD a) (by positivity)
    _ = D ^ (a + b) := (pow_add _ _ _).symm
    _ ≤ D ^ 40 := pow_le_pow_right₀ (by linarith) hab

/-- `2^a D^b x ≤ y` from `D^{20} x ≤ y`, `a + b ≤ 20`. -/
theorem dsm' {D x y : ℝ} (hD : 2 ≤ D) (hx : 0 ≤ x) (h : D ^ 20 * x ≤ y) {a b : ℕ} (hab : a + b ≤ 20) :
    2 ^ a * D ^ b * x ≤ y := by
  refine le_trans (mul_le_mul_of_nonneg_right ?_ hx) h
  calc (2 : ℝ) ^ a * D ^ b ≤ D ^ a * D ^ b :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hD a) (by positivity)
    _ = D ^ (a + b) := (pow_add _ _ _).symm
    _ ≤ D ^ 20 := pow_le_pow_right₀ (by linarith) hab

/-- The deletion degree is at most `ξ₅ w₀^γ`: arithmetic. -/
theorem ddel_arith {D W sp thA Wm p L ξ5 w : ℝ} (hD : 2 ≤ D) (hW : D ^ 60 ≤ W) (hsp : 0 ≤ sp)
    (hthA : 0 ≤ thA) (hWm : 0 ≤ Wm) (hp : 0 < p) (hp1 : p ≤ 1)
    (h1 : D ^ 40 * W ^ 3 * (sp * thA) ≤ 8 * p ^ 4) (h2 : sp * Wm * p ≤ 16 * D * W ^ 4)
    (hL : L ≤ 2 * W * D) (hξ : 1 ≤ D * ξ5) (hw : W ^ 2 ≤ w) :
    2 * W * max (sp * (sp * thA) * Wm) 1 + L ≤ ξ5 * w := by
  have hD0 : 0 < D := by linarith
  have hW1 : 1 ≤ W := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ D)).trans hW
  have hW0 : 0 < W := by linarith
  set X := sp * (sp * thA) * Wm with hX
  -- `D^{30} X ≤ W`
  have hX0 : 0 ≤ X := by positivity
  have h3 : D ^ 40 * W ^ 3 * X * p ≤ 8 * p ^ 4 * (16 * D * W ^ 4) := by
    have e : D ^ 40 * W ^ 3 * X * p = (D ^ 40 * W ^ 3 * (sp * thA)) * (sp * Wm * p) := by
      rw [hX]; ring
    rw [e]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h4 : D ^ 39 * X ≤ 128 * W := by
    have e1 : D ^ 40 * W ^ 3 * X * p = (D * W ^ 3 * p) * (D ^ 39 * X) := by ring
    have e2 : 8 * p ^ 4 * (16 * D * W ^ 4) = (D * W ^ 3 * p) * (128 * p ^ 3 * W) := by ring
    rw [e1, e2] at h3
    have h5 := le_of_mul_le_mul_left h3 (by positivity)
    have h6 : p ^ 3 ≤ 1 := pow_le_one₀ hp.le hp1
    nlinarith only [h5, h6, hW0]
  have h128 : (128 : ℝ) ≤ D ^ 7 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hD 7
    norm_num at this; exact this
  have h5 : D ^ 32 * X ≤ W := by
    have e1 : D ^ 39 * X = D ^ 7 * (D ^ 32 * X) := by ring
    rw [e1] at h4
    have h6 : 128 * (D ^ 32 * X) ≤ D ^ 7 * (D ^ 32 * X) :=
      mul_le_mul_of_nonneg_right h128 (by positivity)
    linarith
  have h32 : (32 : ℝ) ≤ D ^ 5 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hD 5
    norm_num at this; exact this
  have h6 : 32 * D * X ≤ W := by
    refine le_trans ?_ h5
    refine mul_le_mul_of_nonneg_right ?_ hX0
    calc 32 * D ≤ D ^ 5 * D := mul_le_mul_of_nonneg_right h32 hD0.le
      _ = D ^ 6 := by ring
      _ ≤ D ^ 32 := pow_le_pow_right₀ (by linarith) (by norm_num)
  -- `D^2` against `W`
  have h7 : 32 * D ^ 2 ≤ W := by
    refine le_trans ?_ hW
    calc 32 * D ^ 2 ≤ D ^ 5 * D ^ 2 := mul_le_mul_of_nonneg_right h32 (by positivity)
      _ = D ^ 7 := by ring
      _ ≤ D ^ 60 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hmax : max X 1 ≤ X + 1 := max_le (by linarith) (by linarith)
  have h8 : D * (2 * W * max X 1 + L) ≤ W ^ 2 := by
    have a1 : D * (2 * W * max X 1) ≤ D * (2 * W * (X + 1)) := by gcongr
    have a2 : D * L ≤ D * (2 * W * D) := mul_le_mul_of_nonneg_left hL hD0.le
    have a3 : D * (2 * W * (X + 1)) + D * (2 * W * D) =
        W * (2 * (D * X) + 2 * D + 2 * D ^ 2) := by ring
    have a4 : 2 * (D * X) + 2 * D + 2 * D ^ 2 ≤ W := by nlinarith only [h6, h7, hD, hW0]
    calc D * (2 * W * max X 1 + L) = D * (2 * W * max X 1) + D * L := by ring
      _ ≤ W * (2 * (D * X) + 2 * D + 2 * D ^ 2) := by linarith
      _ ≤ W * W := mul_le_mul_of_nonneg_left a4 hW0.le
      _ = W ^ 2 := by ring
  have h9 : W ^ 2 ≤ D * (ξ5 * w) := by
    have a1 : W ^ 2 * 1 ≤ w * (D * ξ5) := mul_le_mul hw hξ zero_le_one ((by positivity : (0:ℝ) ≤ W ^ 2).trans hw)
    calc W ^ 2 = W ^ 2 * 1 := (mul_one _).symm
      _ ≤ w * (D * ξ5) := a1
      _ = D * (ξ5 * w) := by ring
  exact le_of_mul_le_mul_left (h8.trans h9) hD0

set_option maxHeartbeats 16000000 in
/-- **The numerical hypotheses of the iteration step.** -/
theorem regN_of {U : ℕ → Finset V} {k ℓ g : ℕ} {σ β θ ρ ν e c₀ p q q₀ D ξ K8 Cw b h9 η y ξ5 ε : ℝ}
    {s n5 : ℕ} (hg : 4 ≤ g) (hE : RegE g σ β θ ρ ν e c₀)
    (h : RegD ((U k).card : ℝ) ((U (k + 1)).card : ℝ) p q q₀ D ρ ν e c₀)
    (hK80 : 0 ≤ K8) (hK8 : K8 ≤ D) (hy : 1 ≤ y) (hCw : 0 ≤ Cw)
    (hξ5 : 0 < ξ5) (hξ5D : 1 / ξ5 ≤ D) (hn5 : (n5 : ℝ) ≤ D) (hξ0 : 0 ≤ ξ) (hξ : 64 * D * ξ ≤ 1)
    (hL1 : ∑ j ∈ Icc 4 g, (2 * Kc Cw (max 1 (24 * K8 / q₀))) ^ j *
      (((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y) ≤ D)
    (hL2 : ∑ j ∈ Icc 4 g, (2 * Kc Cw (max 1 (24 * K8 / q₀))) ^ (6 * j) *
      (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y) ≤ D)
    (hL3 : ∑ j ∈ Icc 4 g, (2 * Co Cw (max 1 (24 * K8 / q₀))) ^ (4 + j) *
      (4 ^ j * ((j : ℝ) + 1) ^ ℓ * y) ≤ D)
    (hlev : ∀ i, k + 1 ≤ i → i ≤ ℓ → (((U k).card : ℝ) ^ e) ^ 3 ≤ p ^ 4 * (U i).card)
    (hyz2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      ((U i).card : ℝ) ^ β ≤ y * p ^ (4 + 1) * (U i').card)
    (hb : 0 ≤ b) (hη : 0 ≤ η) (hh90 : 0 ≤ h9) (hs1 : 1 ≤ s) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεW : ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * g) ≤ 1)
    (hh : h9 ≤ ε ^ s)
    (hbε : ∀ m ≤ 6 * g * s, (2 * Co Cw (max 1 (24 * K8 / q₀))) ^ m * (b + h9 + b * h9 + η) ≤ ε ^ m)
    (hfin : 4 * η + (12 + 16 * (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ 12 *
      (Real.exp (-((((U k).card : ℝ) ^ (-θ) * p ^ 3 * q ^ 2 * (U (k + 1)).card / (64 * D)) ^ 2 /
          (2 * (((U k).card : ℝ) ^ (-θ) * (U (k + 1)).card +
            ((U k).card : ℝ) ^ (-θ) * p ^ 3 * q ^ 2 * (U (k + 1)).card / (64 * D))))) +
        Real.exp (-((((U k).card : ℝ) ^ (-θ)) ^ 3 * ((1 - ξ) * (p ^ 2 * q * (U (k + 1)).card)) / 20)) +
        Real.exp (-((⌊((U k).card : ℝ) ^ (-θ) * p * (U (k + 1)).card / 4⌋₊ : ℝ) ^ (4 * e) / 240)) +
        tailS g s (((U k).card : ℝ) ^ e)) ≤ ((U k).card : ℝ) ^ (-e)) :
    RegN U k ℓ g p q ξ (((U k).card : ℝ) ^ (-e)) (2 * ξ + 2 * ((U k).card : ℝ) ^ (-e))
      (((U k).card : ℝ) ^ (-e)) (((U k).card : ℝ) ^ (-θ)) β σ K8 Cw b h9 η y (((U k).card : ℝ) ^ e)
      (4 * e) ξ5 ε ((1 - ξ) * (p ^ 2 * q * (U (k + 1)).card))
      (((U k).card : ℝ) ^ (-θ) * p ^ 3 * q ^ 2 * (U (k + 1)).card / (64 * D))
      (spP (p * q) (4 * e) ⌊((U k).card : ℝ) ^ (-θ) * p * (U (k + 1)).card / 4⌋₊)
      (8 * D * ((U k).card : ℝ) ^ (4 * e)) (max 1 (24 * K8 / q₀))
      (2 * (((U k).card : ℝ) ^ (-θ) * p * (U (k + 1)).card)) (24 * K8 / (p ^ 2 * q * (U k).card))
      (K8 * ((U k).card : ℝ) ^ (-σ))
      ⌊(((U k).card : ℝ) ^ (-θ)) ^ 2 * ((1 - ξ) * (p ^ 2 * q * (U (k + 1)).card)) / 8⌋₊
      ⌊((U k).card : ℝ) ^ (-θ) * p * (U (k + 1)).card / 4⌋₊ s n5 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have hn1 := h.hn
  have hD := h.hD
  have hD0 : 0 < D := by linarith
  have hc₀ : 0 ≤ c₀ := by linarith [hE.hec, hE.he0]
  have hp := h.p0
  have hp1 := h.p1 hc₀
  have hq := h.q0
  have hq1 := h.hq1
  have hm := h.m0
  have hDq := h.Dq
  -- the facts of `Sec9NumA`
  have f1 := rpm_ge hE hg h
  have f2 := thU_mono hE hg h hK80 hK8
  have f3 := agrn_le hE hg h
  have f4 := np_le hE h
  have f5 := rrn_ge hE hg h
  have l22 := h.low θ 2 2
  have l23 := h.low θ 2 3
  have l12 := h.low θ 1 2
  have l02 := h.low θ 0 2
  have l01 := h.low θ 0 1
  have a22 := h.absorb (k := 21) (by norm_num) (a := 0)
    (b := 1 - ρ - (2 : ℕ) * θ - (2 : ℕ) * ν) (by push_cast; linarith)
  have a02 := h.absorb (k := 21) (by norm_num) (a := 0)
    (b := 1 - ρ - (0 : ℕ) * θ - (2 : ℕ) * ν) (by push_cast; linarith)
  have a01 := h.absorb (k := 21) (by norm_num) (a := 0)
    (b := 1 - ρ - (0 : ℕ) * θ - (1 : ℕ) * ν) (by push_cast; linarith)
  have a23 := h.absorb (k := 1) (by norm_num) (a := β)
    (b := 1 - ρ - (2 : ℕ) * θ - (3 : ℕ) * ν) (by push_cast; linarith)
  have a12 := h.absorb (k := 10) (by norm_num) (a := 4 * e)
    (b := 1 - ρ - (1 : ℕ) * θ - (2 : ℕ) * ν) (by push_cast; linarith [hE.he0])
  have a12' := h.absorb (k := 10) (by norm_num) (a := 1 + 4 * e)
    (b := 2 * θ + (1 - ρ - (1 : ℕ) * θ - (2 : ℕ) * ν)) (by
      push_cast; linarith [hE.hρ, hE.hν, hE.heθ, hE.hθ0])
  have aρ := h.absorb (k := 10) (by norm_num) (a := 1 - ρ) (b := 1) (by linarith [hE.heρ])
  have aσ := h.absorb (k := 1) (by norm_num) (a := -σ) (b := -θ) (by
    linarith [hE.hβσ, hE.heθ, hE.hθ0])
  -- abbreviations
  set n : ℝ := ((U k).card : ℝ) with hnd
  set m : ℝ := ((U (k + 1)).card : ℝ) with hmd
  set r : ℝ := n ^ (-θ) with hrd
  set W : ℝ := n ^ e with hWd
  have hr : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by linarith [hE.hθ0])
  have hW60 : D ^ 60 ≤ W := h.hDn
  have hW1 : 1 ≤ W := (one_le_pow₀ (by linarith : (1 : ℝ) ≤ D)).trans hW60
  have hW0 : 0 < W := by linarith
  have hW4 : n ^ (4 * e) = W ^ 4 := by
    rw [hWd, ← Real.rpow_mul_natCast hn0.le]; congr 1; push_cast; ring
  have hWinv : n ^ (-e) = W⁻¹ := by rw [hWd, Real.rpow_neg hn0.le]
  have hmn : m ≤ n := h.hm2.trans (by
    calc n ^ (1 - ρ) ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.hρ0])
      _ = n := Real.rpow_one n)
  set Q : ℝ := max 1 (24 * K8 / q₀) with hQd
  have hQ1 : 1 ≤ Q := le_max_left _ _
  set a2 : ℝ := K8 * n ^ (-σ) with ha2d
  set thu : ℝ := 2 * W * max (a2 * n) 1 with hthu
  have hthU : thU U k W a2 = thu := rfl
  have hmax1 : 1 ≤ max (a2 * n) 1 := le_max_right _ _
  have hthu0 : 0 ≤ thu := by positivity
  have hnσ : 0 ≤ n ^ (-σ) := Real.rpow_nonneg hn0.le _
  have ha20 : 0 ≤ a2 := mul_nonneg hK80 hnσ
  have ha2n : a2 * n ≤ thu := by
    have h1 : a2 * n ≤ max (a2 * n) 1 := le_max_left _ _
    rw [hthu]; nlinarith only [h1, hW1, hmax1]
  have ha2r : a2 ≤ r := by
    refine le_trans ?_ aσ
    rw [pow_one]; exact mul_le_mul_of_nonneg_right hK8 hnσ
  set X : ℝ := r * p * m with hXd
  have hn12 : 1 ≤ n ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
  have hXD : D ^ 50 ≤ X := le_trans (le_mul_of_one_le_right (by positivity) hn12) f1
  have hX4 : 4 * D ≤ X := by
    refine le_trans ?_ hXD
    calc 4 * D ≤ D ^ 2 * D := by nlinarith only [hD]
      _ = D ^ 3 := by ring
      _ ≤ D ^ 50 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hX0 : 0 < X := by positivity
  have hXn : X ≤ n := by
    have h1 : r * p ≤ 1 := by nlinarith only [hr1, hp1, hr, hp]
    calc X = (r * p) * m := by rw [hXd]
      _ ≤ 1 * m := mul_le_mul_of_nonneg_right h1 hm.le
      _ ≤ n := by linarith
  obtain ⟨w1, w2, w3⟩ := w0_bounds (X := X) (by linarith)
  set w0 : ℕ := ⌊X / 4⌋₊ with hw0d
  have hspP := spP_bound h hE.he0.le hr w1 (by linarith)
  rw [hW4] at hspP f3 f4 a12
  set sp : ℝ := spP (p * q) (4 * e) w0 with hspd
  have hsp0 : 0 ≤ sp := by rw [hspd]; unfold spP; positivity
  set Y : ℝ := r ^ 2 * p ^ 2 * m with hYd
  have hY0 : 0 < Y := by positivity
  have hYD : D ^ 20 ≤ Y := by
    rw [Real.rpow_zero, mul_one] at a22
    have h1 : D ^ 21 = D * D ^ 20 := by ring
    have h2 : 0 < D ^ 20 := by positivity
    rw [h1] at a22
    nlinarith only [a22, l22, hD, h2]
  have hp2n : D ^ 20 ≤ p ^ 2 * n := by
    rw [Real.rpow_zero, mul_one] at a02
    simp only [pow_zero, one_mul] at l02
    have h1 : D ^ 21 = D * D ^ 20 := by ring
    have h2 : 0 < D ^ 20 := by positivity
    have h3 : p ^ 2 * m ≤ p ^ 2 * n := mul_le_mul_of_nonneg_left hmn (by positivity)
    rw [h1] at a02
    nlinarith only [a02, l02, hD, h2, h3]
  have hpn : D ^ 20 ≤ p * n := by
    rw [Real.rpow_zero, mul_one] at a01
    simp only [pow_zero, one_mul, pow_one] at l01
    have h1 : D ^ 21 = D * D ^ 20 := by ring
    have h2 : 0 < D ^ 20 := by positivity
    have h3 : p * m ≤ p * n := mul_le_mul_of_nonneg_left hmn hp.le
    rw [h1] at a01
    nlinarith only [a01, l01, hD, h2, h3]
  -- `D^{20} thu ≤ Y p`
  have hYp : (r ^ 2 * p ^ 3 * m) = Y * p := by rw [hYd]; ring
  have f2' : D ^ 20 * thu ≤ Y * p := by rw [← hYp]; exact f2
  have hYpY : Y * p ≤ Y := mul_le_of_le_one_right hY0.le hp1
  -- `ξ` small
  have hξ128 : ξ ≤ 1 / 128 := by nlinarith only [hξ, hD, hξ0]
  set s0 : ℝ := (1 - ξ) * (p ^ 2 * q * m) with hs0d
  have hs0Y : Y ≤ 2 * D * (r ^ 2 * s0) := by
    have h1 : r ^ 2 * s0 = (1 - ξ) * q * Y := by rw [hs0d, hYd]; ring
    rw [h1]
    have h2 : 1 ≤ 2 * D * ((1 - ξ) * q) := by nlinarith only [hDq, hξ128]
    calc Y = 1 * Y := (one_mul _).symm
      _ ≤ (2 * D * ((1 - ξ) * q)) * Y := mul_le_mul_of_nonneg_right h2 hY0.le
      _ = 2 * D * ((1 - ξ) * q * Y) := by ring
  have hs00 : 0 ≤ s0 := by
    have : 0 ≤ 1 - ξ := by linarith
    positivity
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hrs : 8 ≤ r ^ 2 * s0 := by
    have h1 : 16 * D ≤ Y := by
      refine le_trans ?_ hYD
      calc 16 * D ≤ D ^ 4 * D := mul_le_mul_of_nonneg_right (by
              have := h.two 4; norm_num at this; exact this) hD0.le
        _ = D ^ 5 := by ring
        _ ≤ D ^ 20 := pow_le_pow_right₀ hD1 (by norm_num)
    have h2 : 2 * D * 8 ≤ 2 * D * (r ^ 2 * s0) := by linarith
    exact le_of_mul_le_mul_left h2 (by positivity)
  set c : ℕ := ⌊r ^ 2 * s0 / 8⌋₊ with hcd
  have hc1 : 1 ≤ c := Nat.le_floor (by push_cast; linarith)
  have hc2 : (c : ℝ) ≤ r ^ 2 * s0 / 8 := Nat.floor_le (by positivity)
  have hc3 : r ^ 2 * s0 ≤ 16 * (c : ℝ) := by
    have h1 := Nat.lt_floor_add_one (r ^ 2 * s0 / 8)
    have h2 : (1 : ℝ) ≤ c := by exact_mod_cast hc1
    linarith
  -- `n^e p` small
  have hWW : W ≤ W ^ 4 := le_self_pow₀ hW1 (by norm_num)
  have hW4p : D ^ 40 * (W ^ 4 * p) ≤ 1 := by rw [← mul_assoc]; exact f4
  have hWp : D ^ 40 * (W * p) ≤ 1 := le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right hWW hp.le) (by positivity)) hW4p
  -- the thresholds
  have hthA0 : 0 ≤ thA U k W r a2 := by
    have h1 : (0 : ℝ) ≤ max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 :=
      zero_le_one.trans (le_max_right _ _)
    unfold thA; positivity
  have hthA : thA U k W r a2 ≤ 8 * W * (r ^ 2 * n) := by
    have hnd : ((U k \ U (k + 1)).card : ℝ) ≤ n := by
      rw [hnd]; exact_mod_cast card_le_card (sdiff_subset (s := U k) (t := U (k + 1)))
    have h1 : (r + a2) ^ 2 ≤ (2 * r) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤ 4 * (r ^ 2 * n) := by
      refine max_le ?_ (by linarith)
      calc (r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ) ≤ (2 * r) ^ 2 * n :=
            mul_le_mul h1 hnd (Nat.cast_nonneg _) (by positivity)
        _ = 4 * (r ^ 2 * n) := by ring
    unfold thA
    calc 2 * W * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1
        ≤ 2 * W * (4 * (r ^ 2 * n)) := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 8 * W * (r ^ 2 * n) := by ring
  -- `D^{40} W^3 (sp·thA) ≤ 8 p^4`
  have hG : D ^ 40 * W ^ 4 * (8 * D * W ^ 4 * r * n) ≤ p ^ 6 * m := f3
  have hspA : D ^ 40 * W ^ 3 * (sp * thA U k W r a2) ≤ 8 * p ^ 4 := by
    have h1 : sp * thA U k W r a2 * (p ^ 2 * m) ≤ 8 * W * (8 * D * W ^ 4 * r * n) := by
      calc sp * thA U k W r a2 * (p ^ 2 * m) ≤ sp * (8 * W * (r ^ 2 * n)) * (p ^ 2 * m) := by
            gcongr
        _ = 8 * W * (r * n) * (sp * (r * p ^ 2 * m)) := by ring
        _ ≤ 8 * W * (r * n) * (8 * D * W ^ 4) := mul_le_mul_of_nonneg_left hspP (by positivity)
        _ = 8 * W * (8 * D * W ^ 4 * r * n) := by ring
    have h2 : D ^ 40 * W ^ 3 * (sp * thA U k W r a2) * (p ^ 2 * m) ≤ 8 * p ^ 4 * (p ^ 2 * m) := by
      calc D ^ 40 * W ^ 3 * (sp * thA U k W r a2) * (p ^ 2 * m)
          = D ^ 40 * W ^ 3 * (sp * thA U k W r a2 * (p ^ 2 * m)) := by ring
        _ ≤ D ^ 40 * W ^ 3 * (8 * W * (8 * D * W ^ 4 * r * n)) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 8 * (D ^ 40 * W ^ 4 * (8 * D * W ^ 4 * r * n)) := by ring
        _ ≤ 8 * (p ^ 6 * m) := mul_le_mul_of_nonneg_left hG (by norm_num)
        _ = 8 * p ^ 4 * (p ^ 2 * m) := by ring
    exact le_of_mul_le_mul_right h2 (by positivity)
  -- `D^6 q^j ≥ 1` for `j ≤ 6`
  have hq6 : ∀ j ≤ 6, 1 ≤ D ^ 6 * q ^ j := by
    intro j hj
    have h1 : 1 ≤ (D * q) ^ 6 := one_le_pow₀ hDq
    have h2 : q ^ 6 ≤ q ^ j := pow_le_pow_of_le_one hq.le hq1 hj
    calc 1 ≤ (D * q) ^ 6 := h1
      _ = D ^ 6 * q ^ 6 := by rw [mul_pow]
      _ ≤ D ^ 6 * q ^ j := mul_le_mul_of_nonneg_left h2 (by positivity)
  -- `m`-inequality without `p`
  have hGpm : r * (8 * D * W ^ 4) * n ≤ p * m := by
    have h1 : 1 ≤ D ^ 40 * W ^ 4 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hD1) (one_le_pow₀ hW1)
    have h2 : 8 * D * W ^ 4 * r * n ≤ D ^ 40 * W ^ 4 * (8 * D * W ^ 4 * r * n) :=
      le_mul_of_one_le_left (by positivity) h1
    have h3 : p ^ 6 * m ≤ p * m := mul_le_mul_of_nonneg_right (by
      calc p ^ 6 ≤ p ^ 1 := pow_le_pow_of_le_one hp.le hp1 (by norm_num)
        _ = p := pow_one p) hm.le
    calc r * (8 * D * W ^ 4) * n = 8 * D * W ^ 4 * r * n := by ring
      _ ≤ p * m := (h2.trans hG).trans h3
  -- the error `Z = r p³ m`
  set Z : ℝ := r * p ^ 3 * m with hZd
  have hZ0 : 0 < Z := by positivity
  have hZthu : D ^ 20 * thu ≤ Z := by
    refine f2'.trans ?_
    have : Y * p = r * Z := by rw [hYd, hZd]; ring
    rw [this]; exact mul_le_of_le_one_left hZ0.le hr1
  have hZX : Z ≤ X := by
    have : Z = X * p ^ 2 := by rw [hZd, hXd]; ring
    rw [this]; exact mul_le_of_le_one_right hX0.le (pow_le_one₀ hp.le hp1)
  have hq2 : q ^ 2 ≤ 1 := pow_le_one₀ hq.le hq1
  have hDq2 : 1 ≤ D ^ 2 * q ^ 2 := by rw [← mul_pow]; exact one_le_pow₀ hDq
  set t : ℝ := r * p ^ 3 * q ^ 2 * m / (64 * D) with htd
  have htZ : 64 * D * t = Z * q ^ 2 := by rw [htd, hZd]; field_simp
  have ht0 : 0 < t := by positivity
  have h64thu : 64 * D * thu ≤ Z * q ^ 2 := by
    have h1 := dsm' hD hthu0 hZthu (a := 6) (b := 3) (by norm_num)
    have h2 : 64 * D * thu * 1 ≤ 64 * D * thu * (D ^ 2 * q ^ 2) :=
      mul_le_mul_of_nonneg_left hDq2 (by positivity)
    have h3 : 64 * D * thu * (D ^ 2 * q ^ 2) = (2 ^ 6 * D ^ 3 * thu) * q ^ 2 := by ring
    calc 64 * D * thu = 64 * D * thu * 1 := (mul_one _).symm
      _ ≤ (2 ^ 6 * D ^ 3 * thu) * q ^ 2 := h2.trans (le_of_eq h3)
      _ ≤ Z * q ^ 2 := mul_le_mul_of_nonneg_right h1 (by positivity)
  have hZq : Z * q ^ 2 ≤ X := (mul_le_of_le_one_right hZ0.le hq2).trans hZX
  have htX : t ≤ X / 128 := by nlinarith only [htZ, hZq, hD, ht0]
  have hthuX : thu ≤ X / 128 := by nlinarith only [h64thu, hZq, hD, hthu0]
  have hwlow : X / 2 ≤ r * ((1 - ξ) * p * m) - t - 2 * thu := by
    have e1 : r * ((1 - ξ) * p * m) = X - ξ * X := by rw [hXd]; ring
    have h1 : ξ * X ≤ 1 / 128 * X := mul_le_mul_of_nonneg_right hξ128 hX0.le
    rw [e1]; linarith
  have hξ5D' : 1 ≤ D * ξ5 := (div_le_iff₀ hξ5).1 hξ5D
  have hsum1 : ∑ j ∈ Icc 4 g, thrL U k (Kc Cw Q) y r p W j ≤ 2 * W * (r ^ 2 * p ^ 3 * m) * D := by
    have e1 : ∀ j ∈ Icc 4 g, thrL U k (Kc Cw Q) y r p W j = 2 * W * (r ^ 2 * p ^ 3 * m) *
        ((2 * Kc Cw Q) ^ j * (((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y)) := fun j _ => by
      unfold thrL; ring
    rw [sum_congr rfl e1, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hL1 (by positivity)
  have hsum2 : ∑ j ∈ Icc 4 g, thrD2 k Cw Q y W j ≤ 2 * W * D := by
    have e1 : ∀ j ∈ Icc 4 g, thrD2 k Cw Q y W j = 2 * W *
        ((2 * Kc Cw Q) ^ (6 * j) * (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y)) := fun j _ => by
      unfold thrD2 Kc; ring
    rw [sum_congr rfl e1, ← mul_sum]
    exact mul_le_mul_of_nonneg_left hL2 (by positivity)
  have hsp1 : sp ≤ 1 := by
    have h1 : 8 * D * W ^ 4 ≤ r * p ^ 2 * m := by
      simp only [pow_one] at l12
      have e1 : D ^ 10 * W ^ 4 = D ^ 9 * (D * W ^ 4) := by ring
      have h2 : 16 ≤ D ^ 9 := by
        have := h.two 9
        exact le_trans (by norm_num) this
      have h3 : 16 * (D * W ^ 4) ≤ D ^ 9 * (D * W ^ 4) :=
        mul_le_mul_of_nonneg_right h2 (by positivity)
      rw [e1] at a12
      linarith
    have h2 : sp * (r * p ^ 2 * m) ≤ 1 * (r * p ^ 2 * m) := by rw [one_mul]; exact hspP.trans h1
    exact le_of_mul_le_mul_right h2 (by positivity)
  refine
    { hg := hg, hr := hr, hr1 := hr1, hp := hp, hp1 := hp1, hq := hq, hq1 := hq1, hξ0 := hξ0,
      hξ8 := by linarith, hξ' := Real.rpow_nonneg hn0.le _, hβ1 := by linarith, hK8 := hK80,
      hU1 := ?_, h12 := ?_, ha1 := le_rfl, ha10 := by positivity, ha11 := ?_, ha2 := le_rfl,
      ha20 := ha20, ha21 := ha2r.trans hr1, ha2r := ha2r, hQ := hQ1, hqa := ?_, hqb := ?_, hqc := ?_,
      hc := hc1, hCw := hCw, hb := hb, hη := hη, hh90 := hh90, hy := hy, hyz := ?_, hε0 := hε0,
      hε1 := hε1, hεW := hεW, hh := hh, hbε := hbε, hγs := hW0, hs1 := hs1, hs0 := le_rfl, hcc := ?_,
      ht := ht0, hγ0 := by linarith [hE.he0], hγ1 := by linarith, hξ5 := hξ5.le, hw0n := ?_,
      hw0w := ?_, hw01 := w3, hpq := ?_, he := ?_, hWm := ?_, hd := ?_, hsp1 := hsp1, hpb := le_rfl,
      hpb1 := hsp1, hpbM := ?_, hag := ?_, hzw := ?_, hra := ?_, hpa := ?_, hyz2 := hyz2,
      hthr1 := ?_, hthr2 := ?_, hfin := ?_, hδ1 := ?_, hδ2 := by linarith,
      hδ3 := by linarith [Real.rpow_nonneg hn0.le (-e)] }
  · -- hU1
    rw [Real.rpow_one] at aρ
    have h1 : 16 ≤ D ^ 10 := le_trans (by norm_num) (h.two 10)
    have h2 : 16 * n ^ (1 - ρ) ≤ D ^ 10 * n ^ (1 - ρ) :=
      mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn0.le _)
    have h3 := h.hm2
    have h4 : ξ * m ≤ 1 / 128 * m := mul_le_mul_of_nonneg_right hξ128 hm.le
    nlinarith only [h2, h3, h4, aρ, hm]
  · -- h12
    have h1 : n ^ (-(1 : ℝ)) ≤ n ^ (-σ) :=
      Real.rpow_le_rpow_of_exponent_le hn1 (by linarith [hE.hσ1])
    have h2 : n ^ (-(1 : ℝ)) * (p * n ^ 2) = p * n := by
      rw [Real.rpow_neg_one]; field_simp
    have h3 : (12 : ℝ) ≤ D ^ 20 := le_trans (by norm_num) (h.two 20)
    calc (12 : ℝ) ≤ p * n := h3.trans hpn
      _ = n ^ (-(1 : ℝ)) * (p * n ^ 2) := h2.symm
      _ ≤ n ^ (-σ) * (p * n ^ 2) := mul_le_mul_of_nonneg_right h1 (by positivity)
  · -- ha11
    rw [div_le_one (by positivity)]
    have h1 : 24 * K8 * D ≤ D ^ 20 := by
      calc 24 * K8 * D ≤ D ^ 5 * D * D := by
            have : (24 : ℝ) ≤ D ^ 5 := le_trans (by norm_num) (h.two 5)
            gcongr
        _ = D ^ 7 := by ring
        _ ≤ D ^ 20 := pow_le_pow_right₀ hD1 (by norm_num)
    have h2 : D * (24 * K8) ≤ D * (p ^ 2 * q * n) := by
      calc D * (24 * K8) = 24 * K8 * D := by ring
        _ ≤ p ^ 2 * n := h1.trans hp2n
        _ = (p ^ 2 * n) * 1 := (mul_one _).symm
        _ ≤ (p ^ 2 * n) * (D * q) := mul_le_mul_of_nonneg_left hDq (by positivity)
        _ = D * (p ^ 2 * q * n) := by ring
    exact le_of_mul_le_mul_left h2 hD0
  · -- hqa
    have h1 : 24 * K8 / q ≤ Q := (div_le_div_of_nonneg_left (by positivity) h.hq₀ h.hqq).trans
      (le_max_right _ _)
    have e1 : p ^ 3 * (24 * K8 / (p ^ 2 * q * n)) = 24 * K8 / q * (p / n) := by field_simp
    rw [e1]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  · -- hqb
    have hc0 : (0 : ℝ) < c := by exact_mod_cast hc1
    have h1 : a2 * n ≤ c * p := by
      have h2 := dsm' hD hthu0 f2' (a := 5) (b := 1) (by norm_num)
      have h3 : Y * p ≤ 2 * D * (r ^ 2 * s0) * p := mul_le_mul_of_nonneg_right hs0Y hp.le
      have h4 : 2 * D * (r ^ 2 * s0) * p ≤ 2 * D * (16 * (c : ℝ)) * p := by gcongr
      have h5 : 32 * D * thu ≤ 32 * D * ((c : ℝ) * p) := by
        calc 32 * D * thu = 2 ^ 5 * D ^ 1 * thu := by ring
          _ ≤ 2 * D * (16 * (c : ℝ)) * p := h2.trans (h3.trans h4)
          _ = 32 * D * ((c : ℝ) * p) := by ring
      exact ha2n.trans (le_of_mul_le_mul_left h5 (by positivity))
    have h2 : a2 * (1 / (c : ℝ)) ≤ p / n := by
      rw [mul_one_div, div_le_div_iff₀ hc0 hn0]; linarith
    exact h2.trans (le_mul_of_one_le_left (by positivity) hQ1)
  · -- hqc
    have h1 : sp * (p ^ 3 * r ^ 2) ≤ p / n := by
      rw [le_div_iff₀ hn0]
      have h2 : sp * (p ^ 3 * r ^ 2) * n * m ≤ p * m := by
        calc sp * (p ^ 3 * r ^ 2) * n * m = (sp * (r * p ^ 2 * m)) * (p * r * n) := by ring
          _ ≤ (8 * D * W ^ 4) * (p * r * n) := mul_le_mul_of_nonneg_right hspP (by positivity)
          _ = p * (r * (8 * D * W ^ 4) * n) := by ring
          _ ≤ p * (p * m) := mul_le_mul_of_nonneg_left hGpm hp.le
          _ ≤ 1 * (p * m) := mul_le_mul_of_nonneg_right hp1 (by positivity)
          _ = p * m := one_mul _
      exact le_of_mul_le_mul_right h2 hm
    exact h1.trans (le_mul_of_one_le_left (by positivity) hQ1)
  · -- hyz
    rw [pow_one] at a23
    have h1 : 0 ≤ n ^ β := Real.rpow_nonneg hn0.le _
    have h2 : n ^ β ≤ r ^ 2 * p ^ 3 * m := by nlinarith only [a23, l23, hD, h1]
    calc n ^ β ≤ r ^ 2 * p ^ 3 * m := h2
      _ ≤ y * (r ^ 2 * p ^ 3 * m) := le_mul_of_one_le_left (by positivity) hy
      _ = y * r ^ 2 * p ^ 3 * m := by ring
  · -- hcc
    rw [hthU]
    have h1 := dsm hD (by positivity) hWp (a := 5) (b := 2) (by norm_num)
    have h2 := dsm' hD hthu0 (f2'.trans hYpY) (a := 5) (b := 1) (by norm_num)
    have h3 : 16 * D * (2 * W * (r ^ 2 * p ^ 3 * m) * D) ≤ Y := by
      calc 16 * D * (2 * W * (r ^ 2 * p ^ 3 * m) * D) = (2 ^ 5 * D ^ 2 * (W * p)) * Y := by
            rw [hYd]; ring
        _ ≤ 1 * Y := mul_le_mul_of_nonneg_right h1 hY0.le
        _ = Y := one_mul _
    have h4 : 16 * D * (2 * thu) ≤ Y := by
      calc 16 * D * (2 * thu) = 2 ^ 5 * D ^ 1 * thu := by ring
        _ ≤ Y := h2
    have h5 : 2 * W * (r ^ 2 * p ^ 3 * m) * D ≤ r ^ 2 * s0 / 8 := by
      have : 16 * D * (2 * W * (r ^ 2 * p ^ 3 * m) * D) ≤ 16 * D * (r ^ 2 * s0 / 8) :=
        h3.trans (hs0Y.trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_left this (by positivity)
    have h6 : 2 * thu ≤ r ^ 2 * s0 / 8 := by
      have : 16 * D * (2 * thu) ≤ 16 * D * (r ^ 2 * s0 / 8) :=
        h4.trans (hs0Y.trans (le_of_eq (by ring)))
      exact le_of_mul_le_mul_left this (by positivity)
    linarith
  · -- hw0n
    rw [hthU]; linarith
  · -- hw0w
    rw [hthU]; linarith
  · -- hpq
    have hw0D : D ^ 3 * n ^ (1 / 2 : ℝ) ≤ (w0 : ℝ) := by
      refine le_trans ?_ w1
      rw [le_div_iff₀ (by norm_num)]
      refine le_trans ?_ f1
      have h1 : D ^ 3 * 8 ≤ D ^ 50 := by
        calc D ^ 3 * 8 ≤ D ^ 3 * D ^ 3 := mul_le_mul_of_nonneg_left (by
                have := h.two 3; norm_num at this; exact this) (by positivity)
          _ = D ^ 6 := by ring
          _ ≤ D ^ 50 := pow_le_pow_right₀ hD1 (by norm_num)
      calc D ^ 3 * n ^ (1 / 2 : ℝ) * 8 = (D ^ 3 * 8) * n ^ (1 / 2 : ℝ) := by ring
        _ ≤ D ^ 50 * n ^ (1 / 2 : ℝ) := mul_le_mul_of_nonneg_right h1 (by linarith)
    have h1 : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ (D ^ 3 * n ^ (1 / 2 : ℝ)) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hw0D (by norm_num)
    have e1 : (D ^ 3 * n ^ (1 / 2 : ℝ)) ^ (-(1 / 3 : ℝ)) = D⁻¹ * n ^ (-(1 / 6 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hn0.le,
        ← Real.rpow_natCast D 3, ← Real.rpow_mul hD0.le]
      congr 1
      · rw [← Real.rpow_neg_one]; congr 1; norm_num
      · congr 1; norm_num
    have h2 : n ^ (-(1 / 6 : ℝ)) ≤ p :=
      (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)).trans h.hpν
    have h3 : D⁻¹ ≤ q := by rw [inv_le_iff_one_le_mul₀ hD0]; linarith
    calc (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ D⁻¹ * n ^ (-(1 / 6 : ℝ)) := h1.trans (le_of_eq e1)
      _ ≤ q * p := mul_le_mul h3 h2 (Real.rpow_nonneg hn0.le _) hq.le
      _ = p * q := mul_comm _ _
  · -- he
    rw [hthU]
    have h1 : 64 * D * (r * ξ * (p ^ 3 * q ^ 2 * m)) ≤ Z * q ^ 2 := by
      calc 64 * D * (r * ξ * (p ^ 3 * q ^ 2 * m)) = (64 * D * ξ) * (Z * q ^ 2) := by rw [hZd]; ring
        _ ≤ 1 * (Z * q ^ 2) := mul_le_mul_of_nonneg_right hξ (by positivity)
        _ = Z * q ^ 2 := one_mul _
    have h2 : Z * q ^ 2 ≤ 8 * D * (ξ5 * (p * q) ^ 2 * w0) := by
      have e1 : Z * q ^ 2 = (p * q) ^ 2 * X := by rw [hZd, hXd]; ring
      rw [e1]
      have h3 : X ≤ 8 * (w0 : ℝ) := by linarith
      calc (p * q) ^ 2 * X ≤ (p * q) ^ 2 * (8 * (w0 : ℝ)) :=
            mul_le_mul_of_nonneg_left h3 (by positivity)
        _ = 1 * ((p * q) ^ 2 * (8 * (w0 : ℝ))) := (one_mul _).symm
        _ ≤ (D * ξ5) * ((p * q) ^ 2 * (8 * (w0 : ℝ))) :=
            mul_le_mul_of_nonneg_right hξ5D' (by positivity)
        _ = 8 * D * (ξ5 * (p * q) ^ 2 * w0) := by ring
    have h4 : 64 * D * (2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * m)) + 2 * (2 * thu)) ≤
        64 * D * (ξ5 * (p * q) ^ 2 * w0) := by
      calc 64 * D * (2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * m)) + 2 * (2 * thu))
          = 2 * (64 * D * t) + 2 * (64 * D * (r * ξ * (p ^ 3 * q ^ 2 * m))) + 4 * (64 * D * thu) := by
            ring
        _ ≤ 2 * (Z * q ^ 2) + 2 * (Z * q ^ 2) + 4 * (Z * q ^ 2) := by
            rw [htZ]; linarith
        _ = 8 * (Z * q ^ 2) := by ring
        _ ≤ 8 * (8 * D * (ξ5 * (p * q) ^ 2 * w0)) := by linarith
        _ = 64 * D * (ξ5 * (p * q) ^ 2 * w0) := by ring
    exact le_of_mul_le_mul_left h4 (by positivity)
  · -- hWm
    rw [hthU]
    have e1 : r * ((1 + ξ) * p * m) = X + ξ * X := by rw [hXd]; ring
    have h1 : ξ * X ≤ 1 / 128 * X := mul_le_mul_of_nonneg_right hξ128 hX0.le
    rw [e1]; linarith
  · -- hd
    unfold dDel
    have hww : W ^ 2 ≤ (w0 : ℝ) ^ (4 * e) := by
      have h1 : n ^ (1 / 2 : ℝ) ≤ (w0 : ℝ) := by
        refine le_trans ?_ w1
        rw [le_div_iff₀ (by norm_num)]
        refine le_trans ?_ f1
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) (h.two 50)) (by linarith)
      calc W ^ 2 = (n ^ (1 / 2 : ℝ)) ^ (4 * e) := by
            rw [hWd, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
        _ ≤ (w0 : ℝ) ^ (4 * e) := Real.rpow_le_rpow (by linarith) h1 (by linarith [hE.he0])
    refine ddel_arith hD hW60 hsp0 hthA0 (by positivity) hp hp1 hspA ?_ hsum2 hξ5D' hww
    calc sp * (2 * X) * p = 2 * (sp * (r * p ^ 2 * m)) := by rw [hXd]; ring
      _ ≤ 2 * (8 * D * W ^ 4) := mul_le_mul_of_nonneg_left hspP (by norm_num)
      _ = 16 * D * W ^ 4 := by ring
  · -- hpbM
    rw [le_div_iff₀ (by positivity), hW4]; exact hspP
  · -- hag
    rw [hW4]
    have h1 : 1 ≤ W ^ 4 := one_le_pow₀ hW1
    nlinarith only [h1, hD]
  · -- hzw
    have h1 : 8 * D * n ^ (4 * e) * n / (r * p ^ 2 * m) ≤ n ^ (2 * θ) := by
      rw [div_le_iff₀ (by positivity)]
      simp only [pow_one] at l12
      rw [Real.rpow_add hn0 1 (4 * e), Real.rpow_one, Real.rpow_add hn0 (2 * θ)] at a12'
      have h2 : 0 ≤ n ^ (2 * θ) := Real.rpow_nonneg hn0.le _
      have h3 : n ^ (2 * θ) * n ^ (1 - ρ - (1 : ℕ) * θ - (2 : ℕ) * ν) ≤
          n ^ (2 * θ) * (2 * (r * p ^ 2 * m)) := mul_le_mul_of_nonneg_left l12 h2
      have h4 : 0 ≤ n * n ^ (4 * e) := mul_nonneg hn0.le (Real.rpow_nonneg hn0.le _)
      have h5 : 16 * D ≤ D ^ 10 := by
        calc 16 * D ≤ D ^ 4 * D := mul_le_mul_of_nonneg_right (by
                have := h.two 4; norm_num at this; exact this) hD0.le
          _ = D ^ 5 := by ring
          _ ≤ D ^ 10 := pow_le_pow_right₀ hD1 (by norm_num)
      have h6 := mul_le_mul_of_nonneg_right h5 h4
      nlinarith only [h3, h6, a12']
    have h2 : (8 * D * n ^ (4 * e) * n / (r * p ^ 2 * m)) ^ (g + 1) ≤ (n ^ (2 * θ)) ^ (g + 1) :=
      pow_le_pow_left₀ (by positivity) h1 _
    calc n ^ β * (8 * D * n ^ (4 * e) * n / (r * p ^ 2 * m)) ^ (g + 1)
        ≤ n ^ β * (n ^ (2 * θ)) ^ (g + 1) :=
          mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn0.le _)
      _ = n ^ (β + 2 * θ * ((g + 1 : ℕ) : ℝ)) := by
          rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0]
      _ ≤ n ^ (1 : ℝ) := by
          refine Real.rpow_le_rpow_of_exponent_le hn1 ?_
          have := hE.hθ; push_cast; linarith
      _ = n := Real.rpow_one n
      _ ≤ y * n := le_mul_of_one_le_left hn0.le hy
  · -- hra
    rw [hW4]; exact hGpm
  · -- hpa
    rw [hW4]
    have h1 := dsm hD (by positivity) hW4p (a := 3) (b := 1) (by norm_num)
    calc p * (8 * D * W ^ 4) = 2 ^ 3 * D ^ 1 * (W ^ 4 * p) := by ring
      _ ≤ 1 := h1
  · -- hthr1
    intro i hi hil i' hi'
    have hi'l : k + 1 ≤ i' ∧ i' ≤ ℓ := by
      simp only [mem_insert, mem_singleton] at hi'; omega
    have hl := hlev i' hi'l.1 hi'l.2
    set u : ℝ := ((U i').card : ℝ) with hud
    have hu0 : 0 ≤ u := Nat.cast_nonneg _
    rw [hWinv]
    have hq6' := hq6 6 le_rfl
    have hWW1 : D ^ 20 ≤ W := le_trans (pow_le_pow_right₀ hD1 (by norm_num)) hW60
    have hpu : 0 ≤ p ^ 4 * u := by positivity
    -- both alternatives, multiplied by `8 W D^6`
    have key : ∀ x : ℝ, 16 * W ^ 2 * D ^ 6 * x ≤ p ^ 4 * u →
        2 * W * x ≤ W⁻¹ / 8 * (p ^ 4 * q ^ 6 * u) := by
      intro x hx
      have h1 : 8 * W * D ^ 6 * (2 * W * x) ≤ 8 * W * D ^ 6 * (W⁻¹ / 8 * (p ^ 4 * q ^ 6 * u)) := by
        calc 8 * W * D ^ 6 * (2 * W * x) = 16 * W ^ 2 * D ^ 6 * x := by ring
          _ ≤ (p ^ 4 * u) * 1 := by rw [mul_one]; exact hx
          _ ≤ (p ^ 4 * u) * (D ^ 6 * q ^ 6) := mul_le_mul_of_nonneg_left hq6' hpu
          _ = 8 * W * D ^ 6 * (W⁻¹ / 8 * (p ^ 4 * q ^ 6 * u)) := by field_simp
      exact le_of_mul_le_mul_left h1 (by positivity)
    rcases max_choice (sp * thA U k W r a2 * u) 1 with hm' | hm'
    · rw [hm']
      refine key _ ?_
      have h1 : 128 * D ^ 6 ≤ D ^ 40 * W := by
        calc 128 * D ^ 6 ≤ D ^ 7 * D ^ 6 := mul_le_mul_of_nonneg_right (by
                have := h.two 7; norm_num at this; exact this) (by positivity)
          _ = D ^ 13 := by ring
          _ ≤ D ^ 40 := pow_le_pow_right₀ hD1 (by norm_num)
          _ ≤ D ^ 40 * W := le_mul_of_one_le_right (by positivity) hW1
      have h2 : 0 ≤ sp * thA U k W r a2 := mul_nonneg hsp0 hthA0
      have h3 : 8 * (16 * W ^ 2 * D ^ 6 * (sp * thA U k W r a2 * u)) ≤ 8 * (p ^ 4 * u) := by
        calc 8 * (16 * W ^ 2 * D ^ 6 * (sp * thA U k W r a2 * u))
            = (128 * D ^ 6) * (W ^ 2 * (sp * thA U k W r a2) * u) := by ring
          _ ≤ (D ^ 40 * W) * (W ^ 2 * (sp * thA U k W r a2) * u) :=
              mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = (D ^ 40 * W ^ 3 * (sp * thA U k W r a2)) * u := by ring
          _ ≤ (8 * p ^ 4) * u := mul_le_mul_of_nonneg_right hspA hu0
          _ = 8 * (p ^ 4 * u) := by ring
      linarith
    · rw [hm']
      refine key _ ?_
      refine le_trans ?_ hl
      have h1 : 16 * D ^ 6 ≤ W := by
        refine le_trans ?_ hWW1
        calc 16 * D ^ 6 ≤ D ^ 4 * D ^ 6 := mul_le_mul_of_nonneg_right (by
                have := h.two 4; norm_num at this; exact this) (by positivity)
          _ = D ^ 10 := by ring
          _ ≤ D ^ 20 := pow_le_pow_right₀ hD1 (by norm_num)
      calc 16 * W ^ 2 * D ^ 6 * 1 = W ^ 2 * (16 * D ^ 6) := by ring
        _ ≤ W ^ 2 * W := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = W ^ 3 := by ring
  · -- hthr2
    intro i hi hil i' _ Qs hV hQc
    rw [hWinv]
    set u : ℝ := ((U i').card : ℝ) with hud
    have hu0 : 0 ≤ u := Nat.cast_nonneg _
    set a := (vset Qs).card with had
    set bq := Qs.card with hbqd
    have hCo0 : 0 ≤ 2 * Co Cw Q := by
      have : 0 ≤ max Cw 1 := zero_le_one.trans (le_max_right _ _)
      unfold Co Kc; positivity
    have hpa0 : 0 ≤ p ^ a * u := by positivity
    have hterm : ∀ j ∈ Icc 4 g, thrR U i i' (Co Cw Q) y p W Qs j ≤
        2 * W * 36 * p * (p ^ a * u) * ((2 * Co Cw Q) ^ (4 + j) * (4 ^ j * ((j : ℝ) + 1) ^ ℓ * y)) := by
      intro j _
      have h1 : ((bq : ℝ)) * ((a : ℝ) + 2) ≤ 36 := by
        have h2 : (bq : ℝ) ≤ 6 := by exact_mod_cast hQc
        have h3 : (a : ℝ) ≤ 4 := by exact_mod_cast hV
        have h4 : (0 : ℝ) ≤ bq := Nat.cast_nonneg _
        have h5 : (0 : ℝ) ≤ a := Nat.cast_nonneg _
        nlinarith only [h2, h3, h4, h5]
      have h2 : ((j : ℝ) + 1) ^ i ≤ ((j : ℝ) + 1) ^ ℓ :=
        pow_le_pow_right₀ (by have : (0 : ℝ) ≤ j := Nat.cast_nonneg _; linarith) hil.le
      have h3 : 0 ≤ (2 * Co Cw Q) ^ (4 + j) := pow_nonneg hCo0 _
      have hy0 : 0 ≤ y := by linarith
      unfold thrR
      rw [← had, ← hbqd, ← hud]
      calc 2 * W * ((2 * Co Cw Q) ^ (4 + j) * ((bq : ℝ) * ((a : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ i *
            y * p ^ (a + 1) * u))
          = 2 * W * p * (p ^ a * u) * ((2 * Co Cw Q) ^ (4 + j) * (4 ^ j * y)) *
              (((bq : ℝ) * ((a : ℝ) + 2)) * ((j : ℝ) + 1) ^ i) := by rw [pow_succ p a]; ring
        _ ≤ 2 * W * p * (p ^ a * u) * ((2 * Co Cw Q) ^ (4 + j) * (4 ^ j * y)) *
              (36 * ((j : ℝ) + 1) ^ ℓ) :=
            mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by norm_num))
              (by positivity)
        _ = _ := by ring
    refine (sum_le_sum hterm).trans ?_
    rw [← mul_sum]
    refine (mul_le_mul_of_nonneg_left hL3 (by positivity)).trans ?_
    have hq6' := hq6 bq hQc
    have h1 := dsm hD (by positivity) hW4p (a := 8) (b := 7) (by norm_num)
    have h2 : 144 * D ^ 7 * (W ^ 2 * p) ≤ 1 := by
      refine le_trans ?_ h1
      have : W ^ 2 * p ≤ W ^ 4 * p :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hW1 (by norm_num)) hp.le
      calc 144 * D ^ 7 * (W ^ 2 * p) ≤ 256 * D ^ 7 * (W ^ 4 * p) := by gcongr; norm_num
        _ = 2 ^ 8 * D ^ 7 * (W ^ 4 * p) := by norm_num
    have h3 : 2 * W * D ^ 6 * (2 * W * 36 * p * (p ^ a * u) * D) ≤
        2 * W * D ^ 6 * (W⁻¹ / 2 * (p ^ a * q ^ bq * u)) := by
      calc 2 * W * D ^ 6 * (2 * W * 36 * p * (p ^ a * u) * D)
          = (144 * D ^ 7 * (W ^ 2 * p)) * (p ^ a * u) := by ring
        _ ≤ 1 * (p ^ a * u) := mul_le_mul_of_nonneg_right h2 hpa0
        _ ≤ (D ^ 6 * q ^ bq) * (p ^ a * u) := mul_le_mul_of_nonneg_right hq6' hpa0
        _ = 2 * W * D ^ 6 * (W⁻¹ / 2 * (p ^ a * q ^ bq * u)) := by field_simp
    exact le_of_mul_le_mul_left h3 (by positivity)
  · -- hfin
    exact hfin
  · -- hδ1
    rw [hWinv]
    have h1 : W⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ hW0 (by norm_num)]
      refine le_trans ?_ hW60
      have := h.two 60
      exact le_trans (by norm_num) this
    linarith

end KSSS.Sec9
