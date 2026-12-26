/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9NumC

/-!
# §9: the parameter regime of Prop. 9.6, the error of stages A–C

* `etaABC`: the bound of `stage_ABC` with `ξ_p = 0`;
* `h81_small`: `h₈₁ ≤ 2e^{−Y}`;
* **`err_small`**: `b + h₉ + bh₉ + η ≤ n^{−T}` for `h₉ = 2h₈₁`, `η = etaABC`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Regime KSSS.Crude KSSS.Reg

variable {n e β α : ℝ} {g M ℓ : ℕ}

/-- The bound of `stage_ABC` with `ξ_p = 0`, tail base `n^e` and `s₁`. -/
noncomputable def etaABC (g : ℕ) (N n m r e β h8 : ℝ) (s₁ : ℕ) : ℝ :=
  3 * (0 + m * Real.exp (-(r * n / 4)) +
    ((g - 3 : ℕ) : ℝ) * (n ^ 3 * g * (2 * ((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) / (n ^ e) ^ s₁)) +
    ∑ r ∈ range (g - 3), 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342))) +
  ((g : ℝ) - 3) * ((N ^ 3 + 1) ^ g * (3 * Real.exp (-(n ^ β / 4)) +
    ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊)) + h8

/-- `h₈₁ ≤ 2e^{−Y}` when `b^α ≤ e^{−2Y}` and `2Y ≤ n^α`. -/
theorem h81_small {N b α' β8 Y : ℝ} (hb1 : b ≤ N ^ (-1 / β8)) (hb2 : b ^ α' ≤ Real.exp (-(2 * Y)))
    (hY : 2 * Y ≤ n ^ α') : h81 N n b α' β8 ≤ 2 * Real.exp (-Y) := by
  unfold h81
  rw [if_pos hb1]
  have h1 : b ^ α' + Real.exp (-(n ^ α')) ≤ (2 * Real.exp (-Y)) ^ 2 := by
    have h2 : Real.exp (-(n ^ α')) ≤ Real.exp (-(2 * Y)) := Real.exp_le_exp.2 (neg_le_neg hY)
    have h3 : Real.exp (-(2 * Y)) = Real.exp (-Y) ^ 2 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    have h4 : 0 ≤ Real.exp (-Y) ^ 2 := by positivity
    rw [h3] at h2 hb2
    calc b ^ α' + Real.exp (-(n ^ α')) ≤ 2 * Real.exp (-Y) ^ 2 := by linarith
      _ ≤ (2 * Real.exp (-Y)) ^ 2 := by rw [mul_pow]; linarith
  calc Real.sqrt (b ^ α' + Real.exp (-(n ^ α'))) ≤ Real.sqrt ((2 * Real.exp (-Y)) ^ 2) :=
        Real.sqrt_le_sqrt h1
    _ = 2 * Real.exp (-Y) := Real.sqrt_sq (by positivity)

set_option maxHeartbeats 800000 in
/-- **The error terms are superpolynomially small**: with `T` a natural number with
`1000(T + 3) ≤ log n`, tails of stage B with exponent `s₁ ≥ 2(T + 6)/e` and `b ≤ n^{−B}`. -/
theorem err_small (h : RegL n g M ℓ e β α) (hg : 4 ≤ g) (hβ1 : β ≤ 1 / 4) (hα : 0 < α)
    {N m r b β8 : ℝ} {s₁ T B : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ n ^ M) (hm : m ≤ n)
    (hr : n ^ (1 / 2 : ℝ) ≤ r * n / 4) (hβ8 : 0 < β8) (hb0 : 0 ≤ b)
    (hT : 1000 * ((T : ℝ) + 3) ≤ Real.log n) (hs₁ : 1 ≤ s₁)
    (has : ((4 * g * s₁ : ℕ) : ℝ) ≤ Real.log n) (hes : (T : ℝ) + 6 ≤ e / 2 * s₁)
    (hb : b ≤ (n ^ B)⁻¹) (hB1 : T + 3 ≤ B) (hB2 : 2 * ((T : ℝ) + 3) ≤ α * B)
    (hB3 : (M : ℝ) / β8 ≤ B) :
    b + 2 * h81 N n b α β8 + b * (2 * h81 N n b α β8) +
      etaABC g N n m r e β (h81 N n b α β8) s₁ ≤ (n ^ T)⁻¹ := by
  have hn0 : 0 < n := by linarith [h.hn]
  have hn1 := h.hn
  have hL := h.L1
  set L := Real.log n with hLd
  have hL0 : 0 < L := by linarith
  have hT0 : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  have hg4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  -- the target `X = n^{−(T+3)}`
  set X : ℝ := Real.exp (-(((T : ℝ) + 3) * L)) with hX
  have hX0 : 0 < X := Real.exp_pos _
  have hXT : X = (n ^ (T + 3))⁻¹ := by
    rw [npow_inv_exp hn0, hX]; congr 1; push_cast; ring
  have hX1 : X ≤ 1 := by
    rw [hX]; exact Real.exp_le_one_iff.2 (by nlinarith only [hT0, hL0])
  have hLL : 1000 * (((T : ℝ) + 3) * L) ≤ L ^ 2 := by nlinarith only [hT, hL0]
  have hconst : 1000 * ((3 * (M : ℝ) + 1) * g + 3 * g + 100) ≤ L := by
    refine le_trans ?_ h.hL
    have : 0 ≤ 12 * (M : ℝ) + 40 * ((ℓ : ℝ) + 1) * g := by positivity
    linarith
  -- `b`
  have hbX : b ≤ X := by
    rw [hXT]
    exact hb.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1 hB1))
  -- `h₈₁`
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hh : h81 N n b α β8 ≤ 2 * X := by
    refine h81_small ?_ ?_ ?_
    · have h1 : (n ^ B)⁻¹ ≤ N ^ (-1 / β8) := by
        have e1 : N ^ (-1 / β8) = (N ^ (1 / β8))⁻¹ := by
          rw [neg_div, Real.rpow_neg (by linarith)]
        rw [e1]
        refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_
        calc N ^ (1 / β8) ≤ (n ^ M) ^ (1 / β8) :=
              Real.rpow_le_rpow (by linarith) hN (by positivity)
          _ = n ^ ((M : ℝ) * (1 / β8)) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
          _ ≤ n ^ (B : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by
              rw [mul_one_div]; exact hB3)
          _ = n ^ B := Real.rpow_natCast _ _
      exact hb.trans h1
    · calc b ^ α ≤ ((n ^ B)⁻¹) ^ α := Real.rpow_le_rpow hb0 hb hα.le
        _ = Real.exp (-(α * B * L)) := by
            rw [npow_inv_exp hn0, ← Real.exp_mul]; congr 1; ring
        _ ≤ Real.exp (-(2 * (((T : ℝ) + 3) * L))) := by
            refine Real.exp_le_exp.2 (neg_le_neg ?_)
            nlinarith only [hB2, hL0]
    · have h1 := h.hLα
      nlinarith only [hLL, h1, sq_nonneg L]
  have hh0 : 0 ≤ h81 N n b α β8 := by
    unfold h81; split_ifs
    · exact Real.sqrt_nonneg _
    · exact zero_le_one
  -- a general bound for the exponentials
  have hgen : ∀ (k : ℕ) (x : ℝ), 1000 * (k : ℝ) ≤ L → L ^ 2 / 342 ≤ x → n ^ k * Real.exp (-x) ≤ X := by
    intro k x hk hx
    rw [npow_exp hn0, ← Real.exp_add, hX]
    refine Real.exp_le_exp.2 ?_
    have h1 : 1000 * ((k : ℝ) * L) ≤ L ^ 2 := by nlinarith only [hk, hL0]
    have h2 : 0 ≤ L ^ 2 := sq_nonneg L
    linarith
  have hL342 : L ^ 2 / 342 ≤ 8 * L ^ 2 / 4 := by nlinarith only [sq_nonneg L]
  -- term 1
  have t1 : m * Real.exp (-(r * n / 4)) ≤ X := by
    have h1 : L ^ 2 / 342 ≤ r * n / 4 := by
      have := h.hLh; nlinarith only [this, hr, sq_nonneg L]
    have h2 := hgen 1 _ (by push_cast; linarith) h1
    rw [pow_one] at h2
    exact (mul_le_mul_of_nonneg_right hm (Real.exp_pos _).le).trans h2
  -- term 2
  have t2 : n ^ 3 * g * (2 * ((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) / (n ^ e) ^ s₁) ≤ 2 * g * X := by
    have h1 := tail_quot h (a := 4 * g) (s := s₁) (Nat.mul_le_mul_right _ (by norm_num))
      (Nat.mul_pos (by omega) hs₁) has
    have h2 : ((n ^ (e / 2)) ^ s₁)⁻¹ ≤ (n ^ (T + 6))⁻¹ := by
      refine inv_anti₀ (by positivity) ?_
      rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by push_cast; exact hes)
    have h3 : n ^ 3 * (n ^ (T + 6))⁻¹ = X := by
      rw [hXT, show T + 6 = 3 + (T + 3) by ring, pow_add]; field_simp
    have hgn : (0 : ℝ) ≤ n ^ 3 * g := by positivity
    calc n ^ 3 * g * (2 * ((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) / (n ^ e) ^ s₁)
        = n ^ 3 * g * (2 * (((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) / (n ^ e) ^ s₁)) := by
          rw [mul_div_assoc]
      _ ≤ n ^ 3 * g * (2 * (n ^ (T + 6))⁻¹) :=
          mul_le_mul_of_nonneg_left (by linarith) hgn
      _ = 2 * g * (n ^ 3 * (n ^ (T + 6))⁻¹) := by ring
      _ = 2 * g * X := by rw [h3]
  -- term 3
  have t3 : ∑ r ∈ range (g - 3), 3 * n ^ (3 * (r + 2)) * Real.exp (-(L ^ 2 / 342)) ≤ 3 * g * X := by
    refine (sum_le_sum (g := fun _ => 3 * X) fun r hr => ?_).trans ?_
    · have hr' : r + 3 < g := by have := mem_range.1 hr; omega
      have hr2 : ((3 * (r + 2) : ℕ) : ℝ) ≤ 3 * g := by exact_mod_cast (by omega : 3 * (r + 2) ≤ 3 * g)
      have h1 := hgen (3 * (r + 2)) _ (by
        have h2 : 0 ≤ (3 * (M : ℝ) + 1) * g := by positivity
        linarith) le_rfl
      rw [mul_assoc]; linarith
    · rw [sum_const, card_range, nsmul_eq_mul]
      have h1 : ((g - 3 : ℕ) : ℝ) ≤ g := by exact_mod_cast Nat.sub_le _ _
      nlinarith only [h1, hX0]
  -- term 4
  have hn2 : (2 : ℝ) ≤ n := by
    have := Real.log_le_sub_one_of_pos hn0; linarith
  have hNp : (N ^ 3 + 1) ^ g ≤ n ^ ((3 * M + 1) * g) := by
    have h2 : N ^ 3 + 1 ≤ n ^ (3 * M + 1) := by
      have h3 : N ^ 3 ≤ n ^ (3 * M) := by
        calc N ^ 3 ≤ (n ^ M) ^ 3 := pow_le_pow_left₀ (by linarith) hN 3
          _ = n ^ (3 * M) := by rw [← pow_mul]; congr 1; ring
      have h4 : 1 ≤ n ^ (3 * M) := one_le_pow₀ hn1
      have h5 : n ^ (3 * M) * 2 ≤ n ^ (3 * M) * n := mul_le_mul_of_nonneg_left hn2 (by linarith)
      have h6 : n ^ (3 * M + 1) = n ^ (3 * M) * n := pow_succ _ _
      rw [h6]
      linarith only [h3, h4, h5]
    calc (N ^ 3 + 1) ^ g ≤ (n ^ (3 * M + 1)) ^ g := pow_le_pow_left₀ (by positivity) h2 g
      _ = _ := (pow_mul _ _ _).symm
  have hk4 : 1000 * (((3 * M + 1) * g : ℕ) : ℝ) ≤ L := by
    push_cast; linarith
  have hnβ := h.hLβ
  have t4a : (N ^ 3 + 1) ^ g * Real.exp (-(n ^ β / 4)) ≤ X :=
    (mul_le_mul_of_nonneg_right hNp (Real.exp_pos _).le).trans (hgen _ _ hk4 (by linarith))
  have t4b : (N ^ 3 + 1) ^ g * ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ ≤ X := by
    have hnβ0 : 0 < n ^ β := Real.rpow_pos_of_pos hn0 _
    have h1 : (n ^ β) ^ 2 / n ≤ Real.exp (-(L / 2)) := by
      have e1 : (n ^ β) ^ 2 / n = n ^ (2 * β - 1) := by
        rw [← Real.rpow_mul_natCast hn0.le, Real.rpow_sub hn0, Real.rpow_one]; congr 2; push_cast; ring
      rw [e1, Real.rpow_def_of_pos hn0]
      refine Real.exp_le_exp.2 ?_
      nlinarith only [hβ1, hL0]
    have h2 : ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ ≤ Real.exp (-(n ^ β / 4)) := by
      calc ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ ≤ Real.exp (-(L / 2)) ^ ⌈n ^ β⌉₊ :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = Real.exp ((⌈n ^ β⌉₊ : ℝ) * (-(L / 2))) := (Real.exp_nat_mul _ _).symm
        _ ≤ Real.exp (-(n ^ β / 4)) := by
            refine Real.exp_le_exp.2 ?_
            have h3 : n ^ β ≤ (⌈n ^ β⌉₊ : ℝ) := Nat.le_ceil _
            nlinarith only [h3, hL, hnβ0]
    exact (mul_le_mul_of_nonneg_left h2 (by positivity)).trans t4a
  -- assembly
  have hg3 : ((g - 3 : ℕ) : ℝ) ≤ g := by exact_mod_cast Nat.sub_le _ _
  have t2' : ((g - 3 : ℕ) : ℝ) * (n ^ 3 * g * (2 * ((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) /
      (n ^ e) ^ s₁)) ≤ g * (2 * g * X) := mul_le_mul hg3 t2 (by positivity) (by linarith)
  have t4 : ((g : ℝ) - 3) * ((N ^ 3 + 1) ^ g * (3 * Real.exp (-(n ^ β / 4)) +
      ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊)) ≤ g * (4 * X) := by
    have h1 : (N ^ 3 + 1) ^ g * (3 * Real.exp (-(n ^ β / 4)) + ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊) ≤
        4 * X := by
      have : (N ^ 3 + 1) ^ g * (3 * Real.exp (-(n ^ β / 4)) + ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊) =
        3 * ((N ^ 3 + 1) ^ g * Real.exp (-(n ^ β / 4))) +
          (N ^ 3 + 1) ^ g * ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ := by ring
      rw [this]; linarith
    exact mul_le_mul (by linarith) h1 (by positivity) (by linarith)
  have hbh : b * (2 * h81 N n b α β8) ≤ 4 * X := by
    calc b * (2 * h81 N n b α β8) ≤ 1 * (2 * h81 N n b α β8) :=
          mul_le_mul_of_nonneg_right (hbX.trans hX1) (by linarith)
      _ ≤ 4 * X := by linarith
  have hsum : b + 2 * h81 N n b α β8 + b * (2 * h81 N n b α β8) +
      etaABC g N n m r e β (h81 N n b α β8) s₁ ≤ (6 * g ^ 2 + 13 * g + 14) * X := by
    unfold etaABC
    rw [← hLd]
    nlinarith only [hbX, hh, hbh, t1, t2', t3, t4]
  -- the constant is at most `n³`
  have hLn : L ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hgn : 1000 * (g : ℝ) ≤ n := by
    refine le_trans ?_ (hconst.trans hLn)
    have : 0 ≤ (3 * (M : ℝ) + 1) * g := by positivity
    linarith
  have hK : 6 * (g : ℝ) ^ 2 + 13 * g + 14 ≤ n ^ 3 := by
    have h1 : (g : ℝ) ^ 2 ≤ n ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : (14 : ℝ) ≤ n := by linarith
    have h3 : n ^ 3 = n * n ^ 2 := by ring
    have h4 : n ≤ n ^ 2 := by nlinarith only [hn1]
    have h5 : 14 * n ^ 2 ≤ n * n ^ 2 := mul_le_mul_of_nonneg_right h2 (by positivity)
    rw [h3]
    nlinarith only [h1, h2, h4, h5, hgn, hg4]
  calc _ ≤ (6 * g ^ 2 + 13 * g + 14) * X := hsum
    _ ≤ n ^ 3 * X := mul_le_mul_of_nonneg_right hK hX0.le
    _ = (n ^ T)⁻¹ := by rw [hXT, pow_add]; field_simp

end KSSS.Sec9
