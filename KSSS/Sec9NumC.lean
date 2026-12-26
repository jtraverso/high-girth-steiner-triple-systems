/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9NumB
public import KSSS.Sec9AsmD

/-!
# §9: the parameter regime of Prop. 9.6, the error terms

With `L = log n`, all error terms are compared with `e^{−T L} = n^{−T}`, `T = 6g(P+1)s`, where `s` is the
exponent of Corollary 2.7 used in §9.2–§9.4 and `s₁ = A(s + 1)` the one of stage B. The conditions
(`RegL`, true for large `n`) allow `s` up to a constant times `log n`; this is what makes the error of the
output superpolynomially small when that of the input is.

* `RegL`, `RegL_ev`;
* `pow_self_le`: `(as)^{as} ≤ (n^{e/2})^s`;
* `tailS_le`, **`fin_ok`**: the total failure probability (`hfin` of `regN_of`).

The bound of `stage_ABC` is treated in `Sec9NumD`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg

/-- The conditions on `n` for the error terms. -/
structure RegL (n : ℝ) (g M ℓ : ℕ) (e β α : ℝ) : Prop where
  hn : 1 ≤ n
  hL : 1000 * ((3 * (M : ℝ) + 1) * g + 3 * g + 12 * M + 40 * ((ℓ : ℝ) + 1) * g + 100) ≤ Real.log n
  hlog : 6 * (g : ℝ) * Real.log (Real.log n) ≤ e / 2 * Real.log n
  hLe : 8 * Real.log n ^ 2 ≤ n ^ e
  hLβ : 8 * Real.log n ^ 2 ≤ n ^ β
  hLα : 8 * Real.log n ^ 2 ≤ n ^ α
  hLh : 8 * Real.log n ^ 2 ≤ n ^ (1 / 2 : ℝ)

theorem ev_logsq {δ : ℝ} (hδ : 0 < δ) : ∀ᶠ n : ℝ in Filter.atTop, 8 * Real.log n ^ 2 ≤ n ^ δ := by
  have h1 := eventually_mul_log_le_rpow (by positivity : 0 < δ / 2) 8
  filter_upwards [h1, Filter.eventually_ge_atTop 1] with n h2 hn
  have hL := Real.log_nonneg hn
  have h3 : (8 * Real.log n) ^ 2 ≤ (n ^ (δ / 2)) ^ 2 := pow_le_pow_left₀ (by positivity) h2 2
  have e1 : (n ^ (δ / 2)) ^ 2 = n ^ δ := by
    rw [← Real.rpow_mul_natCast (by linarith)]; congr 1; push_cast; ring
  rw [e1] at h3
  nlinarith only [h3, sq_nonneg (Real.log n)]

theorem RegL_ev (g M ℓ : ℕ) {e β α : ℝ} (he : 0 < e) (hβ : 0 < β) (hα : 0 < α) :
    ∀ᶠ n : ℝ in Filter.atTop, RegL n g M ℓ e β α := by
  have hlog := Real.tendsto_log_atTop
  have h1 : ∀ᶠ x : ℝ in Filter.atTop, (12 * (g : ℝ) / e) * Real.log x ≤ x ^ (1 : ℝ) :=
    eventually_mul_log_le_rpow one_pos _
  filter_upwards [Filter.eventually_ge_atTop 1, hlog.eventually (Filter.eventually_ge_atTop
    (1000 * ((3 * (M : ℝ) + 1) * g + 3 * g + 12 * M + 40 * ((ℓ : ℝ) + 1) * g + 100))),
    hlog.eventually h1, ev_logsq he, ev_logsq hβ, ev_logsq hα, ev_logsq (by norm_num : (0 : ℝ) < 1 / 2)]
    with n a1 a2 a3 a4 a5 a6 a7
  refine ⟨a1, a2, ?_, a4, a5, a6, a7⟩
  rw [Real.rpow_one] at a3
  have h2 := mul_le_mul_of_nonneg_left a3 (by positivity : 0 ≤ e / 2)
  calc 6 * (g : ℝ) * Real.log (Real.log n) = e / 2 * (12 * (g : ℝ) / e * Real.log (Real.log n)) := by
        field_simp; ring
    _ ≤ e / 2 * Real.log n := h2

section Err

variable {n e β α : ℝ} {g M ℓ : ℕ}

theorem RegL.L1 (h : RegL n g M ℓ e β α) : 100000 ≤ Real.log n := by
  refine le_trans ?_ h.hL
  have h1 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have h2 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have h3 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have h4 : 0 ≤ (3 * (M : ℝ) + 1) * g + 3 * g + 12 * M + 40 * ((ℓ : ℝ) + 1) * g := by positivity
  linarith

theorem npow_exp (hn : 0 < n) (k : ℕ) : n ^ k = Real.exp (k * Real.log n) := by
  rw [mul_comm, Real.exp_mul, Real.exp_log hn, Real.rpow_natCast]

theorem npow_inv_exp (hn : 0 < n) (k : ℕ) : (n ^ k)⁻¹ = Real.exp (-(k * Real.log n)) := by
  rw [npow_exp hn, Real.exp_neg]

/-- `(as)^{as} ≤ (n^{e/2})^s` for `a ≤ 6g`, `as ≤ log n`. -/
theorem pow_self_le (h : RegL n g M ℓ e β α) {a s : ℕ} (ha : a ≤ 6 * g) (hs : 1 ≤ a * s)
    (has : ((a * s : ℕ) : ℝ) ≤ Real.log n) :
    ((a * s : ℕ) : ℝ) ^ (a * s) ≤ (n ^ (e / 2)) ^ s := by
  have hn0 : 0 < n := by linarith [h.hn]
  have hL := h.L1
  have hx : (1 : ℝ) ≤ ((a * s : ℕ) : ℝ) := by exact_mod_cast hs
  have h1 : Real.log ((a * s : ℕ) : ℝ) ≤ Real.log (Real.log n) :=
    Real.log_le_log (by linarith) has
  have hLL : 0 ≤ Real.log (Real.log n) := Real.log_nonneg (by linarith)
  have h2 : ((a * s : ℕ) : ℝ) ^ (a * s) = Real.exp (((a * s : ℕ) : ℝ) * Real.log ((a * s : ℕ) : ℝ)) := by
    exact npow_exp (lt_of_lt_of_le one_pos hx) (a * s)
  have h3 : (n ^ (e / 2)) ^ s = Real.exp ((s : ℝ) * (e / 2 * Real.log n)) := by
    rw [Real.rpow_def_of_pos hn0, ← Real.exp_nat_mul]; congr 1; ring
  rw [h2, h3]
  refine Real.exp_le_exp.2 ?_
  have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have ha' : (a : ℝ) ≤ 6 * g := by exact_mod_cast ha
  calc ((a * s : ℕ) : ℝ) * Real.log ((a * s : ℕ) : ℝ)
      ≤ ((a * s : ℕ) : ℝ) * Real.log (Real.log n) := mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = (s : ℝ) * ((a : ℝ) * Real.log (Real.log n)) := by push_cast; ring
    _ ≤ (s : ℝ) * (6 * g * Real.log (Real.log n)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ha' hLL) hs0
    _ ≤ (s : ℝ) * (e / 2 * Real.log n) := mul_le_mul_of_nonneg_left h.hlog hs0

/-- `(as)^{as}/(n^e)^s ≤ 1/(n^{e/2})^s`. -/
theorem tail_quot (h : RegL n g M ℓ e β α) {a s : ℕ} (ha : a ≤ 6 * g) (hs : 1 ≤ a * s)
    (has : ((a * s : ℕ) : ℝ) ≤ Real.log n) :
    ((a * s : ℕ) : ℝ) ^ (a * s) / (n ^ e) ^ s ≤ ((n ^ (e / 2)) ^ s)⁻¹ := by
  have hn0 : 0 < n := by linarith [h.hn]
  have hv : 0 < (n ^ (e / 2)) ^ s := pow_pos (Real.rpow_pos_of_pos hn0 _) _
  have e1 : (n ^ e) ^ s = (n ^ (e / 2)) ^ s * (n ^ (e / 2)) ^ s := by
    rw [← mul_pow, ← Real.rpow_add hn0]; congr 2; ring
  rw [e1, div_le_iff₀ (by positivity), ← mul_assoc, inv_mul_cancel₀ hv.ne', one_mul]
  exact pow_self_le h ha hs has

theorem tailS_le (h : RegL n g M ℓ e β α) {s : ℕ} (hs1 : 1 ≤ s)
    (has : ((6 * g * s : ℕ) : ℝ) ≤ Real.log n) :
    tailS g s (n ^ e) ≤ 2 * g * ((n ^ (e / 2)) ^ s)⁻¹ := by
  have hn0 : 0 < n := by linarith [h.hn]
  have hv : 0 ≤ ((n ^ (e / 2)) ^ s)⁻¹ := by positivity
  unfold tailS
  refine (sum_le_sum (g := fun _ => 2 * ((n ^ (e / 2)) ^ s)⁻¹) fun j hj => ?_).trans ?_
  · obtain ⟨h4, hjg⟩ := mem_Icc.1 hj
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left (tail_quot h (Nat.mul_le_mul_left _ hjg)
      (Nat.mul_pos (by omega) hs1) (le_trans ?_ has)) (by norm_num)
    exact_mod_cast Nat.mul_le_mul_right s (Nat.mul_le_mul_left 6 hjg)
  · rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
    have h1 : ((g + 1 - 4 : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : g + 1 - 4 ≤ g)
    nlinarith only [h1, hv]

/-- **The total failure probability** (`hfin`): arithmetic. -/
theorem fin_ok (h : RegL n g M ℓ e β α) (hg : 1 ≤ g) (he : e ≤ 1) {N η x1 x2 x3 : ℝ} {s : ℕ} (hs1 : 1 ≤ s)
    (hN0 : 0 ≤ N) (hN : N ≤ n ^ M) (hη : η ≤ (n ^ 2)⁻¹) (hx1 : n ^ e ≤ x1) (hx2 : n ^ e ≤ x2)
    (hx3 : n ^ e ≤ x3) (has : ((6 * g * s : ℕ) : ℝ) ≤ Real.log n)
    (hes : 12 * (M : ℝ) + 2 ≤ e / 2 * s) :
    4 * η + (12 + 16 * (ℓ : ℝ)) * N ^ 12 *
      (Real.exp (-x1) + Real.exp (-x2) + Real.exp (-x3) + tailS g s (n ^ e)) ≤ n ^ (-e) := by
  have hn0 : 0 < n := by linarith [h.hn]
  have hn1 := h.hn
  have hL := h.L1
  set L := Real.log n with hLd
  set Y : ℝ := (n ^ (12 * M + 2))⁻¹ with hY
  have hY0 : 0 ≤ Y := by positivity
  have hYe : Y = Real.exp (-(((12 * M + 2 : ℕ) : ℝ) * L)) := npow_inv_exp hn0 _
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hℓ0 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg _
  have hLM : 12 * (M : ℝ) + 2 ≤ L := by
    refine le_trans ?_ h.hL
    have : 0 ≤ (3 * (M : ℝ) + 1) * g + 3 * g + 40 * ((ℓ : ℝ) + 1) * g := by positivity
    linarith
  -- the exponentials
  have hexp : ∀ x, n ^ e ≤ x → Real.exp (-x) ≤ Y := by
    intro x hx
    rw [hYe]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    push_cast
    have h1 : (12 * (M : ℝ) + 2) * L ≤ L * L := mul_le_mul_of_nonneg_right hLM (by linarith)
    nlinarith only [h1, hx, h.hLe, sq_nonneg L]
  -- the tails
  have htail : tailS g s (n ^ e) ≤ 2 * g * Y := by
    refine (tailS_le h hs1 has).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [hYe, Real.rpow_def_of_pos hn0, ← Real.exp_nat_mul, ← Real.exp_neg]
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    push_cast
    calc (12 * (M : ℝ) + 2) * L ≤ (e / 2 * s) * L := mul_le_mul_of_nonneg_right hes (by linarith)
      _ = (s : ℝ) * (L * (e / 2)) := by ring
  have hN12 : N ^ 12 ≤ n ^ (12 * M) := by
    calc N ^ 12 ≤ (n ^ M) ^ 12 := pow_le_pow_left₀ hN0 hN 12
      _ = n ^ (12 * M) := by rw [← pow_mul]; congr 1; ring
  have hsum : Real.exp (-x1) + Real.exp (-x2) + Real.exp (-x3) + tailS g s (n ^ e) ≤
      (3 + 2 * g) * Y := by
    have := hexp x1 hx1; have := hexp x2 hx2; have := hexp x3 hx3; linarith
  have hYn : n ^ (12 * M) * Y = (n ^ 2)⁻¹ := by
    rw [hY, pow_add]; field_simp
  have h1 : (12 + 16 * (ℓ : ℝ)) * N ^ 12 * (Real.exp (-x1) + Real.exp (-x2) + Real.exp (-x3) +
      tailS g s (n ^ e)) ≤ (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g) * (n ^ 2)⁻¹ := by
    calc _ ≤ (12 + 16 * (ℓ : ℝ)) * N ^ 12 * ((3 + 2 * g) * Y) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ ≤ (12 + 16 * (ℓ : ℝ)) * n ^ (12 * M) * ((3 + 2 * g) * Y) := by gcongr
      _ = (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g) * (n ^ (12 * M) * Y) := by ring
      _ = _ := by rw [hYn]
  -- the constant is at most `n`
  have hLn : L ≤ n := (Real.log_le_sub_one_of_pos hn0).trans (by linarith)
  have hK : 4 + (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g) ≤ n := by
    refine le_trans ?_ (h.hL.trans hLn)
    have h2 : 0 ≤ (M : ℝ) * g := by positivity
    have h3 : 0 ≤ (ℓ : ℝ) * g := by positivity
    have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
    nlinarith only [h2, h3, hg1, hℓ0, hM0, mul_le_mul_of_nonneg_left hg1 hℓ0]
  have h4 : 4 * η + (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g) * (n ^ 2)⁻¹ ≤ n⁻¹ := by
    have h5 : 0 ≤ (n ^ 2)⁻¹ := by positivity
    calc 4 * η + (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g) * (n ^ 2)⁻¹
        ≤ (4 + (12 + 16 * (ℓ : ℝ)) * (3 + 2 * g)) * (n ^ 2)⁻¹ := by linarith
      _ ≤ n * (n ^ 2)⁻¹ := mul_le_mul_of_nonneg_right hK h5
      _ = n⁻¹ := by field_simp
  have h6 : n⁻¹ ≤ n ^ (-e) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  linarith

end Err

end KSSS.Sec9
