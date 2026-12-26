/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9StageB

/-!
# §9, stage B: the arithmetic of the parameters (plain real variables)

The numerical conditions of the coupled regularization rounds (`hA1`–`hA3` of `rounds_good`) and
of `out84_stageB` (`hN2`–`hN5`), proved over plain real variables from a handful of "slack"
inequalities. The variables are `n = |U_k|`, `a = |𝒜*|`, `m = |E(G*)|`, the densities `p, q`, the
tail parameter `γ` of `jdeg_whp` and the constant `K` of the degree bound

  `D_r = K γ p^{3(r+1)} n^{r+1}` (`DmB`), which is `g Λ_{r+4}` of `jdeg_whp`.

The size facts used are `p n² ≤ 4m` (from `card_Gstar_ge`), `p² q n m ≤ 24 a` (from `avg_regOut`)
and `a ≤ n³`. The binomial coefficients are bounded below by `C(N, r) ≥ ((N + 1)/2)^r / r!` for
`2r ≤ N + 1` (`choose_ge_half`, from Mathlib's `Nat.pow_le_choose`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset

/-- **Lower bound for binomial coefficients**: `C(N, r) ≥ ((N + 1)/2)^r / r!` when `2r ≤ N + 1`. -/
theorem choose_ge_half {N r : ℕ} (h : 2 * r ≤ N + 1) :
    (((N : ℝ) + 1) / 2) ^ r / (r.factorial : ℝ) ≤ (N.choose r : ℝ) := by
  refine le_trans ?_ (Nat.pow_le_choose r N)
  have h1 : ((N : ℝ) + 1) / 2 ≤ ((N + 1 - r : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    have : (2 * r : ℝ) ≤ N + 1 := by exact_mod_cast h
    linarith
  have h0 : (0 : ℝ) ≤ ((N : ℝ) + 1) / 2 := by positivity
  have hf : (0 : ℝ) < (r.factorial : ℝ) := by exact_mod_cast r.factorial_pos
  refine div_le_div_of_nonneg_right ?_ hf.le
  have := pow_le_pow_left₀ h0 h1 r
  simpa using this

/-- The stage-B degree bound `D_r = K γ p^{3(r+1)} n^{r+1}`. -/
noncomputable def DmB (K γ p n : ℝ) (r : ℕ) : ℝ := K * γ * p ^ (3 * (r + 1)) * n ^ (r + 1)

theorem DmB_nonneg {K γ p n : ℝ} (hK : 0 ≤ K) (hγ : 0 ≤ γ) (hp : 0 ≤ p) (hn : 0 ≤ n) (r : ℕ) :
    0 ≤ DmB K γ p n r := by
  unfold DmB; positivity

/-! ### The hypotheses of the rounds -/

/-- **`hA3`**: `2·2^{r+2} D_r / C(a, r+1) ≤ B / n^{2r+2}` (with `B = n^β` in the application). -/
theorem hA3_num {n p q K γ B : ℝ} {r an : ℕ} (hn : 0 < n) (hp : 0 < p) (hq : 0 < q)
    (hK : 0 ≤ K) (hγ : 0 ≤ γ) (han : 2 * (r + 1) ≤ an)
    (ha : p ^ 3 * q * n ^ 3 ≤ 96 * an)
    (hS : 2 ^ (r + 3) * ((r + 1).factorial : ℝ) * 192 ^ (r + 1) * (K * γ) ≤ q ^ (r + 1) * B) :
    2 * 2 ^ (r + 2) * DmB K γ p n r / (an.choose (r + 1) : ℝ) ≤ B / n ^ (2 * r + 2) := by
  set P : ℝ := (p ^ 3 * n ^ 3) ^ (r + 1) with hPdef
  have hP : 0 < P := by positivity
  have hf : (0 : ℝ) < ((r + 1).factorial : ℝ) := by exact_mod_cast (r + 1).factorial_pos
  set L : ℝ := q ^ (r + 1) * P / (192 ^ (r + 1) * ((r + 1).factorial : ℝ)) with hLdef
  have hL0 : 0 < L := by positivity
  have hLc : L ≤ (an.choose (r + 1) : ℝ) := by
    refine le_trans ?_ (choose_ge_half (by omega))
    have h1 : p ^ 3 * q * n ^ 3 / 192 ≤ ((an : ℝ) + 1) / 2 := by linarith
    have h2 := pow_le_pow_left₀ (by positivity) h1 (r + 1)
    have h3 : L = (p ^ 3 * q * n ^ 3 / 192) ^ (r + 1) / ((r + 1).factorial : ℝ) := by
      rw [hLdef, hPdef, div_pow, div_div]; ring
    rw [h3]
    exact div_le_div_of_nonneg_right h2 hf.le
  have hc : 0 < (an.choose (r + 1) : ℝ) := lt_of_lt_of_le hL0 hLc
  have hB : 0 ≤ B := by
    have : 0 ≤ q ^ (r + 1) * B := le_trans (by positivity) hS
    exact nonneg_of_mul_nonneg_right this (by positivity)
  rw [div_le_div_iff₀ hc (by positivity)]
  have e1 : 2 * 2 ^ (r + 2) * DmB K γ p n r * n ^ (2 * r + 2) = 2 ^ (r + 3) * (K * γ) * P := by
    rw [hPdef]; unfold DmB; ring
  rw [e1]
  have h4 : 2 ^ (r + 3) * (K * γ) * P ≤ B * L := by
    rw [hLdef, mul_div_assoc', le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right hS hP.le
    nlinarith [this]
  exact h4.trans (mul_le_mul_of_nonneg_left hLc hB)

/-- **`hA2`**: the degree bound for `𝔥 = 𝔥¹ ∪ 𝔥² ∪ 𝔊` against `C(a − 1, r + 1)`. -/
theorem hA2_num {n δ : ℝ} {Dm : ℕ → ℝ} {r an : ℕ} (hD0 : ∀ r', 0 ≤ Dm r')
    (han : 2 * (r + 1) ≤ an)
    (h1 : 6 * n ^ 2 ≤ δ * an)
    (h2 : ∀ r' ≤ r, 18 * Dm r' ≤ δ * (an : ℝ) ^ (r' + 1))
    (hδ : ((r : ℝ) + 2) * δ * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ)) ≤ 1) :
    (6 * n ^ 2 * (an : ℝ) ^ r + ∑ r' ∈ range r, 2 * (9 * Dm r') * (an : ℝ) ^ (r - r') + Dm r) *
        (36 * 2 ^ (r + 2)) ≤ ((an - 1).choose (r + 1) : ℝ) := by
  set A : ℝ := (an : ℝ)
  have hA0 : 0 ≤ A := Nat.cast_nonneg _
  have t1 : 6 * n ^ 2 * A ^ r ≤ δ * A ^ (r + 1) := by
    calc 6 * n ^ 2 * A ^ r ≤ δ * A * A ^ r := mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = δ * A ^ (r + 1) := by ring
  have t2 : ∑ r' ∈ range r, 2 * (9 * Dm r') * A ^ (r - r') ≤ ∑ _r' ∈ range r, δ * A ^ (r + 1) := by
    refine sum_le_sum fun r' hr' => ?_
    have hr'r : r' < r := mem_range.1 hr'
    have := h2 r' hr'r.le
    calc 2 * (9 * Dm r') * A ^ (r - r') = 18 * Dm r' * A ^ (r - r') := by ring
      _ ≤ δ * A ^ (r' + 1) * A ^ (r - r') := mul_le_mul_of_nonneg_right this (by positivity)
      _ = δ * A ^ (r + 1) := by rw [mul_assoc, ← pow_add]; congr 2; omega
  have t3 : Dm r ≤ δ * A ^ (r + 1) := by
    have := h2 r le_rfl
    linarith [hD0 r]
  rw [sum_const, card_range, nsmul_eq_mul] at t2
  have hsum : 6 * n ^ 2 * A ^ r + ∑ r' ∈ range r, 2 * (9 * Dm r') * A ^ (r - r') + Dm r ≤
      ((r : ℝ) + 2) * (δ * A ^ (r + 1)) := by linarith
  have hch : A ^ (r + 1) / (2 ^ (r + 1) * ((r + 1).factorial : ℝ)) ≤
      ((an - 1).choose (r + 1) : ℝ) := by
    refine le_trans (le_of_eq ?_) (choose_ge_half (N := an - 1) (by omega))
    have : ((an - 1 : ℕ) : ℝ) + 1 = A := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this, div_pow]; ring
  refine le_trans ?_ hch
  have hf : (0 : ℝ) < 2 ^ (r + 1) * ((r + 1).factorial : ℝ) := by
    have := (r + 1).factorial_pos; positivity
  rw [le_div_iff₀ hf]
  have hc : 0 ≤ 36 * (2 : ℝ) ^ (r + 2) := by positivity
  calc (6 * n ^ 2 * A ^ r + ∑ r' ∈ range r, 2 * (9 * Dm r') * A ^ (r - r') + Dm r) *
        (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ))
      ≤ ((r : ℝ) + 2) * (δ * A ^ (r + 1)) * (36 * 2 ^ (r + 2)) *
          (2 ^ (r + 1) * ((r + 1).factorial : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsum hc) hf.le
    _ = (((r : ℝ) + 2) * δ * (36 * 2 ^ (r + 2)) * (2 ^ (r + 1) * ((r + 1).factorial : ℝ))) *
          A ^ (r + 1) := by ring
    _ ≤ 1 * A ^ (r + 1) := mul_le_mul_of_nonneg_right hδ (by positivity)
    _ = A ^ (r + 1) := one_mul _

/-! ### The numerical conditions of `out84_stageB` -/

/-- **`hN3`**: `a · 9D_r ≤ C a^{r+2}/m^{r+1}`. -/
theorem hN3_num {n p q K γ C a m : ℝ} {r : ℕ} (hn : 0 ≤ n) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq : 0 < q) (hK : 0 ≤ K) (hγ : 0 ≤ γ) (ha : 0 ≤ a) (hm : 0 < m)
    (h24 : p ^ 2 * q * n * m ≤ 24 * a)
    (hS : 9 * 24 ^ (r + 1) * (K * γ) * p ≤ C * q ^ (r + 1)) :
    a * (9 * DmB K γ p n r) ≤ C * a ^ (r + 2) / m ^ (r + 1) := by
  rw [le_div_iff₀ (by positivity)]
  have hX : (p ^ 2 * q * n * m) ^ (r + 1) ≤ (24 * a) ^ (r + 1) :=
    pow_le_pow_left₀ (by positivity) h24 _
  have hpp : p ^ (r + 1) ≤ p := pow_le_of_le_one hp0 hp1 (by omega)
  have hqr : 0 < q ^ (r + 1) := by positivity
  have hKγ : 0 ≤ K * γ := mul_nonneg hK hγ
  refine le_of_mul_le_mul_right ?_ hqr
  calc a * (9 * DmB K γ p n r) * m ^ (r + 1) * q ^ (r + 1)
      = a * 9 * (K * γ) * p ^ (r + 1) * (p ^ 2 * q * n * m) ^ (r + 1) := by unfold DmB; ring
    _ ≤ a * 9 * (K * γ) * p * (24 * a) ^ (r + 1) := by
        have h0 : 0 ≤ a * 9 * (K * γ) := by positivity
        exact mul_le_mul (mul_le_mul_of_nonneg_left hpp h0) hX (by positivity) (by positivity)
    _ = a ^ (r + 2) * (9 * 24 ^ (r + 1) * (K * γ) * p) := by ring
    _ ≤ a ^ (r + 2) * (C * q ^ (r + 1)) := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = C * a ^ (r + 2) * q ^ (r + 1) := by ring

/-- **`hN2`**: `2(log a)² ≤ e · a^{r+1}/m^{r+1}` (with `e = n^{−1/C}` in the application). -/
theorem hN2_num {n p q e a m : ℝ} {r : ℕ} (hn : 1 ≤ n) (ha1 : 1 ≤ a) (ha3 : a ≤ n ^ 3)
    (hm : 0 < m) (he : 0 ≤ e) (h24 : p ^ 2 * q * n * m ≤ 24 * a) (hpq : 24 ≤ p ^ 2 * q * n)
    (hS : 2 * (3 * Real.log n) ^ 2 * 24 ≤ e * (p ^ 2 * q * n)) :
    2 * Real.log a ^ 2 ≤ e * a ^ (r + 1) / m ^ (r + 1) := by
  have hla0 : 0 ≤ Real.log a := Real.log_nonneg ha1
  have hla : Real.log a ≤ 3 * Real.log n := by
    have := Real.log_le_log (by linarith) ha3
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlog : Real.log a ^ 2 ≤ (3 * Real.log n) ^ 2 := pow_le_pow_left₀ hla0 hla 2
  -- `a/m ≥ p²qn/24 ≥ 1`
  have ham : p ^ 2 * q * n / 24 ≤ a / m := by
    rw [div_le_div_iff₀ (by norm_num) hm]; linarith
  have ham1 : 1 ≤ a / m := le_trans (by rw [le_div_iff₀ (by norm_num)]; linarith) ham
  have hpow : a / m ≤ (a / m) ^ (r + 1) := by
    calc a / m = (a / m) ^ 1 := (pow_one _).symm
      _ ≤ (a / m) ^ (r + 1) := pow_le_pow_right₀ ham1 (by omega)
  rw [mul_div_assoc, ← div_pow]
  have h1 : e * (p ^ 2 * q * n / 24) ≤ e * (a / m) ^ (r + 1) :=
    mul_le_mul_of_nonneg_left (ham.trans hpow) he
  have h2 : 2 * Real.log a ^ 2 ≤ e * (p ^ 2 * q * n / 24) := by
    rw [mul_div_assoc']
    rw [le_div_iff₀ (by norm_num)]
    nlinarith
  linarith

/-- **`hN4`**: `n^{1−β} m ≤ a` (with `Bm = n^{1−β}`). -/
theorem hN4_num {n p q Bm a m : ℝ} (hm : 0 ≤ m) (h24 : p ^ 2 * q * n * m ≤ 24 * a)
    (hS : 24 * Bm ≤ p ^ 2 * q * n) : Bm * m ≤ a := by
  nlinarith

/-- **`hN5`**: `n^{2−β} ≤ m` (with `B2 = n^{2−β}`). -/
theorem hN5_num {n p B2 m : ℝ} (hm : p * n ^ 2 ≤ 4 * m) (hS : 4 * B2 ≤ p * n ^ 2) : B2 ≤ m := by
  linarith

end KSSS.Sec9
