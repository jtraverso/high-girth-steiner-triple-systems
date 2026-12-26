/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Thm81Prod

/-!
# §8, proof of Theorem 8.1: evaluation of the product formula (8.1)

With `m = |E(0)|/3`, `A(t) = (m − t) f_edge(t) = |𝒜(0)| p(t)³ e^{−ρ(t)}` and `p(t) = (m − t)/m`:

* `harm_ge`: `Σ_{t<b} 1/(m − t) ≥ log((m+1)/(m − b + 1))` (the harmonic sum
  `Σ f_edge/A = log(1/p) + O(1)` of the paper, lower bound);
* `exp_harm_le`: `exp(−aκ Σ_{t<b} 1/(m−t)) ≤ ((m−b+1)/(m+1))^a · exp(a(1−κ) log(m+1))`;
* `prod_q81_eq`: the product over the steps factors over the chosen triangles;
* **`sum_prod_q81_le`**: `Σ_f ∏_{t<τ} q81 f t ≤ e² (16m/(r_low|𝒜(0)|))^{r₁} (2p(τ))^{r₂}` if
  `9δ(r₁ + r₂) log(m + 1) ≤ 1` and `r₁(r₂ + 3r₁) ≤ m − τ + 1`.
-/

@[expose] public section

namespace KSSS.Process

open Finset

/-- The harmonic sum `Σ_{t<b} 1/(m − t)`. -/
noncomputable def H81 (m : ℝ) (b : ℕ) : ℝ := ∑ t ∈ range b, 1 / (m - t)

/-- **Harmonic lower bound.** -/
theorem harm_ge (m : ℝ) : ∀ b : ℕ, (b : ℝ) ≤ m → Real.log ((m + 1) / (m - b + 1)) ≤ H81 m b
  | 0, hb => by
    have : m + 1 ≠ 0 := by simp at hb; linarith
    simp [H81, div_self this]
  | b + 1, hb => by
    push_cast at hb
    have ih := harm_ge m b (by linarith)
    unfold H81 at ih ⊢
    rw [sum_range_succ]
    have h1 : 0 < m - b := by linarith
    have h2 : 0 < m - b + 1 := by linarith
    have h3 : 0 < m + 1 := by have : (0 : ℝ) ≤ b := Nat.cast_nonneg _; linarith
    have e : (m + 1) / (m - ((b + 1 : ℕ) : ℝ) + 1) =
        (m + 1) / (m - b + 1) * ((m - b + 1) / (m - b)) := by
      push_cast
      have n1 := h1.ne'
      have n2 := h2.ne'
      have e3 : m - (b + 1) + 1 = m - b := by ring
      rw [e3]
      field_simp
    rw [e, Real.log_mul (by positivity) (by positivity)]
    have h4 : Real.log ((m - b + 1) / (m - b)) ≤ 1 / (m - b) := by
      have := Real.log_le_sub_one_of_pos (show 0 < (m - b + 1) / (m - b) by positivity)
      have e2 : (m - b + 1) / (m - b) - 1 = 1 / (m - b) := by
        rw [div_sub_one h1.ne']; congr 1; ring
      linarith
    linarith

/-- `0 ≤ log((m+1)/(m−b+1)) ≤ log(m+1)`. -/
theorem logratio_bounds {m : ℝ} {b : ℕ} (hb : (b : ℝ) ≤ m) :
    0 ≤ Real.log ((m + 1) / (m - b + 1)) ∧ Real.log ((m + 1) / (m - b + 1)) ≤ Real.log (m + 1) := by
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h2 : 1 ≤ m - b + 1 := by linarith
  have h3 : 0 < m + 1 := by linarith
  constructor
  · apply Real.log_nonneg
    rw [le_div_iff₀ (by linarith)]; linarith
  · apply Real.log_le_log (by positivity)
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- **`exp(−aκH) ≤ z^a e^{a(1−κ)ℓ}`** with `z = (m−b+1)/(m+1)`, `ℓ = log(1/z)`. -/
theorem exp_harm_le {m κ : ℝ} {b : ℕ} (hb : (b : ℝ) ≤ m) (hκ0 : 0 ≤ κ) (a : ℕ) :
    Real.exp (-((a : ℝ) * κ * H81 m b)) ≤
      ((m - b + 1) / (m + 1)) ^ a *
        Real.exp ((a : ℝ) * (1 - κ) * Real.log ((m + 1) / (m - b + 1))) := by
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have h2 : 0 < m - b + 1 := by linarith
  have h3 : 0 < m + 1 := by linarith
  set ℓ := Real.log ((m + 1) / (m - b + 1)) with hℓ
  have hH := harm_ge m b hb
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg _
  have hz : Real.exp (-ℓ) = (m - b + 1) / (m + 1) := by
    rw [Real.exp_neg, hℓ, Real.exp_log (by positivity), inv_div]
  calc Real.exp (-((a : ℝ) * κ * H81 m b)) ≤ Real.exp (-((a : ℝ) * κ * ℓ)) := by
        apply Real.exp_le_exp.2
        have := mul_le_mul_of_nonneg_left hH (mul_nonneg ha hκ0)
        linarith
    _ = Real.exp ((a : ℝ) * (-ℓ)) * Real.exp ((a : ℝ) * (1 - κ) * ℓ) := by
        rw [← Real.exp_add]; congr 1; ring
    _ = _ := by rw [Real.exp_nat_mul, hz]

/-- `(m − b + 1)/(m + 1) ≤ 2(m − b)/m` for `b + 1 ≤ m`. -/
theorem ratio_le_two {m : ℝ} {b : ℕ} (hb : (b : ℝ) + 1 ≤ m) :
    (m - b + 1) / (m + 1) ≤ 2 * ((m - b) / m) := by
  have h0 : (0 : ℝ) ≤ b := Nat.cast_nonneg _
  have hm : 0 < m := by linarith
  rw [div_le_iff₀ (by linarith)]
  have e : 2 * ((m - b) / m) * (m + 1) = 2 * (m - b) * (m + 1) / m := by ring
  rw [e, le_div_iff₀ hm]
  nlinarith

/-- The factor of one chosen triangle. -/
noncomputable def phi81 (κ δ m : ℝ) (fe : ℕ → ℝ) (t : ℕ) : ℝ :=
  1 / ((1 - δ) * ((m - t) * fe t)) * Real.exp (-(3 * κ * H81 m t))

/-- **The product over the steps factors over the chosen triangles.** -/
theorem prod_q81_eq {V : Type*} {Ds : Finset (Finset V)} {τ : ℕ} (κ δ m : ℝ) (fe : ℕ → ℝ) (r2 : ℕ)
    (f : Ds → Fin τ) :
    ∏ t ∈ range τ, q81 κ δ m fe Ds.card r2 f t =
      Real.exp (-((r2 : ℝ) * κ * H81 m τ) +
        κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) *
        ∏ D : Ds, phi81 κ δ m fe (f D) := by
  classical
  have hmaps : ∀ D ∈ (univ : Finset Ds), ((f D : ℕ)) ∈ range τ := fun D _ => mem_range.2 (f D).2
  -- the powers
  have hpow : ∏ t ∈ range τ, (1 / ((1 - δ) * ((m - t) * fe t))) ^ fibN f t =
      ∏ D : Ds, 1 / ((1 - δ) * ((m - (f D : ℕ)) * fe (f D))) := by
    rw [← prod_fiberwise_of_maps_to hmaps]
    refine prod_congr rfl fun t _ => ?_
    rw [prod_congr rfl (g := fun _ => 1 / ((1 - δ) * ((m - t) * fe t))) (fun D hD => by
      rw [(mem_filter.1 hD).2]), prod_const]
    rfl
  -- the number of chosen triangles
  have hfib : ∑ t ∈ range τ, (fibN f t : ℝ) = Ds.card := by
    have := card_eq_sum_card_fiberwise hmaps
    rw [card_univ, Fintype.card_coe] at this
    rw [this]; push_cast; rfl
  -- the later triangles
  have hlat : ∑ t ∈ range τ, (laterN f t : ℝ) / (m - t) = ∑ D : Ds, H81 m (f D) := by
    have e1 : ∀ t, (laterN f t : ℝ) / (m - t) =
        ∑ D : Ds, if t < (f D : ℕ) then 1 / (m - t) else 0 := by
      intro t
      unfold laterN
      rw [card_filter, Nat.cast_sum, sum_div]
      refine sum_congr rfl fun D _ => ?_
      split_ifs <;> simp
    simp_rw [e1]
    rw [sum_comm]
    refine sum_congr rfl fun D _ => ?_
    rw [← sum_filter]
    unfold H81
    congr 1
    ext t
    simp only [mem_filter, mem_range]
    constructor
    · rintro ⟨_, h⟩; exact h
    · intro h; exact ⟨lt_trans h (f D).2, h⟩
  have hsum : ∑ t ∈ range τ, (-(κ * ((r2 : ℝ) + 3 * laterN f t) / (m - t)) +
      κ * fibN f t * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) =
      -((r2 : ℝ) * κ * H81 m τ) - 3 * κ * ∑ D : Ds, H81 m (f D) +
        κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) := by
    have e2 : ∀ t ∈ range τ, (-(κ * ((r2 : ℝ) + 3 * laterN f t) / (m - t)) +
        κ * fibN f t * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) =
        -((r2 : ℝ) * κ * (1 / (m - t))) - 3 * κ * ((laterN f t : ℝ) / (m - t)) +
          (κ * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) * (fibN f t : ℝ) := by
      intro t _; ring
    have s1 : ∑ t ∈ range τ, -((r2 : ℝ) * κ * (1 / (m - t))) = -((r2 : ℝ) * κ * H81 m τ) := by
      rw [sum_neg_distrib, ← mul_sum]; rfl
    have s2 : ∑ t ∈ range τ, 3 * κ * ((laterN f t : ℝ) / (m - t)) =
        3 * κ * ∑ D : Ds, H81 m (f D) := by rw [← mul_sum, hlat]
    have s3 : ∑ t ∈ range τ, κ * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) * (fibN f t : ℝ) =
        κ * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) * Ds.card := by rw [← mul_sum, hfib]
    rw [sum_congr rfl e2, sum_add_distrib, sum_sub_distrib, s1, s2, s3]
    ring
  unfold q81
  rw [prod_mul_distrib, hpow, ← Real.exp_sum, hsum]
  unfold phi81
  rw [prod_mul_distrib, ← Real.exp_sum]
  have e3 : ∑ D : Ds, -(3 * κ * H81 m (f D)) = -(3 * κ * ∑ D : Ds, H81 m (f D)) := by
    rw [sum_neg_distrib, mul_sum]
  rw [e3]
  have e4 : -((r2 : ℝ) * κ * H81 m τ) - 3 * κ * ∑ D : Ds, H81 m (f D) +
      κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) =
      (-((r2 : ℝ) * κ * H81 m τ) + κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) +
        -(3 * κ * ∑ D : Ds, H81 m (f D)) := by ring
  rw [e4, Real.exp_add]
  ring

/-- **The factor of one chosen triangle is `O(1/|𝒜(0)|)`.** -/
theorem phi81_le {δ m A0 rl ep : ℝ} {fe : ℕ → ℝ} {t : ℕ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2)
    (ht : (t : ℝ) + 1 ≤ m) (hA0 : 0 < A0) (hrl : 0 < rl)
    (hfe : (m - t) * fe t = A0 * ((m - t) / m) ^ 3 * ep) (hep : rl ≤ ep) :
    phi81 ((1 - 2 * δ) / (1 + δ)) δ m fe t ≤
      16 / (rl * A0) * Real.exp (9 * δ * Real.log (m + 1)) := by
  have h0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm : 0 < m := by linarith
  have hp : 0 < (m - t) / m := div_pos (by linarith) hm
  have hep0 : 0 < ep := lt_of_lt_of_le hrl hep
  have hκ0 : 0 ≤ (1 - 2 * δ) / (1 + δ) := div_nonneg (by linarith) (by linarith)
  have hk1 : 1 - (1 - 2 * δ) / (1 + δ) = 3 * δ / (1 + δ) := by field_simp; ring
  have hk2 : 0 ≤ 1 - (1 - 2 * δ) / (1 + δ) ∧ 1 - (1 - 2 * δ) / (1 + δ) ≤ 3 * δ := by
    rw [hk1]
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
  obtain ⟨hl0, hl1⟩ := logratio_bounds (m := m) (b := t) (by linarith)
  have he := exp_harm_le (m := m) (b := t) (by linarith) hκ0 3
  have hz := ratio_le_two ht
  have hz0 : 0 ≤ (m - t + 1) / (m + 1) := div_nonneg (by linarith) (by linarith)
  have hexp : Real.exp (((3 : ℕ) : ℝ) * (1 - (1 - 2 * δ) / (1 + δ)) *
      Real.log ((m + 1) / (m - t + 1))) ≤ Real.exp (9 * δ * Real.log (m + 1)) := by
    apply Real.exp_le_exp.2
    push_cast
    have := mul_le_mul hk2.2 hl1 hl0 (by linarith)
    nlinarith [mul_nonneg hk2.1 hl0]
  unfold phi81
  rw [hfe]
  have hden : 0 < (1 - δ) * (A0 * ((m - t) / m) ^ 3 * ep) := by
    have : 0 < 1 - δ := by linarith
    positivity
  calc 1 / ((1 - δ) * (A0 * ((m - t) / m) ^ 3 * ep)) *
        Real.exp (-(3 * ((1 - 2 * δ) / (1 + δ)) * H81 m t))
      ≤ 1 / ((1 - δ) * (A0 * ((m - t) / m) ^ 3 * ep)) *
        (((m - t + 1) / (m + 1)) ^ 3 * Real.exp (9 * δ * Real.log (m + 1))) := by
        refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hden).le
        refine le_trans (by push_cast at he ⊢; exact he) ?_
        exact mul_le_mul_of_nonneg_left hexp (pow_nonneg hz0 3)
    _ ≤ 1 / ((1 / 2) * (A0 * ((m - t) / m) ^ 3 * rl)) *
        ((2 * ((m - t) / m)) ^ 3 * Real.exp (9 * δ * Real.log (m + 1))) := by
        apply mul_le_mul _ _ (by positivity) (by positivity)
        · apply one_div_le_one_div_of_le (by positivity)
          apply mul_le_mul (by linarith) _ (by positivity) (by linarith)
          exact mul_le_mul_of_nonneg_left hep (by positivity)
        · exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hz0 hz 3) (Real.exp_pos _).le
    _ = 16 / (rl * A0) * Real.exp (9 * δ * Real.log (m + 1)) := by
        have n1 : m - t ≠ 0 := (show (0 : ℝ) < m - t by linarith).ne'
        have n2 : m ≠ 0 := hm.ne'
        have n3 : A0 ≠ 0 := hA0.ne'
        have n4 : rl ≠ 0 := hrl.ne'
        field_simp
        ring

/-- **Evaluation of (8.1).** -/
theorem sum_prod_q81_le {V : Type*} [DecidableEq V] (Ds : Finset (Finset V)) (τ r2 : ℕ) {δ m A0 rl : ℝ}
    {fe ep : ℕ → ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hm : (τ : ℝ) + 1 ≤ m) (hA0 : 0 < A0)
    (hrl : 0 < rl) (hfe : ∀ t < τ, (m - t) * fe t = A0 * ((m - t) / m) ^ 3 * ep t)
    (hep : ∀ t < τ, rl ≤ ep t)
    (h1 : 9 * δ * ((Ds.card : ℝ) + r2) * Real.log (m + 1) ≤ 1)
    (h2 : (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) ≤ m - τ + 1) :
    ∑ f : Ds → Fin τ, ∏ t ∈ range τ, q81 ((1 - 2 * δ) / (1 + δ)) δ m fe Ds.card r2 f t ≤
      Real.exp 2 * (16 * m / (rl * A0)) ^ Ds.card * (2 * ((m - τ) / m)) ^ r2 := by
  classical
  set κ := (1 - 2 * δ) / (1 + δ) with hκ
  have hτ0 : (0 : ℝ) ≤ τ := Nat.cast_nonneg _
  have hm0 : 0 < m := by linarith
  have hκ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
  have hκ1 : κ ≤ 1 := by rw [hκ, div_le_one (by linarith)]; linarith
  have hk1 : 1 - κ = 3 * δ / (1 + δ) := by rw [hκ]; field_simp; ring
  have hk2 : 0 ≤ 1 - κ ∧ 1 - κ ≤ 3 * δ := by
    rw [hk1]
    exact ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
  have hQ0 : 0 ≤ (2 * ((m - τ) / m)) ^ r2 :=
    pow_nonneg (mul_nonneg zero_le_two (div_nonneg (by linarith) hm0.le)) _
  set L := Real.log (m + 1) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set Φ := 16 / (rl * A0) * Real.exp (9 * δ * L) with hΦ
  have hΦ0 : 0 ≤ Φ := by rw [hΦ]; positivity
  -- each triangle factor
  have hphi : ∀ j : Fin τ, phi81 κ δ m fe j ≤ Φ := fun j => by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ τ := by exact_mod_cast j.2
    exact phi81_le hδ0 hδ (by linarith) hA0 hrl (hfe j j.2) (hep j j.2)
  have hphi0 : ∀ j : Fin τ, 0 ≤ phi81 κ δ m fe j := fun j => by
    have hj : ((j : ℕ) : ℝ) + 1 ≤ τ := by exact_mod_cast j.2
    have hmj : 0 < m - (j : ℕ) := by linarith
    have hpos : 0 < (m - (j : ℕ)) * fe j := by
      rw [hfe j j.2]
      have := lt_of_lt_of_le hrl (hep j j.2)
      have : 0 < (m - (j : ℕ)) / m := div_pos hmj hm0
      positivity
    unfold phi81
    have : 0 < 1 - δ := by linarith
    positivity
  -- the edge factor
  set Ef := Real.exp (-((r2 : ℝ) * κ * H81 m τ) +
    κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) with hEf
  have hEf : Ef ≤ (2 * ((m - τ) / m)) ^ r2 * Real.exp (3 * δ * r2 * L +
      (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) := by
    rw [hEf, Real.exp_add]
    have he := exp_harm_le (m := m) (b := τ) (by linarith) hκ0 r2
    obtain ⟨hl0, hl1⟩ := logratio_bounds (m := m) (b := τ) (by linarith)
    have hz := ratio_le_two hm
    have hz0 : 0 ≤ (m - τ + 1) / (m + 1) := div_nonneg (by linarith) (by linarith)
    have hr2 : (0 : ℝ) ≤ r2 := Nat.cast_nonneg _
    have hc0 : (0 : ℝ) ≤ Ds.card * ((r2 : ℝ) + 3 * Ds.card) := by positivity
    have hd : 0 < m - τ + 1 := by linarith
    have e1 : Real.exp (3 * δ * r2 * L + (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) =
        Real.exp (3 * δ * r2 * L) * Real.exp ((Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) /
          (m - τ + 1)) := Real.exp_add _ _
    rw [e1]
    have hA : Real.exp (-((r2 : ℝ) * κ * H81 m τ)) ≤ (2 * ((m - τ) / m)) ^ r2 *
        Real.exp (3 * δ * r2 * L) := by
      refine he.trans ?_
      apply mul_le_mul (pow_le_pow_left₀ hz0 hz r2) _ (Real.exp_pos _).le hQ0
      apply Real.exp_le_exp.2
      have := mul_le_mul hk2.2 hl1 hl0 (by linarith)
      nlinarith [mul_nonneg hk2.1 hl0, mul_nonneg hr2 (mul_nonneg hk2.1 hl0)]
    have hB : Real.exp (κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) ≤
        Real.exp ((Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) := by
      apply Real.exp_le_exp.2
      rw [mul_assoc]
      apply div_le_div_of_nonneg_right _ hd.le
      nlinarith
    calc Real.exp (-((r2 : ℝ) * κ * H81 m τ)) *
          Real.exp (κ * Ds.card * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1))
        ≤ ((2 * ((m - τ) / m)) ^ r2 * Real.exp (3 * δ * r2 * L)) *
          Real.exp ((Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1)) :=
          mul_le_mul hA hB (Real.exp_pos _).le (mul_nonneg hQ0 (Real.exp_pos _).le)
      _ = _ := by ring
  have hEf0 : 0 ≤ Ef := (Real.exp_pos _).le
  -- assemble
  have hsplit : ∀ f : Ds → Fin τ, ∏ t ∈ range τ, q81 κ δ m fe Ds.card r2 f t =
      Ef * ∏ D : Ds, phi81 κ δ m fe (f D) := fun f => prod_q81_eq κ δ m fe r2 f
  rw [sum_congr rfl fun f _ => hsplit f, ← mul_sum]
  have hpsum : ∑ f : Ds → Fin τ, ∏ D : Ds, phi81 κ δ m fe (f D) =
      (∑ j : Fin τ, phi81 κ δ m fe j) ^ Ds.card := by
    rw [← Fintype.prod_sum (fun (_ : Ds) (j : Fin τ) => phi81 κ δ m fe j), prod_const, card_univ,
      Fintype.card_coe]
  rw [hpsum]
  have hS0 : 0 ≤ ∑ j : Fin τ, phi81 κ δ m fe j := sum_nonneg fun j _ => hphi0 j
  have hS : ∑ j : Fin τ, phi81 κ δ m fe j ≤ m * Φ := by
    calc ∑ j : Fin τ, phi81 κ δ m fe j ≤ ∑ _j : Fin τ, Φ := sum_le_sum fun j _ => hphi j
      _ = τ * Φ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ ≤ m * Φ := mul_le_mul_of_nonneg_right (by linarith) hΦ0
  have hSp := pow_le_pow_left₀ hS0 hS Ds.card
  have hmΦ : (m * Φ) ^ Ds.card = (16 * m / (rl * A0)) ^ Ds.card *
      Real.exp (9 * δ * Ds.card * L) := by
    rw [hΦ, show m * (16 / (rl * A0) * Real.exp (9 * δ * L)) =
      16 * m / (rl * A0) * Real.exp (9 * δ * L) by ring, mul_pow, ← Real.exp_nat_mul]
    congr 2; ring
  have hexp2 : 3 * δ * r2 * L + (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) +
      9 * δ * Ds.card * L ≤ 2 := by
    have hd : 0 < m - τ + 1 := by linarith
    have hq : (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) ≤ 1 := by
      rw [div_le_one hd]; exact h2
    have hr2 : (0 : ℝ) ≤ r2 := Nat.cast_nonneg _
    have : 3 * δ * r2 * L ≤ 9 * δ * r2 * L := by
      have := mul_nonneg (mul_nonneg hδ0 hr2) hL0
      nlinarith
    nlinarith
  have hP0 : 0 ≤ (16 * m / (rl * A0)) ^ Ds.card := by positivity
  calc Ef * (∑ j : Fin τ, phi81 κ δ m fe j) ^ Ds.card
      ≤ ((2 * ((m - τ) / m)) ^ r2 * Real.exp (3 * δ * r2 * L +
          (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1))) * (m * Φ) ^ Ds.card :=
        mul_le_mul hEf hSp (pow_nonneg hS0 _) (mul_nonneg hQ0 (Real.exp_pos _).le)
    _ = Real.exp (3 * δ * r2 * L + (Ds.card : ℝ) * ((r2 : ℝ) + 3 * Ds.card) / (m - τ + 1) +
          9 * δ * Ds.card * L) * (16 * m / (rl * A0)) ^ Ds.card * (2 * ((m - τ) / m)) ^ r2 := by
        rw [hmΦ]; simp only [Real.exp_add]; ring
    _ ≤ Real.exp 2 * (16 * m / (rl * A0)) ^ Ds.card * (2 * ((m - τ) / m)) ^ r2 := by
        apply mul_le_mul_of_nonneg_right _ hQ0
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hexp2) hP0

end KSSS.Process
