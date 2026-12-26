/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Weight systems and the moment lemma (Kwan–Sah–Sawhney–Simkin, §2.1)

Fix a finite ground set `W`. A multiset `𝔛` of configurations (subsets of `W`) is encoded by its
multiplicity function `x : Finset W → ℕ`; a weight system is `π : W → ℝ` with `π ≥ 0`.

* `psi x π H = Σ_{H ⊆ S} x_S ∏_{T ∈ S \ H} π_T` (Definition 2.4, `ψ(𝔛, ℋ)`),
* `kappa x π = max_H psi x π H` (`κ(𝔛)`).

A random subset `ℛ ⊆ W` is given by a probability weight `P : Finset W → ℝ` on its values, and
`X(ℛ) = Σ_{S ⊆ ℛ} x_S` counts the configurations of `𝔛` contained in `ℛ`.

Main results (**Lemma 2.5**): if every configuration has size at most `d` and
`Pr[𝒯 ⊆ ℛ] ≤ C ∏_{T ∈ 𝒯} π_T` for all `|𝒯| ≤ d s`, then
* `moment_le`: `E[X^s] ≤ C (d s)^{d s} κ^s` (for any `κ ≥ max_H ψ`), and
* `tail_le`: `Pr[X ≥ γ κ(𝔛)] ≤ C (d s)^{d s} / γ^s` for `γ > 0`, provided `𝔛` is nonempty.

The nonemptiness assumption is necessary and is missing from the statement of Lemma 2.5 in the
paper: for `𝔛 = ∅` we have `κ = 0` and `X = 0`, so `Pr[X ≥ γ κ] = 1`, which exceeds
`C (d s)^{d s} / γ^s` for large `γ` (the proof of Corollary 2.6 in the paper does assume `𝔛 ≠ ∅`).

The proof follows the paper's recursion for `M_t`, organised as an induction on "planted" moments
`E[1_{U ⊆ ℛ} X^s]`.
-/

@[expose] public section

namespace KSSS.Weight

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `ψ(𝔛, ℋ)`. -/
noncomputable def psi (x : Finset W → ℕ) (π : W → ℝ) (H : Finset W) : ℝ :=
  ∑ S ∈ univ.filter (fun S => H ⊆ S), (x S : ℝ) * ∏ T ∈ S \ H, π T

/-- `κ(𝔛) = max_ℋ ψ(𝔛, ℋ)`. -/
noncomputable def kappa (x : Finset W → ℕ) (π : W → ℝ) : ℝ :=
  (univ : Finset (Finset W)).sup' univ_nonempty (psi x π)

/-- `X(ℛ)`: the number of configurations (with multiplicity) contained in `ℛ`. -/
noncomputable def Xc (x : Finset W → ℕ) (R : Finset W) : ℝ :=
  ∑ S, (x S : ℝ) * (if S ⊆ R then 1 else 0)

/-- `Pr[𝒯 ⊆ ℛ]` for a random subset with law `P`. -/
noncomputable def prSub (P : Finset W → ℝ) (U : Finset W) : ℝ :=
  ∑ R, P R * (if U ⊆ R then 1 else 0)

theorem psi_le_kappa (x : Finset W → ℕ) (π : W → ℝ) (H : Finset W) : psi x π H ≤ kappa x π :=
  le_sup' (psi x π) (mem_univ H)

theorem Xc_nonneg (x : Finset W → ℕ) (R : Finset W) : 0 ≤ Xc x R :=
  sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> norm_num)

/-- `κ(𝔛) ≥ 1` when `𝔛` is nonempty. -/
theorem one_le_kappa {x : Finset W → ℕ} {π : W → ℝ} (hπ : ∀ T, 0 ≤ π T) {S₀ : Finset W}
    (hS₀ : x S₀ ≠ 0) : 1 ≤ kappa x π := by
  refine le_trans ?_ (psi_le_kappa x π S₀)
  unfold psi
  have hmem : S₀ ∈ univ.filter (fun S => S₀ ⊆ S) := mem_filter.2 ⟨mem_univ _, subset_refl _⟩
  rw [← add_sum_erase _ _ hmem, sdiff_self, bot_eq_empty, prod_empty, mul_one]
  have h1 : (1 : ℝ) ≤ x S₀ := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hS₀
  have h2 : 0 ≤ ∑ S ∈ (univ.filter (fun S => S₀ ⊆ S)).erase S₀, (x S : ℝ) * ∏ T ∈ S \ S₀, π T :=
    sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun T _ => hπ T)
  linarith

/-- The number of subsets of `U` of size at most `d` is at most `(|U| + 1)^d`. -/
theorem card_small_subsets (U : Finset W) (d : ℕ) :
    (U.powerset.filter (fun L => L.card ≤ d)).card ≤ (U.card + 1) ^ d := by
  have heq : U.powerset.filter (fun L => L.card ≤ d) =
      (range (d + 1)).biUnion (fun i => U.powersetCard i) := by
    ext L
    simp only [mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨L.card, by omega, h1, rfl⟩
    · rintro ⟨i, hi, h1, rfl⟩; exact ⟨h1, by omega⟩
  rw [heq]
  refine (card_biUnion_le).trans ?_
  simp only [card_powersetCard]
  rw [add_pow]
  refine sum_le_sum fun i hi => ?_
  rw [one_pow, mul_one]
  have h1 := Nat.choose_le_pow U.card i
  have h2 : 1 ≤ d.choose i := Nat.choose_pos (by rw [mem_range] at hi; omega)
  calc U.card.choose i ≤ U.card ^ i := h1
    _ = U.card ^ i * 1 := (mul_one _).symm
    _ ≤ U.card ^ i * d.choose i := Nat.mul_le_mul_left _ h2

variable {x : Finset W → ℕ} {π : W → ℝ} {d : ℕ} {κ : ℝ}

/-- The key estimate in the recursion: `Σ_S x_S ∏_{S \ U} π ≤ (|U| + 1)^d κ`. -/
theorem sum_planted_le (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T)
    (hκ : ∀ H, psi x π H ≤ κ) (hκ0 : 0 ≤ κ) (U : Finset W) :
    ∑ S, (x S : ℝ) * ∏ T ∈ S \ U, π T ≤ ((U.card + 1 : ℕ) : ℝ) ^ d * κ := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := U.powerset) (g := fun S => S ∩ U)
    (fun S _ => mem_powerset.2 inter_subset_right)]
  have hinner : ∀ L ∈ U.powerset, ∑ S ∈ univ.filter (fun S => S ∩ U = L),
      (x S : ℝ) * ∏ T ∈ S \ U, π T ≤ if L.card ≤ d then κ else 0 := by
    intro L hL
    split_ifs with hLd
    · refine le_trans ?_ (hκ L)
      unfold psi
      calc ∑ S ∈ univ.filter (fun S => S ∩ U = L), (x S : ℝ) * ∏ T ∈ S \ U, π T
          = ∑ S ∈ univ.filter (fun S => S ∩ U = L), (x S : ℝ) * ∏ T ∈ S \ L, π T := by
            refine sum_congr rfl fun S hS => ?_
            rw [mem_filter] at hS
            have : S \ U = S \ L := by
              rw [← hS.2]; ext v; simp
            rw [this]
        _ ≤ ∑ S ∈ univ.filter (fun S => L ⊆ S), (x S : ℝ) * ∏ T ∈ S \ L, π T := by
            refine sum_le_sum_of_subset_of_nonneg ?_ ?_
            · intro S hS
              rw [mem_filter] at hS ⊢
              exact ⟨hS.1, hS.2 ▸ inter_subset_left⟩
            · intro S _ _
              exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun T _ => hπ T)
    · refine le_of_eq (sum_eq_zero fun S hS => ?_)
      rw [mem_filter] at hS
      have hcard : L.card ≤ S.card := card_le_card (hS.2 ▸ inter_subset_left)
      rw [hx S (by omega), Nat.cast_zero, zero_mul]
  refine (sum_le_sum hinner).trans ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ hκ0
  exact_mod_cast card_small_subsets U d

/-- Planted moments `A_s(U) = E[1_{U ⊆ ℛ} X^s]`. -/
noncomputable def planted (x : Finset W → ℕ) (P : Finset W → ℝ) (s : ℕ) (U : Finset W) : ℝ :=
  ∑ R, P R * (if U ⊆ R then 1 else 0) * Xc x R ^ s

theorem planted_succ (P : Finset W → ℝ) (s : ℕ) (U : Finset W) :
    planted x P (s + 1) U = ∑ S, (x S : ℝ) * planted x P s (U ∪ S) := by
  unfold planted Xc
  simp_rw [Finset.mul_sum, pow_succ', Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => sum_congr rfl fun R _ => ?_
  have : (if U ∪ S ⊆ R then (1 : ℝ) else 0) = (if U ⊆ R then 1 else 0) * (if S ⊆ R then 1 else 0) := by
    by_cases h1 : U ⊆ R <;> by_cases h2 : S ⊆ R <;> simp [h1, h2, union_subset_iff]
  rw [this]
  ring

/-- The bound on planted moments. -/
theorem planted_le {P : Finset W → ℝ} (hP : ∀ R, 0 ≤ P R) {C : ℝ} (hC : 0 < C) {s₀ : ℕ}
    (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T)
    (hκ : ∀ H, psi x π H ≤ κ) (hκ0 : 0 ≤ κ)
    (hpr : ∀ U : Finset W, U.card ≤ d * s₀ → prSub P U ≤ C * ∏ T ∈ U, π T) :
    ∀ s U, U.card + d * s ≤ d * s₀ → planted x P s U ≤
      C * (∏ T ∈ U, π T) * ∏ k ∈ range s, (((U.card + d * k + 1 : ℕ) : ℝ) ^ d * κ) := by
  intro s
  induction s with
  | zero =>
    intro U hU
    simp only [range_zero, prod_empty, mul_one]
    have := hpr U (by omega)
    unfold planted prSub at *
    simpa using this
  | succ s ih =>
    intro U hU
    rw [planted_succ]
    have hprodU : 0 ≤ ∏ T ∈ U, π T := prod_nonneg fun T _ => hπ T
    -- bound each term
    have hterm : ∀ S, (x S : ℝ) * planted x P s (U ∪ S) ≤
        (x S : ℝ) * (∏ T ∈ S \ U, π T) *
          (C * (∏ T ∈ U, π T) * ∏ k ∈ range s, (((U.card + d * (k + 1) + 1 : ℕ) : ℝ) ^ d * κ)) := by
      intro S
      by_cases hS : x S = 0
      · simp [hS]
      have hSd : S.card ≤ d := by by_contra h; exact hS (hx S (by omega))
      have hUS : (U ∪ S).card ≤ U.card + d := (card_union_le U S).trans (by omega)
      have h1 := ih (U ∪ S) (by rw [Nat.mul_succ] at hU; omega)
      have hsplit : ∏ T ∈ U ∪ S, π T = (∏ T ∈ U, π T) * ∏ T ∈ S \ U, π T := by
        rw [← union_sdiff_self_eq_union, prod_union disjoint_sdiff]
      rw [hsplit] at h1
      have hmono : ∏ k ∈ range s, ((((U ∪ S).card + d * k + 1 : ℕ) : ℝ) ^ d * κ) ≤
          ∏ k ∈ range s, (((U.card + d * (k + 1) + 1 : ℕ) : ℝ) ^ d * κ) := by
        refine prod_le_prod₀ (fun k _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hκ0)
          fun k _ => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hκ0
        exact_mod_cast (show (U ∪ S).card + d * k + 1 ≤ U.card + d * (k + 1) + 1 by
          rw [Nat.mul_succ]; omega)
      have hSU : 0 ≤ ∏ T ∈ S \ U, π T := prod_nonneg fun T _ => hπ T
      have hx0 : (0 : ℝ) ≤ x S := Nat.cast_nonneg _
      calc (x S : ℝ) * planted x P s (U ∪ S)
          ≤ (x S : ℝ) * (C * ((∏ T ∈ U, π T) * ∏ T ∈ S \ U, π T) *
              ∏ k ∈ range s, ((((U ∪ S).card + d * k + 1 : ℕ) : ℝ) ^ d * κ)) :=
            mul_le_mul_of_nonneg_left h1 hx0
        _ ≤ (x S : ℝ) * (C * ((∏ T ∈ U, π T) * ∏ T ∈ S \ U, π T) *
              ∏ k ∈ range s, (((U.card + d * (k + 1) + 1 : ℕ) : ℝ) ^ d * κ)) := by
            refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmono ?_) hx0
            exact mul_nonneg hC.le (mul_nonneg hprodU hSU)
        _ = _ := by ring
    refine (sum_le_sum fun S _ => hterm S).trans ?_
    rw [← sum_mul]
    have hsum := sum_planted_le hx hπ hκ hκ0 U
    have hrest : 0 ≤ C * (∏ T ∈ U, π T) *
        ∏ k ∈ range s, (((U.card + d * (k + 1) + 1 : ℕ) : ℝ) ^ d * κ) :=
      mul_nonneg (mul_nonneg hC.le hprodU)
        (prod_nonneg fun k _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hκ0)
    refine (mul_le_mul_of_nonneg_right hsum hrest).trans (le_of_eq ?_)
    rw [prod_range_succ']
    simp only [mul_zero, add_zero]
    ring

/-- **Lemma 2.5, moment form.** `E[X^s] ≤ C (d s)^{d s} κ^s`. -/
theorem moment_le {P : Finset W → ℝ} (hP : ∀ R, 0 ≤ P R) {C : ℝ} (hC : 0 < C) {s : ℕ}
    (hd : 1 ≤ d) (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T)
    (hκ : ∀ H, psi x π H ≤ κ) (hκ0 : 0 ≤ κ)
    (hpr : ∀ U : Finset W, U.card ≤ d * s → prSub P U ≤ C * ∏ T ∈ U, π T) :
    ∑ R, P R * Xc x R ^ s ≤ C * ((d * s : ℕ) : ℝ) ^ (d * s) * κ ^ s := by
  have h := planted_le hP hC hx hπ hκ hκ0 hpr s ∅ (by simp)
  have hE : planted x P s ∅ = ∑ R, P R * Xc x R ^ s := by
    unfold planted; simp
  rw [hE] at h
  refine h.trans ?_
  simp only [prod_empty, mul_one, card_empty, zero_add]
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  calc ∏ k ∈ range s, (((d * k + 1 : ℕ) : ℝ) ^ d * κ)
      ≤ ∏ k ∈ range s, (((d * s : ℕ) : ℝ) ^ d * κ) := by
        refine prod_le_prod₀ (fun k _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) hκ0)
          fun k hk => mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ _) hκ0
        rw [mem_range] at hk
        exact_mod_cast (show d * k + 1 ≤ d * s by nlinarith)
    _ = ((d * s : ℕ) : ℝ) ^ (d * s) * κ ^ s := by
        rw [prod_const, card_range, mul_pow, ← pow_mul, mul_comm d s]

/-- **Lemma 2.5, tail form.** If `𝔛` is nonempty, `Pr[X ≥ γ κ(𝔛)] ≤ C (d s)^{d s} / γ^s`. -/
theorem tail_le {P : Finset W → ℝ} (hP : ∀ R, 0 ≤ P R) {C : ℝ} (hC : 0 < C) {s : ℕ}
    (hd : 1 ≤ d) (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T)
    (hne : ∃ S, x S ≠ 0)
    (hpr : ∀ U : Finset W, U.card ≤ d * s → prSub P U ≤ C * ∏ T ∈ U, π T)
    {γ : ℝ} (hγ : 0 < γ) :
    ∑ R ∈ univ.filter (fun R => γ * kappa x π ≤ Xc x R), P R ≤
      C * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s := by
  obtain ⟨S₀, hS₀⟩ := hne
  have hκ1 := one_le_kappa hπ hS₀
  have hκ0 : 0 < kappa x π := by linarith
  have hm := moment_le hP hC hd hx hπ (psi_le_kappa x π) hκ0.le hpr
  have hγκ : 0 < (γ * kappa x π) ^ s := pow_pos (mul_pos hγ hκ0) s
  have hmark : ∑ R ∈ univ.filter (fun R => γ * kappa x π ≤ Xc x R), P R ≤
      (∑ R, P R * Xc x R ^ s) / (γ * kappa x π) ^ s := by
    rw [le_div_iff₀ hγκ, sum_mul]
    calc ∑ R ∈ univ.filter (fun R => γ * kappa x π ≤ Xc x R), P R * (γ * kappa x π) ^ s
        ≤ ∑ R ∈ univ.filter (fun R => γ * kappa x π ≤ Xc x R), P R * Xc x R ^ s := by
          refine sum_le_sum fun R hR => mul_le_mul_of_nonneg_left ?_ (hP R)
          exact pow_le_pow_left₀ (mul_nonneg hγ.le hκ0.le) (mem_filter.1 hR).2 s
      _ ≤ ∑ R, P R * Xc x R ^ s :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
            fun R _ _ => mul_nonneg (hP R) (pow_nonneg (Xc_nonneg x R) s)
  refine hmark.trans ?_
  rw [div_le_div_iff₀ hγκ (pow_pos hγ s)]
  calc (∑ R, P R * Xc x R ^ s) * γ ^ s ≤ C * ((d * s : ℕ) : ℝ) ^ (d * s) * kappa x π ^ s * γ ^ s :=
        mul_le_mul_of_nonneg_right hm (pow_nonneg hγ.le s)
    _ = C * ((d * s : ℕ) : ℝ) ^ (d * s) * (γ * kappa x π) ^ s := by ring

end KSSS.Weight
