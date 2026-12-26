/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.MomentsCor

/-!
# Corollary 2.7 (Kwan–Sah–Sawhney–Simkin), quantitative form

The singleton case of Corollary 2.6: if `Pr[𝒰 ⊆ ℛ] ≤ C (p + ε)^{|𝒰|}` for `|𝒰| ≤ s` and
`ε (|𝒲| + 1) ≤ 1`, then `Pr[|ℛ| ≥ 2γ max(p |𝒲|, 1)] ≤ C s^s / γ^s` (`tail_card`).
-/

@[expose] public section

namespace KSSS.Weight

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The family of all singletons. -/
def single1 : Finset W → ℕ := fun S => if S.card = 1 then 1 else 0

theorem Xc_single1 (R : Finset W) : Xc single1 R = R.card := by
  unfold Xc single1
  have : ∀ S : Finset W, ((if S.card = 1 then 1 else 0 : ℕ) : ℝ) * (if S ⊆ R then 1 else 0) =
      if S ∈ R.powersetCard 1 then 1 else 0 := by
    intro S
    simp only [mem_powersetCard]
    by_cases h1 : S.card = 1 <;> by_cases h2 : S ⊆ R <;> simp [h1, h2]
  rw [sum_congr rfl (fun S _ => this S), sum_boole, filter_mem_eq_inter, univ_inter,
    card_powersetCard, Nat.choose_one_right]

theorem psi_single1_le {p : ℝ} (hp : 0 ≤ p) (H : Finset W) :
    psi single1 (fun _ => p) H ≤ max (p * Fintype.card W) 1 := by
  unfold psi single1
  by_cases hH : H = ∅
  · subst hH
    refine le_trans (le_of_eq ?_) (le_max_left _ _)
    have : ∀ S ∈ (univ : Finset (Finset W)).filter (fun S => ∅ ⊆ S),
        ((if S.card = 1 then 1 else 0 : ℕ) : ℝ) * ∏ _T ∈ S \ ∅, p =
          if S ∈ (univ : Finset W).powersetCard 1 then p else 0 := by
      intro S _
      simp only [mem_powersetCard, subset_univ, true_and, sdiff_empty, prod_const]
      by_cases h1 : S.card = 1 <;> simp [h1]
    rw [sum_congr rfl this, sum_ite_mem, filter_true_of_mem (fun S _ => empty_subset S),
      univ_inter, sum_const, card_powersetCard, card_univ, Nat.choose_one_right, nsmul_eq_mul,
      mul_comm]
  · refine le_trans ?_ (le_max_right _ _)
    rw [sum_eq_single H]
    · simp only [sdiff_self, prod_empty, mul_one]
      split_ifs <;> simp
    · intro S hS hSH
      have hHS := (mem_filter.1 hS).2
      have hc : H.card < S.card := card_lt_card (ssubset_of_subset_of_ne hHS (Ne.symm hSH))
      have h1 : 1 ≤ H.card := card_pos.2 (nonempty_iff_ne_empty.2 hH)
      simp [show S.card ≠ 1 by omega]
    · intro h; exact absurd (mem_filter.2 ⟨mem_univ _, subset_refl H⟩) h

/-- **Corollary 2.7** (quantitative form). -/
theorem tail_card {P : Finset W → ℝ} (hP : ∀ R, 0 ≤ P R) {C : ℝ} (hC : 0 < C) {s : ℕ}
    [Nonempty W] {p : ℝ} (hp : 0 ≤ p) {ε : ℝ} (hε0 : 0 ≤ ε)
    (hε : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1)
    (hpr : ∀ U : Finset W, U.card ≤ s → prSub P U ≤ C * (p + ε) ^ U.card)
    {γ : ℝ} (hγ : 0 < γ) :
    ∑ R ∈ univ.filter (fun R : Finset W => 2 * γ * max (p * Fintype.card W) 1 ≤ R.card), P R ≤
      C * (s : ℝ) ^ s / γ ^ s := by
  obtain ⟨w⟩ := ‹Nonempty W›
  have hx : ∀ S : Finset W, 1 < S.card → single1 S = 0 := by
    intro S hS; simp [single1, show S.card ≠ 1 by omega]
  have hne : ∃ S, single1 S ≠ 0 := ⟨{w}, by simp [single1]⟩
  have hpr' : ∀ U : Finset W, U.card ≤ 1 * s → prSub P U ≤ C * ∏ _T ∈ U, (p + ε) := by
    intro U hU
    rw [prod_const]
    exact hpr U (by omega)
  have ht := tail_shift_le (x := single1) (π := fun _ => p) (d := 1) hP hC le_rfl hx
    (fun _ => hp) hne hε0 (by simpa using hε) hpr' hγ
  have hk : kappa single1 (fun _ : W => p) ≤ max (p * Fintype.card W) 1 :=
    sup'_le _ _ fun H _ => psi_single1_le hp H
  simp only [one_mul, Nat.cast_id] at ht
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => hP R) ht
  intro R hR
  simp only [mem_filter, mem_univ, true_and] at hR ⊢
  rw [Xc_single1]
  have : 2 * γ * kappa single1 (fun _ : W => p) ≤ 2 * γ * max (p * Fintype.card W) 1 :=
    mul_le_mul_of_nonneg_left hk (by linarith)
  linarith

end KSSS.Weight
