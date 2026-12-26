/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop96

/-!
# §10: iterating Proposition 9.6

* `DataInv EG 𝒜₀`: for outcomes of positive weight, `𝒜, 𝓘 ∪ 𝓓 ⊆ 𝒜₀` and every edge of `EG` not covered by
  `𝓘 ∪ 𝓓` belongs to `G`;
* `dataInv_step`: this is preserved by the update of Proposition 9.6;
* **`prop_9_6_iter`**: `k ≤ ℓ` applications of Proposition 9.6.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset KSSS KSSS.Sec9

/-- The invariants of the data along the iteration. -/
def DataInv {V : Type} [DecidableEq V] {Θ : Type} (EG 𝒜₀ : Finset (Finset V)) (μ : Θ → ℝ)
    (G A I D : Θ → Finset (Finset V)) : Prop :=
  ∀ θ, μ θ ≠ 0 → A θ ⊆ 𝒜₀ ∧ I θ ∪ D θ ⊆ 𝒜₀ ∧ ∀ e ∈ EG, e ∉ edgesOf (I θ ∪ D θ) → e ∈ G θ

theorem dataInv_step {V : Type} [Fintype V] [DecidableEq V] {Θ Z : Type} [Fintype Θ] [Fintype Z]
    [DecidableEq Θ] {EG 𝒜₀ : Finset (Finset V)} {μ : Θ → ℝ} {G A I D : Θ → Finset (Finset V)}
    (h : DataInv EG 𝒜₀ μ G A I D) {U' : Finset V} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {μ' : Z → ℝ} {π : Z → Θ} {M : Z → Finset (Finset V)} (h0 : ∀ z, 0 ≤ μ' z)
    (hmarg : ∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), μ' z = μ θ)
    (hM : ∀ z, μ (π z) ≠ 0 → M z ⊆ A (π z)) :
    DataInv EG 𝒜₀ (condW μ' (fun z => CovOut U' (G (π z)) (M z)))
      (fun z => updG U' (G (π z)) (M z))
      (fun z => updA U' g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
      (fun z => I (π z)) (fun z => D (π z) ∪ M z) := by
  classical
  intro z hz
  obtain ⟨hcov, hz'⟩ := condW_ne hz
  have hμ : μ (π z) ≠ 0 := by
    intro hc
    have h1 := hmarg (π z)
    rw [hc] at h1
    have h2 := (sum_eq_zero_iff_of_nonneg fun z' _ => h0 z').1 h1 z
      (mem_filter.2 ⟨mem_univ _, rfl⟩)
    exact hz' h2
  obtain ⟨h1, h2, h3⟩ := h (π z) hμ
  refine ⟨fun T hT => h1 ?_, ?_, fun e he heC => ?_⟩
  · simp only [updA, mem_filter] at hT
    exact hT.1
  · refine union_subset (subset_union_left.trans h2) (union_subset (subset_union_right.trans h2) ?_)
    exact (hM z hμ).trans h1
  · have h4 : e ∉ edgesOf (I (π z) ∪ D (π z)) := fun h5 => heC (by
      obtain ⟨T, hT, heT⟩ := mem_biUnion.1 h5
      refine mem_biUnion.2 ⟨T, ?_, heT⟩
      rcases mem_union.1 hT with h6 | h6
      · exact mem_union_left _ h6
      · exact mem_union_right _ (mem_union_left _ h6))
    have h5 : e ∉ edgesOf (M z) := fun h6 => heC (by
      obtain ⟨T, hT, heT⟩ := mem_biUnion.1 h6
      exact mem_biUnion.2 ⟨T, mem_union_right _ (mem_union_right _ hT), heT⟩)
    have h6 := h3 e he h4
    exact mem_sdiff.2 ⟨mem_filter.2 ⟨h6, by_contra fun h7 => h5 (hcov e h6 h7)⟩, h5⟩

/-- **Iteration of Proposition 9.6.** -/
theorem prop_9_6_iter :
    ∃ (β₀ : ℕ → ℝ) (ρ₀ ν₀ : ℕ → ℝ → ℝ), (∀ g, 0 < β₀ g) ∧ (∀ g x, 0 < x → 0 < ρ₀ g x) ∧
      (∀ g x, 0 < x → 0 < ν₀ g x) ∧
      ∀ (g : ℕ) (β ρ ν : ℝ), 4 ≤ g → 0 < β → β ≤ β₀ g → 0 < ρ → ρ ≤ ρ₀ g β → ρ ≤ 1 / 2 → 0 < ν →
        ν ≤ ν₀ g ρ → ∀ (ℓ : ℕ) (Cws C₀ c₀ q₀ : ℝ) (ξ₀ b₀ : ℕ → ℝ), 0 ≤ C₀ → 0 < c₀ → 0 < q₀ →
        Filter.Tendsto ξ₀ Filter.atTop (nhds 0) → (∀ N, 0 ≤ b₀ N) → SuperPoly b₀ →
      ∀ k ≤ ℓ, ∃ (C : ℝ) (ξ b : ℕ → ℝ) (N₀ : ℕ), 0 ≤ C ∧ Filter.Tendsto ξ Filter.atTop (nhds 0) ∧
        (∀ N, 0 ≤ b N) ∧ SuperPoly b ∧
        ∀ (V : Type) [Fintype V] [DecidableEq V] (U : ℕ → Finset V)
          (F : ℕ → Finset (Finset (Finset V))) (p q : ℝ),
          N₀ ≤ Fintype.card V → Structured U ℓ ρ β g Cws F →
          ((U ℓ).card : ℝ) ^ (-ν) ≤ p → p ≤ (Fintype.card V : ℝ) ^ (-c₀) → q₀ ≤ q → q ≤ 1 →
        ∀ (EG 𝒜₀ : Finset (Finset V)) (Θ : Type) [Fintype Θ] (μ : Θ → ℝ)
          (G A I D : Θ → Finset (Finset V)),
          IterGood EG U ℓ g F 0 p q (ξ₀ (Fintype.card V)) C₀ (b₀ (Fintype.card V)) μ G A I D →
          DataInv EG 𝒜₀ μ G A I D →
        ∃ (Z : Type) (_ : Fintype Z) (μ' : Z → ℝ) (G' A' I' D' : Z → Finset (Finset V)),
          IterGood EG U ℓ g F k p q (ξ (Fintype.card V)) C (b (Fintype.card V)) μ' G' A' I' D' ∧
          DataInv EG 𝒜₀ μ' G' A' I' D' := by
  classical
  obtain ⟨β₀, ρ₀, ν₀, hβ₀, hρ₀, hν₀, hmain⟩ := prop_9_6.{0, 0}
  refine ⟨β₀, ρ₀, ν₀, hβ₀, hρ₀, hν₀, ?_⟩
  intro g β ρ ν hg hβ hβ' hρ hρ' hρ2 hν hν' ℓ Cws C₀ c₀ q₀ ξ₀ b₀ hC₀ hc₀ hq₀ hξ₀ hb₀ hbS k
  induction k with
  | zero =>
    intro _
    exact ⟨C₀, ξ₀, b₀, 0, hC₀, hξ₀, hb₀, hbS, fun V _ _ U F p q _ _ _ _ _ _ EG 𝒜₀ Θ _ μ G A I D
      h1 h2 => ⟨Θ, inferInstance, μ, G, A, I, D, h1, h2⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨C, ξ, b, N₁, hC, hξ, hb0, hb, hprev⟩ := ih (by omega)
    obtain ⟨C', ξ', b', N₂, hC', hξ', hb0', hb', hstep⟩ := hmain g β ρ ν hg hβ hβ' hρ hρ' hν hν' ℓ
      Cws C c₀ q₀ ξ b hC hc₀ hq₀ hξ hb0 hb
    refine ⟨C', ξ', b', max (max N₁ N₂) (64 ^ 3 ^ ℓ), hC', hξ', hb0', hb', ?_⟩
    intro V _ _ U F p q hN hS hp1 hp2 hq1 hq2 EG 𝒜₀ Θ _ μ G A I D hin hinv
    have hN1 : N₁ ≤ Fintype.card V := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
    have hN2 : N₂ ≤ Fintype.card V := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
    have hN3 : 64 ^ 3 ^ ℓ ≤ Fintype.card V := (le_max_right _ _).trans hN
    obtain ⟨Z, _, μ₁, G₁, A₁, I₁, D₁, h1, h2⟩ := hprev V U F p q hN1 hS hp1 hp2 hq1 hq2 EG 𝒜₀ Θ μ
      G A I D hin hinv
    have hUk : 0 < (U k).card := by
      have h3 := vsize' hS hρ2 hN3 (show k ≤ ℓ by omega)
      by_contra hc
      have h4 : (U k).card = 0 := by omega
      rw [h4, zero_pow (by positivity)] at h3
      have : 0 < 64 ^ 3 ^ ℓ := by positivity
      omega
    have hpk : p ≤ ((U k).card : ℝ) ^ (-c₀) := hp2.trans
      (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hUk) (by exact_mod_cast card_le_univ _)
        (by linarith))
    obtain ⟨Z', _, μ₂, π, M, h3, h4, h5, -, h6⟩ := hstep V U F k p q hN2 hS (by omega) hp1 hpk hq1 hq2
      Z μ₁ EG G₁ A₁ I₁ D₁ h1
    exact ⟨Z', inferInstance, _, _, _, _, _, h6, dataInv_step h2 h3 h4 h5⟩

end KSSS.Sec10
