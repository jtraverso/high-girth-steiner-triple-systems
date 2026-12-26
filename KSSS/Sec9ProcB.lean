/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ProcA
public import KSSS.Theorem81

/-!
# §9, stage C: Theorem 8.1 on the good event

**`stage_C`**: Theorem 8.1 (`theorem_8_1_tau`) applied to random data that satisfy the
per-outcome fields of Definition 8.2 (`Out84`) only on a good event of probability `≥ 1/2`: the
data are conditioned on the good event (`isGood84_cond`), Theorem 8.1 is applied on the
conditioned space, and the conclusion is transferred back (`cond_back`). The output: the
probability that the good event holds but the conclusion (A3) of Theorem 8.1 fails is at most
`h81`. In the proof of Prop. 9.6 this is used for every fixed outcome of the coupling coins `e`
(for which `𝔉^sup(e)` is fixed), with the good event of `out84_good`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process

universe u v

theorem ite_not_one_zero {p : Prop} {_ : Decidable p} {_ : Decidable (¬ p)} :
    (if ¬ p then (1 : ℝ) else 0) = if p then 0 else 1 := by
  by_cases hp : p
  · rw [if_neg (not_not.2 hp), if_pos hp]
  · rw [if_pos hp, if_neg hp]

theorem h81_nonneg (N n b α β : ℝ) : 0 ≤ h81 N n b α β := by
  unfold h81; split_ifs
  · exact Real.sqrt_nonneg _
  · exact zero_le_one

/-- The failure of the conclusion (A3) of Theorem 8.1 (`theorem_8_1_tau`) at one outcome. -/
noncomputable def A3fail {V : Type*} [Fintype V] [DecidableEq V] (g : ℕ) (U : ℕ → Finset V) (k : ℕ)
    (β K b α : ℝ) (E0 A0 : Finset (Finset V)) (Jf : ℕ → Finset (Finset (Finset V))) : Prop :=
  ¬ (∀ τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊,
      ∀ Ds ⊆ A0, ∀ Es ⊆ E0,
      pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊
          A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C)) ≤
      (K * E0.card / A0.card) ^ Ds.card *
        (K * (((E0.card : ℝ) - 3 * τ) / E0.card)) ^ Es.card +
        2 * h81 (Fintype.card V) (U k).card b α β)

open Classical in
/-- **Theorem 8.1** in the form of `theorem_8_1_tau`, recording that its `β = 1/P` is at most `1`. -/
theorem theorem_8_1_tau' (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) :
    ∃ β : ℝ, (0 < β ∧ β ≤ 1) ∧ ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ),
        IsGood84 U k g F ν D E0 A0 Jf C β b → n₀ ≤ (U k).card →
        (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        ∑ θ, ν θ * (if ∀ τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊,
            ∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
            pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊
                (A0 θ).card.factorial) (fun ω =>
              Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C ∧
              Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C)) ≤
            (K * (E0 θ).card / (A0 θ).card) ^ Ds.card *
              (K * ((((E0 θ).card : ℝ) - 3 * τ) / (E0 θ).card)) ^ Es.card +
              2 * h81 (Fintype.card V) (U k).card b α β then 0 else 1) ≤
          h81 (Fintype.card V) (U k).card b α β := by
  obtain ⟨hβ, hK, -⟩ := consts81_pos g hg C 0
  have hβ1 : ((Ppar g (Cpar C) : ℝ))⁻¹ ≤ 1 := by
    have h0 : 0 < Ppar g (Cpar C) := by
      rcases Nat.eq_zero_or_pos (Ppar g (Cpar C)) with h | h
      · rw [h] at hβ; simp at hβ
      · exact h
    exact inv_le_one_of_one_le₀ (by exact_mod_cast h0)
  refine ⟨_, ⟨hβ, hβ1⟩, K81 g C, hK, fun M =>
    ⟨_, (consts81_pos g hg C M).2.2, fun k => ⟨n081 g k C,
    fun V _ _ Θ _ U F ν D E0 A0 Jf b hgood hn0 hNM => ?_⟩⟩⟩
  obtain ⟨-, h2⟩ := theorem_8_1_param g hg C hC M k V Θ U F ν D E0 A0 Jf b hgood hn0 hNM
  refine le_trans (sum_le_sum fun θ _ => ?_) h2
  refine mul_le_mul_of_nonneg_left ?_ (hgood.prob_nonneg θ)
  exact ite_zero_one_mono fun h => h.1

open Classical in
/-- **Stage C** (Theorem 8.1 on a good event of probability `≥ 1/2`). -/
theorem stage_C (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) :
    ∃ β : ℝ, (0 < β ∧ β ≤ 1) ∧ ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ)
        (Good : Θ → Prop),
        IsVortex U k → (∀ θ, 0 ≤ ν θ) → ∑ θ, ν θ = 1 →
        1 / 2 ≤ ∑ θ, ν θ * (if Good θ then 1 else 0) →
        (∀ j, 4 ≤ j → j ≤ g →
          IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) (F j)) →
        0 ≤ b →
        (∀ Ds : Finset (Finset V), Ds.Nonempty → (∀ T ∈ Ds, T.card = 3) →
          2 * ∑ θ, ν θ * (if Ds ⊆ D θ then 1 else 0) ≤
            (((U k).card : ℝ) ^ β) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b)) →
        (∀ θ, Good θ → ν θ ≠ 0 → Out84 U k g F C β (D θ) (E0 θ) (A0 θ) (Jf θ)) →
        n₀ ≤ (U k).card → (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        ∑ θ, ν θ * (if Good θ ∧ A3fail g U k β K b α (E0 θ) (A0 θ) (Jf θ) then 1 else 0) ≤
          h81 (Fintype.card V) (U k).card b α β := by
  obtain ⟨β, hβ, K, hK, h⟩ := theorem_8_1_tau'.{u, v} g hg C hC
  refine ⟨β, hβ, K, hK, fun M => ?_⟩
  obtain ⟨α, hα, h'⟩ := h M
  refine ⟨α, hα, fun k => ?_⟩
  obtain ⟨n₀, h''⟩ := h' k
  refine ⟨n₀, fun V _ _ Θ _ U F ν D E0 A0 Jf b Good hU hν0 hν1 hP hws hb hwd hout hn hNM => ?_⟩
  have hgood := isGood84_cond Good hU hν0 hν1 hP hws hb (fun T => lamU_nonneg T) hwd hout
  have hmain := h'' V {θ // Good θ} U F _ (fun θ => D θ.1) (fun θ => E0 θ.1) (fun θ => A0 θ.1)
    (fun θ => Jf θ.1) b hgood hn hNM
  have hpos : 0 < ∑ θ, ν θ * (if Good θ then 1 else 0) := by linarith
  refine cond_back Good hν0 hν1 hpos (fun θ => A3fail g U k β K b α (E0 θ) (A0 θ) (Jf θ))
    (le_trans (le_of_eq ?_) hmain) (h81_nonneg _ _ _ _ _)
  refine sum_congr rfl fun θ _ => ?_
  congr 1
  exact ite_not_one_zero

end KSSS.Sec9
