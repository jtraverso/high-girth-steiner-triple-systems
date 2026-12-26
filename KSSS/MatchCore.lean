/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.HallCriterion
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Robust perfect matchings: the deterministic step of Lemma 5.4

Let `R` be a bipartite graph between `X` and `Y` (`|X| = |Y| = m`, a relation `R : α → β → Prop`)
such that for all `S ⊆ X`, `S' ⊆ Y` with `|S'| < |S| ≤ ⌈m/2⌉` there are more than `d |S|` edges of
`R` between `S` and `Y ∖ S'`, and symmetrically. Then for every `F` of maximum degree at most `d`,
`R ∖ F` has a perfect matching (`robust_matching`). This is the last paragraph of the proof of
Lemma 5.4 (with `d = ξ n^γ` and the bound `e_{R'}(S, Y ∖ S') ≥ n^γ |S| / 20`), via Lemma 5.3.
-/

@[expose] public section

namespace KSSS

open Finset

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- The number of edges of `R` between `S` and `T`. -/
def eRel (R : α → β → Prop) [∀ a b, Decidable (R a b)] (S : Finset α) (T : Finset β) : ℕ :=
  ((S ×ˢ T).filter (fun x => R x.1 x.2)).card

theorem eRel_le_of_sub (R F : α → β → Prop) [∀ a b, Decidable (R a b)]
    [∀ a b, Decidable (F a b)] (S : Finset α) (T : Finset β) (Y : Finset β) (hT : T ⊆ Y)
    (d : ℕ) (hF : ∀ x ∈ S, (Y.filter (F x)).card ≤ d)
    (hRF : ∀ s ∈ S, ∀ y ∈ T, R s y → F s y) : eRel R S T ≤ d * S.card := by
  unfold eRel
  have hsub : (S ×ˢ T).filter (fun x => R x.1 x.2) ⊆ S.biUnion (fun s => (Y.filter (F s)).map
      ⟨fun y => (s, y), fun a b h => (Prod.mk.inj h).2⟩) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    obtain ⟨hs, ht⟩ := mem_product.1 hx1
    refine mem_biUnion.2 ⟨x.1, hs, mem_map.2 ⟨x.2, mem_filter.2 ⟨hT ht, hRF _ hs _ ht hx2⟩, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  calc ∑ s ∈ S, ((Y.filter (F s)).map _).card ≤ ∑ _s ∈ S, d := by
        refine sum_le_sum fun s hs => ?_
        rw [card_map]; exact hF s hs
    _ = d * S.card := by rw [sum_const]; simp [mul_comm]

/-- **Lemma 5.4, deterministic step**: robust perfect matchings from edge expansion. -/
theorem robust_matching (R F : α → β → Prop) [∀ a b, Decidable (R a b)]
    [∀ a b, Decidable (F a b)] (X : Finset α) (Y : Finset β) (m d : ℕ) (hX : X.card = m)
    (hY : Y.card = m)
    (hFX : ∀ x ∈ X, (Y.filter (F x)).card ≤ d) (hFY : ∀ y ∈ Y, (X.filter (fun x => F x y)).card ≤ d)
    (h1 : ∀ S ⊆ X, ∀ S' ⊆ Y, S'.card < S.card → S.card ≤ (m + 1) / 2 →
      d * S.card < eRel R S (Y \ S'))
    (h2 : ∀ T' ⊆ X, ∀ T ⊆ Y, T'.card < T.card → T.card ≤ (m + 1) / 2 →
      d * T.card < eRel (fun b a => R a b) T (X \ T')) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x : X, R x (f x) ∧ ¬ F x (f x) := by
  refine hall_criterion (fun a b => R a b ∧ ¬ F a b) X Y m hX hY ?_ ?_
  · intro S hS S' hS' hlt hle
    by_contra hcon
    push_neg at hcon
    have := eRel_le_of_sub R F S (Y \ S') Y sdiff_subset d (fun x hx => hFX x (hS hx))
      (fun s hs y hy hR => hcon s hs y (mem_sdiff.1 hy).1 (mem_sdiff.1 hy).2 hR)
    have := h1 S hS S' hS' hlt hle
    omega
  · intro T' hT' T hT hlt hle
    by_contra hcon
    push_neg at hcon
    have := eRel_le_of_sub (fun b a => R a b) (fun b a => F a b) T (X \ T') X sdiff_subset d
      (fun y hy => hFY y (hT hy))
      (fun t ht x hx hR => hcon t ht x (mem_sdiff.1 hx).1 (mem_sdiff.1 hx).2 hR)
    have := h2 T' hT' T hT hlt hle
    omega

end KSSS
