/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.Hall.Basic

/-!
# A Hall-type criterion for perfect matchings (Kwan–Sah–Sawhney–Simkin, Lemma 5.3)

Let `G` be a bipartite graph between `X` and `Y` with `|X| = |Y| = n` (given by a relation
`r : α → β → Prop`). Suppose that for all `S ⊆ X`, `S' ⊆ Y` with `|S'| < |S| ≤ ⌈n/2⌉` there is an
edge between `S` and `Y \ S'`, and symmetrically for all `T' ⊆ X`, `T ⊆ Y` with
`|T'| < |T| ≤ ⌈n/2⌉` there is an edge between `T` and `X \ T'`. Then `G` has a perfect matching.

The paper cites this as an immediate consequence of a theorem of [SS17]; here it is derived from
Hall's theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`). `⌈n/2⌉ = (n + 1) / 2`.
-/

@[expose] public section

namespace KSSS

open Finset

/-- **Lemma 5.3.** -/
theorem hall_criterion {α β : Type*} [DecidableEq α] [DecidableEq β] (r : α → β → Prop)
    [∀ a b, Decidable (r a b)] (X : Finset α) (Y : Finset β) (n : ℕ) (hX : X.card = n)
    (hY : Y.card = n)
    (h1 : ∀ S ⊆ X, ∀ S' ⊆ Y, S'.card < S.card → S.card ≤ (n + 1) / 2 →
      ∃ s ∈ S, ∃ y ∈ Y, y ∉ S' ∧ r s y)
    (h2 : ∀ T' ⊆ X, ∀ T ⊆ Y, T'.card < T.card → T.card ≤ (n + 1) / 2 →
      ∃ t ∈ T, ∃ x ∈ X, x ∉ T' ∧ r x t) :
    ∃ f : X → Y, Function.Bijective f ∧ ∀ x : X, r x (f x) := by
  let t : X → Finset β := fun x => Y.filter (r x.1)
  have hall : ∀ s : Finset X, s.card ≤ (s.biUnion t).card := by
    intro s
    set S : Finset α := s.map (Function.Embedding.subtype _) with hSdef
    have hSX : S ⊆ X := by
      intro a ha
      obtain ⟨x, -, rfl⟩ := mem_map.1 ha
      exact x.2
    have hSc : S.card = s.card := card_map _
    set N := s.biUnion t with hN
    have hNY : N ⊆ Y := by
      intro b hb
      obtain ⟨x, -, hb⟩ := mem_biUnion.1 hb
      exact (mem_filter.1 hb).1
    have hmemN : ∀ a ∈ S, ∀ b ∈ Y, r a b → b ∈ N := by
      intro a ha b hb hab
      obtain ⟨x, hx, rfl⟩ := mem_map.1 ha
      exact mem_biUnion.2 ⟨x, hx, mem_filter.2 ⟨hb, hab⟩⟩
    by_contra hlt
    push Not at hlt
    rw [← hSc] at hlt
    rcases Nat.lt_or_ge ((n + 1) / 2) S.card with hbig | hsmall
    · -- the complement of the neighbourhood is large and has no neighbour in `S`
      set T := Y \ N with hT
      have hTc : T.card = n - N.card := by rw [hT, card_sdiff_of_subset hNY, hY]
      have hNn : N.card ≤ n := hY ▸ card_le_card hNY
      have hSn : S.card ≤ n := hX ▸ card_le_card hSX
      obtain ⟨T₀, hT₀T, hT₀c⟩ := exists_subset_card_eq
        (show min T.card ((n + 1) / 2) ≤ T.card from min_le_left _ _)
      have hT'c : (X \ S).card = n - S.card := by rw [card_sdiff_of_subset hSX, hX]
      obtain ⟨b, hb, a, ha, haS, hab⟩ := h2 (X \ S) sdiff_subset T₀ (hT₀T.trans sdiff_subset)
        (by rw [hT'c, hT₀c]; omega) (by rw [hT₀c]; exact min_le_right _ _)
      have haS' : a ∈ S := by
        by_contra h; exact haS (mem_sdiff.2 ⟨ha, h⟩)
      have hbT := hT₀T hb
      rw [hT, mem_sdiff] at hbT
      exact hbT.2 (hmemN a haS' b hbT.1 hab)
    · obtain ⟨a, ha, b, hb, hbN, hab⟩ := h1 S hSX N hNY hlt hsmall
      exact hbN (hmemN a ha b hb hab)
  obtain ⟨f, hfinj, hf⟩ := (all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have hfY : ∀ x, f x ∈ Y := fun x => (mem_filter.1 (hf x)).1
  let g : X → Y := fun x => ⟨f x, hfY x⟩
  have hginj : Function.Injective g := by
    intro x y h
    exact hfinj (congrArg Subtype.val h)
  have hcard : Fintype.card X = Fintype.card Y := by
    rw [Fintype.card_coe, Fintype.card_coe, hX, hY]
  refine ⟨g, (Fintype.bijective_iff_injective_and_card g).2 ⟨hginj, hcard⟩, fun x => ?_⟩
  exact (mem_filter.1 (hf x)).2

end KSSS
