/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Triangle decompositions

A graph is a `Finset (Finset V)` of `2`-sets. `IsTriDecomp G 𝓓` says that `𝓓` is a set of
triangles such that every `2`-set lies in exactly one triangle of `𝓓` if it is an edge of `G`, and
in none otherwise (the same notion as `IsDecomposition 3 2` in refined-absorption-lean).

* `IsTriDecomp.isLinear` — the triangles of a decomposition pairwise share at most one vertex.
* `isTriDecomp_of_linear` — a linear triangle system decomposes the union of its edge sets.
* `isTriDecomp_biUnion` — gluing decompositions of pairwise edge-disjoint graphs.
* `IsTriDecomp.map` — transport along an injection of vertex types.
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [DecidableEq V]

/-- The edges (`2`-subsets) of a triangle. -/
def tEdges (T : Finset V) : Finset (Finset V) := T.powersetCard 2

/-- The graph covered by a family of triangles. -/
def edgesOf (𝓓 : Finset (Finset V)) : Finset (Finset V) := 𝓓.biUnion tEdges

/-- `G` is a graph: all members are `2`-sets. -/
def IsGraph (G : Finset (Finset V)) : Prop := ∀ e ∈ G, e.card = 2

/-- `𝓓` is a triangle decomposition of `G`. -/
def IsTriDecomp (G 𝓓 : Finset (Finset V)) : Prop :=
  IsTriSys 𝓓 ∧ ∀ e : Finset V, e.card = 2 → (𝓓.filter (fun T => e ⊆ T)).card = if e ∈ G then 1 else 0

theorem mem_tEdges {T e : Finset V} : e ∈ tEdges T ↔ e ⊆ T ∧ e.card = 2 := mem_powersetCard

theorem mem_edgesOf {𝓓 : Finset (Finset V)} {e : Finset V} :
    e ∈ edgesOf 𝓓 ↔ e.card = 2 ∧ ∃ T ∈ 𝓓, e ⊆ T := by
  simp only [edgesOf, mem_biUnion, mem_tEdges]
  constructor
  · rintro ⟨T, hT, he, hc⟩; exact ⟨hc, T, hT, he⟩
  · rintro ⟨hc, T, hT, he⟩; exact ⟨T, hT, he, hc⟩

theorem isGraph_edgesOf (𝓓 : Finset (Finset V)) : IsGraph (edgesOf 𝓓) :=
  fun _ he => (mem_edgesOf.1 he).1

/-- Two vertex sets sharing two vertices share a `2`-set. -/
theorem exists_two_subset_inter {T T' : Finset V} (h : 1 < (T ∩ T').card) :
    ∃ e : Finset V, e.card = 2 ∧ e ⊆ T ∧ e ⊆ T' := by
  obtain ⟨e, he, hc⟩ := exists_subset_card_eq (show 2 ≤ (T ∩ T').card by omega)
  exact ⟨e, hc, he.trans inter_subset_left, he.trans inter_subset_right⟩

theorem card_filter_le_one_of_linear {𝓓 : Finset (Finset V)} (hlin : IsLinear 𝓓) {e : Finset V}
    (he : e.card = 2) : (𝓓.filter (fun T => e ⊆ T)).card ≤ 1 := by
  rw [card_le_one]
  intro T hT T' hT'
  rw [mem_filter] at hT hT'
  by_contra hne
  have := hlin T hT.1 T' hT'.1 hne
  have := card_le_card (subset_inter hT.2 hT'.2)
  omega

/-- The triangles of a decomposition pairwise share at most one vertex. -/
theorem IsTriDecomp.isLinear {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) : IsLinear 𝓓 := by
  intro T hT T' hT' hne
  by_contra hlt
  push Not at hlt
  obtain ⟨e, he, heT, heT'⟩ := exists_two_subset_inter hlt
  have h1 := h.2 e he
  have : ({T, T'} : Finset (Finset V)) ⊆ 𝓓.filter (fun T => e ⊆ T) := by
    intro X hX
    simp only [mem_insert, mem_singleton] at hX
    rcases hX with rfl | rfl <;> simp_all
  have := card_le_card this
  rw [card_pair hne] at this
  split_ifs at h1 <;> omega

/-- Every edge of a decomposition's triangle is an edge of the graph. -/
theorem IsTriDecomp.mem_of_subset {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) {T e : Finset V}
    (hT : T ∈ 𝓓) (he : e.card = 2) (heT : e ⊆ T) : e ∈ G := by
  have h1 := h.2 e he
  have : 0 < (𝓓.filter (fun T => e ⊆ T)).card := card_pos.2 ⟨T, mem_filter.2 ⟨hT, heT⟩⟩
  by_contra hn
  rw [if_neg hn] at h1
  omega

theorem IsTriDecomp.exists_of_mem {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) {e : Finset V}
    (he : e.card = 2) (heG : e ∈ G) : ∃ T ∈ 𝓓, e ⊆ T := by
  have h1 := h.2 e he
  rw [if_pos heG] at h1
  obtain ⟨T, hT⟩ := card_pos.1 (by omega : 0 < (𝓓.filter (fun T => e ⊆ T)).card)
  exact ⟨T, (mem_filter.1 hT).1, (mem_filter.1 hT).2⟩

/-- For a graph `G`, a decomposition covers exactly `G`. -/
theorem IsTriDecomp.edgesOf_eq {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) (hG : IsGraph G) :
    edgesOf 𝓓 = G := by
  ext e
  rw [mem_edgesOf]
  constructor
  · rintro ⟨hc, T, hT, he⟩; exact h.mem_of_subset hT hc he
  · intro he; exact ⟨hG e he, h.exists_of_mem (hG e he) he⟩

/-- A linear triangle system decomposes the union of its edge sets. -/
theorem isTriDecomp_of_linear {𝓓 : Finset (Finset V)} (htri : IsTriSys 𝓓) (hlin : IsLinear 𝓓) :
    IsTriDecomp (edgesOf 𝓓) 𝓓 := by
  refine ⟨htri, fun e he => ?_⟩
  have hle := card_filter_le_one_of_linear hlin he
  split_ifs with hm
  · obtain ⟨-, T, hT, heT⟩ := mem_edgesOf.1 hm
    have : 0 < (𝓓.filter (fun T => e ⊆ T)).card := card_pos.2 ⟨T, mem_filter.2 ⟨hT, heT⟩⟩
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro T hT heT
    exact hm (mem_edgesOf.2 ⟨he, T, hT, heT⟩)

/-- A triangle contains a `2`-subset. -/
theorem exists_edge_of_card_three {T : Finset V} (hT : T.card = 3) : ∃ e, e.card = 2 ∧ e ⊆ T := by
  obtain ⟨e, he, hc⟩ := exists_subset_card_eq (show 2 ≤ T.card by omega)
  exact ⟨e, hc, he⟩

/-- **Gluing.** Decompositions of pairwise edge-disjoint graphs combine. -/
theorem isTriDecomp_biUnion {ι : Type*} [DecidableEq ι] (s : Finset ι) (G 𝓓 : ι → Finset (Finset V))
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j))
    (hdec : ∀ i ∈ s, IsTriDecomp (G i) (𝓓 i)) :
    IsTriDecomp (s.biUnion G) (s.biUnion 𝓓) := by
  -- the triangle families are pairwise disjoint
  have hdisj' : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (𝓓 i) (𝓓 j) := by
    intro i hi j hj hij
    rw [disjoint_left]
    intro T hTi hTj
    obtain ⟨e, he, heT⟩ := exists_edge_of_card_three ((hdec i hi).1 T hTi)
    have h1 := (hdec i hi).mem_of_subset hTi he heT
    have h2 := (hdec j hj).mem_of_subset hTj he heT
    exact disjoint_left.1 (hdisj i hi j hj hij) h1 h2
  refine ⟨?_, fun e he => ?_⟩
  · intro T hT
    obtain ⟨i, hi, hT⟩ := mem_biUnion.1 hT
    exact (hdec i hi).1 T hT
  · rw [filter_biUnion, card_biUnion (fun i hi j hj hij =>
      disjoint_filter_filter (hdisj' i hi j hj hij))]
    rw [sum_congr rfl (fun i hi => (hdec i hi).2 e he), sum_boole]
    have hle : (s.filter (fun i => e ∈ G i)).card ≤ 1 := by
      rw [card_le_one]
      intro i hi j hj
      rw [mem_filter] at hi hj
      by_contra hij
      exact disjoint_left.1 (hdisj i hi.1 j hj.1 hij) hi.2 hj.2
    simp only [Nat.cast_id]
    split_ifs with hm
    · obtain ⟨i, hi, heG⟩ := mem_biUnion.1 hm
      have : 0 < (s.filter (fun i => e ∈ G i)).card := card_pos.2 ⟨i, mem_filter.2 ⟨hi, heG⟩⟩
      omega
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro i hi heG; exact hm (mem_biUnion.2 ⟨i, hi, heG⟩)

/-- Transport of a decomposition along an injection of vertex types. -/
theorem IsTriDecomp.map {W : Type*} [DecidableEq W] (f : V ↪ W) {G 𝓓 : Finset (Finset V)}
    (h : IsTriDecomp G 𝓓) (hG : IsGraph G) :
    IsTriDecomp (G.map (mapEmbedding f).toEmbedding) (𝓓.map (mapEmbedding f).toEmbedding) := by
  have hlin := h.isLinear
  have htri : IsTriSys (𝓓.map (mapEmbedding f).toEmbedding) := by
    intro T hT
    obtain ⟨T₀, hT₀, rfl⟩ := mem_map.1 hT
    simp [h.1 T₀ hT₀]
  have hlin' : IsLinear (𝓓.map (mapEmbedding f).toEmbedding) := by
    intro T hT T' hT' hne
    obtain ⟨T₀, hT₀, rfl⟩ := mem_map.1 hT
    obtain ⟨T₁, hT₁, rfl⟩ := mem_map.1 hT'
    have hne' : T₀ ≠ T₁ := fun h' => hne (by rw [h'])
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
    rw [← map_inter, card_map]
    exact hlin T₀ hT₀ T₁ hT₁ hne'
  have key := isTriDecomp_of_linear htri hlin'
  have hE : edgesOf (𝓓.map (mapEmbedding f).toEmbedding) = G.map (mapEmbedding f).toEmbedding := by
    ext e
    rw [mem_edgesOf, mem_map]
    constructor
    · rintro ⟨hc, T, hT, heT⟩
      obtain ⟨T₀, hT₀, rfl⟩ := mem_map.1 hT
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at heT ⊢
      obtain ⟨e', he', rfl⟩ := subset_map_iff.1 heT
      refine ⟨e', h.mem_of_subset hT₀ (by simpa using hc) he', rfl⟩
    · rintro ⟨e', he', rfl⟩
      obtain ⟨T, hT, heT⟩ := h.exists_of_mem (hG e' he') he'
      refine ⟨by simp [hG e' he'], T.map f, mem_map.2 ⟨T, hT, rfl⟩, ?_⟩
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
      exact map_subset_map.2 heT
  rw [hE] at key
  exact key

end KSSS
