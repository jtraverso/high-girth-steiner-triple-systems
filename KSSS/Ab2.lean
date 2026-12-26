/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Ring

/-!
# The argument behind property Ab2 of Theorem 3.1 (Kwan–Sah–Sawhney–Simkin)

An abstract version of the proof of Ab2: triangles `𝓑` covered by "spheres" `Bt i` with private
vertex sets `Wt i` (pairwise disjoint, avoided by the triangles of the other spheres, contained in
`V(H) ∖ X`), such that every nonempty linear family of at most `g` triangles of one sphere has a
vertex of `Wt i` lying in exactly one of its triangles (Lemma 3.7(1)). Then for every set `𝓡` of at
most `g` triangles there is `𝓛_𝓡 ⊆ 𝓑` with `|𝓛_𝓡| ≤ 12 g²` such that every Erdős configuration
`𝓔 ⊇ 𝓡` on at most `g` vertices satisfies `𝓔 ∩ 𝓑 ⊆ 𝓛_𝓡`, or contains a triangle `T ∉ 𝓡 ∪ 𝓑`
with a vertex in `V(H) ∖ X` (`ab2_abstract`).
-/

@[expose] public section

namespace KSSS

open Finset

variable {W ι : Type*} [DecidableEq W] [DecidableEq ι]

theorem IsErdos.isLinear {j : ℕ} {𝓔 : Finset (Finset W)} (h : IsErdos j 𝓔) : IsLinear 𝓔 := by
  intro X hX Y hY hXY
  obtain ⟨h5, htri, -, -, hmin⟩ := h
  have hsub : ({X, Y} : Finset (Finset W)) ⊆ 𝓔 := by
    intro Z hZ; simp only [mem_insert, mem_singleton] at hZ; rcases hZ with rfl | rfl <;> assumption
  have := hmin _ hsub (by rw [card_pair hXY]) (by rw [card_pair hXY]; omega)
  rw [card_pair hXY] at this
  have hv : vset {X, Y} = X ∪ Y := by ext v; simp [mem_vset]
  rw [hv] at this
  have := card_union_add_card_inter X Y
  rw [htri X hX, htri Y hY] at this
  omega

theorem card_vset_le_of_tri {𝓡 : Finset (Finset W)} (hR : IsTriSys 𝓡) :
    (vset 𝓡).card ≤ 3 * 𝓡.card := by
  refine card_biUnion_le.trans ?_
  rw [sum_const_nat (fun T hT => (show (id T).card = 3 from hR T hT)), mul_comm]

/-- **The Ab2 argument.** -/
theorem ab2_abstract {g : ℕ} (𝓘 : Finset ι) (Bt : ι → Finset (Finset W)) (Wt : ι → Finset W)
    (Good : Finset W)
    (hP1 : ∀ i ∈ 𝓘, ∀ i' ∈ 𝓘, i ≠ i' → ∀ t ∈ Bt i', ∀ v ∈ t, v ∉ Wt i)
    (hP2 : ∀ i ∈ 𝓘, ∀ i' ∈ 𝓘, i ≠ i' → Disjoint (Wt i) (Wt i'))
    (hP3 : ∀ i ∈ 𝓘, ∀ 𝓚 ⊆ Bt i, 𝓚.Nonempty → 𝓚.card ≤ g → IsLinear 𝓚 →
      ∃ v ∈ Wt i, ∃ t ∈ 𝓚, v ∈ t ∧ ∀ t' ∈ 𝓚, v ∈ t' → t' = t)
    (hP4 : ∀ i ∈ 𝓘, Wt i ⊆ Good) (hP5 : ∀ i ∈ 𝓘, (Bt i).card ≤ 4 * g)
    {𝓑 : Finset (Finset W)} (h𝓑 : 𝓑 ⊆ 𝓘.biUnion Bt)
    {𝓡 : Finset (Finset W)} (hR : IsTriSys 𝓡) (hRg : 𝓡.card ≤ g) :
    ∃ 𝓛 ⊆ 𝓑, 𝓛.card ≤ 12 * g ^ 2 ∧ ∀ j, j ≤ g → ∀ 𝓔 : Finset (Finset W), IsErdos j 𝓔 →
      𝓡 ⊆ 𝓔 → 𝓔 ∩ 𝓑 ⊆ 𝓛 ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ v ∈ T, v ∈ Good := by
  classical
  set 𝓘R := 𝓘.filter (fun i => ¬ Disjoint (Wt i) (vset 𝓡)) with h𝓘R
  set 𝓛 := 𝓑.filter (fun T => ∃ i ∈ 𝓘R, T ∈ Bt i) with h𝓛
  refine ⟨𝓛, filter_subset _ _, ?_, ?_⟩
  · -- counting
    have hIR : 𝓘R.card ≤ 3 * g := by
      have h1 : (𝓘R.biUnion (fun i => Wt i ∩ vset 𝓡)).card = ∑ i ∈ 𝓘R, (Wt i ∩ vset 𝓡).card := by
        refine card_biUnion (fun i hi i' hi' hii => ?_)
        exact disjoint_of_subset_left inter_subset_left (disjoint_of_subset_right inter_subset_left
          (hP2 i (mem_filter.1 hi).1 i' (mem_filter.1 hi').1 hii))
      have h2 : (𝓘R.biUnion (fun i => Wt i ∩ vset 𝓡)).card ≤ (vset 𝓡).card :=
        card_le_card (biUnion_subset.2 fun i _ => inter_subset_right)
      have h3 : 𝓘R.card ≤ ∑ i ∈ 𝓘R, (Wt i ∩ vset 𝓡).card := by
        rw [card_eq_sum_ones]
        refine sum_le_sum fun i hi => ?_
        have := (mem_filter.1 hi).2
        rw [not_disjoint_iff_nonempty_inter] at this
        exact card_pos.2 this
      have h4 := card_vset_le_of_tri hR
      omega
    have h1 : 𝓛 ⊆ 𝓘R.biUnion Bt := by
      intro T hT
      obtain ⟨i, hi, hTi⟩ := (mem_filter.1 hT).2
      exact mem_biUnion.2 ⟨i, hi, hTi⟩
    refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
    calc ∑ i ∈ 𝓘R, (Bt i).card ≤ ∑ _i ∈ 𝓘R, 4 * g :=
          sum_le_sum fun i hi => hP5 i (mem_filter.1 hi).1
      _ = 𝓘R.card * (4 * g) := sum_const_nat (fun _ _ => rfl)
      _ ≤ 3 * g * (4 * g) := Nat.mul_le_mul_right _ hIR
      _ = 12 * g ^ 2 := by ring
  · intro j hj 𝓔 hE hR𝓔
    by_cases hsub : 𝓔 ∩ 𝓑 ⊆ 𝓛
    · exact Or.inl hsub
    right
    by_contra hno
    simp only [not_exists, not_and, not_not] at hno
    rw [not_subset] at hsub
    obtain ⟨Ts, hTs, hTsL⟩ := hsub
    obtain ⟨hTsE, hTsB⟩ := mem_inter.1 hTs
    obtain ⟨i0, hi0, hTsi0⟩ := mem_biUnion.1 (h𝓑 hTsB)
    have hi0R : Disjoint (Wt i0) (vset 𝓡) := by
      by_contra hd
      exact hTsL (mem_filter.2 ⟨hTsB, i0, mem_filter.2 ⟨hi0, hd⟩, hTsi0⟩)
    set 𝓚 := (Bt i0).filter (fun t => t ∈ 𝓔)
    have hKE : 𝓚 ⊆ 𝓔 := fun t ht => (mem_filter.1 ht).2
    have hKne : 𝓚.Nonempty := ⟨Ts, mem_filter.2 ⟨hTsi0, hTsE⟩⟩
    have hKg : 𝓚.card ≤ g := by
      have := card_le_card hKE
      have := hE.2.2.1
      omega
    have hKlin : IsLinear 𝓚 := fun t ht t' ht' htt =>
      hE.isLinear t (hKE ht) t' (hKE ht') htt
    obtain ⟨v, hv, t, ht, hvt, huniq⟩ := hP3 i0 hi0 𝓚 (filter_subset _ _) hKne hKg hKlin
    refine hE.not_unique (hKE ht) hvt (fun T hT hvT => ?_)
    by_cases hTR : T ∈ 𝓡
    · exact absurd (mem_vset.2 ⟨T, hTR, hvT⟩) (disjoint_left.1 hi0R hv)
    by_cases hTB : T ∈ 𝓑
    · obtain ⟨i', hi', hTi'⟩ := mem_biUnion.1 (h𝓑 hTB)
      by_cases hii : i0 = i'
      · subst hii
        exact huniq T (mem_filter.2 ⟨hTi', hT⟩) hvT
      · exact absurd hv (hP1 i0 hi0 i' hi' hii T hTi' v hvT)
    · exact absurd (hP4 i0 hi0 hv) (hno T hT hTR hTB v hvT)

end KSSS
