/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreA

/-!
# §9.4: the deterministic parts of iteration-goodness for the updated data

For a set `𝓜` of pairwise edge-disjoint triangles of `G` (with `𝓜 ⊆ 𝒜`) covering every edge of
`G` not inside `U' = U_{k+1}`, the updated data `(G_{U'}(𝓜), 𝒜_{U'}(𝓘 ∪ 𝓓 ∪ 𝓜), 𝓘, 𝓓 ∪ 𝓜)`:

* `even_unc`, **`evenDeg_upd`**: IG0 (a triangle meets a vertex in `0` or `2` edges);
* **`amb_upd`**: the ambient conditions (`G_{U'}(𝓜) ⊆ K[U']`, `𝒜_{U'}` triangles of it);
* **`ig2_upd`**: IG2 from IG2, IG4 for the input and the avoidance of `𝓘 ∪ 𝓓 ∪ 𝓜` (A2, C3);
* **`ig4_upd`**: IG4 (by the definition of `𝒜_{U'}`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude KSSS.Process

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The uncovered edges at `v` are even in number when `deg_G(v)` is even. -/
theorem even_unc {G M : Finset (Finset V)} {v : V}
    (hG2 : ∀ e ∈ G, e.card = 2) (hEven : Even (G.filter (fun e => v ∈ e)).card)
    (hM : ∀ T ∈ M, T.card = 3 ∧ tEdges T ⊆ G)
    (hdisj : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → Disjoint (tEdges T) (tEdges T')) :
    Even ((G.filter (fun e => v ∈ e)).filter (fun e => e ∉ edgesOf M)).card := by
  set Ev := G.filter (fun e => v ∈ e)
  set Cov := Ev.filter (fun e => e ∈ edgesOf M)
  set Unc := Ev.filter (fun e => e ∉ edgesOf M)
  have hsplit : Cov.card + Unc.card = Ev.card := card_filter_add_card_filter_not _
  have hCov : Cov = (M.filter (fun T => v ∈ T)).biUnion
      (fun T => (tEdges T).filter (fun e => v ∈ e)) := by
    ext e
    simp only [Cov, Ev, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨heG, hve⟩, heM⟩
      obtain ⟨-, T, hT, heT⟩ := mem_edgesOf.1 heM
      exact ⟨T, ⟨hT, heT hve⟩, mem_tEdges.2 ⟨heT, hG2 e heG⟩, hve⟩
    · rintro ⟨T, ⟨hT, -⟩, heT, hve⟩
      exact ⟨⟨(hM T hT).2 heT, hve⟩, mem_biUnion.2 ⟨T, hT, heT⟩⟩
  have hCovc : Cov.card = 2 * (M.filter (fun T => v ∈ T)).card := by
    rw [hCov, card_biUnion]
    · rw [sum_congr rfl fun T hT => card_tEdges_at (hM T (mem_filter.1 hT).1).1
        (mem_filter.1 hT).2, sum_const, smul_eq_mul, mul_comm]
    · intro T hT T' hT' hne
      exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
        (filter_subset _ _) (hdisj T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1 hne))
  have h2 : Even Cov.card := ⟨(M.filter (fun T => v ∈ T)).card, by rw [hCovc]; ring⟩
  rw [← hsplit] at hEven
  exact (Nat.even_add.1 hEven).1 h2

/-- **IG0 for the updated graph.** -/
theorem evenDeg_upd {U' : Finset V} {G M : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hEven : EvenDeg G) (hM : ∀ T ∈ M, T.card = 3 ∧ tEdges T ⊆ G)
    (hdisj : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hcov : ∀ e ∈ G, ¬ e ⊆ U' → e ∈ edgesOf M) : EvenDeg (updG U' G M) := by
  intro v
  have heq : (updG U' G M).filter (fun e => v ∈ e) =
      (G.filter (fun e => v ∈ e)).filter (fun e => e ∉ edgesOf M) := by
    ext e
    simp only [updG, mem_filter, mem_sdiff]
    constructor
    · rintro ⟨⟨⟨heG, -⟩, heM⟩, hve⟩
      exact ⟨⟨heG, hve⟩, heM⟩
    · rintro ⟨⟨heG, hve⟩, heM⟩
      exact ⟨⟨⟨heG, by_contra fun h => heM (hcov e heG h)⟩, heM⟩, hve⟩
  rw [heq]
  exact even_unc hG2 (hEven v) hM hdisj

/-- **The ambient conditions for the updated data.** -/
theorem amb_upd {U' : Finset V} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D M : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hA3 : ∀ T ∈ A, T.card = 3) (hID : ∀ T ∈ I ∪ D, T.card = 3) (hM3 : ∀ T ∈ M, T.card = 3) :
    (∀ e ∈ updG U' G M, e.card = 2 ∧ e ⊆ U') ∧
    (∀ T ∈ updA U' g F G A (I ∪ (D ∪ M)), T.card = 3 ∧ tEdges T ⊆ updG U' G M) ∧
    (∀ T ∈ I ∪ (D ∪ M), T.card = 3) := by
  refine ⟨fun e he => ?_, fun T hT => ?_, fun T hT => ?_⟩
  · simp only [updG, mem_sdiff, mem_filter] at he
    exact ⟨hG2 e he.1.1, he.1.2⟩
  · simp only [updA, mem_filter] at hT
    refine ⟨hA3 T hT.1, hT.2.1.trans fun e he => ?_⟩
    simp only [updG, mem_sdiff, mem_filter] at he ⊢
    exact ⟨he.1, fun h => he.2 (edgesOf_mono (subset_union_right.trans subset_union_right) h)⟩
  · rcases mem_union.1 hT with h | h
    · exact hID T (mem_union_left _ h)
    · rcases mem_union.1 h with h | h
      · exact hID T (mem_union_right _ h)
      · exact hM3 T h

/-- Two sets sharing two points share an edge. -/
theorem edge_of_inter {T T' : Finset V} (h : 2 ≤ (T ∩ T').card) :
    ∃ e, e.card = 2 ∧ e ⊆ T ∧ e ⊆ T' := by
  obtain ⟨e, he, he2⟩ := exists_subset_card_eq h
  exact ⟨e, he2, he.trans inter_subset_left, he.trans inter_subset_right⟩

/-- **IG2 for the updated data.** -/
theorem ig2_upd {g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {G I D M : Finset (Finset V)}
    (hIG2 : IG2 g F I D) (hGID : Disjoint G (edgesOf (I ∪ D)))
    (hM : ∀ T ∈ M, T.card = 3 ∧ tEdges T ⊆ G)
    (hdisj : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hav : AvoidsF g F (I ∪ D ∪ M)) : IG2 g F I (D ∪ M) := by
  obtain ⟨hID, hlin, -⟩ := hIG2
  -- a triangle of `𝓜` shares no edge with a triangle of `𝓘 ∪ 𝓓`
  have hcross : ∀ T ∈ M, ∀ T' ∈ I ∪ D, (T ∩ T').card ≤ 1 := by
    intro T hT T' hT'
    by_contra hc
    obtain ⟨e, he2, heT, heT'⟩ := edge_of_inter (by omega : 2 ≤ (T ∩ T').card)
    exact disjoint_left.1 hGID ((hM T hT).2 (mem_tEdges.2 ⟨heT, he2⟩))
      (mem_edgesOf.2 ⟨he2, T', hT', heT'⟩)
  have hMM : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → (T ∩ T').card ≤ 1 := by
    intro T hT T' hT' hne
    by_contra hc
    obtain ⟨e, he2, heT, heT'⟩ := edge_of_inter (by omega : 2 ≤ (T ∩ T').card)
    exact disjoint_left.1 (hdisj T hT T' hT' hne) (mem_tEdges.2 ⟨heT, he2⟩)
      (mem_tEdges.2 ⟨heT', he2⟩)
  refine ⟨disjoint_union_right.2 ⟨hID, disjoint_left.2 fun T hTI hTM => ?_⟩, ?_, ?_⟩
  · have h3 := (hM T hTM).1
    have := hcross T hTM T (mem_union_left _ hTI)
    rw [inter_self, h3] at this
    omega
  · intro T hT T' hT' hne
    rw [← union_assoc] at hT hT'
    rcases mem_union.1 hT with hT | hT <;> rcases mem_union.1 hT' with hT' | hT'
    · exact hlin T hT T' hT' hne
    · rw [inter_comm]; exact hcross T' hT' T hT
    · exact hcross T hT T' hT'
    · exact hMM T hT T' hT' hne
  · rw [← union_assoc]; exact hav

/-- **IG4 for the updated data.** -/
theorem ig4_upd {U' : Finset V} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D M : Finset (Finset V)} (hGID : Disjoint G (edgesOf (I ∪ D)))
    (hav : AvoidsF g F (I ∪ (D ∪ M))) :
    IG4 g F (updG U' G M) (updA U' g F G A (I ∪ (D ∪ M))) I (D ∪ M) := by
  refine ⟨disjoint_left.2 fun e he heI => ?_, fun T hT j hj S hS hsub => ?_⟩
  · simp only [updG, mem_sdiff, mem_filter] at he
    obtain ⟨he2, T, hT, heT⟩ := mem_edgesOf.1 heI
    rw [← union_assoc] at hT
    rcases mem_union.1 hT with hT | hT
    · exact disjoint_left.1 hGID he.1.1 (mem_edgesOf.2 ⟨he2, T, hT, heT⟩)
    · exact he.2 (mem_edgesOf.2 ⟨he2, T, hT, heT⟩)
  · simp only [updA, mem_filter] at hT
    by_cases hTS : T ∈ S
    · exact hT.2.2 j hj S hS hTS hsub
    · exact hav j hj S hS ((subset_insert_iff_of_notMem hTS).1 hsub)

end KSSS.Sec9
