/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessConfig

/-!
# §8: the threat count (equation (8.4) of the paper, `|𝒯_T| = Σ_{e⊆T} |𝒳_e| − 3 + Σ_j |𝔛_{T,j,j−4}| ± O(Z_{T,T})`)

For an available triangle `T` (state satisfying the invariant, all available triangles of size 3):

* `cthreat 𝔍 S T`: the configurations `𝓔 ∈ 𝔍` containing `T` whose only other available triangle
  is one triangle `T'` (all others chosen) — for `𝔍 = ⋃_j 𝔍_j` this is `⋃_j 𝔛_{T,j,j−4}`;
* `edgeThr`, `cfgThr`: threats through a shared edge, resp. through a configuration;
  `threats_eq`: `𝒯_T = edgeThr ∪ cfgThr`;
* `card_edgeThr`: `|edgeThr| + 3 = Σ_{e ⊆ T} |𝒳_e|` (distinct triangles share at most one edge);
* **`card_threats_le`**: `|𝒯_T| + 3 ≤ Σ_{e ⊆ T} |𝒳_e| + |cthreat|`;
* **`le_card_threats`**: `Σ_{e ⊆ T} |𝒳_e| + |cthreat| ≤ |𝒯_T| + 3 + |edgeThr ∩ cfgThr| + collide`,
  where `collide` counts ordered pairs of distinct configurations with the same partner (the paper's
  `Z_{T,T}`) and `|edgeThr ∩ cfgThr|` is at most `Σ_{e ⊆ T} Z_{e,T}`-type overlaps.
-/

@[expose] public section

namespace KSSS.Process

open Finset

variable {V : Type*} [DecidableEq V]

/-- Configurations through `T` with exactly one other available triangle, all others chosen. -/
def cthreat (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) :
    Finset (Finset (Finset V)) :=
  𝔍.filter (fun E => T ∈ E ∧ (freeA S E).card = 2 ∧ ∀ T'' ∈ E, T'' ∈ S.C ∨ T'' ∈ S.A)

/-- Threats through a shared edge. -/
def edgeThr (S : PState V) (T : Finset V) : Finset (Finset V) :=
  (tEdges T).biUnion (fun e => (Xe S e).erase T)

/-- Threats through a configuration. -/
def cfgThr (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) : Finset (Finset V) :=
  (cthreat 𝔍 S T).biUnion (fun E => (freeA S E).erase T)

/-- Ordered pairs of distinct threatening configurations with the same partner. -/
def collide (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) : ℕ :=
  ∑ E ∈ cthreat 𝔍 S T, ∑ E' ∈ (cthreat 𝔍 S T).erase E,
    ((freeA S E).erase T ∩ (freeA S E').erase T).card

theorem threats_eq {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) {T : Finset V} (hT : T ∈ S.A) :
    threats 𝔍 S T = edgeThr S T ∪ cfgThr 𝔍 S T := by
  ext T'
  rw [mem_union]
  constructor
  · intro h
    obtain ⟨hT'A, hne, hor⟩ := mem_filter.1 h
    rcases hor with h2 | ⟨E, hE, hsub⟩
    · -- a shared edge
      left
      obtain ⟨e, he, he2⟩ := exists_subset_card_eq h2
      refine mem_biUnion.2 ⟨e, mem_tEdges.2 ⟨he.trans inter_subset_left, he2⟩, ?_⟩
      exact mem_erase.2 ⟨hne, mem_filter.2 ⟨hT'A, he.trans inter_subset_right⟩⟩
    · right
      have hTE : T ∈ E := by
        by_contra hn
        refine hI.2.1 T' hT'A E hE fun x hx => ?_
        rcases mem_insert.1 (hsub hx) with rfl | h'
        · exact absurd hx hn
        · exact h'
      have hT'E : T' ∈ E := by
        by_contra hn
        refine hI.2.1 T hT E hE fun x hx => ?_
        rcases mem_insert.1 (hsub hx) with rfl | h'
        · exact mem_insert_self _ _
        · rcases mem_insert.1 h' with rfl | h''
          · exact absurd hx hn
          · exact mem_insert_of_mem h''
      have hfree : freeA S E = {T, T'} := by
        ext x
        rw [mem_freeA, mem_insert, mem_singleton]
        constructor
        · rintro ⟨hx, hxA⟩
          rcases mem_insert.1 (hsub hx) with h' | h'
          · exact Or.inl h'
          · rcases mem_insert.1 h' with h'' | h''
            · exact Or.inr h''
            · exact absurd h'' (hCA x hxA)
        · rintro (rfl | rfl)
          · exact ⟨hTE, hT⟩
          · exact ⟨hT'E, hT'A⟩
      refine mem_biUnion.2 ⟨E, mem_filter.2 ⟨hE, hTE, ?_, fun x hx => ?_⟩, ?_⟩
      · rw [hfree, card_pair (Ne.symm hne)]
      · rcases mem_insert.1 (hsub hx) with rfl | h'
        · exact Or.inr hT
        · rcases mem_insert.1 h' with rfl | h''
          · exact Or.inr hT'A
          · exact Or.inl h''
      · rw [hfree]
        exact mem_erase.2 ⟨hne, mem_insert_of_mem (mem_singleton_self _)⟩
  · rintro (h | h)
    · obtain ⟨e, he, hT'⟩ := mem_biUnion.1 h
      obtain ⟨hne, hX⟩ := mem_erase.1 hT'
      obtain ⟨hT'A, heT'⟩ := mem_filter.1 hX
      obtain ⟨heT, he2⟩ := mem_tEdges.1 he
      refine mem_filter.2 ⟨hT'A, hne, Or.inl ?_⟩
      have := card_le_card (subset_inter heT heT')
      omega
    · obtain ⟨E, hE, hT'⟩ := mem_biUnion.1 h
      obtain ⟨hne, hT'f⟩ := mem_erase.1 hT'
      obtain ⟨hE𝔍, hTE, hc2, hall⟩ := mem_filter.1 hE
      refine mem_filter.2 ⟨(mem_freeA.1 hT'f).2, hne, Or.inr ⟨E, hE𝔍, fun x hx => ?_⟩⟩
      rcases hall x hx with hC | hA
      · exact mem_insert_of_mem (mem_insert_of_mem hC)
      · -- `x` is available, so it is `T` or `T'`
        have hTf : T ∈ freeA S E := mem_freeA.2 ⟨hTE, hT⟩
        have hxf : x ∈ freeA S E := mem_freeA.2 ⟨hx, hA⟩
        have hsub2 : ({T, T'} : Finset (Finset V)) ⊆ freeA S E :=
          insert_subset hTf (singleton_subset_iff.2 hT'f)
        have heq : ({T, T'} : Finset (Finset V)) = freeA S E :=
          eq_of_subset_of_card_le hsub2 (by rw [hc2, card_pair (Ne.symm hne)])
        rw [← heq, mem_insert, mem_singleton] at hxf
        rcases hxf with rfl | rfl
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_insert_self _ _)

/-- Distinct triangles share at most one edge, so the edge threats are a disjoint union. -/
theorem card_edgeThr {S : PState V} (hA3 : ∀ T ∈ S.A, T.card = 3) {T : Finset V} (hT : T ∈ S.A) :
    (edgeThr S T).card + 3 = ∑ e ∈ tEdges T, (Xe S e).card := by
  unfold edgeThr
  rw [card_biUnion]
  · have h1 : ∀ e ∈ tEdges T, ((Xe S e).erase T).card + 1 = (Xe S e).card := by
      intro e he
      exact card_erase_add_one (mem_filter.2 ⟨hT, (mem_tEdges.1 he).1⟩)
    have h2 := card_tEdges_three (hA3 T hT)
    rw [← sum_congr rfl h1, sum_add_distrib, sum_const, h2, smul_eq_mul, mul_one]
  · intro e he e' he' hne
    show Disjoint ((Xe S e).erase T) ((Xe S e').erase T)
    rw [Finset.disjoint_left]
    intro T' h1 h2
    obtain ⟨hne1, hX1⟩ := mem_erase.1 h1
    obtain ⟨hT'A, heT'⟩ := mem_filter.1 hX1
    have heT'2 := (mem_filter.1 (mem_erase.1 h2).2).2
    obtain ⟨heT, he2⟩ := mem_tEdges.1 he
    obtain ⟨he'T, he2'⟩ := mem_tEdges.1 he'
    have hinter : (e ∩ e').card ≤ 1 := by
      by_contra hc
      push_neg at hc
      have a1 : e ∩ e' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
      have a2 : e ∩ e' = e' := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact hne (a1.symm.trans a2)
    have hu := card_union_add_card_inter e e'
    have hsub : e ∪ e' ⊆ T ∩ T' :=
      union_subset (subset_inter heT heT') (subset_inter he'T heT'2)
    have h3 := card_le_card hsub
    have hT'3 := hA3 T' hT'A
    have hT3 := hA3 T hT
    have h4 : T ∩ T' = T' := eq_of_subset_of_card_le inter_subset_right (by omega)
    have h5 : T' ⊆ T := h4 ▸ inter_subset_left
    exact hne1 (eq_of_subset_of_card_le h5 (by omega))

theorem card_cfgThr_le (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T : Finset V}
    (hT : T ∈ S.A) : (cfgThr 𝔍 S T).card ≤ (cthreat 𝔍 S T).card := by
  unfold cfgThr
  refine card_biUnion_le.trans (le_of_eq ?_)
  rw [card_eq_sum_ones]
  refine sum_congr rfl fun E hE => ?_
  obtain ⟨_, hTE, hc2, _⟩ := mem_filter.1 hE
  rw [card_erase_of_mem (mem_freeA.2 ⟨hTE, hT⟩), hc2]

theorem le_card_cfgThr (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T : Finset V}
    (hT : T ∈ S.A) : (cthreat 𝔍 S T).card ≤ (cfgThr 𝔍 S T).card + collide 𝔍 S T := by
  have h := sum_card_le_card_biUnion_add (cthreat 𝔍 S T) (fun E => (freeA S E).erase T)
  have h1 : ∑ E ∈ cthreat 𝔍 S T, ((freeA S E).erase T).card = (cthreat 𝔍 S T).card := by
    rw [card_eq_sum_ones]
    refine sum_congr rfl fun E hE => ?_
    obtain ⟨_, hTE, hc2, _⟩ := mem_filter.1 hE
    rw [card_erase_of_mem (mem_freeA.2 ⟨hTE, hT⟩), hc2]
  rw [h1] at h
  unfold cfgThr collide
  exact h

/-- **Upper bound on the threats**: `|𝒯_T| + 3 ≤ Σ_{e ⊆ T} |𝒳_e| + |cthreat|`. -/
theorem card_threats_le {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) (hA3 : ∀ T ∈ S.A, T.card = 3) {T : Finset V} (hT : T ∈ S.A) :
    (threats 𝔍 S T).card + 3 ≤ ∑ e ∈ tEdges T, (Xe S e).card + (cthreat 𝔍 S T).card := by
  rw [threats_eq hI hCA hT]
  have h1 := card_union_le (edgeThr S T) (cfgThr 𝔍 S T)
  have h2 := card_edgeThr hA3 hT
  have h3 := card_cfgThr_le 𝔍 S hT
  omega

/-- **Lower bound on the threats**, with the overlap and collision errors explicit. -/
theorem le_card_threats {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) (hA3 : ∀ T ∈ S.A, T.card = 3) {T : Finset V} (hT : T ∈ S.A) :
    ∑ e ∈ tEdges T, (Xe S e).card + (cthreat 𝔍 S T).card ≤
      (threats 𝔍 S T).card + 3 + (edgeThr S T ∩ cfgThr 𝔍 S T).card + collide 𝔍 S T := by
  rw [threats_eq hI hCA hT]
  have h1 := card_union_add_card_inter (edgeThr S T) (cfgThr 𝔍 S T)
  have h2 := card_edgeThr hA3 hT
  have h3 := le_card_cfgThr 𝔍 S hT
  omega

theorem card_freeA_add (S : PState V) (hCA : CADisj S) {E : Finset (Finset V)}
    (hall : ∀ x ∈ E, x ∈ S.C ∨ x ∈ S.A) :
    (freeA S E).card + (E.filter (· ∈ S.C)).card = E.card := by
  have : E.filter (· ∈ S.A) = E.filter (fun x => ¬ x ∈ S.C) := by
    refine filter_congr fun x hx => ⟨fun h => hCA x h, fun h => ?_⟩
    rcases hall x hx with h' | h'
    · exact absurd h' h
    · exact h'
  rw [freeA, this, add_comm]
  exact card_filter_add_card_filter_not _

/-- For `𝔍 = ⋃_{j=4}^g 𝔍_j` (configurations of `𝔍_j` of size `j − 2`):
`cthreat = ⋃_j 𝔛_{T,j,j−4}`. -/
theorem cthreat_eq_biUnion (Jf : ℕ → Finset (Finset (Finset V))) (g : ℕ) {S : PState V}
    (hCA : CADisj S) (T : Finset V) (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) :
    cthreat ((Icc 4 g).biUnion Jf) S T = (Icc 4 g).biUnion (fun j => XT (Jf j) S T (j - 4)) := by
  ext E
  rw [mem_biUnion]
  unfold cthreat
  rw [mem_filter, mem_biUnion]
  constructor
  · rintro ⟨⟨j, hj, hE⟩, hTE, h2, hall⟩
    have h := card_freeA_add S hCA hall
    rw [h2, hsize j hj E hE] at h
    have := (mem_Icc.1 hj).1
    exact ⟨j, hj, mem_filter.2 ⟨hE, hTE, by omega, hall⟩⟩
  · rintro ⟨j, hj, hE'⟩
    obtain ⟨hE, hTE, hc, hall⟩ := mem_filter.1 hE'
    have h := card_freeA_add S hCA hall
    rw [hc, hsize j hj E hE] at h
    have := (mem_Icc.1 hj).1
    exact ⟨⟨j, hj, hE⟩, hTE, by omega, hall⟩

/-- `|cthreat| = Σ_{j=4}^g |𝔛_{T,j,j−4}|` (the families are separated by size). -/
theorem card_cthreat_eq_sum (Jf : ℕ → Finset (Finset (Finset V))) (g : ℕ) {S : PState V}
    (hCA : CADisj S) (T : Finset V) (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) :
    (cthreat ((Icc 4 g).biUnion Jf) S T).card = ∑ j ∈ Icc 4 g, (XT (Jf j) S T (j - 4)).card := by
  rw [cthreat_eq_biUnion Jf g hCA T hsize, card_biUnion]
  intro j hj j' hj' hne
  show Disjoint (XT (Jf j) S T (j - 4)) (XT (Jf j') S T (j' - 4))
  rw [Finset.disjoint_left]
  intro E h1 h2
  have a1 := hsize j hj E (mem_filter.1 h1).1
  have a2 := hsize j' hj' E (mem_filter.1 h2).1
  have := (mem_Icc.1 hj).1
  have := (mem_Icc.1 hj').1
  omega

end KSSS.Process
