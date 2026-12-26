/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# Configurations of triangles, girth and Erdős configurations

Kwan–Sah–Sawhney–Simkin, *High-girth Steiner triple systems*, §1 and §2.

A *triangle* (triple) is a `Finset V` of size `3`; a triple system is a `Finset (Finset V)`.

* A `(j, j-2)`-configuration of a triple system `𝓣` is a set of `j - 2` triples of `𝓣` spanning at
  most `j` vertices (`IsConfig`, `HasConfig`).
* `𝓣` has *girth greater than `g`* if it has no `(j, j-2)`-configuration for `4 ≤ j ≤ g`
  (`GirthGT`; Definition 1.2 of the paper: the girth is the least `g ≥ 4` with a
  `(g, g-2)`-configuration).
* An *Erdős `j`-configuration* (`j ≥ 5`) is a set of `j - 2` triangles on exactly `j` vertices in
  which every `2 ≤ w ≤ j - 3` triangles span at least `w + 3` vertices (`IsErdos`); equivalently
  (`isErdos_iff_girth`) a set of `j - 2` triangles on `j` vertices with no `(i, i-2)`-configuration
  for `4 ≤ i < j`, i.e. a configuration "with `j` vertices and girth exactly `j`".

Main results:
* `IsErdos.card_touch` / `IsErdos.two_le_deg` — Lemma 2.1 (minimality): every set of
  `1 ≤ v ≤ j - 4` vertices touches at least `v + 1` triangles; in particular every vertex of an
  Erdős configuration lies in at least two of its triangles. `IsErdos.card_vset_ge` and
  `IsErdos.card_touch'` are Lemma 2.1(2).
* `girthGT_iff_no_erdos` — a linear triple system (two triples share at most one vertex, e.g. any
  set of edge-disjoint triangles) has girth greater than `g` iff it contains no Erdős
  `j`-configuration for `5 ≤ j ≤ g`.
* `not_isErdos_five` — there are no Erdős `5`-configurations.
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [DecidableEq V]

/-- The vertex set `V(𝓢)` of a family of triples. -/
def vset (𝓢 : Finset (Finset V)) : Finset V := 𝓢.biUnion id

/-- `𝓢` is a `(j, j-2)`-configuration: `j - 2` triples spanning at most `j` vertices. -/
def IsConfig (j : ℕ) (𝓢 : Finset (Finset V)) : Prop :=
  𝓢.card + 2 = j ∧ (vset 𝓢).card ≤ j

/-- The triple system `𝓣` contains a `(j, j-2)`-configuration. -/
def HasConfig (𝓣 : Finset (Finset V)) (j : ℕ) : Prop :=
  ∃ 𝓢 ⊆ 𝓣, IsConfig j 𝓢

/-- `𝓣` has girth greater than `g`: no `(j, j-2)`-configuration for `4 ≤ j ≤ g`. -/
def GirthGT (𝓣 : Finset (Finset V)) (g : ℕ) : Prop :=
  ∀ j, 4 ≤ j → j ≤ g → ¬ HasConfig 𝓣 j

/-- All members of `𝓣` are triangles (`3`-sets). -/
def IsTriSys (𝓣 : Finset (Finset V)) : Prop := ∀ T ∈ 𝓣, T.card = 3

/-- `𝓣` is linear: two distinct triples share at most one vertex. -/
def IsLinear (𝓣 : Finset (Finset V)) : Prop :=
  ∀ T ∈ 𝓣, ∀ T' ∈ 𝓣, T ≠ T' → (T ∩ T').card ≤ 1

/-- An Erdős `j`-configuration: `j ≥ 5`, `j - 2` triangles on exactly `j` vertices, in which every
`2 ≤ w ≤ j - 3` of the triangles span at least `w + 3` vertices. -/
def IsErdos (j : ℕ) (𝓔 : Finset (Finset V)) : Prop :=
  5 ≤ j ∧ IsTriSys 𝓔 ∧ 𝓔.card + 2 = j ∧ (vset 𝓔).card = j ∧
    ∀ 𝓢 ⊆ 𝓔, 2 ≤ 𝓢.card → 𝓢.card + 3 ≤ j → 𝓢.card + 3 ≤ (vset 𝓢).card

theorem mem_vset {𝓢 : Finset (Finset V)} {v : V} : v ∈ vset 𝓢 ↔ ∃ T ∈ 𝓢, v ∈ T := by
  simp [vset]

theorem vset_mono {𝓢 𝓢' : Finset (Finset V)} (h : 𝓢 ⊆ 𝓢') : vset 𝓢 ⊆ vset 𝓢' :=
  biUnion_subset_biUnion_of_subset_left _ h

theorem subset_vset {𝓢 : Finset (Finset V)} {T : Finset V} (hT : T ∈ 𝓢) : T ⊆ vset 𝓢 :=
  fun _ hv => mem_vset.2 ⟨T, hT, hv⟩

theorem vset_subset_iff {𝓢 : Finset (Finset V)} {W : Finset V} :
    vset 𝓢 ⊆ W ↔ ∀ T ∈ 𝓢, T ⊆ W := by
  constructor
  · intro h T hT; exact (subset_vset hT).trans h
  · intro h v hv
    obtain ⟨T, hT, hvT⟩ := mem_vset.1 hv
    exact h T hT hvT

/-- The Erdős condition is equivalent to "`j` vertices and girth exactly `j`": the configuration
itself is a `(j, j-2)`-configuration and it has no `(i, i-2)`-subconfiguration for `4 ≤ i < j`. -/
theorem isErdos_iff_girth (j : ℕ) (𝓔 : Finset (Finset V)) :
    IsErdos j 𝓔 ↔ 5 ≤ j ∧ IsTriSys 𝓔 ∧ 𝓔.card + 2 = j ∧ (vset 𝓔).card = j ∧
      ∀ i, 4 ≤ i → i < j → ¬ HasConfig 𝓔 i := by
  constructor
  · rintro ⟨h5, htri, hc, hv, hmin⟩
    refine ⟨h5, htri, hc, hv, ?_⟩
    rintro i hi4 hij ⟨𝓢, hsub, hSc, hSv⟩
    have := hmin 𝓢 hsub (by omega) (by omega)
    omega
  · rintro ⟨h5, htri, hc, hv, hno⟩
    refine ⟨h5, htri, hc, hv, ?_⟩
    intro 𝓢 hsub h2 hj
    by_contra hlt
    exact hno (𝓢.card + 2) (by omega) (by omega) ⟨𝓢, hsub, rfl, by omega⟩

/-- **Lemma 2.1(1), vertex form.** In an Erdős `j`-configuration, every set `W` of
`1 ≤ |W| ≤ j - 4` vertices of the configuration touches at least `|W| + 1` of its triangles. -/
theorem IsErdos.card_touch {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) {W : Finset V}
    (hW : W ⊆ vset 𝓔) (h1 : 1 ≤ W.card) (h2 : W.card + 4 ≤ j) :
    W.card + 1 ≤ (𝓔.filter (fun T => ∃ v ∈ W, v ∈ T)).card := by
  obtain ⟨h5, htri, hc, hv, hmin⟩ := h
  by_contra hlt
  push Not at hlt
  set 𝓐 := 𝓔.filter (fun T => ¬ ∃ v ∈ W, v ∈ T) with h𝓐
  have hsplit := card_filter_add_card_filter_not (s := 𝓔) (p := fun T => ∃ v ∈ W, v ∈ T)
  rw [← h𝓐] at hsplit
  -- the triangles avoiding `W` live in `V(𝓔) \ W`
  have hA : vset 𝓐 ⊆ vset 𝓔 \ W := by
    rw [vset_subset_iff]
    intro T hT
    rw [h𝓐, mem_filter] at hT
    intro v hvT
    refine mem_sdiff.2 ⟨subset_vset hT.1 hvT, fun hvW => hT.2 ⟨v, hvW, hvT⟩⟩
  have hAc : (vset 𝓐).card ≤ j - W.card := by
    have := card_le_card hA
    rw [card_sdiff_of_subset hW] at this
    omega
  -- choose `j - 2 - |W|` of them
  have hbig : j - 2 - W.card ≤ 𝓐.card := by omega
  obtain ⟨𝓑, h𝓑A, h𝓑c⟩ := exists_subset_card_eq hbig
  have h𝓑E : 𝓑 ⊆ 𝓔 := h𝓑A.trans (filter_subset _ _)
  have := hmin 𝓑 h𝓑E (by omega) (by omega)
  have := card_le_card (vset_mono h𝓑A)
  omega

/-- **Lemma 2.1(2), triangle form.** Every `1 ≤ w ≤ j - 2` triangles of an Erdős
`j`-configuration span at least `w + 2` vertices. -/
theorem IsErdos.card_vset_ge {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔)
    {𝓢 : Finset (Finset V)} (hsub : 𝓢 ⊆ 𝓔) (h1 : 1 ≤ 𝓢.card) :
    𝓢.card + 2 ≤ (vset 𝓢).card := by
  obtain ⟨h5, htri, hc, hv, hmin⟩ := h
  have hle := card_le_card hsub
  rcases Nat.lt_or_ge 𝓢.card 2 with hlt | hge
  · obtain ⟨T, hT⟩ := card_pos.1 (by omega : 0 < 𝓢.card)
    have := card_le_card (subset_vset hT)
    rw [htri T (hsub hT)] at this
    omega
  · rcases Nat.lt_or_ge (𝓢.card + 3) (j + 1) with hlt' | hge'
    · have := hmin 𝓢 hsub hge (by omega)
      omega
    · have heq : 𝓢 = 𝓔 := eq_of_subset_of_card_le hsub (by omega)
      subst heq
      omega

/-- **Lemma 2.1(2), vertex form.** Every set of `0 ≤ v ≤ j - 2` vertices of an Erdős
`j`-configuration touches at least `v` of its triangles. -/
theorem IsErdos.card_touch' {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) {W : Finset V}
    (hW : W ⊆ vset 𝓔) (h2 : W.card + 2 ≤ j) :
    W.card ≤ (𝓔.filter (fun T => ∃ v ∈ W, v ∈ T)).card := by
  rcases Nat.eq_zero_or_pos W.card with h0 | hpos
  · omega
  have hE := h
  obtain ⟨h5, htri, hc, hv, hmin⟩ := h
  by_contra hlt
  push Not at hlt
  set 𝓐 := 𝓔.filter (fun T => ¬ ∃ v ∈ W, v ∈ T) with h𝓐
  have hsplit := card_filter_add_card_filter_not (s := 𝓔) (p := fun T => ∃ v ∈ W, v ∈ T)
  rw [← h𝓐] at hsplit
  have hA : vset 𝓐 ⊆ vset 𝓔 \ W := by
    rw [vset_subset_iff]
    intro T hT
    rw [h𝓐, mem_filter] at hT
    intro v hvT
    refine mem_sdiff.2 ⟨subset_vset hT.1 hvT, fun hvW => hT.2 ⟨v, hvW, hvT⟩⟩
  have hAc : (vset 𝓐).card ≤ j - W.card := by
    have := card_le_card hA
    rw [card_sdiff_of_subset hW] at this
    omega
  have hbig : j - 1 - W.card ≤ 𝓐.card := by omega
  obtain ⟨𝓑, h𝓑A, h𝓑c⟩ := exists_subset_card_eq hbig
  have h𝓑E : 𝓑 ⊆ 𝓔 := h𝓑A.trans (filter_subset _ _)
  have := hE.card_vset_ge h𝓑E (by omega)
  have := card_le_card (vset_mono h𝓑A)
  omega

/-- Every vertex of an Erdős configuration lies in at least two of its triangles
(Lemma 2.1(1) with `v = 1`). -/
theorem IsErdos.two_le_deg {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) {v : V}
    (hv : v ∈ vset 𝓔) : 2 ≤ (𝓔.filter (fun T => v ∈ T)).card := by
  have h5 := h.1
  have := h.card_touch (W := {v}) (by simpa using hv) (by simp) (by simp; omega)
  simpa using this

/-- A vertex lying in exactly one triangle of `𝓔` rules out `𝓔` being an Erdős configuration. -/
theorem IsErdos.not_unique {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) {v : V} {T : Finset V}
    (hT : T ∈ 𝓔) (hvT : v ∈ T) (huniq : ∀ T' ∈ 𝓔, v ∈ T' → T' = T) : False := by
  have h2 := h.two_le_deg (mem_vset.2 ⟨T, hT, hvT⟩)
  have : 𝓔.filter (fun T => v ∈ T) ⊆ {T} := by
    intro T' hT'
    rw [mem_filter] at hT'
    simp [huniq T' hT'.1 hT'.2]
  have := card_le_card this
  simp at this
  omega

theorem IsErdos.isConfig {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) : IsConfig j 𝓔 :=
  ⟨h.2.2.1, h.2.2.2.1.le⟩

/-- Two distinct triples of a linear triangle system span at least `5` vertices. -/
theorem card_vset_pair {𝓣 : Finset (Finset V)} (htri : IsTriSys 𝓣) (hlin : IsLinear 𝓣)
    {𝓢 : Finset (Finset V)} (hsub : 𝓢 ⊆ 𝓣) (h2 : 𝓢.card = 2) : 5 ≤ (vset 𝓢).card := by
  obtain ⟨T, T', hne, rfl⟩ := card_eq_two.1 h2
  have hT : T ∈ 𝓣 := hsub (by simp)
  have hT' : T' ∈ 𝓣 := hsub (by simp)
  have hv : vset {T, T'} = T ∪ T' := by
    ext v; simp [mem_vset]
  rw [hv]
  have := card_union_add_card_inter T T'
  have := hlin T hT T' hT' hne
  rw [htri T hT, htri T' hT'] at *
  omega

/-- **Girth via Erdős configurations.** A linear triangle system has girth greater than `g` iff it
contains no Erdős `j`-configuration with `5 ≤ j ≤ g`. -/
theorem girthGT_iff_no_erdos {𝓣 : Finset (Finset V)} (htri : IsTriSys 𝓣) (hlin : IsLinear 𝓣)
    (g : ℕ) : GirthGT 𝓣 g ↔ ∀ j, 5 ≤ j → j ≤ g → ∀ 𝓔 ⊆ 𝓣, ¬ IsErdos j 𝓔 := by
  constructor
  · intro hG j h5 hj 𝓔 hsub hE
    exact hG j (by omega) hj ⟨𝓔, hsub, hE.isConfig⟩
  · intro hno j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      rintro h4 hjg ⟨𝓢, hsub, hSc, hSv⟩
      rcases Nat.lt_or_ge j 5 with hj5 | hj5
      · have h2 : 𝓢.card = 2 := by omega
        have := card_vset_pair htri hlin hsub h2
        omega
      · -- `𝓢` spans exactly `j` vertices, by minimality of `j`
        have hvj : (vset 𝓢).card = j := by
          by_contra hne
          obtain ⟨T, hT⟩ := card_pos.1 (by omega : 0 < 𝓢.card)
          refine ih (j - 1) (by omega) (by omega) (by omega) ⟨𝓢.erase T, (erase_subset _ _).trans hsub,
            ?_, ?_⟩
          · rw [card_erase_of_mem hT]; omega
          · have := card_le_card (vset_mono (erase_subset T 𝓢)); omega
        refine hno j hj5 hjg 𝓢 hsub ⟨hj5, fun T hT => htri T (hsub hT), hSc, hvj, ?_⟩
        intro 𝓡 hR h2 hR3
        by_contra hlt
        exact ih (𝓡.card + 2) (by omega) (by omega) (by omega)
          ⟨𝓡, hR.trans hsub, rfl, by omega⟩

/-- There are no Erdős `5`-configurations: two of its three triangles would share two vertices. -/
theorem not_isErdos_five (𝓔 : Finset (Finset V)) : ¬ IsErdos 5 𝓔 := by
  rintro ⟨-, htri, hc, hv, hmin⟩
  have h3 : 𝓔.card = 3 := by omega
  obtain ⟨A, B, C, hAB, hAC, hBC, rfl⟩ := card_eq_three.1 h3
  have hAB' := hmin {A, B} (by intro x; simp; tauto) (by simp [hAB]) (by simp [hAB])
  have hAC' := hmin {A, C} (by intro x; simp; tauto) (by simp [hAC]) (by simp [hAC])
  have hBC' := hmin {B, C} (by intro x; simp; tauto) (by simp [hBC]) (by simp [hBC])
  have e2 : ∀ X Y : Finset V, vset {X, Y} = X ∪ Y := fun X Y => by ext v; simp [mem_vset]
  have e3 : vset {A, B, C} = A ∪ B ∪ C := by ext v; simp [mem_vset]
  rw [e2] at hAB' hAC' hBC'
  rw [e3] at hv
  rw [card_pair hAB] at hAB'
  rw [card_pair hAC] at hAC'
  rw [card_pair hBC] at hBC'
  have tA := htri A (by simp)
  have tB := htri B (by simp)
  have tC := htri C (by simp)
  have u1 := card_union_add_card_inter A B
  have u2 := card_union_add_card_inter (A ∪ B) C
  have u3 := card_union_add_card_inter A C
  have u4 := card_union_add_card_inter B C
  -- `(A ∪ B) ∩ C = (A ∩ C) ∪ (B ∩ C)` has at most `2` elements
  have hsub : (A ∪ B) ∩ C ⊆ (A ∩ C) ∪ (B ∩ C) := by
    intro x; simp only [mem_inter, mem_union]; tauto
  have := card_le_card hsub
  have := card_union_le (A ∩ C) (B ∩ C)
  omega

end KSSS
