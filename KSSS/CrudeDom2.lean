/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CrudeDom

/-!
# §8, proof of Lemma 8.6: common threats of two triangles

For edge-disjoint available triangles `T₁ ≠ T₂` (the paper's (8.3), `X_{T₁,T₂} = |𝒯_{T₁} ∩ 𝒯_{T₂}|`):

* `card_edgeThr_inter_le`: at most `9` triangles threaten both through shared edges (the paper
  omits this `O(1)` term);
* `card_edgeThr_inter_cfgThr_le`: through an edge of `T₁` and a configuration with `T₂`:
  `≤ Σ_{e ⊆ T₁} X(𝔎^{(2)}_{e,T₂})(ℛ)` (the paper's `Σ_{e ⊆ T₁} Z_{e,T₂}`);
* `card_cfgThr_inter_le`: through configurations with both: `≤ X(𝔎^{(3)}_{T₁,T₂})(ℛ)` (`Z_{T₁,T₂}`);
* **`card_threats_inter_le`**: `|𝒯_{T₁} ∩ 𝒯_{T₂}| ≤ 9 + Σ_{e⊆T₁} X(𝔎^{(2)}_{e,T₂}) +
  Σ_{e⊆T₂} X(𝔎^{(2)}_{e,T₁}) + X(𝔎^{(3)}_{T₁,T₂})`.
-/

@[expose] public section

namespace KSSS.Crude

open Finset KSSS.Weight KSSS.Process KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {𝔍 : Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

omit [Fintype V] in
theorem mem_edgeThr {S : PState V} {T Ts : Finset V} :
    Ts ∈ edgeThr S T ↔ ∃ e ∈ tEdges T, Ts ∈ S.A ∧ e ⊆ Ts ∧ Ts ≠ T := by
  unfold edgeThr
  simp only [mem_biUnion, mem_erase, Xe, mem_filter]
  constructor
  · rintro ⟨e, he, hne, hA, heTs⟩; exact ⟨e, he, hA, heTs, hne⟩
  · rintro ⟨e, he, hA, heTs, hne⟩; exact ⟨e, he, hne, hA, heTs⟩

omit [Fintype V] in
theorem mem_cfgThr {S : PState V} {T Ts : Finset V} :
    Ts ∈ cfgThr 𝔍 S T ↔ ∃ E ∈ cthreat 𝔍 S T, Ts ∈ (freeA S E).erase T := by
  unfold cfgThr; rw [mem_biUnion]

omit [Fintype V] in
/-- An edge threat of a triangle meets it in an edge. -/
theorem inter_edge {S : PState V} {T Ts : Finset V} (hT3 : T.card = 3) (hTs3 : Ts.card = 3)
    (h : Ts ∈ edgeThr S T) : Ts ∩ T ∈ tEdges T := by
  obtain ⟨e, he, _, heTs, hne⟩ := mem_edgeThr.1 h
  have heT := (mem_powersetCard.1 he).1
  have he2 := (mem_powersetCard.1 he).2
  refine mem_powersetCard.2 ⟨inter_subset_right, le_antisymm ?_ ?_⟩
  · by_contra hc
    have h3 : 3 ≤ (Ts ∩ T).card := by omega
    have h1 : Ts ∩ T = Ts := eq_of_subset_of_card_le inter_subset_left (by omega)
    have h2 : Ts ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact hne (h1.symm.trans h2)
  · rw [← he2]; exact card_le_card (subset_inter heTs heT)

/-- Edge threats of two edge-disjoint triangles: at most `9`. -/
theorem card_edgeThr_inter_le {S : PState V} {T1 T2 : Finset V} (hT1 : T1.card = 3)
    (hT2 : T2.card = 3) (hA3 : ∀ T ∈ S.A, T.card = 3) (hlin : (T1 ∩ T2).card ≤ 1) :
    (edgeThr S T1 ∩ edgeThr S T2).card ≤ 9 := by
  have hc : (tEdges T1 ×ˢ tEdges T2).card = 9 := by
    rw [card_product, card_tEdges_three hT1, card_tEdges_three hT2]
  rw [← hc]
  refine card_le_card_of_injOn (fun Ts => (Ts ∩ T1, Ts ∩ T2)) (fun Ts hTs => ?_)
    fun Ts hTs Ts' hTs' heq => ?_
  · obtain ⟨h1, h2⟩ := mem_inter.1 (mem_coe.1 hTs)
    have hTs3 : Ts.card = 3 := hA3 Ts (mem_edgeThr.1 h1).choose_spec.2.1
    exact mem_coe.2 (mem_product.2 ⟨inter_edge hT1 hTs3 h1, inter_edge hT2 hTs3 h2⟩)
  · -- `T* = (T* ∩ T₁) ∪ (T* ∩ T₂)`
    have key : ∀ X, X ∈ edgeThr S T1 ∩ edgeThr S T2 → X = (X ∩ T1) ∪ (X ∩ T2) := by
      intro X hX
      obtain ⟨h1, h2⟩ := mem_inter.1 hX
      have hX3 : X.card = 3 := hA3 X (mem_edgeThr.1 h1).choose_spec.2.1
      have e1 := (mem_powersetCard.1 (inter_edge hT1 hX3 h1)).2
      have e2 := (mem_powersetCard.1 (inter_edge hT2 hX3 h2)).2
      have hii : (X ∩ T1) ∩ (X ∩ T2) ⊆ T1 ∩ T2 := fun x hx => by
        simp only [mem_inter] at hx ⊢; exact ⟨hx.1.2, hx.2.2⟩
      have hcu := card_union_add_card_inter (X ∩ T1) (X ∩ T2)
      have := card_le_card hii
      symm
      exact eq_of_subset_of_card_le (union_subset inter_subset_left inter_subset_left) (by omega)
    rw [key Ts (mem_coe.1 hTs), key Ts' (mem_coe.1 hTs')]
    simp only [Prod.mk.injEq] at heq
    rw [heq.1, heq.2]

/-- Through an edge of `T₁` and a configuration with `T₂`. -/
theorem card_edgeThr_inter_cfgThr_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V}
    (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T1 T2 : Finset V}
    (hT1 : T1 ∈ S.A) (hT2 : T2 ∈ S.A) :
    ((edgeThr S T1 ∩ cfgThr 𝔍 S T2).card : ℝ) ≤
      ∑ e ∈ tEdges T1, Xc (K2 U k g F e T2) R := by
  classical
  set X := edgeThr S T1 ∩ cfgThr 𝔍 S T2
  have hT13 := (h.htri T1 (hAA hT1)).1
  have hw : ∀ Ts ∈ X, ∃ E ∈ cthreat 𝔍 S T2, Ts ∈ (freeA S E).erase T2 := fun Ts hTs =>
    mem_cfgThr.1 (mem_inter.1 hTs).2
  choose! Ef hEf hTsEf using hw
  have hfib := card_eq_sum_card_fiberwise (s := X) (t := tEdges T1) (f := fun Ts => Ts ∩ T1)
    (fun Ts hTs => by
      have h1 := (mem_inter.1 hTs).1
      exact inter_edge hT13 (h.htri Ts (hAA (mem_edgeThr.1 h1).choose_spec.2.1)).1 h1)
  rw [hfib]
  push_cast
  refine sum_le_sum fun e he => ?_
  unfold K2
  refine Xc_ge_card (Icc 4 g) (fun j => (univ : Finset (Finset V)) ×ˢ F j)
    (fun _ d => d.1.card = 3 ∧ d.1 ≠ T2 ∧ d.1 ⊆ U k ∧ e ⊆ d.1 ∧ T2 ∈ d.2 ∧ d.1 ∈ d.2)
    (fun _ d => d.2 \ {T2, d.1}) R _ (fun Ts => (jl (Ef Ts), (Ts, Sl (Ef Ts))))
    (fun Ts hTs => ?_) (fun Ts _ Ts' _ heq => (Prod.ext_iff.1 (Prod.ext_iff.1 heq).2).1)
  obtain ⟨hTsX, hTse⟩ := mem_filter.1 hTs
  have hE := hEf Ts hTsX
  have hTsE := hTsEf Ts hTsX
  obtain ⟨hEJ, hT2E, _, hall⟩ := mem_cthreat.1 hE
  have hTsA : Ts ∈ S.A := (mem_freeA.1 (mem_erase.1 hTsE).2).2
  obtain ⟨h3, hUk⟩ := h.htri Ts (hAA hTsA)
  have hp := freeA_eq_pair hE hT2 hTsE
  refine ⟨h.hj _ hEJ, mem_product.2 ⟨mem_univ _, h.hS _ hEJ⟩,
    ⟨h3, (mem_erase.1 hTsE).1, hUk, hTse ▸ inter_subset_left, h.hsub _ hEJ hT2E,
      h.hsub _ hEJ (mem_freeA.1 (mem_erase.1 hTsE).2).1⟩, ?_⟩
  refine h.rest_subset hEJ hDR fun T'' hT'' => ?_
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hT''
  rcases hall T'' h1 with hC | hA
  · exact hCR hC
  · exfalso
    have : T'' ∈ freeA S (Ef Ts) := mem_freeA.2 ⟨h1, hA⟩
    rw [hp] at this
    exact h2 this

/-- Through configurations with both. -/
theorem card_cfgThr_inter_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V}
    (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T1 T2 : Finset V}
    (hT1 : T1 ∈ S.A) (hT2 : T2 ∈ S.A) (hne : T1 ≠ T2) :
    ((cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2).card : ℝ) ≤ Xc (K3 U k g F T1 T2) R := by
  classical
  set X := cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2
  have hw1 : ∀ Ts ∈ X, ∃ E ∈ cthreat 𝔍 S T1, Ts ∈ (freeA S E).erase T1 := fun Ts hTs =>
    mem_cfgThr.1 (mem_inter.1 hTs).1
  have hw2 : ∀ Ts ∈ X, ∃ E ∈ cthreat 𝔍 S T2, Ts ∈ (freeA S E).erase T2 := fun Ts hTs =>
    mem_cfgThr.1 (mem_inter.1 hTs).2
  choose! E1 hE1 hTsE1 using hw1
  choose! E2 hE2 hTsE2 using hw2
  rw [K3_eq]
  refine Xc_ge_card (Icc 4 g ×ˢ Icc 4 g) (fun p => (univ : Finset (Finset V)) ×ˢ (F p.1 ×ˢ F p.2))
    (fun p d => d.1.card = 3 ∧ d.1 ≠ T1 ∧ d.1 ≠ T2 ∧ d.1 ⊆ U k ∧ d.2.1 ≠ d.2.2 ∧
      ({T1, T2, d.1} : Finset (Finset V)) ∩ d.2.1 = {T1, d.1} ∧
      ({T1, T2, d.1} : Finset (Finset V)) ∩ d.2.2 = {T2, d.1})
    (fun _ d => (d.2.1 ∪ d.2.2) \ {T1, T2, d.1}) R X
    (fun Ts => ((jl (E1 Ts), jl (E2 Ts)), (Ts, (Sl (E1 Ts), Sl (E2 Ts)))))
    (fun Ts hTs => ?_) (fun Ts _ Ts' _ heq => (Prod.ext_iff.1 (Prod.ext_iff.1 heq).2).1)
  have hE1' := hE1 Ts hTs
  have hE2' := hE2 Ts hTs
  have hTs1 := hTsE1 Ts hTs
  have hTs2 := hTsE2 Ts hTs
  obtain ⟨hEJ1, hT1E, _, hall1⟩ := mem_cthreat.1 hE1'
  obtain ⟨hEJ2, hT2E, _, hall2⟩ := mem_cthreat.1 hE2'
  have hp1 := freeA_eq_pair hE1' hT1 hTs1
  have hp2 := freeA_eq_pair hE2' hT2 hTs2
  have hTsA : Ts ∈ S.A := (mem_freeA.1 (mem_erase.1 hTs1).2).2
  have hTsT1 : Ts ≠ T1 := (mem_erase.1 hTs1).1
  have hTsT2 : Ts ≠ T2 := (mem_erase.1 hTs2).1
  obtain ⟨h3, hUk⟩ := h.htri Ts (hAA hTsA)
  -- the trace of `{T₁, T₂, T*}` on a lift
  have htrace : ∀ E ∈ cthreat 𝔍 S T1 ∪ cthreat 𝔍 S T2, ∀ Ta Tb : Finset V,
      freeA S E = {Ta, Ts} → Ta ∈ ({T1, T2} : Finset (Finset V)) →
      Tb ∈ ({T1, T2} : Finset (Finset V)) → Ta ≠ Tb →
      ({T1, T2, Ts} : Finset (Finset V)) ∩ Sl E = {Ta, Ts} := by
    intro E hE Ta Tb hp hTa hTb hab
    have hEJ : E ∈ 𝔍 := by
      rcases mem_union.1 hE with hE | hE <;> exact (mem_cthreat.1 hE).1
    ext X
    simp only [mem_inter, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hX, hXS⟩
      have hXA : X ∈ S.A := by rcases hX with rfl | rfl | rfl <;> assumption
      have hXE : X ∈ E := by
        rw [← h.inter_eq hEJ]; exact mem_inter.2 ⟨hXS, hAA hXA⟩
      have : X ∈ freeA S E := mem_freeA.2 ⟨hXE, hXA⟩
      rw [hp, mem_insert, mem_singleton] at this
      exact this
    · intro hX
      have hXE : X ∈ freeA S E := by rw [hp]; rcases hX with rfl | rfl <;> simp
      refine ⟨?_, h.hsub E hEJ (mem_freeA.1 hXE).1⟩
      rcases hX with rfl | rfl
      · simp only [mem_insert, mem_singleton] at hTa; tauto
      · tauto
  have hrest : ∀ E ∈ cthreat 𝔍 S T1 ∪ cthreat 𝔍 S T2, ∀ Ta : Finset V,
      freeA S E = {Ta, Ts} → Ta ∈ ({T1, T2} : Finset (Finset V)) →
      Sl E \ {T1, T2, Ts} ⊆ R := by
    intro E hE Ta hp hTa
    have hEJ : E ∈ 𝔍 := by
      rcases mem_union.1 hE with hE | hE <;> exact (mem_cthreat.1 hE).1
    have hall : ∀ T'' ∈ E, T'' ∈ S.C ∨ T'' ∈ S.A := by
      rcases mem_union.1 hE with hE | hE <;> exact (mem_cthreat.1 hE).2.2.2
    refine h.rest_subset hEJ hDR fun T'' hT'' => ?_
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hT''
    rcases hall T'' h1 with hC | hA
    · exact hCR hC
    · exfalso
      have : T'' ∈ freeA S E := mem_freeA.2 ⟨h1, hA⟩
      rw [hp, mem_insert, mem_singleton] at this
      simp only [mem_insert, mem_singleton] at h2 hTa
      rcases this with rfl | rfl <;> tauto
  have hm1 : (T1 : Finset V) ∈ ({T1, T2} : Finset (Finset V)) := mem_insert_self _ _
  have hm2 : (T2 : Finset V) ∈ ({T1, T2} : Finset (Finset V)) :=
    mem_insert_of_mem (mem_singleton_self _)
  refine ⟨mem_product.2 ⟨h.hj _ hEJ1, h.hj _ hEJ2⟩,
    mem_product.2 ⟨mem_univ _, mem_product.2 ⟨h.hS _ hEJ1, h.hS _ hEJ2⟩⟩,
    ⟨h3, hTsT1, hTsT2, hUk, fun heq => ?_,
      htrace _ (mem_union_left _ hE1') T1 T2 hp1 hm1 hm2 hne,
      htrace _ (mem_union_right _ hE2') T2 T1 hp2 hm2 hm1 (Ne.symm hne)⟩, ?_⟩
  · have hEq := h.lift_inj hEJ1 hEJ2 heq
    rw [hEq, hp2] at hp1
    have : T1 ∈ ({T2, Ts} : Finset (Finset V)) := by rw [hp1]; exact mem_insert_self _ _
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h'
    · exact hne h'
    · exact hTsT1 h'.symm
  · show (Sl (E1 Ts) ∪ Sl (E2 Ts)) \ {T1, T2, Ts} ⊆ R
    rw [union_sdiff_distrib]
    exact union_subset (hrest _ (mem_union_left _ hE1') T1 hp1 hm1)
      (hrest _ (mem_union_right _ hE2') T2 hp2 hm2)

/-- **Common threats of two edge-disjoint triangles** (the paper's (8.3), first line). -/
theorem card_threats_inter_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V}
    (hI : Inv 𝔍 S) (hCA : CADisj S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R)
    (hCR : S.C ⊆ R) {T1 T2 : Finset V} (hT1 : T1 ∈ S.A) (hT2 : T2 ∈ S.A) (hne : T1 ≠ T2)
    (hlin : (T1 ∩ T2).card ≤ 1) :
    ((threats 𝔍 S T1 ∩ threats 𝔍 S T2).card : ℝ) ≤
      9 + ∑ e ∈ tEdges T1, Xc (K2 U k g F e T2) R + ∑ e ∈ tEdges T2, Xc (K2 U k g F e T1) R +
        Xc (K3 U k g F T1 T2) R := by
  classical
  rw [threats_eq hI hCA hT1, threats_eq hI hCA hT2]
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => (h.htri T (hAA hT)).1
  have hsub : (edgeThr S T1 ∪ cfgThr 𝔍 S T1) ∩ (edgeThr S T2 ∪ cfgThr 𝔍 S T2) ⊆
      ((edgeThr S T1 ∩ edgeThr S T2) ∪ (edgeThr S T1 ∩ cfgThr 𝔍 S T2)) ∪
        ((edgeThr S T2 ∩ cfgThr 𝔍 S T1) ∪ (cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2)) := by
    intro x hx
    simp only [mem_inter, mem_union] at hx ⊢
    tauto
  have h1 := card_le_card hsub
  have h2 := card_union_le ((edgeThr S T1 ∩ edgeThr S T2) ∪ (edgeThr S T1 ∩ cfgThr 𝔍 S T2))
    ((edgeThr S T2 ∩ cfgThr 𝔍 S T1) ∪ (cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2))
  have h3 := card_union_le (edgeThr S T1 ∩ edgeThr S T2) (edgeThr S T1 ∩ cfgThr 𝔍 S T2)
  have h4 := card_union_le (edgeThr S T2 ∩ cfgThr 𝔍 S T1) (cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2)
  have b1 := card_edgeThr_inter_le (hA3 T1 hT1) (hA3 T2 hT2) hA3 hlin
  have b2 := card_edgeThr_inter_cfgThr_le h hAA hDR hCR hT1 hT2
  have b3 := card_edgeThr_inter_cfgThr_le h hAA hDR hCR hT2 hT1
  have b4 := card_cfgThr_inter_le h hAA hDR hCR hT1 hT2 hne
  have hsum : ((((edgeThr S T1 ∪ cfgThr 𝔍 S T1) ∩ (edgeThr S T2 ∪ cfgThr 𝔍 S T2)).card : ℕ) : ℝ) ≤
      (edgeThr S T1 ∩ edgeThr S T2).card + (edgeThr S T1 ∩ cfgThr 𝔍 S T2).card +
        (edgeThr S T2 ∩ cfgThr 𝔍 S T1).card + (cfgThr 𝔍 S T1 ∩ cfgThr 𝔍 S T2).card := by
    exact_mod_cast (by omega)
  have b1' : ((edgeThr S T1 ∩ edgeThr S T2).card : ℝ) ≤ 9 := by exact_mod_cast b1
  linarith

end KSSS.Crude
