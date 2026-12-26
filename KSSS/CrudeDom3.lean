/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CrudeDom2
public import KSSS.Lemma72e

/-!
# §8, proof of Lemma 8.6: the failed gains (the paper's `Z_{T,j,c−1}`)

A configuration `𝓔 ∈ 𝔛_{T,j,c−1}` fails to move to `𝔛_{T,j,c}` when the chosen `T* ∈ 𝓔 ∩ 𝒜 ∖ {T}`
threatens another available triangle `T'` of `𝓔` (`badSet`). Since configurations are linear, the
threat comes from a second configuration `𝓔'` with `𝓔' ∩ 𝒜 = {T', T*} ⊆ 𝓔 ∩ 𝒜`, the rest of `𝓔'`
chosen. Lifting `𝓔, 𝓔'` to `𝓢 ∈ 𝔉_{j''}`, `𝓢' ∈ 𝔉_{j'}` gives a datum of `𝔎^{(4)}` (Lemma 7.2(4)):
`𝓞 = 𝓔 ∩ 𝒜 ∖ {T}` has `j − c − 2` triangles, `|𝓢' ∩ (𝓞 ∪ {T})| = 2`, `𝓢' ⊄ 𝓢` (no configuration
of `𝔍` contains another), and `j' ≥ 5`.

* `badSet_witness`;
* **`badSet_sum_le`**: `Σ_{𝓔 ∈ 𝔛_{T,j,c−1}} |badSet 𝓔| ≤ 2 Σ_{j ≤ j'' ≤ g} X(𝔎^{(4)}_{T,j'',c+j''−j})(ℛ)`.
-/

@[expose] public section

namespace KSSS.Crude

open Finset KSSS.Weight KSSS.Process KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {𝔍 : Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

omit [Fintype V] in
theorem mem_XT_iff {Fj : Finset (Finset (Finset V))} {S : PState V} {T : Finset V} {c : ℕ}
    {E : Finset (Finset V)} :
    E ∈ XT Fj S T c ↔ E ∈ Fj ∧ T ∈ E ∧ (E.filter (· ∈ S.C)).card = c ∧
      ∀ T' ∈ E, T' ∈ S.C ∨ T' ∈ S.A := by
  unfold XT; rw [mem_filter]

/-- A failed gain has a witness configuration. -/
theorem badSet_witness (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) {T : Finset V} {E : Finset (Finset V)} (hE : E ∈ 𝔍) {Ts : Finset V}
    (hTs : Ts ∈ badSet 𝔍 S T E) :
    ∃ E' ∈ 𝔍, Ts ∈ freeA S E' ∧ (freeA S E').card = 2 ∧ freeA S E' ⊆ freeA S E ∧
      ∀ x ∈ E', x ∈ S.C ∨ x ∈ S.A := by
  obtain ⟨hTs1, T', hT'f, hne, hthr⟩ := mem_filter.1 hTs
  have hTsf : Ts ∈ freeA S E := (mem_erase.1 hTs1).2
  obtain ⟨hTsA, _, hor⟩ := mem_filter.1 hthr
  have hT'A := (mem_freeA.1 hT'f).2
  rcases hor with h2 | ⟨E', hE', hsub⟩
  · exfalso
    have := h.linear hE T' (mem_freeA.1 hT'f).1 Ts (mem_freeA.1 hTsf).1 hne
    omega
  · have hT'E' : T' ∈ E' := by
      by_contra hc
      exact hI.2.1 Ts hTsA E' hE' fun x hx => by
        have := hsub hx
        rw [mem_insert] at this
        rcases this with rfl | this
        · exact absurd hx hc
        · exact this
    have hTsE' : Ts ∈ E' := by
      by_contra hc
      exact hI.2.1 T' hT'A E' hE' fun x hx => by
        have := hsub hx
        rw [mem_insert, mem_insert] at this
        rcases this with rfl | rfl | this
        · exact mem_insert_self _ _
        · exact absurd hx hc
        · exact mem_insert_of_mem this
    have hfree : freeA S E' = {T', Ts} := by
      ext x
      rw [mem_freeA, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hx, hxA⟩
        have := hsub hx
        rw [mem_insert, mem_insert] at this
        rcases this with h' | h' | h'
        · exact Or.inl h'
        · exact Or.inr h'
        · exact absurd h' (hCA x hxA)
      · rintro (rfl | rfl)
        · exact ⟨hT'E', hT'A⟩
        · exact ⟨hTsE', hTsA⟩
    refine ⟨E', hE', mem_freeA.2 ⟨hTsE', hTsA⟩, by rw [hfree, card_pair hne], ?_, ?_⟩
    · rw [hfree]; exact insert_subset hT'f (singleton_subset_iff.2 hTsf)
    · intro x hx
      have := hsub hx
      rw [mem_insert, mem_insert] at this
      rcases this with rfl | rfl | h'
      · exact Or.inr hT'A
      · exact Or.inr hTsA
      · exact Or.inl h'

/-- **The failed gains** `≤ 2 Σ_{j''} X(𝔎^{(4)})(ℛ)`. -/
theorem badSet_sum_le (h : Induced U k g F D A0 𝔍 jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    (hanti : ∀ E ∈ 𝔍, ∀ E' ∈ 𝔍, E' ⊆ E → E' = E)
    {S : PState V} (hI : Inv 𝔍 S) (hCA : CADisj S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)}
    (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T : Finset V} (hT : T ∈ S.A)
    {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j c : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hc1 : 1 ≤ c) (hcj : c + 4 ≤ j) :
    ∑ E ∈ XT Jj S T (c - 1), ((badSet 𝔍 S T E).card : ℝ) ≤
      2 * ∑ j'' ∈ Icc j g, Xc (K4 U k g F T j'' (c + j'' - j)) R := by
  classical
  set X := XT Jj S T (c - 1)
  -- facts about `𝓔 ∈ 𝔛_{T,j,c−1}`
  have hXf : ∀ E ∈ X, E ∈ 𝔍 ∧ T ∈ freeA S E ∧ (freeA S E).card + 3 + c = j + 2 ∧
      (∀ x ∈ E, x ∈ S.C ∨ x ∈ S.A) ∧ jl E ∈ Icc j g := by
    intro E hE
    obtain ⟨hEJ, hTE, _, hall⟩ := mem_XT_iff.1 hE
    have hcf := card_freeA Jj hCA hE
    have hs := hsize E hEJ
    have hEJ' := hJj hEJ
    have hjl := h.hj E hEJ'
    have hc := hcard (jl E) hjl (Sl E) (h.hS E hEJ')
    have hle := card_le_card (h.hsub E hEJ')
    refine ⟨hEJ', mem_freeA.2 ⟨hTE, hT⟩, by omega, hall, mem_Icc.2 ⟨by omega, (mem_Icc.1 hjl).2⟩⟩
  -- the pairs `(𝓔, 𝓔')`
  set cond : Finset (Finset V) × Finset (Finset V) → Prop := fun p =>
    (freeA S p.2).card = 2 ∧ freeA S p.2 ⊆ freeA S p.1 ∧ ∀ x ∈ p.2, x ∈ S.C ∨ x ∈ S.A with hcond
  set O := (X ×ˢ 𝔍).filter cond
  have hO : ∀ E ∈ X, ((badSet 𝔍 S T E).card : ℝ) ≤ 2 * (𝔍.filter (fun E' => cond (E, E'))).card := by
    intro E hE
    have hsub : badSet 𝔍 S T E ⊆ (𝔍.filter (fun E' => cond (E, E'))).biUnion (freeA S) := by
      intro Ts hTs
      obtain ⟨E', hE', h1, h2, h3, h4⟩ := badSet_witness h hI hCA (hXf E hE).1 hTs
      exact mem_biUnion.2 ⟨E', mem_filter.2 ⟨hE', h2, h3, h4⟩, h1⟩
    have h1 := (card_le_card hsub).trans card_biUnion_le
    have h2 : ∑ E' ∈ 𝔍.filter (fun E' => cond (E, E')), (freeA S E').card =
        2 * (𝔍.filter (fun E' => cond (E, E'))).card := by
      rw [sum_congr rfl fun E' hE' => (mem_filter.1 hE').2.1, sum_const, smul_eq_mul, mul_comm]
    rw [h2] at h1
    exact_mod_cast h1
  have hOcard : (O.card : ℝ) = ∑ E ∈ X, ((𝔍.filter (fun E' => cond (E, E'))).card : ℝ) := by
    rw [card_filter, sum_product]
    push_cast
    refine sum_congr rfl fun E _ => ?_
    rw [card_filter]; push_cast; rfl
  have hstep1 : ∑ E ∈ X, ((badSet 𝔍 S T E).card : ℝ) ≤ 2 * O.card := by
    rw [hOcard, mul_sum]
    exact sum_le_sum hO
  refine hstep1.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
  -- split `O` by the level of the lift of `𝓔`
  have hfib := card_eq_sum_card_fiberwise (s := O) (t := Icc j g) (f := fun p => jl p.1)
    (fun p hp => (hXf p.1 (mem_product.1 (mem_filter.1 hp).1).1).2.2.2.2)
  rw [hfib]
  push_cast
  refine sum_le_sum fun j'' hj'' => ?_
  have hjj : j ≤ j'' := (mem_Icc.1 hj'').1
  unfold K4
  refine Xc_ge_card (Icc 5 g) (fun j' => (univ : Finset (Finset (Finset V))) ×ˢ (F j'' ×ˢ F j'))
    (fun _ d => T ∈ d.2.1 ∧ d.1 ⊆ d.2.1 \ {T} ∧ d.1.card = j'' - (c + j'' - j) - 2 ∧
      (∀ T'' ∈ d.1, T'' ⊆ U k) ∧ (d.2.2 ∩ insert T d.1).card = 2 ∧ ¬ d.2.2 ⊆ d.2.1)
    (fun _ d => (d.2.1 ∪ d.2.2) \ insert T d.1) R _
    (fun p => (jl p.2, ((freeA S p.1).erase T, (Sl p.1, Sl p.2)))) (fun p hp => ?_)
    (fun p hp q hq heq => ?_)
  · obtain ⟨hpO, hpj⟩ := mem_filter.1 hp
    have hpO' := mem_filter.1 hpO
    obtain ⟨hE, hE'⟩ := mem_product.1 hpO'.1
    have hcp : cond p := hpO'.2
    rw [hcond] at hcp
    obtain ⟨hc2, hcsub, hall'⟩ := hcp
    obtain ⟨hEJ, hTf, hcf, hall, -⟩ := hXf p.1 hE
    have hjl : jl p.1 = j'' := hpj
    -- `𝓢(𝓔') ∩ (𝓔 ∩ 𝒜) = 𝓔' ∩ 𝒜`
    have htr : Sl p.2 ∩ freeA S p.1 = freeA S p.2 := by
      ext x
      rw [mem_inter]
      constructor
      · rintro ⟨hx1, hx2⟩
        have hxA := (mem_freeA.1 hx2).2
        have : x ∈ p.2 := by rw [← h.inter_eq hE']; exact mem_inter.2 ⟨hx1, hAA hxA⟩
        exact mem_freeA.2 ⟨this, hxA⟩
      · intro hx
        exact ⟨h.hsub _ hE' (mem_freeA.1 hx).1, hcsub hx⟩
    have hins : insert T ((freeA S p.1).erase T) = freeA S p.1 := insert_erase hTf
    have hne : p.2 ≠ p.1 := by
      intro heq'
      rw [heq'] at hc2
      omega
    -- the level of `𝓢'` is at least `5`
    have hj'5 : jl p.2 ∈ Icc 5 g := by
      have hj4 := h.hj _ hE'
      refine mem_Icc.2 ⟨?_, (mem_Icc.1 hj4).2⟩
      by_contra hlt
      have h4 : jl p.2 = 4 := by have := (mem_Icc.1 hj4).1; omega
      have hc := hcard _ hj4 _ (h.hS _ hE')
      rw [h4] at hc
      have hsub1 : freeA S p.2 ⊆ Sl p.2 := (filter_subset _ _).trans (h.hsub _ hE')
      have heqS : freeA S p.2 = Sl p.2 := eq_of_subset_of_card_le hsub1 (by omega)
      have hE'sub : p.2 ⊆ p.1 := fun x hx =>
        (mem_freeA.1 (hcsub (heqS ▸ h.hsub _ hE' hx))).1
      exact hne (hanti _ hEJ _ hE' hE'sub)
    refine ⟨hj'5, mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hjl ▸ h.hS _ hEJ, h.hS _ hE'⟩⟩,
      ⟨h.hsub _ hEJ (mem_freeA.1 hTf).1, fun x hx => ?_, ?_, fun x hx => ?_, ?_, ?_⟩, ?_⟩
    · obtain ⟨hxT, hxf⟩ := mem_erase.1 hx
      exact mem_sdiff.2 ⟨h.hsub _ hEJ (mem_freeA.1 hxf).1, by simpa using hxT⟩
    · rw [card_erase_of_mem hTf]; omega
    · exact (h.htri x (hAA (mem_freeA.1 (mem_erase.1 hx).2).2)).2
    · rw [hins, htr, hc2]
    · intro hsubS
      have : p.2 ⊆ p.1 := by
        intro x hx
        have hx1 : x ∈ Sl p.1 := hsubS (h.hsub _ hE' hx)
        rw [← h.inter_eq hEJ]; exact mem_inter.2 ⟨hx1, h.hA _ hE' hx⟩
      exact hne (hanti _ hEJ _ hE' this)
    · show (Sl p.1 ∪ Sl p.2) \ insert T ((freeA S p.1).erase T) ⊆ R
      rw [hins, union_sdiff_distrib]
      refine union_subset (h.rest_subset hEJ hDR fun x hx => ?_)
        (h.rest_subset hE' hDR fun x hx => ?_)
      · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        rcases hall x hx1 with hC | hA
        · exact hCR hC
        · exact absurd (mem_freeA.2 ⟨hx1, hA⟩) hx2
      · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        rcases hall' x hx1 with hC | hA
        · exact hCR hC
        · exact absurd (hcsub (mem_freeA.2 ⟨hx1, hA⟩)) hx2
  · have hpX := mem_product.1 (mem_filter.1 (mem_filter.1 hp).1).1
    have hqX := mem_product.1 (mem_filter.1 (mem_filter.1 hq).1).1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, _, h3, h4⟩ := heq
    exact Prod.ext (h.lift_inj (hXf _ hpX.1).1 (hXf _ hqX.1).1 h3) (h.lift_inj hpX.2 hqX.2 h4)

end KSSS.Crude
