/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessThreat
public import KSSS.Lemma72c

/-!
# §8, proof of Lemma 8.6: the crude statistics are dominated by counts in `𝒟 ∪ 𝒞`

The forbidden configurations `𝔍 = ⋃_j 𝔍_j` are induced from the well-spread families `𝔉_j^{sup}`:
every `𝓔 ∈ 𝔍` lies in some `𝓢 = 𝓢(𝓔) ∈ 𝔉_{j(𝓔)}` with `𝓢 ∖ 𝓔 ⊆ 𝒟` (Definition 8.2; the lift is
given by functions `jl`, `Sl`). Since `𝒟` and `𝒜(0)` are disjoint and `𝓔 ⊆ 𝒜(0)`, the lift
recovers `𝓔 = 𝓢 ∩ 𝒜(0)`, so lifting is injective. For any `ℛ ⊇ 𝒟 ∪ 𝒞(t)` (in the proof:
`ℛ = 𝒟 ∪ 𝒞(τ_traj ∧ τ_cut)`):

* `Xc_ge_card`: a family of objects mapped injectively to data of a multiset `𝔎` whose
  configurations lie in `ℛ` has at most `X(𝔎)(ℛ)` members;
* **`edgeThr_inter_cfgThr`**: a triangle never threatens `T` both through a shared edge and
  through a configuration (configurations are linear), so the overlap term of (8.4) vanishes;
* **`collide_le`**: the collision term of (8.4) (the paper's `Z_{T,T}`) is at most
  `X(𝔎^{(3)}_{T,T})(ℛ)`;
* **`Xe_drop_le`**: one step decreases `|𝒳_e|` by at most `3 + X(𝔎^{(2)}_{e,T*})(ℛ)` (the paper's
  `1 + Z_{e,T*}`; the `3` counts the triangles through `e` sharing an edge with `T*`).
-/

@[expose] public section

namespace KSSS.Crude

open Finset KSSS.Weight KSSS.Process KSSS.Sec7

/-! ### Counting tool -/

section Count

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- Objects mapped injectively to data whose configurations lie in `ℛ` are at most `X(𝔎)(ℛ)`. -/
theorem Xc_ge_card {ι β γ : Type*} [DecidableEq ι] [DecidableEq β] (I : Finset ι)
    (Ds : ι → Finset β) (P : ι → β → Prop) [∀ i, DecidablePred (P i)] (f : ι → β → Finset W)
    (R : Finset W) (O : Finset γ) (φ : γ → ι × β)
    (hφ : ∀ o ∈ O, (φ o).1 ∈ I ∧ (φ o).2 ∈ Ds (φ o).1 ∧ P (φ o).1 (φ o).2 ∧
      f (φ o).1 (φ o).2 ⊆ R)
    (hinj : ∀ o ∈ O, ∀ o' ∈ O, φ o = φ o' → o = o') :
    (O.card : ℝ) ≤
      Xc (fun S => ∑ i ∈ I, ((Ds i).filter (fun d => P i d ∧ f i d = S)).card) R := by
  classical
  -- `X(𝔎)(ℛ) = Σ_i #{d : P i d ∧ f i d ⊆ ℛ}`
  have hX : Xc (fun S => ∑ i ∈ I, ((Ds i).filter (fun d => P i d ∧ f i d = S)).card) R =
      ∑ i ∈ I, (((Ds i).filter (fun d => P i d ∧ f i d ⊆ R)).card : ℝ) := by
    unfold Xc
    push_cast
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    have hfib := card_eq_sum_card_fiberwise (s := (Ds i).filter (fun d => P i d ∧ f i d ⊆ R))
      (t := (univ : Finset (Finset W))) (f := f i) (fun _ _ => mem_univ _)
    rw [hfib]
    push_cast
    refine sum_congr rfl fun S _ => ?_
    by_cases hS : S ⊆ R
    · rw [if_pos hS, mul_one, filter_filter]
      congr 2
      refine filter_congr fun d _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hS⟩, h2⟩
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rw [if_neg hS, mul_zero]
      symm
      norm_cast
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun d hd h => ?_)
      exact hS (h ▸ (mem_filter.1 hd).2.2)
  rw [hX]
  have hfib := card_eq_sum_card_fiberwise (s := O) (t := I) (f := fun o => (φ o).1)
    (fun o ho => (hφ o ho).1)
  rw [hfib]
  push_cast
  refine sum_le_sum fun i _ => ?_
  norm_cast
  refine card_le_card_of_injOn (fun o => (φ o).2) (fun o ho => ?_) (fun o ho o' ho' h => ?_)
  · have hmem := mem_filter.1 (mem_coe.1 ho)
    obtain ⟨_, h2, h3, h4⟩ := hφ o hmem.1
    rw [← hmem.2]
    exact mem_coe.2 (mem_filter.2 ⟨h2, h3, h4⟩)
  · obtain ⟨ho, hi⟩ := mem_filter.1 (mem_coe.1 ho)
    obtain ⟨ho', hi'⟩ := mem_filter.1 (mem_coe.1 ho')
    refine hinj o ho o' ho' (Prod.ext (hi.trans hi'.symm) h)

end Count

/-! ### The lifted configurations -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The induced structure of the forbidden configurations (Definition 8.2), with the lift given
by functions. -/
structure Induced (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (D A0 : Finset (Finset V)) (𝔍 : Finset (Finset (Finset V)))
    (jl : Finset (Finset V) → ℕ) (Sl : Finset (Finset V) → Finset (Finset V)) : Prop where
  hj : ∀ E ∈ 𝔍, jl E ∈ Icc 4 g
  hS : ∀ E ∈ 𝔍, Sl E ∈ F (jl E)
  hsub : ∀ E ∈ 𝔍, E ⊆ Sl E
  hD : ∀ E ∈ 𝔍, Sl E \ E ⊆ D
  hA : ∀ E ∈ 𝔍, E ⊆ A0
  hDA : Disjoint D A0
  htri : ∀ T ∈ A0, T.card = 3 ∧ T ⊆ U k
  hlin : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, IsLinear 𝓢

variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {𝔍 : Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

/-- The lift recovers the configuration: `𝓢(𝓔) ∩ 𝒜(0) = 𝓔`. -/
theorem Induced.inter_eq (h : Induced U k g F D A0 𝔍 jl Sl) {E : Finset (Finset V)} (hE : E ∈ 𝔍) :
    Sl E ∩ A0 = E := by
  ext T
  rw [mem_inter]
  constructor
  · rintro ⟨h1, h2⟩
    by_contra h3
    exact disjoint_left.1 h.hDA (h.hD E hE (mem_sdiff.2 ⟨h1, h3⟩)) h2
  · intro hT; exact ⟨h.hsub E hE hT, h.hA E hE hT⟩

theorem Induced.lift_inj (h : Induced U k g F D A0 𝔍 jl Sl) {E E' : Finset (Finset V)}
    (hE : E ∈ 𝔍) (hE' : E' ∈ 𝔍) (heq : Sl E = Sl E') : E = E' := by
  rw [← h.inter_eq hE, ← h.inter_eq hE', heq]

theorem Induced.linear (h : Induced U k g F D A0 𝔍 jl Sl) {E : Finset (Finset V)} (hE : E ∈ 𝔍) :
    IsLinear E := fun T hT T' hT' hne =>
  h.hlin (jl E) (h.hj E hE) (Sl E) (h.hS E hE) T (h.hsub E hE hT) T' (h.hsub E hE hT') hne

/-- The rest of a lifted configuration lies in `ℛ`. -/
theorem Induced.rest_subset (h : Induced U k g F D A0 𝔍 jl Sl) {E : Finset (Finset V)}
    (hE : E ∈ 𝔍) {X R : Finset (Finset V)} (hDR : D ⊆ R) (hER : E \ X ⊆ R) :
    Sl E \ X ⊆ R := by
  intro T hT
  obtain ⟨h1, h2⟩ := mem_sdiff.1 hT
  by_cases h3 : T ∈ E
  · exact hER (mem_sdiff.2 ⟨h3, h2⟩)
  · exact hDR (h.hD E hE (mem_sdiff.2 ⟨h1, h3⟩))

/-! ### The overlap term of (8.4) vanishes -/

omit [Fintype V] in
theorem mem_cthreat {S : PState V} {T : Finset V} {E : Finset (Finset V)} :
    E ∈ cthreat 𝔍 S T ↔ E ∈ 𝔍 ∧ T ∈ E ∧ (freeA S E).card = 2 ∧
      ∀ T'' ∈ E, T'' ∈ S.C ∨ T'' ∈ S.A := by
  unfold cthreat; rw [mem_filter]


theorem edgeThr_inter_cfgThr (h : Induced U k g F D A0 𝔍 jl Sl) (S : PState V) (T : Finset V) :
    edgeThr S T ∩ cfgThr 𝔍 S T = ∅ := by
  refine eq_empty_of_forall_notMem fun T' hT' => ?_
  obtain ⟨h1, h2⟩ := mem_inter.1 hT'
  obtain ⟨e, he, heT'⟩ := mem_biUnion.1 h1
  obtain ⟨hne, hXe⟩ := mem_erase.1 heT'
  have heT : e ⊆ T := (mem_powersetCard.1 he).1
  have he2 : e.card = 2 := (mem_powersetCard.1 he).2
  have heT' : e ⊆ T' := (mem_filter.1 hXe).2
  obtain ⟨E, hE, hT'E⟩ := mem_biUnion.1 h2
  obtain ⟨hne', hT'f⟩ := mem_erase.1 hT'E
  have hEJ := (mem_cthreat.1 hE).1
  have hTE := (mem_cthreat.1 hE).2.1
  have hT'E' := (mem_filter.1 hT'f).1
  have hlin := h.linear hEJ T hTE T' hT'E' (Ne.symm hne')
  have : e ⊆ T ∩ T' := subset_inter heT heT'
  have := card_le_card this
  omega

/-! ### The collision term of (8.4) -/

/-- `K3` as a single sum over pairs of indices. -/
theorem K3_eq (T T' : Finset V) :
    K3 U k g F T T' = fun 𝓚 => ∑ p ∈ Icc 4 g ×ˢ Icc 4 g,
      (((univ : Finset (Finset V)) ×ˢ (F p.1 ×ˢ F p.2)).filter (fun d =>
        (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ≠ T' ∧ d.1 ⊆ U k ∧ d.2.1 ≠ d.2.2 ∧
          ({T, T', d.1} : Finset (Finset V)) ∩ d.2.1 = {T, d.1} ∧
          ({T, T', d.1} : Finset (Finset V)) ∩ d.2.2 = {T', d.1}) ∧
        (d.2.1 ∪ d.2.2) \ {T, T', d.1} = 𝓚)).card := by
  funext 𝓚
  unfold K3
  rw [sum_product]

omit [Fintype V] in
/-- `freeA E = {T, T*}` for `𝓔 ∈ cthreat T` with partner `T*`. -/
theorem freeA_eq_pair {S : PState V} {T Ts : Finset V} {E : Finset (Finset V)}
    (hE : E ∈ cthreat 𝔍 S T) (hTA : T ∈ S.A) (hTs : Ts ∈ (freeA S E).erase T) :
    freeA S E = {T, Ts} := by
  obtain ⟨_, hTE, h2, _⟩ := mem_cthreat.1 hE
  have hsub : ({T, Ts} : Finset (Finset V)) ⊆ freeA S E :=
    insert_subset (mem_freeA.2 ⟨hTE, hTA⟩) (singleton_subset_iff.2 (mem_erase.1 hTs).2)
  have hne : T ≠ Ts := Ne.symm (mem_erase.1 hTs).1
  exact (eq_of_subset_of_card_le hsub (by rw [h2, card_pair hne])).symm

/-- **The collision term** `≤ X(𝔎^{(3)}_{T,T})(ℛ)`. -/
theorem collide_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V}
    (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T : Finset V}
    (hT : T ∈ S.A) :
    (collide 𝔍 S T : ℝ) ≤ Xc (K3 U k g F T T) R := by
  classical
  set Ct := cthreat 𝔍 S T
  -- the triples `(𝓔, 𝓔', T*)`
  set O := (Ct ×ˢ (Ct ×ˢ S.A)).filter (fun x => x.1 ≠ x.2.1 ∧
    x.2.2 ∈ (freeA S x.1).erase T ∩ (freeA S x.2.1).erase T) with hO
  have hcol : collide 𝔍 S T ≤ O.card := by
    unfold collide
    rw [hO, card_filter, sum_product]
    refine sum_le_sum fun E _ => ?_
    rw [sum_product]
    calc ∑ E' ∈ Ct.erase E, ((freeA S E).erase T ∩ (freeA S E').erase T).card
        ≤ ∑ E' ∈ Ct, if E ≠ E' then ((freeA S E).erase T ∩ (freeA S E').erase T).card else 0 := by
          rw [← sum_filter]
          refine le_of_eq (sum_congr ?_ fun _ _ => rfl)
          ext E'; simp only [mem_erase, mem_filter]
          constructor
          · rintro ⟨h1, h2⟩; exact ⟨h2, Ne.symm h1⟩
          · rintro ⟨h1, h2⟩; exact ⟨Ne.symm h2, h1⟩
      _ ≤ _ := by
          refine sum_le_sum fun E' _ => ?_
          split_ifs with hne
          · simp only [sum_boole, Nat.cast_id]
            refine card_le_card fun Ts hTs => ?_
            have hTsA : Ts ∈ S.A := (mem_freeA.1 (mem_erase.1 (mem_inter.1 hTs).1).2).2
            exact mem_filter.2 ⟨hTsA, hne, hTs⟩
          · exact Nat.zero_le _
  have hcol' : (collide 𝔍 S T : ℝ) ≤ O.card := by exact_mod_cast hcol
  refine hcol'.trans ?_
  rw [K3_eq]
  refine Xc_ge_card (Icc 4 g ×ˢ Icc 4 g) (fun p => (univ : Finset (Finset V)) ×ˢ (F p.1 ×ˢ F p.2))
    (fun p d => d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ≠ T ∧ d.1 ⊆ U k ∧ d.2.1 ≠ d.2.2 ∧
      ({T, T, d.1} : Finset (Finset V)) ∩ d.2.1 = {T, d.1} ∧
      ({T, T, d.1} : Finset (Finset V)) ∩ d.2.2 = {T, d.1})
    (fun _ d => (d.2.1 ∪ d.2.2) \ {T, T, d.1}) R O
    (fun x => ((jl x.1, jl x.2.1), (x.2.2, (Sl x.1, Sl x.2.1)))) (fun x hx => ?_)
    (fun x hx x' hx' heq => ?_)
  · obtain ⟨hx1, hne, hTs⟩ := mem_filter.1 hx
    have hE := (mem_product.1 hx1).1
    have hE' := (mem_product.1 (mem_product.1 hx1).2).1
    have hTsA := (mem_product.1 (mem_product.1 hx1).2).2
    obtain ⟨hEJ, hTE, _, hEall⟩ := mem_cthreat.1 hE
    obtain ⟨hE'J, hTE', _, hE'all⟩ := mem_cthreat.1 hE'
    obtain ⟨hTs1, hTs2⟩ := mem_inter.1 hTs
    have hp1 := freeA_eq_pair hE hT hTs1
    have hp2 := freeA_eq_pair hE' hT hTs2
    have hTsT : x.2.2 ≠ T := (mem_erase.1 hTs1).1
    have hTsE : x.2.2 ∈ x.1 := (mem_freeA.1 (mem_erase.1 hTs1).2).1
    have hTsE' : x.2.2 ∈ x.2.1 := (mem_freeA.1 (mem_erase.1 hTs2).2).1
    obtain ⟨hc3, hUk⟩ := h.htri x.2.2 (hAA hTsA)
    -- the pair condition
    have hpair : ∀ E ∈ 𝔍, T ∈ E → x.2.2 ∈ E →
        ({T, T, x.2.2} : Finset (Finset V)) ∩ Sl E = {T, x.2.2} := by
      intro E hE hTE hTsE
      rw [insert_eq_of_mem (mem_insert_self _ _)]
      exact inter_eq_left.2 (insert_subset (h.hsub E hE hTE)
        (singleton_subset_iff.2 (h.hsub E hE hTsE)))
    -- the rest lies in `ℛ`
    have hrest : ∀ E ∈ cthreat 𝔍 S T, freeA S E = {T, x.2.2} →
        Sl E \ {T, T, x.2.2} ⊆ R := by
      intro E hE hp
      obtain ⟨hEJ, _, _, hall⟩ := mem_cthreat.1 hE
      refine h.rest_subset hEJ hDR fun T'' hT'' => ?_
      obtain ⟨h1, h2⟩ := mem_sdiff.1 hT''
      rcases hall T'' h1 with hC | hA
      · exact hCR hC
      · exfalso
        have : T'' ∈ freeA S E := mem_freeA.2 ⟨h1, hA⟩
        rw [hp] at this
        rw [insert_eq_of_mem (mem_insert_self _ _)] at h2
        exact h2 this
    refine ⟨mem_product.2 ⟨h.hj _ hEJ, h.hj _ hE'J⟩,
      mem_product.2 ⟨mem_univ _, mem_product.2 ⟨h.hS _ hEJ, h.hS _ hE'J⟩⟩,
      ⟨hc3, hTsT, hTsT, hUk, fun heq => hne (h.lift_inj hEJ hE'J heq),
        hpair _ hEJ hTE hTsE, hpair _ hE'J hTE' hTsE'⟩, ?_⟩
    show (Sl x.1 ∪ Sl x.2.1) \ {T, T, x.2.2} ⊆ R
    rw [union_sdiff_distrib]
    exact union_subset (hrest _ hE hp1) (hrest _ hE' hp2)
  · obtain ⟨hx1, _, _⟩ := mem_filter.1 hx
    obtain ⟨hx1', _, _⟩ := mem_filter.1 hx'
    have hE := (mem_cthreat.1 (mem_product.1 hx1).1).1
    have hE' := (mem_cthreat.1 (mem_product.1 (mem_product.1 hx1).2).1).1
    have hF := (mem_cthreat.1 (mem_product.1 hx1').1).1
    have hF' := (mem_cthreat.1 (mem_product.1 (mem_product.1 hx1').2).1).1
    simp only [Prod.mk.injEq] at heq
    obtain ⟨_, h3, h4, h5⟩ := heq
    exact Prod.ext (h.lift_inj hE hF h4) (Prod.ext (h.lift_inj hE' hF' h5) h3)

/-! ### One step of `|𝒳_e|` -/

/-- Triangles through `e` sharing an edge with `T* ⊉ e`: at most `3`. -/
theorem card_edge_share_le {e Ts : Finset V} (he : e.card = 2) (heTs : ¬ e ⊆ Ts)
    (X : Finset (Finset V)) (hX : ∀ T ∈ X, T.card = 3 ∧ e ⊆ T ∧ 2 ≤ (Ts ∩ T).card) :
    X.card ≤ Ts.card := by
  classical
  have hmap : ∀ T ∈ X, T \ e ⊆ Ts ∧ (T \ e).card = 1 := by
    intro T hT
    obtain ⟨h3, heT, h2⟩ := hX T hT
    have hc : (T \ e).card = 1 := by rw [card_sdiff_of_subset heT, h3, he]
    refine ⟨?_, hc⟩
    obtain ⟨v, hv⟩ := card_eq_one.1 hc
    rw [hv, singleton_subset_iff]
    have hTe : T = insert v e := by
      have h0 : T = e ∪ (T \ e) := (union_sdiff_of_subset heT).symm
      rw [h0, hv, union_comm, ← insert_eq]
    by_contra hvTs
    have hsub : Ts ∩ T ⊆ Ts ∩ e := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      rw [hTe, mem_insert] at hx2
      rcases hx2 with rfl | hx2
      · exact absurd hx1 hvTs
      · exact mem_inter.2 ⟨hx1, hx2⟩
    have h1 : (Ts ∩ e).card ≤ 1 := by
      by_contra hc2
      have hle : (Ts ∩ e).card ≤ e.card := card_le_card inter_subset_right
      have : Ts ∩ e = e := eq_of_subset_of_card_le inter_subset_right (by omega)
      exact heTs (this ▸ inter_subset_left)
    have := card_le_card hsub
    omega
  calc X.card ≤ (Ts.powersetCard 1).card := by
        refine card_le_card_of_injOn (fun T => T \ e)
          (fun T hT => mem_coe.2 (mem_powersetCard.2 (hmap T (mem_coe.1 hT))))
          fun T hT T' hT' heq => ?_
        have h1 := (union_sdiff_of_subset (hX T (mem_coe.1 hT)).2.1).symm
        have h2 := (union_sdiff_of_subset (hX T' (mem_coe.1 hT')).2.1).symm
        rw [h1, h2]
        exact congrArg (e ∪ ·) heq
    _ = Ts.card := by rw [card_powersetCard, Nat.choose_one_right]

/-- **One step of `|𝒳_e|`**: `|𝒳_e(t)| − |𝒳_e(t+1)| ≤ 3 + X(𝔎^{(2)}_{e,T*})(ℛ)`. -/
theorem Xe_drop_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V} (hI : Inv 𝔍 S)
    (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {e Ts : Finset V}
    (he : e.card = 2) (hTs : Ts ∈ S.A \ Xe S e) :
    ((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S Ts) e).card ≤ 3 + Xc (K2 U k g F e Ts) R := by
  classical
  obtain ⟨hTsA, hTsX⟩ := mem_sdiff.1 hTs
  have heTs : ¬ e ⊆ Ts := fun h' => hTsX (mem_filter.2 ⟨hTsA, h'⟩)
  have hsub : Xe (stepT 𝔍 S Ts) e ⊆ Xe S e := by
    rw [Xe_stepT]; exact filter_subset _ _
  set G1 := (Xe S e).filter (fun T => 2 ≤ (Ts ∩ T).card)
  set G2 := (Xe S e).filter (fun T => ∃ E ∈ 𝔍, E ⊆ insert T (insert Ts S.C))
  have hdrop : Xe S e \ Xe (stepT 𝔍 S Ts) e ⊆ G1 ∪ G2 := by
    intro T hT
    obtain ⟨hT1, hT2⟩ := mem_sdiff.1 hT
    have hTA := (mem_filter.1 hT1).1
    have hnot : ¬ Survives 𝔍 S.C Ts T := by
      intro hs
      exact hT2 (by rw [Xe_stepT]; exact mem_filter.2 ⟨hT1, mem_filter.2 ⟨hTA, hs⟩⟩)
    unfold Survives at hnot
    push_neg at hnot
    by_cases h2 : 2 ≤ (Ts ∩ T).card
    · exact mem_union_left _ (mem_filter.2 ⟨hT1, h2⟩)
    · obtain ⟨E, hE, hEs⟩ := hnot (by omega)
      exact mem_union_right _ (mem_filter.2 ⟨hT1, E, hE, hEs⟩)
  have hcard : ((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S Ts) e).card ≤ G1.card + G2.card := by
    have h1 := card_sdiff_add_card_eq_card hsub
    have h2 := card_le_card hdrop
    have h3 := card_union_le G1 G2
    have : (Xe S e).card ≤ G1.card + G2.card + (Xe (stepT 𝔍 S Ts) e).card := by omega
    have : ((Xe S e).card : ℝ) ≤ G1.card + G2.card + (Xe (stepT 𝔍 S Ts) e).card := by
      exact_mod_cast this
    linarith
  have hG1 : (G1.card : ℝ) ≤ 3 := by
    have := card_edge_share_le he heTs G1 fun T hT => by
      obtain ⟨hT1, h2⟩ := mem_filter.1 hT
      obtain ⟨hTA, heT⟩ := mem_filter.1 hT1
      exact ⟨(h.htri T (hAA hTA)).1, heT, h2⟩
    rw [(h.htri Ts (hAA hTsA)).1] at this
    exact_mod_cast this
  -- the configuration threats
  have hG2 : (G2.card : ℝ) ≤ Xc (K2 U k g F e Ts) R := by
    have hw : ∀ T ∈ G2, ∃ E ∈ 𝔍, T ∈ E ∧ Ts ∈ E ∧ E \ {Ts, T} ⊆ S.C := by
      intro T hT
      obtain ⟨hT1, E, hE, hEs⟩ := mem_filter.1 hT
      have hTA := (mem_filter.1 hT1).1
      have hTE : T ∈ E := by
        by_contra hc
        exact hI.2.1 Ts hTsA E hE fun x hx => by
          have := hEs hx
          rw [mem_insert] at this
          rcases this with rfl | this
          · exact absurd hx hc
          · exact this
      have hTsE : Ts ∈ E := by
        by_contra hc
        exact hI.2.1 T hTA E hE fun x hx => by
          have := hEs hx
          rw [mem_insert, mem_insert] at this
          rcases this with rfl | rfl | this
          · exact mem_insert_self _ _
          · exact absurd hx hc
          · exact mem_insert_of_mem this
      refine ⟨E, hE, hTE, hTsE, fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      have := hEs hx1
      simp only [mem_insert, mem_singleton] at this hx2
      push_neg at hx2
      rcases this with rfl | rfl | this
      · exact absurd rfl hx2.2
      · exact absurd rfl hx2.1
      · exact this
    choose! Ef hEf hTEf hTsEf hrest using hw
    unfold K2
    refine Xc_ge_card (Icc 4 g) (fun j => (univ : Finset (Finset V)) ×ˢ F j)
      (fun _ d => d.1.card = 3 ∧ d.1 ≠ Ts ∧ d.1 ⊆ U k ∧ e ⊆ d.1 ∧ Ts ∈ d.2 ∧ d.1 ∈ d.2)
      (fun _ d => d.2 \ {Ts, d.1}) R G2 (fun T => (jl (Ef T), (T, Sl (Ef T))))
      (fun T hT => ?_) (fun T _ T' _ heq => (Prod.ext_iff.1 (Prod.ext_iff.1 heq).2).1)
    obtain ⟨hT1, _⟩ := mem_filter.1 hT
    obtain ⟨hTA, heT⟩ := mem_filter.1 hT1
    have hE := hEf T hT
    obtain ⟨h3, hUk⟩ := h.htri T (hAA hTA)
    refine ⟨h.hj _ hE, mem_product.2 ⟨mem_univ _, h.hS _ hE⟩,
      ⟨h3, fun h' => hTsX (h' ▸ hT1), hUk, heT, h.hsub _ hE (hTsEf T hT),
        h.hsub _ hE (hTEf T hT)⟩, ?_⟩
    exact h.rest_subset hE hDR ((hrest T hT).trans hCR)
  linarith

end KSSS.Crude
