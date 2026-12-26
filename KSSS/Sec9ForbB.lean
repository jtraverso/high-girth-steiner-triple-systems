/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ForbA

/-!
# §9.2, the impact of forbidden configurations: the deterministic link with `X(𝔏_{e,j})`

* `Xc_Lcfg`: `X(𝔏_{e,j})(ℛ)` is the number of data `((𝒮, T), 𝓐)` of Lemma 7.7 whose marked
  configuration lies in `ℛ`;
* `forbG`: the triangles of `𝒜` through the internal edge `e` with their two other edges in `R`
  that complete a configuration of `⋃_j 𝔉_j` together with `𝓑 ∪ M` (`𝓑 = 𝓘 ∪ 𝓓 ∪ 𝓜*`);
* **`card_forbG_le`**: `|forbG| ≤ Σ_{j=4}^g X(𝔏_{e,j})(ℛ)` with `ℛ = rSet(𝓘, 𝓓, R, 𝓜*, M)`,
  provided `𝓑 ∪ M` avoids the configurations (B3 at the current step), every triangle of `𝒜`
  avoids them together with `𝓘 ∪ 𝓓` (IG4), and the edges of `R` are not covered by `𝓘`. This is
  the paper's "`X(𝔏_{f_i,j})` is an upper bound on the number of configurations containing a
  candidate for `T_i`".
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Sec7 KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `X(𝔏_{e,j})(ℛ)` counts the data of Lemma 7.7 whose configuration lies in `ℛ`. -/
theorem Xc_Lcfg (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e : Finset V)
    (R : Finset (Finset V × Fin 3)) :
    Xc (Lcfg U k 𝔉 e) R = ((((𝔉 ×ˢ fan e (U (k + 1))) ×ˢ
      (univ : Finset (Finset (Finset V)))).filter (fun d =>
        (d.1.2 ∈ d.1.1 ∧ d.2 ⊆ d.1.1 \ {d.1.2} ∧ d.2.Nonempty) ∧
          lset e d.1.2 d.1.1 d.2 ⊆ R)).card : ℝ) := by
  set Dm := ((𝔉 ×ˢ fan e (U (k + 1))) ×ˢ (univ : Finset (Finset (Finset V))))
  unfold Xc Lcfg
  have h1 : ∀ 𝓚 : Finset (Finset V × Fin 3),
      (((Dm.filter (fun d => (d.1.2 ∈ d.1.1 ∧ d.2 ⊆ d.1.1 \ {d.1.2} ∧ d.2.Nonempty) ∧
        lset e d.1.2 d.1.1 d.2 = 𝓚)).card : ℕ) : ℝ) * (if 𝓚 ⊆ R then 1 else 0) =
      (((Dm.filter (fun d => (d.1.2 ∈ d.1.1 ∧ d.2 ⊆ d.1.1 \ {d.1.2} ∧ d.2.Nonempty) ∧
        lset e d.1.2 d.1.1 d.2 ⊆ R)).filter (fun d => lset e d.1.2 d.1.1 d.2 = 𝓚)).card : ℝ) := by
    intro 𝓚
    by_cases h : 𝓚 ⊆ R
    · rw [if_pos h, mul_one, filter_filter]
      congr 2
      refine filter_congr fun d _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ h⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rw [if_neg h, mul_zero, filter_filter]
      symm
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro d - ⟨⟨-, h2⟩, h3⟩
      exact h (h3 ▸ h2)
  rw [sum_congr rfl fun 𝓚 _ => h1 𝓚]
  rw [card_eq_sum_card_fiberwise (f := fun d => lset e d.1.2 d.1.1 d.2) (t := univ)
    (fun _ _ => mem_univ _)]
  push_cast
  rfl

open Classical in
/-- The forbidden fan triangles of an internal edge `e`. -/
noncomputable def forbG (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (A R B M : Finset (Finset V))
    (e : Finset V) : Finset (Finset V) :=
  A.filter (fun T => e ⊆ T ∧ (tEdges T).erase e ⊆ R ∧ ¬ AvoidsF g F (insert T (B ∪ M)))

open Classical in
/-- **The deterministic link**: forbidden candidates are counted by `Σ_j X(𝔏_{e,j})(ℛ)`. -/
theorem card_forbG_le {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {A R I D Ms M : Finset (Finset V)} {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k \ U (k + 1)) (hA3 : ∀ T ∈ A, T.card = 3) (hR : ∀ x ∈ R, IsCross U k x)
    (hRI : ∀ x ∈ R, x ∉ edgesOf I) (hIG4 : ∀ T ∈ A, AvoidsF g F (insert T (I ∪ D)))
    (hBM : AvoidsF g F (I ∪ D ∪ Ms ∪ M)) :
    ((forbG g F A R (I ∪ D ∪ Ms) M e).card : ℝ) ≤
      ∑ j ∈ Icc 4 g, Xc (Lcfg U k (F j) e) (rSet I D R Ms M) := by
  set ℛ := rSet I D R Ms M
  set Fb := forbG g F A R (I ∪ D ∪ Ms) M e
  -- for every forbidden triangle, a configuration through it
  have hcfg : ∀ T ∈ Fb, ∃ j ∈ Icc 4 g, ∃ S ∈ F j, T ∈ S ∧ S ⊆ insert T (I ∪ D ∪ Ms ∪ M) := by
    intro T hT
    obtain ⟨-, -, -, hnot⟩ := mem_filter.1 hT
    unfold AvoidsF at hnot
    push_neg at hnot
    obtain ⟨j, hj, S, hS, hSsub⟩ := hnot
    refine ⟨j, hj, S, hS, ?_, hSsub⟩
    by_contra hTS
    exact hBM j hj S hS (fun x hx => by
      rcases mem_insert.1 (hSsub hx) with rfl | h
      · exact absurd hx hTS
      · exact h)
  set Fj : ℕ → Finset (Finset V) := fun j =>
    Fb.filter (fun T => ∃ S ∈ F j, T ∈ S ∧ S ⊆ insert T (I ∪ D ∪ Ms ∪ M))
  have hcover : Fb ⊆ (Icc 4 g).biUnion Fj := by
    intro T hT
    obtain ⟨j, hj, S, hS, hTS, hSsub⟩ := hcfg T hT
    exact mem_biUnion.2 ⟨j, hj, mem_filter.2 ⟨hT, S, hS, hTS, hSsub⟩⟩
  have hj : ∀ j ∈ Icc 4 g, ((Fj j).card : ℝ) ≤ Xc (Lcfg U k (F j) e) ℛ := by
    intro j hjm
    rw [Xc_Lcfg]
    norm_cast
    -- the injection `T ↦ ((S_T, T), 𝓐_T)`
    set Sof : Finset V → Finset (Finset V) := fun T =>
      if h : ∃ S ∈ F j, T ∈ S ∧ S ⊆ insert T (I ∪ D ∪ Ms ∪ M) then Classical.choose h else ∅
      with hSof
    refine card_le_card_of_injOn (fun T => ((Sof T, T), (Sof T \ {T}) \ I))
      (fun T hT => ?_) (fun T _ T' _ heq => ?_)
    · have hT' : T ∈ Fj j := mem_coe.1 hT
      have hex := (mem_filter.1 hT').2
      have hSdef : Sof T = Classical.choose hex := by rw [hSof]; exact dif_pos hex
      obtain ⟨hS, hTS, hSsub⟩ := Classical.choose_spec hex
      rw [← hSdef] at hS hTS hSsub
      show ((Sof T, T), (Sof T \ {T}) \ I) ∈ _
      set S := Sof T
      obtain ⟨hTA, heT, hER, -⟩ := mem_filter.1 (mem_filter.1 hT').1
      have hT3 := hA3 T hTA
      -- `T` is in the fan of `e` towards `U_{k+1}`
      have hfan : T ∈ fan e (U (k + 1)) := by
        obtain ⟨v, hvT, hve⟩ : ∃ v ∈ T, v ∉ e := by
          by_contra hcon
          push_neg at hcon
          have := card_le_card (show T ⊆ e from hcon)
          omega
        have hTeq : insert v e = T := by
          refine (eq_of_subset_of_card_le (insert_subset hvT heT) ?_)
          rw [card_insert_of_notMem hve, he, hT3]
        refine mem_fan.2 ⟨v, ?_, hve, hTeq⟩
        obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < e.card)
        have hav : a ≠ v := fun h => hve (h ▸ ha)
        have hedge : ({a, v} : Finset V) ∈ (tEdges T).erase e := by
          refine mem_erase.2 ⟨fun h => hve (h ▸ (by simp)), mem_tEdges.2 ⟨?_, card_pair hav⟩⟩
          intro x hx; simp at hx; rcases hx with rfl | rfl
          · exact heT ha
          · exact hvT
        obtain ⟨x, hx, y, hy, hxy⟩ := hR _ (hER hedge)
        have haU := heU ha
        have hy' : y ∈ ({a, v} : Finset V) := by rw [hxy]; simp
        rcases (by simpa using hy' : y = a ∨ y = v) with rfl | rfl
        · exact absurd hy (mem_sdiff.1 haU).2
        · exact hy
      have hne : ((S \ {T}) \ I).Nonempty := by
        by_contra hemp
        rw [not_nonempty_iff_eq_empty, sdiff_eq_empty_iff_subset] at hemp
        refine hIG4 T hTA j hjm S hS fun x hx => ?_
        by_cases hxT : x = T
        · rw [hxT]; exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_union_left _ (hemp (mem_sdiff.2 ⟨hx, by simpa using hxT⟩)))
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨hS, hfan⟩, mem_univ _⟩,
        ⟨hTS, sdiff_subset, hne⟩, ?_⟩
      -- the marked configuration lies in `ℛ`
      intro z hz
      unfold lset at hz
      unfold ℛ rSet
      rw [mem_filter]
      refine ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hz with hz | hz
      · rcases mem_union.1 hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          exact Or.inl ⟨rfl, hER hx, hRI x (hER hx)⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          obtain ⟨-, hxI⟩ := mem_sdiff.1 hx
          refine Or.inr (Or.inl ⟨rfl, ?_⟩)
          by_contra hxI'
          exact hxI (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, hxI'⟩)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        obtain ⟨hx1, hxI⟩ := mem_sdiff.1 hx
        obtain ⟨hxS, hxT⟩ := mem_sdiff.1 hx1
        refine Or.inr (Or.inr ⟨rfl, ?_⟩)
        rcases mem_insert.1 (hSsub hxS) with h | h
        · exact absurd (h ▸ mem_singleton_self T) hxT
        · simp only [mem_union] at h ⊢
          tauto
    · exact (Prod.ext_iff.1 (Prod.ext_iff.1 heq).1).2
  calc (Fb.card : ℝ) ≤ (((Icc 4 g).biUnion Fj).card : ℝ) := by
        exact_mod_cast card_le_card hcover
    _ ≤ ∑ j ∈ Icc 4 g, ((Fj j).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ j ∈ Icc 4 g, Xc (Lcfg U k (F j) e) ℛ := sum_le_sum hj

end KSSS.Sec9
