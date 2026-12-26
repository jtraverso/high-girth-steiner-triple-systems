/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10Final
public import KSSS.Sec9Defs
public import KSSS.ProcessModel

/-!
# §10: the initial sparsification, deterministic part

For every outcome of the generalized high-girth process on `(Gab EH, Aab EH 𝓑, 𝔍)` at any time `t`, the data
`G = E(t)`, `𝒜 = 𝒜(t)`, `𝓘 = 𝒞(t)`, `𝓓 = ∅` satisfy

* `Fab g 𝓑 j`: the family `𝔉_j^𝓑` of Lemma 6.2;
* `exists_Jab_sub`: every configuration of `𝔉_j^𝓑` consisting of available triangles contains one of `⋃ 𝔍_j`
  (the removal of redundancies);
* **`init_amb`**, **`init_even`** (IG0), **`init_ig2`**, **`init_ig4`**.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset KSSS KSSS.P810 KSSS.Process KSSS.Sec9

variable {V : Type*} [Fintype V] [DecidableEq V] {𝓑 EH : Finset (Finset V)}

open Classical in
/-- The family `𝔉_j^𝓑` (Lemma 6.2). -/
noncomputable def Fab (g : ℕ) (𝓑 : Finset (Finset V)) (j : ℕ) : Finset (Finset (Finset V)) :=
  univ.filter (IsAbsConfig g j 𝓑)

theorem mem_Fab {g j : ℕ} {S : Finset (Finset V)} : S ∈ Fab g 𝓑 j ↔ IsAbsConfig g j 𝓑 S := by
  unfold Fab; simp

/-- Every configuration of `𝔍_j'` contains one of `⋃_j 𝔍_j`. -/
theorem exists_Jab_sub {g : ℕ} : ∀ j ∈ Icc 4 g, ∀ S ∈ Jpr g EH 𝓑 j,
    ∃ S' ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), S' ⊆ S := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj S hS
    by_cases h : S ∈ Jab g EH 𝓑 j
    · exact ⟨S, mem_biUnion.2 ⟨j, hj, h⟩, subset_rfl⟩
    · have h1 : ¬ ∀ j' ∈ Ico 4 j, ∀ S' ∈ Jpr g EH 𝓑 j', ¬ S' ⊆ S := fun h2 => h (mem_Jab.2 ⟨hS, h2⟩)
      push Not at h1
      obtain ⟨j', hj', S', hS', hsub⟩ := h1
      have h2 := mem_Ico.1 hj'
      have h3 := mem_Icc.1 hj
      obtain ⟨S'', h4, h5⟩ := ih j' h2.2 (mem_Icc.2 ⟨h2.1, by omega⟩) S' hS'
      exact ⟨S'', h4, h5.trans hsub⟩

/-- Avoiding `⋃ 𝔍_j` suffices for sets of available triangles. -/
theorem avoidsF_of_Jab {g : ℕ} {𝓣 : Finset (Finset V)} (hA : 𝓣 ⊆ Aab EH 𝓑)
    (h : ∀ S ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), ¬ S ⊆ 𝓣) : AvoidsF g (Fab g 𝓑) 𝓣 := by
  intro j hj S hS hsub
  obtain ⟨S', h1, h2⟩ := exists_Jab_sub j hj S (mem_Jpr.2 ⟨mem_Fab.1 hS, hsub.trans hA⟩)
  exact h S' h1 (h2.trans hsub)

theorem Jab_two_le {g : ℕ} : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), 2 ≤ 𝓔.card := by
  intro 𝓔 h
  obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
  have := (Jab_sub hE).2
  have := (mem_Icc.1 hj).1
  omega

variable {g L M t : ℕ} (ω : Fin L → Fin M)

/-- The state of the initial process. -/
noncomputable def ini (g : ℕ) (EH 𝓑 : Finset (Finset V)) {L M : ℕ} (t : ℕ) (ω : Fin L → Fin M) :
    PState V :=
  run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω

theorem ini_inv : Inv ((Icc 4 g).biUnion (Jab g EH 𝓑)) (ini g EH 𝓑 t ω) :=
  inv_run _ _ Jab_two_le ω t

theorem ini_C_sub : (ini g EH 𝓑 t ω).C ⊆ Aab EH 𝓑 := run_C_subset _ _ ω t

theorem ini_A_sub : (ini g EH 𝓑 t ω).A ⊆ Aab EH 𝓑 := run_A_subset _ _ ω t

theorem ini_C_three : IsTriSys (ini g EH 𝓑 t ω).C := fun T hT => (mem_Aab.1 (ini_C_sub ω hT)).1

theorem ini_C_lin : IsLinear (ini g EH 𝓑 t ω).C := fun T hT T' hT' hne => by
  have := (ini_inv (g := g) (EH := EH) (𝓑 := 𝓑) (t := t) ω).2.2.1 T hT T' hT' hne
  omega

/-- The ambient conditions. -/
theorem init_amb : (∀ e ∈ uncov (Gab EH) (ini g EH 𝓑 t ω), e.card = 2) ∧
    (∀ T ∈ (ini g EH 𝓑 t ω).A, T.card = 3 ∧ tEdges T ⊆ uncov (Gab EH) (ini g EH 𝓑 t ω)) := by
  refine ⟨fun e he => (mem_Gab.1 (mem_sdiff.1 he).1).1, fun T hT => ?_⟩
  have h1 := mem_Aab.1 (ini_A_sub ω hT)
  refine ⟨h1.1, fun e he => mem_sdiff.2 ⟨h1.2.1 he, fun heC => ?_⟩⟩
  obtain ⟨h2, T', hT', heT'⟩ := mem_edgesOf.1 heC
  have h3 := (ini_inv (g := g) (EH := EH) (𝓑 := 𝓑) (t := t) ω).1 T hT T' hT'
  have h4 := card_le_card (subset_inter (mem_tEdges.1 he).1 heT')
  omega

/-- **IG0** for the initial data. -/
theorem init_even {X X₀ : Finset V} {M' : ℕ} (h : Planted g M' 𝓑 EH X X₀)
    (hN : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) :
    EvenDeg (uncov (Gab EH) (ini g EH 𝓑 t ω)) := by
  intro v
  have h1 := h.even_Gab hN v
  have h2 := even_edgesOf (ini_C_three (g := g) (EH := EH) (𝓑 := 𝓑) (t := t) ω) (ini_C_lin ω) v
  have hsub : edgesOf (ini g EH 𝓑 t ω).C ⊆ Gab EH := fun e he => by
    obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he
    exact (mem_Aab.1 (ini_C_sub ω hT)).2.1 heT
  have h3 : (uncov (Gab EH) (ini g EH 𝓑 t ω)).filter (fun e => v ∈ e) =
      (Gab EH).filter (fun e => v ∈ e) \ (edgesOf (ini g EH 𝓑 t ω).C).filter (fun e => v ∈ e) := by
    ext e; simp only [uncov, mem_filter, mem_sdiff]; tauto
  rw [h3, card_sdiff_of_subset (filter_subset_filter _ hsub)]
  exact even_tsub h1 h2

/-- **IG2** for the initial data. -/
theorem init_ig2 : IG2 g (Fab g 𝓑) (ini g EH 𝓑 t ω).C ∅ := by
  refine ⟨disjoint_empty_right _, ?_, ?_⟩
  · rw [union_empty]; exact ini_C_lin ω
  · rw [union_empty]
    exact avoidsF_of_Jab (ini_C_sub ω) (ini_inv ω).2.2.2

/-- **IG4** for the initial data. -/
theorem init_ig4 : IG4 g (Fab g 𝓑) (uncov (Gab EH) (ini g EH 𝓑 t ω)) (ini g EH 𝓑 t ω).A
    (ini g EH 𝓑 t ω).C ∅ := by
  unfold IG4
  rw [union_empty]
  refine ⟨sdiff_disjoint, fun T hT => ?_⟩
  exact avoidsF_of_Jab (insert_subset (ini_A_sub ω hT) (ini_C_sub ω)) ((ini_inv ω).2.1 T hT)

end KSSS.Sec10
