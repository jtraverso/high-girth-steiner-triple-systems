/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Cond

/-!
# §9, stage B: the data of Theorem 8.1 for one outcome

**`out84_stageB`**: for one outcome of `(G, 𝒜, 𝓘, 𝓓)` (with the ambient conditions, IG2 and the
first half of IG4), of the reserve `R` and of the coupling coins `e`, if `𝒜*` is the output of
Lemma 4.1 (`RegOut`), every round of the coupled regularization succeeded (maximum degrees
`≤ 9D_r`, all degrees within `(log |𝒜*|)²`), and five explicit numerical conditions hold, then
`(𝒟, E, 𝒜, 𝔍) = (𝓘 ∪ 𝓓, G*, 𝒜*, 𝔍*)` satisfies the per-outcome fields of Definition 8.2 with
respect to `𝔉^sup` (`Out84`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge degrees of `𝒜*` in the form of Definition 8.2. -/
theorem deg_edge_regOut {Gs A0s As : Finset (Finset V)} {n : ℕ} {pL C : ℝ}
    (hGs : ∀ e ∈ Gs, e.card = 2) (hA : ∀ T ∈ As, T.card = 3 ∧ tEdges T ⊆ Gs)
    (hreg : RegOut Gs A0s As n pL)
    (hN1 : 4 * (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (n : ℝ) ^ (-1 / C))
    (hN1' : (n : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2) {e : Finset V} (he : e ∈ Gs) :
    |((As.filter (fun T => e ⊆ T)).card : ℝ) - 3 * (As.card : ℝ) / Gs.card| ≤
      (n : ℝ) ^ (-1 / C) * (3 * (As.card : ℝ) / Gs.card) := by
  have h1 := deg_regOut hGs hA hreg.2 he
  have h2 := avg_regOut hGs hA ⟨e, he⟩ hreg.2
  set c := pL ^ 2 * n / 4
  set x := (n : ℝ) ^ (-(1 / 4 : ℝ))
  set avg := 3 * (As.card : ℝ) / Gs.card
  have hc : 0 ≤ c := by positivity
  have hx : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have havg : c ≤ 2 * avg := by
    have := (abs_le.1 h2).1
    nlinarith
  have hav0 : 0 ≤ avg := by positivity
  have h3 : 2 * (x * c) ≤ 4 * x * avg := by nlinarith
  have h4 : 4 * x * avg ≤ (n : ℝ) ^ (-1 / C) * avg := mul_le_mul_of_nonneg_right hN1 hav0
  exact h1.trans (h3.trans h4)

/-- **The per-outcome fields of Definition 8.2 for the stage-B data.** -/
theorem out84_stageB {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D R As : Finset (Finset V)} {pL C β : ℝ} {T : ℕ}
    (e : Fin T → Finset (Finset V) → Bool) (hT : T = g - 3)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hID3 : ∀ T ∈ I ∪ D, T.card = 3) (hlin : IsLinear (I ∪ D))
    (h4 : Disjoint G (edgesOf (I ∪ D)))
    (hreg : RegOut (Gstar U k G R) (Astar0 A (Gstar U k G R)) As (U k).card pL)
    (Dm : ℕ → ℝ)
    (hJd : ∀ r < T, ∀ v, (hdeg (Jst g F As (I ∪ D) T e T r) v : ℝ) ≤ 9 * Dm r)
    (hJs : ∀ r < T, ∀ u v, (hdeg (Jst g F As (I ∪ D) T e T r) u : ℝ) ≤
      hdeg (Jst g F As (I ∪ D) T e T r) v + Real.log (Fintype.card ↥As) ^ 2)
    (hN1 : 4 * ((U k).card : ℝ) ^ (-(1 / 4 : ℝ)) ≤ ((U k).card : ℝ) ^ (-1 / C))
    (hN1' : ((U k).card : ℝ) ^ (-(1 / 4 : ℝ)) ≤ 1 / 2)
    (hN2 : ∀ j ∈ Icc 4 g, 2 * Real.log (Fintype.card ↥As) ^ 2 ≤
      ((U k).card : ℝ) ^ (-1 / C) * (As.card : ℝ) ^ (j - 3) /
        ((Gstar U k G R).card : ℝ) ^ (j - 3))
    (hN3 : ∀ j ∈ Icc 4 g, (As.card : ℝ) * (9 * Dm (j - 4)) ≤
      C * (As.card : ℝ) ^ (j - 2) / ((Gstar U k G R).card : ℝ) ^ (j - 3))
    (hN4 : ((U k).card : ℝ) ^ (1 - β) * (Gstar U k G R).card ≤ As.card)
    (hN5 : ((U k).card : ℝ) ^ (2 - β) ≤ (Gstar U k G R).card) :
    Out84 U k g (Fsup U k F e) C β (I ∪ D) (Gstar U k G R) As (Jout g F As (I ∪ D) T e) := by
  set Gs := Gstar U k G R
  have hGs : ∀ x ∈ Gs, x ∈ G := fun x hx => (mem_Gstar.1 hx).1
  have hA' : ∀ T ∈ As, T.card = 3 ∧ tEdges T ⊆ Gs := by
    intro T hT
    obtain ⟨hTA, hTs⟩ := mem_filter.1 (hreg.1 hT)
    exact ⟨(hA T hTA).1, hTs⟩
  have hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k := by
    intro T hT
    exact ⟨(hA' T hT).1, tri_subset_U (fun x hx => hG x (hGs x hx)) hA' hT⟩
  have hjT : ∀ j ∈ Icc 4 g, j - 4 < T := fun j hj => by
    have := mem_Icc.1 hj; omega
  refine ⟨hID3, hlin, fun x hx => hG x (hGs x hx),
    disjoint_of_subset_left (fun x hx => hGs x hx) h4, hA', fun j hj S hS => ?_,
    fun j hj S hS => ?_, fun x hx => ?_, fun t ht j hj => ?_, hN4, hN5, fun j hj => ?_,
    fun S hS S' hS' hsub => ?_⟩
  · exact Jout_sub g F As (I ∪ D) e (mem_Icc.1 hj).1 (hjT j hj) hS
  · exact Jout_lift U k g F As (I ∪ D) hAs e (mem_Icc.1 hj).1 (mem_Icc.1 hj).2 (hjT j hj) hS
  · exact deg_edge_regOut (fun y hy => (hG y (hGs y hy)).1) hA' hreg hN1 hN1' hx
  · have h := Jout_deg_cfg g F As (I ∪ D) e (mem_Icc.1 hj).1 (hjT j hj) (hJs (j - 4) (hjT j hj)) ht
    exact h.trans (hN2 j hj)
  · exact (Jout_card_le g F As (I ∪ D) e (hjT j hj) (hJd (j - 4) (hjT j hj))).trans (hN3 j hj)
  · exact Jout_antichain g F As (I ∪ D) e (by omega) hS hS' hsub

end KSSS.Sec9
