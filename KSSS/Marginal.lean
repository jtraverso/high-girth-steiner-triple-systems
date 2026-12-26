/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.FiniteProb

/-!
# Marginals of finite product spaces

An event that only depends on the coordinates in a sub-index set has the same probability in
the product space over all coordinates and in the product space over the sub-index set
(`pProb_restrict`), also along an embedding of index types (`pProb_embed`). Used to transfer
the bipartite random-subgraph bound of `MatchSparse.lean` to the random subgraph of the whole
graph (Lemma 5.4).
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {P : ι → α → ℝ}

theorem pE_restrict (p : ι → Prop) [DecidablePred p] (hP : IsPMF P)
    (g : ({i // p i} → α) → ℝ) :
    pE P (fun ω => g (fun i => ω i.1)) = pE (fun i : {i // p i} => P i.1) g := by
  unfold pE pw
  set e := Equiv.piEquivPiSubtypeProd p (fun _ : ι => α)
  rw [← e.symm.sum_comp, Fintype.sum_prod_type]
  refine Fintype.sum_congr _ _ fun a => ?_
  have hsplit : ∀ b, ∏ i, P i (e.symm (a, b) i) =
      (∏ i : {i // p i}, P i.1 (a i)) * ∏ i : {i // ¬ p i}, P i.1 (b i) := by
    intro b
    rw [← Fintype.prod_subtype_mul_prod_subtype p]
    congr 1
    · refine Fintype.prod_congr _ _ fun i => ?_
      simp [e, Equiv.piEquivPiSubtypeProd, i.2]
    · refine Fintype.prod_congr _ _ fun i => ?_
      simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  have hres : ∀ b, (fun i : {i // p i} => e.symm (a, b) i.1) = a := by
    intro b; funext i; simp [e, Equiv.piEquivPiSubtypeProd, i.2]
  have hQ : IsPMF (fun i : {i // ¬ p i} => P i.1) := ⟨fun i a => hP.1 _ a, fun i => hP.2 _⟩
  have h1 : ∑ b : {i // ¬ p i} → α, ∏ i : {i // ¬ p i}, P i.1 (b i) = 1 := sum_pw hQ
  simp_rw [hsplit, hres]
  rw [← Finset.sum_mul, ← Finset.mul_sum, h1, mul_one]

theorem pProb_restrict (p : ι → Prop) [DecidablePred p] (hP : IsPMF P)
    (S : ({i // p i} → α) → Prop) :
    pProb P (fun ω => S (fun i => ω i.1)) = pProb (fun i : {i // p i} => P i.1) S := by
  classical
  unfold pProb
  exact pE_restrict p hP (fun a => if S a then 1 else 0)

/-- Marginalisation along an embedding of index types. -/
theorem pProb_embed {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ ↪ ι) (hP : IsPMF P)
    (S : (κ → α) → Prop) :
    pProb P (fun ω => S (fun k => ω (e k))) = pProb (fun k => P (e k)) S := by
  classical
  set p : ι → Prop := fun i => ∃ k, e k = i
  set f : κ ≃ {i // p i} := Equiv.ofInjective e e.injective
  have h1 := pProb_restrict (P := P) p hP (fun a => S (fun k => a (f k)))
  have h2 := pProb_equiv f.symm (fun i : {i // p i} => P i.1) (fun a => S (fun k => a (f k)))
  simp only at h1 h2
  have h3 : (fun j => P (f.symm.symm j).1) = fun k => P (e k) := by
    funext k; rfl
  have h4 : (fun ω' : κ → α => S (fun k => (ω' ∘ f.symm) (f k))) = S := by
    funext ω'; simp
  rw [h3, h4] at h2
  rw [← h2]
  exact h1

end KSSS
