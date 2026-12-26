/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma86

/-!
# §8: Theorem 8.4, explicit form (trajectories over all randomness)

**`theorem_8_4_explicit`**: over all randomness (initial data `θ` with weights `ν`, then the
process), the probability that some tracked statistic leaves its trajectory at some time `t ≤ L`
is at most

`(|I₁| + … + |I₄|) · 2(2gs)^{2gs}/γ^s + Σ_θ ν θ · (L + 1)(Σ_{edge stats} b_edge + Σ_{cfg stats} b_{j,c})`,

the first term from Lemma 8.6 (`lemma_8_6`, the crude bounds fail while on trajectory) and the
second from the Freedman core `traj_whp` applied for each outcome of the initial data. All
hypotheses are explicit; the `n^β` regime that makes this bound `≤ b^α + exp(−n^α)` is separate.
-/

@[expose] public section

namespace KSSS.Crude

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Theorem 8.4** (Kwan–Sah–Sawhney–Simkin), explicit form: the trajectories hold up to `L`. -/
theorem theorem_8_4_explicit {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {y z : ℝ}
    (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hg : 4 ≤ g) (hz : 1 ≤ z)
    (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    (D : Θ → Finset (Finset V)) (E0 A0 : Θ → Finset (Finset V))
    (Jf : Θ → ℕ → Finset (Finset (Finset V))) (jl : Θ → Finset (Finset V) → ℕ)
    (Sl : Θ → Finset (Finset V) → Finset (Finset V)) (L : Θ → ℕ) (J : Θ → ℕ → ℝ)
    (Pmin : Θ → ℝ)
    (hind : ∀ θ, Induced U k g F (D θ) (A0 θ) ((Icc 4 g).biUnion (Jf θ)) (jl θ) (Sl θ))
    (hanti : ∀ θ, ∀ E ∈ (Icc 4 g).biUnion (Jf θ), ∀ E' ∈ (Icc 4 g).biUnion (Jf θ),
      E' ⊆ E → E' = E)
    (hsize : ∀ θ, ∀ j ∈ Icc 4 g, ∀ E ∈ Jf θ j, E.card = j - 2)
    (hE0 : ∀ θ, ∀ e ∈ E0 θ, e.card = 2) (hE0U : ∀ θ, ∀ e ∈ E0 θ, e ⊆ U k)
    (hA0E : ∀ θ, ∀ T ∈ A0 θ, tEdges T ⊆ E0 θ)
    {B : ℕ} {C eps Wn We : ℝ} {Wc : ℕ → ℕ → ℝ}
    (hp : ∀ θ, DriftParams g B (E0 θ).card (A0 θ).card C eps (Pmin θ) Wn (J θ))
    (hL : ∀ θ, 0 < L θ)
    (hLt : ∀ θ, ∀ t < L θ, 3 * ((t : ℝ) + 1) < (E0 θ).card ∧ Pmin θ ≤ pt (E0 θ).card t)
    {w b ε γ : ℝ} {s : ℕ} (hw : 1 ≤ 2 * w) (hw0 : 0 ≤ w) (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hγ : 0 < γ)
    (hwL : ∀ θ, (L θ : ℝ) * (U k).card ≤
      w * (((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2))
    (hD : ∀ U' : Finset (Finset V), ∑ θ, ν θ * (if U' ⊆ D θ then 1 else 0) ≤
      w ^ U'.card * (∏ T ∈ U', lamU U k T + b))
    (hε : ε * (((allTri V).card + 1 : ℕ) : ℝ) ^ (2 * g) ≤ 1)
    (hbε : ∀ m ≤ 2 * g * s, (2 * w) ^ m * b ≤ ε ^ m)
    (h3eps : th3 g k z w γ ≤ eps)
    (hWn : (g : ℝ) ^ 2 * (12 + 6 * th2 g k z w γ + th3 g k z w γ) ≤ Wn)
    (hbad : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
      2 * ((g : ℝ) * th4 g k z w γ (U k).card (j - c)) ≤
        3 * rlow g C * eps * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 3 - c))
    (hWe : 3 + th2 g k z w γ ≤ We)
    (hWc : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
      (g : ℝ) * th1 g k z w γ (U k).card (j - c + 1) +
        (if c + 5 ≤ j then
          (1 + 3 * (Kthr g C + ((g : ℝ) + 7) / 2) * (((A0 θ).card : ℝ) / (E0 θ).card)) *
            ((g : ℝ) * th1 g k z w γ (U k).card (j - c))
        else 9 + 6 * th2 g k z w γ + 2 * th3 g k z w γ) ≤ Wc j c)
    (hWc0 : ∀ j c, 0 ≤ Wc j c)
    (DtE lamE : Θ → ℝ) (DtC lamC : Θ → ℕ → ℕ → ℝ)
    (hDtE : ∀ θ, 0 < DtE θ) (hDtC : ∀ θ j c, 0 < DtC θ j c)
    (hlamE : ∀ θ, 0 < lamE θ) (hlamC : ∀ θ j c, 0 < lamC θ j c)
    (htrE : ∀ θ, ∀ i < L θ,
      |fedge g (E0 θ).card (A0 θ).card (J θ) ((i + 1 : ℕ) : ℝ) -
          fedge g (E0 θ).card (A0 θ).card (J θ) (i : ℝ)| +
        |eedge B eps (E0 θ).card ((i + 1 : ℕ) : ℝ) - eedge B eps (E0 θ).card (i : ℝ)| ≤ DtE θ)
    (htrC : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j → ∀ i < L θ,
      |fjc g (E0 θ).card (A0 θ).card (J θ) j c ((i + 1 : ℕ) : ℝ) -
          fjc g (E0 θ).card (A0 θ).card (J θ) j c (i : ℝ)| +
        |ejc B eps (E0 θ).card (A0 θ).card j c ((i + 1 : ℕ) : ℝ) -
          ejc B eps (E0 θ).card (A0 θ).card j c (i : ℝ)| ≤ DtC θ j c)
    (hinitE : ∀ θ, ∀ e ∈ E0 θ, |((Xe ⟨∅, A0 θ⟩ e).card : ℝ) -
      fedge g (E0 θ).card (A0 θ).card (J θ) 0| ≤ eedge B eps (E0 θ).card 0 - lamE θ)
    (hinitC : ∀ θ, ∀ T ∈ A0 θ, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
      |((XT (Jf θ j) ⟨∅, A0 θ⟩ T c).card : ℝ) - fjc g (E0 θ).card (A0 θ).card (J θ) j c 0| ≤
        ejc B eps (E0 θ).card (A0 θ).card j c 0 - lamC θ j c) :
    ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t ≤ L θ,
        ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) t
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ≤
      (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card : ℕ) : ℝ) *
          (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) +
        ∑ θ, ν θ * (((L θ : ℝ) + 1) * (∑ _k ∈ edgeIdx (E0 θ),
          Real.exp (-(lamE θ ^ 2 / (2 * (2 * (We + DtE θ)) *
            (lamE θ + 2 * ((L θ : ℝ) * (sxEdge g C (E0 θ).card (A0 θ).card + DtE θ)))))) +
        ∑ k ∈ cfgIdx (A0 θ) g,
          Real.exp (-(lamC θ k.1.2.1 k.1.2.2 ^ 2 / (2 * (2 * (Wc k.1.2.1 k.1.2.2 +
              DtC θ k.1.2.1 k.1.2.2)) *
            (lamC θ k.1.2.1 k.1.2.2 + 2 * ((L θ : ℝ) *
              (sxCfg g C (E0 θ).card (A0 θ).card (Pmin θ) k.1.2.1 k.1.2.2 +
                DtC θ k.1.2.1 k.1.2.2)))))))) := by
  have hP : ∀ θ, IsPMF (unifP (L θ) (A0 θ).card.factorial) :=
    fun θ => isPMF_unifP (Nat.factorial_pos _)
  have hcrude := lemma_8_6 ν hν hU hn hg hz hF D E0 A0 Jf jl Sl L J Pmin hind hanti hsize hE0
    hE0U hA0E hp hLt hw hw0 hb hε0 hγ hwL hD hε hbε h3eps hWn hbad hWe hWc
  have hWe0 : 0 ≤ We := by
    have : 0 ≤ th2 g k z w γ := by
      have hz0 : 0 ≤ z := by linarith
      unfold th2; positivity
    linarith
  have hstep : ∀ θ, pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t ≤ L θ,
        ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) t
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ≤
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω =>
          (∀ t < L θ, (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
              (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) →
            CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
              (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
            CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ∧
          ∃ t ≤ L θ, ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) t
            (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) +
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t < L θ,
        (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
        ¬ (CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
            (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
          CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω))) := by
    intro θ
    refine (pProb_mono (hP θ) fun ω hω => ?_).trans (pProb_or_le (hP θ) _ _)
    by_cases hc : ∀ t < L θ, (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps
        (J θ) i (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) →
        CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
        CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)
    · exact Or.inl ⟨hc, hω⟩
    · right
      push_neg at hc
      obtain ⟨t, ht, hon, hn'⟩ := hc
      exact ⟨t, ht, hon, fun h => hn' h.1 h.2⟩
  have htraj : ∀ θ, pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω =>
          (∀ t < L θ, (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
              (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) →
            CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
              (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
            CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ∧
          ∃ t ≤ L θ, ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) t
            (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ≤
      ((L θ : ℝ) + 1) * (∑ _k ∈ edgeIdx (E0 θ),
          Real.exp (-(lamE θ ^ 2 / (2 * (2 * (We + DtE θ)) *
            (lamE θ + 2 * ((L θ : ℝ) * (sxEdge g C (E0 θ).card (A0 θ).card + DtE θ)))))) +
        ∑ k ∈ cfgIdx (A0 θ) g,
          Real.exp (-(lamC θ k.1.2.1 k.1.2.2 ^ 2 / (2 * (2 * (Wc k.1.2.1 k.1.2.2 +
              DtC θ k.1.2.1 k.1.2.2)) *
            (lamC θ k.1.2.1 k.1.2.2 + 2 * ((L θ : ℝ) *
              (sxCfg g C (E0 θ).card (A0 θ).card (Pmin θ) k.1.2.1 k.1.2.2 +
                DtC θ k.1.2.1 k.1.2.2))))))) := fun θ =>
    traj_whp (Jf θ) (E0 θ) (A0 θ) Wc (DtC θ) (lamC θ) (hp θ) (hE0 θ)
      (fun T hT => ((hind θ).htri T hT).1) (hA0E θ) (hsize θ) rfl (hL θ) (hLt θ) hWe0 hWc0
      (hDtE θ) (hDtC θ) (hlamE θ) (hlamC θ) (htrE θ) (htrC θ) (hinitE θ) (hinitC θ)
  calc _ ≤ ∑ θ, (ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t < L θ,
        (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
        ¬ (CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
            (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
          CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω))) +
      ν θ * (((L θ : ℝ) + 1) * (∑ _k ∈ edgeIdx (E0 θ),
          Real.exp (-(lamE θ ^ 2 / (2 * (2 * (We + DtE θ)) *
            (lamE θ + 2 * ((L θ : ℝ) * (sxEdge g C (E0 θ).card (A0 θ).card + DtE θ)))))) +
        ∑ k ∈ cfgIdx (A0 θ) g,
          Real.exp (-(lamC θ k.1.2.1 k.1.2.2 ^ 2 / (2 * (2 * (Wc k.1.2.1 k.1.2.2 +
              DtC θ k.1.2.1 k.1.2.2)) *
            (lamC θ k.1.2.1 k.1.2.2 + 2 * ((L θ : ℝ) *
              (sxCfg g C (E0 θ).card (A0 θ).card (Pmin θ) k.1.2.1 k.1.2.2 +
                DtC θ k.1.2.1 k.1.2.2))))))))) := by
        refine sum_le_sum fun θ _ => ?_
        rw [← mul_add]
        refine mul_le_mul_of_nonneg_left ((hstep θ).trans ?_) (hν θ)
        exact (add_le_add (htraj θ) le_rfl).trans (le_of_eq (add_comm _ _))
    _ ≤ _ := by rw [sum_add_distrib]; exact add_le_add hcrude le_rfl

end KSSS.Crude
