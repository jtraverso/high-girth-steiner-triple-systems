/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Regime84d

/-!
# §8: the conclusion of Theorem 8.4 and its deterministic derivation

* `ConclAt`: the four claims of Theorem 8.4 at one state (`δ` stands for `n^{−β}`, `h` for
  `n^{1/2}`; the trajectories are those of Definition 8.3 with `|𝔍_j|` the true sizes);
* `Concl84`: the process runs for `L` steps without terminating and the claims hold for every
  `0 ≤ t ≤ L`;
* `claim_ef`: `(g+7) e_edge(t) ≤ δ f_edge(t)` from `(g+7)ε ≤ δ · 3(|𝒜|/|E|) r₀ p_min^{B+2}`;
* **`concl_of_traj`**: if all tracked statistics are on their trajectories at every `t ≤ L` and
  the counts `Crude34` hold at every `t ≤ L`, then `Concl84` holds (deterministic).
-/

@[expose] public section

namespace KSSS.Process

open Finset KSSS.Traj KSSS.Crude

variable {V : Type*} [DecidableEq V]

/-- The four claims of Theorem 8.4 at a state `S` at time `t` (`δ = n^{−β}`, `h = n^{1/2}`). -/
def ConclAt (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    (δ h : ℝ) (t : ℕ) (S : PState V) : Prop :=
  (∀ e ∈ uncov E0 S,
    |((Xe S e).card : ℝ) - fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t| ≤
      δ * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) ∧
  (∀ T ∈ S.A,
    |((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) -
        fthreat g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t| ≤
      δ * fthreat g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) ∧
  (∀ T ∈ S.A, ∀ T' ∈ S.A, (T ∩ T').card ≤ 1 →
    ((threats ((Icc 4 g).biUnion Jf) S T ∩ threats ((Icc 4 g).biUnion Jf) S T').card : ℝ) ≤ h) ∧
  (∀ e ∈ uncov E0 S, ∀ T ∈ S.A, ¬ e ⊆ T →
    ((Xe S e ∩ threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) ≤ h)

/-- **The conclusion of Theorem 8.4** for one run: the process runs for `L` steps without
terminating, and the four claims hold at every `0 ≤ t ≤ L`. -/
def Concl84 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    (δ h : ℝ) {L M : ℕ} (ω : Fin L → Fin M) : Prop :=
  (∀ t < L, (run ((Icc 4 g).biUnion Jf) A0 t ω).A.Nonempty) ∧
  ∀ t ≤ L, ConclAt Jf E0 A0 g δ h t (run ((Icc 4 g).biUnion Jf) A0 t ω)

/-- `(g+7) e_edge(t) ≤ δ f_edge(t)`. -/
theorem claim_ef {g B : ℕ} {E0r A0r C eps Pmin Wn δ : ℝ} {J : ℕ → ℝ}
    (hp : DriftParams g B E0r A0r C eps Pmin Wn J) {t : ℕ} (ht : 3 * (t : ℝ) < E0r)
    (hPP : Pmin ≤ pt E0r t) (hδ : 0 ≤ δ)
    (hclaim : ((g : ℝ) + 7) * eps ≤ δ * (3 * (A0r / E0r) * rlow g C * Pmin ^ (B + 2))) :
    ((g : ℝ) + 7) * eedge B eps E0r t ≤ δ * fedge g E0r A0r J t := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hPm := hp.hPm
  have hp0 : 0 < pt E0r t := lt_of_lt_of_le hPm hPP
  have hpB : 0 < pt E0r t ^ B := by positivity
  have ha : 0 < A0r / E0r := div_pos hp.hA hp.hE
  have hr := exp_neg_rho_ge (g := g) (J := J) hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht.le
  have hrl : rlow g C = Real.exp (-((g : ℝ) ^ 2 * C)) := rfl
  have hrl0 : 0 < rlow g C := Real.exp_pos _
  have hPow : Pmin ^ (B + 2) ≤ pt E0r t ^ (B + 2) := pow_le_pow_left₀ hPm.le hPP _
  unfold eedge
  rw [fedge_eq]
  have e1 : ((g : ℝ) + 7) * (eps / pt E0r t ^ B) = ((g : ℝ) + 7) * eps / pt E0r t ^ B := by ring
  rw [e1, div_le_iff₀ hpB]
  calc ((g : ℝ) + 7) * eps ≤ δ * (3 * (A0r / E0r) * rlow g C * Pmin ^ (B + 2)) := hclaim
    _ ≤ δ * (3 * (A0r / E0r) * rlow g C * pt E0r t ^ (B + 2)) := by gcongr
    _ = δ * (3 * (A0r / E0r) * pt E0r t ^ 2 * rlow g C) * pt E0r t ^ B := by ring
    _ ≤ δ * (3 * (A0r / E0r) * pt E0r t ^ 2 * Real.exp (-rho g A0r J t)) * pt E0r t ^ B := by
        gcongr
        rw [hrl]; exact hr

variable [Fintype V]

/-- **The claims of Theorem 8.4 from the trajectories and the counts** (deterministic). -/
theorem concl_of_traj {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {D E0 A0 : Finset (Finset V)} {Jf : ℕ → Finset (Finset (Finset V))}
    {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}
    (hind : Induced U k g F D A0 ((Icc 4 g).biUnion Jf) jl Sl)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    {B : ℕ} {C eps Pmin Wn Wtt Wte Wcol δ h : ℝ}
    (hp : DriftParams g B E0.card A0.card C eps Pmin Wn (fun j => ((Jf j).card : ℝ)))
    {L M : ℕ} (hLt : ∀ t < L, 3 * ((t : ℝ) + 1) < E0.card ∧ Pmin ≤ pt E0.card t)
    (hL3 : 3 * (L : ℝ) < E0.card) (hPL : Pmin ≤ pt E0.card L) (hδ : 0 ≤ δ)
    (hclaim : ((g : ℝ) + 7) * eps ≤
      δ * (3 * ((A0.card : ℝ) / E0.card) * rlow g C * Pmin ^ (B + 2)))
    (hWtt : Wtt ≤ h) (hWte : Wte ≤ h) (hWcol : Wcol ≤ eps) (ω : Fin L → Fin M)
    (htraj : ∀ t ≤ L, OnTraj Jf E0 g B E0.card A0.card eps (fun j => ((Jf j).card : ℝ)) t
      (run ((Icc 4 g).biUnion Jf) A0 t ω))
    (hcr : ∀ t ≤ L, Crude34 ((Icc 4 g).biUnion Jf) E0 Wtt Wte Wcol
      (run ((Icc 4 g).biUnion Jf) A0 t ω)) :
    Concl84 Jf E0 A0 g δ h ω := by
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set J : ℕ → ℝ := fun j => ((Jf j).card : ℝ) with hJdef
  have hA03 : ∀ T ∈ A0, T.card = 3 := fun T hT => (hind.htri T hT).1
  have hJ2 : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card := by
    intro 𝓔 hE
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 hE
    rw [hsize j hj 𝓔 hE]; have := (mem_Icc.1 hj).1; omega
  -- every `t ≤ L` is before the end of the graph and above `p_min`
  have hPall : ∀ t ≤ L, 3 * (t : ℝ) < E0.card ∧ Pmin ≤ pt E0.card t := by
    intro t ht
    rcases Nat.lt_or_ge t L with h1 | h1
    · obtain ⟨h2, h3⟩ := hLt t h1; exact ⟨by linarith, h3⟩
    · have : t = L := le_antisymm ht h1
      subst this; exact ⟨hL3, hPL⟩
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · -- alive
    have hg := good86_of_traj (Jf := Jf) E0 A0 hp rfl hA03 hA0E hsize hLt ω ht
      (fun i hi => htraj i (by omega)) t le_rfl
    obtain ⟨hon, -, hcnt⟩ := hg
    have hpos : 0 < (uncov E0 (run 𝔍 A0 t ω)).card := by
      have h1 := (hLt t ht).1
      have : (0 : ℝ) < (uncov E0 (run 𝔍 A0 t ω)).card := by rw [hcnt]; linarith
      exact_mod_cast this
    obtain ⟨e, he⟩ := card_pos.1 hpos
    exact card_pos.1 (card_A_pos_of_onTraj Jf E0 hp (hLt t ht).1 (hLt t ht).2 hon he)
  · set S := run 𝔍 A0 t ω with hS
    obtain ⟨ht3, hPP⟩ := hPall t ht
    have hon := htraj t ht
    obtain ⟨hc1, hc2, hc3⟩ := hcr t ht
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
    have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 ht3 (by linarith [hp.heps])
    have hcl := claim_ef (J := J) hp ht3 hPP hδ hclaim
    have hee0 : 0 ≤ eedge B eps (E0.card : ℝ) t := by linarith [hp.heps]
    have hg7 : eedge B eps (E0.card : ℝ) t ≤ ((g : ℝ) + 7) * eedge B eps (E0.card : ℝ) t := by
      have : (1 : ℝ) ≤ (g : ℝ) + 7 := by have := Nat.cast_nonneg (α := ℝ) g; linarith
      nlinarith
    have hfe := fedge_le_fthreat (g := g) (J := J) hp.hE hp.hA hp.hJ0 ht0 ht3.le
    refine ⟨fun e he => ?_, fun T hT => ?_,
      fun T hT T' hT' hTT' => (hc1 T hT T' hT' hTT').trans hWtt,
      fun e he T hT heT => (hc2 e he T hT heT).trans hWte⟩
    · exact ((hon.1 e he).trans hg7).trans hcl
    · have hI := inv_run 𝔍 A0 hJ2 ω t
      have hAsub := run_A_subset 𝔍 A0 ω t
      have hCA : CADisj S := fun T' hT' => not_mem_C_of_inv hI hT' (by
        rw [hA03 T' (hAsub hT')]; omega)
      have hZ : ((((edgeThr S T ∩ cfgThr 𝔍 S T).card + collide 𝔍 S T : ℕ) : ℝ) ≤
          eedge B eps (E0.card : ℝ) t) := by
        rw [edgeThr_inter_cfgThr hind S T, card_empty, zero_add]
        exact ((hc3 T hT).trans hWcol).trans hee
      have hthr := threat_traj Jf (B := B) (E0r := (E0.card : ℝ)) (A0r := (A0.card : ℝ))
        (eps := eps) (J := J) E0 hI hCA (fun T' hT' => hA03 T' (hAsub hT'))
        (fun T' hT' => hA0E T' (hAsub hT')) hsize hon.1 hT
        (fun j hj => hon.2 T hT j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega)) hZ
        (by linarith [hp.heps])
      calc _ ≤ ((g : ℝ) + 7) * eedge B eps (E0.card : ℝ) t := hthr
        _ ≤ δ * fedge g E0.card A0.card J t := hcl
        _ ≤ δ * fthreat g E0.card A0.card J t := mul_le_mul_of_nonneg_left hfe hδ

end KSSS.Process
