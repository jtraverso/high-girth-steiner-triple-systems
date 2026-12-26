/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QWhp

/-!
# §8.4, Prop. 8.10(2): the probabilistic core

* **`ext2_whp`**: on the conclusion of Theorem 8.4 and the crude bounds `CrudeQ`, `Y_Q` stays on
  its trajectory `|U| p^{|V(Q)|} e^{−|Q|ρ}` (error `e₀/p^K`) while `Q` is uncovered, except with
  probability `2(L+1) exp(−λ²/(4C(λ + 2Ls)))`, `λ = e₀/2`;
* `card_YQ_threats_le`: in case (i) the per-step count of `CrudeQ` is at most `|𝒳_e ∩ 𝒯_T|`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

set_option maxHeartbeats 1600000 in
/-- **Prop. 8.10(2), probabilistic core.** On the conclusion of Theorem 8.4 (accuracy `δ ≤ 1/4`)
and the crude bounds `CrudeQ` at the times `t ≤ L` with `3(t + 1) ≤ (1 − p_min)|E|`, `||Y_Q(t)| − |U| p(t)^{|V(Q)|} e^{−|Q|ρ(t)}| ≤ e₀/p(t)^K` for
every `t` with `3t ≤ (1 − p_min)|E|` and `Q ⊆ E(t)`, except with probability
`2(L+1) exp(−λ²/(4C(λ + 2Ls)))`, `λ = e₀/2`. -/
theorem ext2_whp (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 Q : Finset (Finset V)) {g L : ℕ}
    {δ h pmin e0 W Z C : ℝ} {K : ℕ} (U : Finset V)
    (hE2 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hQ2 : ∀ e ∈ Q, e.card = 2)
    (hlin : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card)
    (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hL : 0 < L) (hpmin : 0 < pmin) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) (h0 : 0 ≤ h) (hW0 : 0 ≤ W) (hZ0 : 0 ≤ Z) (hC : 0 ≤ C)
    (hJ : ∀ j ∈ Icc 4 g, ((Jf j).card : ℝ) ≤
      C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    (hK : 20 * cQ g (vset Q).card Q.card C ≤ K) (hδu : δ * U.card ≤ e0) (he0u : e0 ≤ U.card)
    (hcu : cQ g (vset Q).card Q.card C * U.card ≤ E0.card * pmin * e0)
    (hOv : 20 * U.card * (3 * Q.card + ovQ (vset Q).card Q.card h W) ≤
      K * (pmin ^ 2 * Real.exp (-((g : ℝ) ^ 2 * C)) * (3 * (A0.card : ℝ) / E0.card)) * e0)
    (h15 : 15 * (Q.card : ℝ) ≤ E0.card * pmin) (he0 : 0 < e0)
    (hLt : (1 - pmin) * E0.card ≤ 3 * L)
    (hinit : |((YQ Q U ⟨∅, A0⟩).card : ℝ) - U.card| ≤ e0 / 2) :
    pProb (unifP L A0.card.factorial) (fun ω => Concl84 Jf E0 A0 g δ h ω ∧
        (∀ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card →
          CrudeQ ((Icc 4 g).biUnion Jf) Q U W Z (run ((Icc 4 g).biUnion Jf) A0 t ω)) ∧
        ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - pmin) * E0.card ∧
          Q ⊆ uncov E0 (run ((Icc 4 g).biUnion Jf) A0 t ω) ∧
          e0 / pt E0.card t ^ K <
            |((YQ Q U (run ((Icc 4 g).biUnion Jf) A0 t ω)).card : ℝ) -
              U.card * phiQ g (vset Q).card Q.card E0.card A0.card (fun j => ((Jf j).card : ℝ)) t|) ≤
      ((L : ℝ) + 1) * (2 * Real.exp (-((e0 / 2) ^ 2 /
        (2 * (2 * CbQ (3 + Q.card * Z) U.card (cQ g (vset Q).card Q.card C) E0.card pmin
          (3 * K * e0 / (E0.card * pmin ^ (K + 1)))) *
          (e0 / 2 + 2 * ((L : ℝ) * sbQ U.card (cQ g (vset Q).card Q.card C) K E0.card pmin
            (3 * K * e0 / (E0.card * pmin ^ (K + 1))))))))) := by
  classical
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set M := A0.card.factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hM
  have hE : (0 : ℝ) < E0.card := by exact_mod_cast hE0
  have hc0 : 0 ≤ cQ g (vset Q).card Q.card C := by unfold cQ; positivity
  set dmax := 3 * K * e0 / (E0.card * pmin ^ (K + 1)) with hdmax
  have hdmax0 : 0 ≤ dmax := by positivity
  set Cb := CbQ (3 + Q.card * Z) U.card (cQ g (vset Q).card Q.card C) E0.card pmin dmax with hCbdef
  set sb := sbQ U.card (cQ g (vset Q).card Q.card C) K E0.card pmin dmax with hsbdef
  have hCb : 0 < Cb := by
    rw [hCbdef]; unfold CbQ
    have : 0 ≤ (Q.card : ℝ) * Z := mul_nonneg (Nat.cast_nonneg _) hZ0
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card C / (E0.card * pmin) := by positivity
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card C / (E0.card * pmin) ^ 2 := by positivity
    linarith
  have hsb : 0 < sb := by
    rw [hsbdef]; unfold sbQ
    have hdpos : 0 < dmax := by
      rw [hdmax]
      have hK1 : (1 : ℝ) ≤ K := by
        have : (20 : ℝ) ≤ 20 * cQ g (vset Q).card Q.card C := by
          have : (1 : ℝ) ≤ cQ g (vset Q).card Q.card C := by
            unfold cQ
            have : (1 : ℝ) ≤ (3 * ((vset Q).card : ℝ) + 6 * Q.card + Q.card * (g : ℝ) ^ 3 * C +
                Q.card * (g : ℝ) ^ 4 * C + 1) ^ 2 := one_le_pow₀ (by
                  have : 0 ≤ 3 * ((vset Q).card : ℝ) + 6 * Q.card + Q.card * (g : ℝ) ^ 3 * C +
                    Q.card * (g : ℝ) ^ 4 * C := by positivity
                  linarith)
            have : 0 ≤ (Q.card : ℝ) * (g : ℝ) ^ 4 * C := by positivity
            linarith
          linarith
        linarith
      have : 0 < (K : ℝ) := by linarith
      positivity
    have : 0 ≤ 4 * (U.card : ℝ) * (cQ g (vset Q).card Q.card C + K) / (E0.card * pmin) := by
      positivity
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card C / (E0.card * pmin) := by positivity
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card C / (E0.card * pmin) ^ 2 := by positivity
    linarith
  set G := GoodQ Jf E0 A0 Q g δ h pmin e0 K W Z U with hGdef
  set Bad : Bool → ℕ → (Fin L → Fin M) → Prop := fun b τ ω =>
    (∀ i < τ, G i (run 𝔍 A0 i ω)) ∧ Q ⊆ uncov E0 (run 𝔍 A0 τ ω) ∧
      0 < statQ Jf E0 A0 Q g U e0 (sgn b) K τ (run 𝔍 A0 τ ω) with hBad
  have hone : ∀ b ∈ (univ : Finset Bool), ∀ τ ≤ L, pProb (unifP L M) (Bad b τ) ≤
      Real.exp (-((e0 / 2) ^ 2 / (2 * (2 * Cb) * (e0 / 2 + 2 * ((L : ℝ) * sb))))) := by
    intro b _ τ hτ
    have hs := sgn_cases b
    refine genQ_exit 𝔍 A0 E0 Q hL G (statQ Jf E0 A0 Q g U e0 (sgn b) K) hCb hsb (by positivity)
      (fun i S hS => (ext2_state Jf E0 A0 Q U hE2 hA03 hA0E hQ2 hlin hE0 hA0 hpmin hδ0 hδ h0 hW0
        hC hJ hK hδu he0u hcu hOv h15 hS).1)
      (fun i S hS => (ext2_state Jf E0 A0 Q U hE2 hA03 hA0E hQ2 hlin hE0 hA0 hpmin hδ0 hδ h0 hW0
        hC hJ hK hδu he0u hcu hOv h15 hS).2.1 _ hs)
      (fun i S hS => (ext2_state Jf E0 A0 Q U hE2 hA03 hA0E hQ2 hlin hE0 hA0 hpmin hδ0 hδ h0 hW0
        hC hJ hK hδu he0u hcu hOv h15 hS).2.2.1 _ hs)
      (fun i S hS => (ext2_state Jf E0 A0 Q U hE2 hA03 hA0E hQ2 hlin hE0 hA0 hpmin hδ0 hδ h0 hW0
        hC hJ hK hδu he0u hcu hOv h15 hS).2.2.2 _ hs)
      ?_ hτ
    unfold statQ
    rw [phiQ_zero hE.ne', pt_zero hE.ne', one_pow, div_one, mul_one]
    rcases hs with h1 | h1 <;> rw [h1] <;> rw [abs_le] at hinit <;> linarith
  have hsub : ∀ ω : Fin L → Fin M, (Concl84 Jf E0 A0 g δ h ω ∧
      (∀ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card → CrudeQ 𝔍 Q U W Z (run 𝔍 A0 t ω)) ∧
      ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - pmin) * E0.card ∧ Q ⊆ uncov E0 (run 𝔍 A0 t ω) ∧
        e0 / pt E0.card t ^ K <
          |((YQ Q U (run 𝔍 A0 t ω)).card : ℝ) -
            U.card * phiQ g (vset Q).card Q.card E0.card A0.card (fun j => ((Jf j).card : ℝ)) t|) →
      ∃ τ ∈ range (L + 1), ∃ b ∈ (univ : Finset Bool), Bad b τ ω := by
    rintro ω ⟨hC84, hCr, hex⟩
    let τ := Nat.find hex
    have hτ := Nat.find_spec hex
    have hmin : ∀ i < τ, ¬ (3 * (i : ℝ) ≤ (1 - pmin) * E0.card ∧ Q ⊆ uncov E0 (run 𝔍 A0 i ω) ∧
        e0 / pt E0.card i ^ K <
          |((YQ Q U (run 𝔍 A0 i ω)).card : ℝ) -
            U.card * phiQ g (vset Q).card Q.card E0.card A0.card (fun j => ((Jf j).card : ℝ)) i|) :=
      fun i hi => Nat.find_min hex hi
    have hτL : τ ≤ L := by
      have h1 : 3 * (τ : ℝ) ≤ 3 * L := hτ.1.trans hLt
      have : (τ : ℝ) ≤ L := by linarith
      exact_mod_cast this
    have hgood : ∀ i < τ, G i (run 𝔍 A0 i ω) := by
      intro i hi
      have hiL : i ≤ L := by omega
      have hi3 : 3 * ((i : ℝ) + 1) ≤ (1 - pmin) * E0.card := by
        have : ((i : ℝ) + 1) ≤ τ := by exact_mod_cast hi
        linarith [hτ.1]
      have hQi : Q ⊆ uncov E0 (run 𝔍 A0 i ω) := fun e he =>
        uncov_anti 𝔍 A0 E0 ω (le_of_lt hi) (hτ.2.1 he)
      refine ⟨hC84.2 i hiL, card_uncov_run 𝔍 A0 E0 hA03 hA0E hJ2 ω i
        ⟨hiL, fun s hs => card_pos.2 (hC84.1 s (by omega))⟩, inv_run 𝔍 A0 hJ2 ω i,
        run_A_subset 𝔍 A0 ω i, hi3, hQi, ?_, hCr i hiL hi3⟩
      by_contra hc
      exact hmin i hi ⟨by linarith, hQi, lt_of_not_ge hc⟩
    refine ⟨τ, mem_range.2 (by omega), ?_⟩
    have h2 := hτ.2.2
    rcases lt_abs.1 h2 with h3 | h3
    · refine ⟨true, mem_univ _, hgood, hτ.2.1, ?_⟩
      unfold statQ; simp only [sgn, if_true]; linarith
    · refine ⟨false, mem_univ _, hgood, hτ.2.1, ?_⟩
      unfold statQ; simp only [sgn]; norm_num; linarith
  refine (pProb_mono hP hsub).trans ?_
  have := exit_union' hM (univ : Finset Bool) Bad _ hone
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at this
  push_cast at this
  exact this


/-- Case (i) of Prop. 8.10(2): the per-step count of `CrudeQ` is at most `|𝒳_e ∩ 𝒯_T|`, which
Theorem 8.4 (claim 4) and the crude bound `3 + X(𝔎^{(2)}_{e,T})` control. -/
theorem card_YQ_threats_le (𝔍 : Finset (Finset (Finset V))) {Q : Finset (Finset V)}
    {U : Finset V} {S : PState V} (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2)
    {e : Finset V} (he : e ∈ Q) {T : Finset V} (hT : T ∈ S.A) :
    ((YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e))).card ≤
      (Xe S e ∩ threats 𝔍 S T).card := by
  refine card_le_card_of_injOn (fun u => insert u e) (fun u hu => ?_) (fun u hu u' hu' huu => ?_)
  · obtain ⟨huY, hthr⟩ := mem_filter.1 hu
    have heu := (mem_YQ.1 huY).2 e he
    exact mem_inter.2 ⟨mem_filter.2 ⟨heu, subset_insert u e⟩,
      (mem_threats_comm 𝔍 heu hT).1 hthr⟩
  · have hu1 := not_mem_edge_of_YQ hA3 hQ2 (mem_filter.1 hu).1 he
    have hu2 := not_mem_edge_of_YQ hA3 hQ2 (mem_filter.1 hu').1 he
    have huu' : insert u e = insert u' e := huu
    have hmem : u ∈ insert u' e := huu' ▸ mem_insert_self u e
    rcases mem_insert.1 hmem with h' | h'
    · exact h'
    · exact absurd h' hu1

end KSSS.Process
