/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegStep

/-!
# Lemma 4.2: the probability bound of one round (`reg_step`)
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RegT

variable {A H' : Finset (Finset V)} {F j : ℕ}

theorem le_n_aux {j n : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ n) : j + 1 ≤ n :=
  le_trans (Nat.le_mul_of_pos_left _ (by positivity)) hn

/-- **One round of Lemma 4.2.** With probability at least `1 − 3n e^{−F/342}`, the sampled
`k`-graph (`k = j + 2`) has maximum degree `≤ 4F` and the degrees of `A ∪ (sample ∖ H')` differ by
at most `F/2`. -/
theorem reg_step (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V) (hAH : A ⊆ H')
    (hH : ∀ v, (hdeg H' v : ℝ) * (4 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (hFc : (F : ℝ) * 2 ^ (j + 2) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) (hF : 0 < F)
    (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) :
    pProb (bernLaw (prb A F j)) (fun ω => ¬ ((∀ v, (hdeg (samp ω) v : ℝ) ≤ 4 * F) ∧
      ∀ u v, (hdeg (A ∪ (samp ω \ H')) u : ℝ) ≤ hdeg (A ∪ (samp ω \ H')) v + F / 2)) ≤
      3 * Fintype.card V * Real.exp (-(F / 342)) := by
  set n := Fintype.card V with hn_def
  have hn1 : j + 1 ≤ n := le_n_aux hn
  have h01 : ∀ S, 0 ≤ prb A F j S ∧ prb A F j S ≤ 1 :=
    fun S => ⟨prb_nonneg hs hF hn1 S, prb_le_one hs hF hn1 hFc S⟩
  have hP := isPMF_bernLaw h01
  have hF0 : (0 : ℝ) < F := by exact_mod_cast hF
  set I : V → Finset (KSet V (j + 2)) := fun v => univ.filter (fun S => v ∈ S.1)
  set N : V → Finset (KSet V (j + 2)) := fun v => univ.filter (fun S => v ∈ S.1 ∧ S.1 ∉ H')
  set μI : V → ℝ := fun v => ∑ S ∈ I v, prb A F j S
  set μN : V → ℝ := fun v => ∑ S ∈ N v, prb A F j S
  have hNI : ∀ v, N v ⊆ I v := fun v S hS => mem_filter.2 ⟨mem_univ _, (mem_filter.1 hS).2.1⟩
  have hμNI : ∀ v, μN v ≤ μI v := fun v =>
    sum_le_sum_of_subset_of_nonneg (hNI v) fun S _ _ => (h01 S).1
  have hμsplit : ∀ v, μI v - (F : ℝ) / 4 ≤ μN v := by
    intro v
    have h1 := forbidden_mass (H' := H') hs hF hn1 hH v
    have h2 : μI v = μN v + ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H'),
        prb A F j S := by
      simp only [μI, μN, I, N]
      rw [← sum_filter_add_sum_filter_not (univ.filter (fun S : KSet V (j + 2) => v ∈ S.1))
        (fun S => S.1 ∈ H'), filter_filter, filter_filter, add_comm]
    linarith
  have hμ := fun v => mu_bounds hs hF hn1 v
  have hw := wt_bounds hs
  have hθ : (2 : ℝ) ^ (j + 1) * (j + 1) / n ≤ 1 / 72 := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    rw [div_le_div_iff₀ hn0 (by norm_num)]
    have : ((72 * 2 ^ (j + 1) * (j + 1) : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at this
    linarith
  -- the bad events
  set B1 : V → (KSet V (j + 2) → Bool) → Prop := fun v ω => (F : ℝ) / 9 ≤ |succ (N v) ω - μN v|
  set B2 : V → (KSet V (j + 2) → Bool) → Prop := fun v ω => 2 * (F : ℝ) ≤ succ (I v) ω - μI v
  have hB1 : ∀ v, pProb (bernLaw (prb A F j)) (B1 v) ≤ 2 * Real.exp (-(F / 342)) := by
    intro v
    refine (bern_abs_tail h01 (N v) rfl (by positivity)).trans ?_
    have hμ2 : μN v ≤ 2 * F := (hμNI v).trans ((hμ v).2.trans (hw v).2)
    have hμ0 : 0 ≤ μN v := sum_nonneg fun S _ => (h01 S).1
    have : (F : ℝ) / 342 ≤ ((F : ℝ) / 9) ^ 2 / (2 * (μN v + F / 9)) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  have hB2 : ∀ v, pProb (bernLaw (prb A F j)) (B2 v) ≤ Real.exp (-(F / 342)) := by
    intro v
    refine (bern_upper_tail h01 (I v) rfl (by positivity)).trans ?_
    have hμ2 : μI v ≤ 2 * F := (hμ v).2.trans (hw v).2
    have hμ0 : 0 ≤ μI v := sum_nonneg fun S _ => (h01 S).1
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have hU : pProb (bernLaw (prb A F j)) (fun ω => ∃ v ∈ (univ : Finset V), B1 v ω ∨ B2 v ω) ≤
      3 * n * Real.exp (-(F / 342)) := by
    refine (pProb_exists_le hP univ (fun v ω => B1 v ω ∨ B2 v ω)).trans ?_
    calc ∑ v ∈ (univ : Finset V), pProb (bernLaw (prb A F j)) (fun ω => B1 v ω ∨ B2 v ω)
        ≤ ∑ _v ∈ (univ : Finset V), 3 * Real.exp (-(F / 342)) := by
          refine sum_le_sum fun v _ => (pProb_or_le hP _ _).trans ?_
          linarith [hB1 v, hB2 v]
      _ = 3 * n * Real.exp (-(F / 342)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]; ring
  refine le_trans (pProb_mono hP fun ω hω => ?_) hU
  by_contra hcon
  push_neg at hcon
  apply hω
  constructor
  · intro v
    have h2 := (hcon v (mem_univ v)).2
    simp only [B2, not_le] at h2
    rw [hdeg_samp]
    have := (hμ v).2.trans (hw v).2
    simp only [I] at h2
    linarith
  · -- the degrees of the new graph
    have hdeg_eq : ∀ v, (hdeg A v : ℝ) + wt A F v = (univ.sup (hdeg A) : ℕ) + F := by
      intro v; unfold wt; ring
    have hup : ∀ v, (hdeg (A ∪ (samp ω \ H')) v : ℝ) ≤ (univ.sup (hdeg A) : ℕ) + F + F / 9 := by
      intro v
      have h1 := (hcon v (mem_univ v)).1
      simp only [B1, not_le] at h1
      rw [hdeg_new hAH]
      have := (abs_lt.1 h1).2
      have := hμNI v
      have := (hμ v).2
      have := hdeg_eq v
      simp only [μN, μI, N, I] at *
      linarith
    have hlow : ∀ v, ((univ.sup (hdeg A) : ℕ) : ℝ) + F - F / 2 + F / 9 ≤
        hdeg (A ∪ (samp ω \ H')) v := by
      intro v
      have h1 := (hcon v (mem_univ v)).1
      simp only [B1, not_le] at h1
      rw [hdeg_new hAH]
      have h3 := (abs_lt.1 h1).1
      have h4 := hμsplit v
      have h5 := (hμ v).1
      have h6 := hdeg_eq v
      have h7 : 2 * (F : ℝ) * (2 ^ (j + 1) * (j + 1) / n) ≤ 2 * F * (1 / 72) :=
        mul_le_mul_of_nonneg_left hθ (by positivity)
      simp only [μN, μI, N, I] at *
      linarith
    intro u v
    have := hup u
    have := hlow v
    linarith

end RegT

end KSSS
