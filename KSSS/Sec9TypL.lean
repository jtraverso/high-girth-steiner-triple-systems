/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchW
public import KSSS.Lemma54Main

/-!
# §9.3: Lemma 5.4 at a typical link graph, and the sparsification law

Deterministic inputs of `mcond_whp` at an outcome of the first four layers:

* `robustPM_anti`: a robust perfect matching for degree `d` is one for every `d' ≤ d`;
* **`link54_le`**: if `L_v[W_v]` is `(c, ξ)`-typical, `|W_v| ≥ max(n₀, w₀)` is even,
  `|W_v|^{−1/3} ≤ c ≤ 1` and `d ≤ ξ w₀^γ`, then Lemma 5.4 (with the `ξ, n₀` of `lemma_5_4_prob`)
  bounds the failure of `RobustPM(d)` in the sparsified link graph by `e^{−w₀^γ/240}`;
* `spPi_bounds`: when every `|W_v| ≥ w₀`, the sparsification coins lie in `[0, spP(w₀)]`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem robustPM_anti {W : Type*} {R : W → W → Prop} {d d' : ℝ} (h : RobustPM R d)
    (hd : d' ≤ d) : RobustPM R d' :=
  fun F hF => h F fun v => (hF v).trans hd

/-- **Lemma 5.4 at a typical link graph.** -/
theorem link54_le {ξ γ : ℝ} {n₀ : ℕ}
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n₀ ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hγ0 : 0 ≤ γ) (hξ0 : 0 ≤ ξ) (A : Finset (Finset V)) (v : V) (W : Finset V) {c d : ℝ} {w0 : ℕ}
    (hn₀ : n₀ ≤ W.card) (hw0 : w0 ≤ W.card) (hev : Even W.card)
    (hc : (W.card : ℝ) ^ (-(1 / 3 : ℝ)) ≤ c) (hc1 : c ≤ 1)
    (htyp : IsTypical (linkG A v W) c ξ) (hd : d ≤ ξ * (w0 : ℝ) ^ γ)
    (hsp1 : spP c γ W.card ≤ 1) :
    pProb (bernLaw (fun _ : ↥(linkG A v W).edgeFinset => spP c γ W.card))
        (fun ζ => ¬ RobustPM (rsub (linkG A v W) ζ) d) ≤
      Real.exp (-((w0 : ℝ) ^ γ / 240)) := by
  have hcard : Fintype.card ↥W = W.card := Fintype.card_coe W
  have h := h54 W (linkG A v W) c (by rw [hcard]; exact hn₀) (by rw [hcard]; exact hev)
    (by rw [hcard]; exact hc) hc1 htyp
  rw [hcard] at h
  have hspP : (fun _ : ↥(linkG A v W).edgeFinset => spP c γ W.card) =
      (fun _ : ↥(linkG A v W).edgeFinset => (W.card : ℝ) ^ γ / (c * W.card)) := rfl
  have hw : (w0 : ℝ) ^ γ ≤ (W.card : ℝ) ^ γ :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hw0) hγ0
  have hdd : d ≤ ξ * (W.card : ℝ) ^ γ := hd.trans (mul_le_mul_of_nonneg_left hw hξ0)
  have hexp : Real.exp (-((W.card : ℝ) ^ γ / 240)) ≤ Real.exp (-((w0 : ℝ) ^ γ / 240)) :=
    Real.exp_le_exp.2 (by linarith)
  refine le_trans ?_ (h.trans hexp)
  rw [hspP]
  unfold pProb pE
  refine sum_le_sum fun ζ _ => ?_
  have h0 : 0 ≤ (W.card : ℝ) ^ γ / (c * W.card) := by
    have hc0 : 0 ≤ c := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hc
    positivity
  have hP : 0 ≤ pw (bernLaw (fun _ : ↥(linkG A v W).edgeFinset =>
      (W.card : ℝ) ^ γ / (c * W.card))) ζ :=
    pw_nonneg (isPMF_bernLaw fun _ => ⟨h0, hsp1⟩) ζ
  refine mul_le_mul_of_nonneg_left ?_ hP
  beta_reduce
  have key : ¬ RobustPM (rsub (linkG A v W) ζ) d →
      ¬ RobustPM (rsub (linkG A v W) ζ) (ξ * (W.card : ℝ) ^ γ) :=
    fun h1 h2 => h1 (robustPM_anti h2 hdd)
  by_cases h1 : RobustPM (rsub (linkG A v W) ζ) d
  · simp only [h1, not_true_eq_false, if_false]
    split_ifs <;> norm_num
  · have h2 := key h1
    simp only [h1, h2, not_false_eq_true, if_true, le_refl]

omit [Fintype V] in
/-- **The sparsification coins lie in `[0, spP(w₀)]`** when every `|W_v| ≥ w₀`. -/
theorem spPi_bounds (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) {c γ : ℝ}
    (hc : 0 < c) (hγ1 : γ ≤ 1) {w0 : ℕ} (hw0 : 1 ≤ w0) (hW : ∀ v ∈ Vs, w0 ≤ (Wf v).card)
    :
    ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ spP c γ w0 := by
  intro i
  have h0 : ∀ m : ℕ, 0 ≤ spP c γ m := fun m => by
    unfold spP
    have := Real.rpow_nonneg (Nat.cast_nonneg m) γ
    positivity
  unfold spPi
  split_ifs with h
  · exact ⟨h0 _, spP_anti hc hγ1 hw0 (hW i.1 h.1)⟩
  · exact ⟨le_rfl, h0 _⟩

end KSSS.Sec9
