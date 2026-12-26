/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessDriftTraj
public import KSSS.ProcessThreat
public import KSSS.ProcessExit

/-!
# §8: condition (A) at the good states of the process

The good event of the proof of Theorem 8.4 (`t < τ_stop`) consists of

* `OnTraj`: all tracked statistics on their trajectories, `|X_e(t) − f_edge(t)| ≤ e_edge(t)` for
  `e ∈ E(t)` and `|X_{T,j,c}(t) − f_{j,c}(t)| ≤ e_{j,c}(t)` for `T ∈ 𝒜(t)` (`t < τ_traj`);
* `CrudeA`: the redundancy statistics used by condition (A) below their thresholds (`t < τ_crude`):
  the overlap and collision errors of the threat count (8.4) at most `ε`, the pair-overlap errors
  of a configuration (the paper's `Σ X_{T',T''}`) at most `W_n`, and the failed gains (the paper's
  `Z_{T,j,c−1}`) at most `3 e^{−g²C} ε (A0/E0)^{j−3−c}`;
* the parameter relations `DriftParams` (the paper's "`β` small, `B` large, `n` large", in explicit
  form; the threat deviation constant is `K = g + 7`), and `t < τ_cut` in the form
  `3(t+1) < E0`, `p_min ≤ p(t)`.

Results:

* **`threat_traj`**: the threat count (8.4) with trajectories:
  `|𝒯_T(t)| = f_threat(t) ± (g + 7) e_edge(t)`;
* **`edge_good_drift`**, **`cfg_good_drift`**: condition (A) for `statE`, `statC` (both signs) at
  every good state, i.e. the `hdrift` hypotheses of `edge_exit`, `cfg_exit`.
-/

@[expose] public section

namespace KSSS.Process

open Finset KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- All tracked statistics on their trajectories at time `t` (`t < τ_traj`). -/
def OnTraj (Jf : ℕ → Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (g B : ℕ)
    (E0r A0r eps : ℝ) (J : ℕ → ℝ) (t : ℕ) (S : PState V) : Prop :=
  (∀ e ∈ uncov E0 S, |((Xe S e).card : ℝ) - fedge g E0r A0r J t| ≤ eedge B eps E0r t) ∧
  (∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
    |((XT (Jf j) S T c).card : ℝ) - fjc g E0r A0r J j c t| ≤ ejc B eps E0r A0r j c t)

/-- The redundancy statistics used by condition (A) below their thresholds. -/
def CrudeA (Jf : ℕ → Finset (Finset (Finset V))) (g : ℕ) (E0r A0r C eps Wn : ℝ)
    (S : PState V) : Prop :=
  (∀ T ∈ S.A, ((((edgeThr S T ∩ cfgThr ((Icc 4 g).biUnion Jf) S T).card +
      collide ((Icc 4 g).biUnion Jf) S T : ℕ) : ℝ) ≤ eps)) ∧
  (∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j → ∀ E ∈ XT (Jf j) S T c,
    ((pairErr ((Icc 4 g).biUnion Jf) S E + 3 * (freeA S E).card ^ 2 : ℕ) : ℝ) ≤ Wn) ∧
  (∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
    ∑ E ∈ XT (Jf j) S T (c - 1), ((badSet ((Icc 4 g).biUnion Jf) S T E).card : ℝ) ≤
      3 * rlow g C * eps * (A0r / E0r) ^ (j - 3 - c))

/-- The parameter relations of condition (A) (the threat deviation constant is `K = g + 7`). -/
structure DriftParams (g B : ℕ) (E0 A0 C eps Pmin Wn : ℝ) (J : ℕ → ℝ) : Prop where
  hE : 0 < E0
  hA : 0 < A0
  hC : 0 ≤ C
  hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j
  hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3)
  hPm : 0 < Pmin
  heps : 1 ≤ eps
  hef : 2 * eps ≤ 3 * (A0 / E0) * rlow g C * Pmin ^ (B + 2)
  hAE : 3 * Kedge g C * A0 ≤ eps * E0 ^ 2
  hD : 12 * (1 + Kthr g C + ((g : ℝ) + 7) / 2) ≤ E0 * Pmin
  hEeps : 6 + 18 * Kthr g C * (A0 / E0) ≤ eps * E0
  hWn0 : 0 ≤ Wn
  hWn : (g : ℝ) + Wn ≤ eps
  hB1 : 2 * g ≤ B
  hBe : 26 * (Kthr g C - 1) + 6 * (((g : ℝ) + 7) + 2) + 2 ≤ B
  hBc : ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
    Bcfg g C ((g : ℝ) + 7) j c ≤ ((B - 2 * (j - 4 - c) : ℕ) : ℝ)

theorem ejc_top {B : ℕ} {eps E0 A0 : ℝ} (j : ℕ) (t : ℝ) :
    ejc B eps E0 A0 j (j - 4) t = eedge B eps E0 t := by
  unfold ejc; rw [show j - 4 - (j - 4) = 0 by omega, pow_zero, mul_one]

/-- **The threat count (8.4) with trajectories.** -/
theorem threat_traj (Jf : ℕ → Finset (Finset (Finset V))) {g B : ℕ} {E0r A0r eps : ℝ}
    {J : ℕ → ℝ} (E0 : Finset (Finset V)) {S : PState V}
    (hI : Inv ((Icc 4 g).biUnion Jf) S) (hCA : CADisj S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    {t : ℝ} (hX : ∀ e ∈ uncov E0 S, |((Xe S e).card : ℝ) - fedge g E0r A0r J t| ≤
      eedge B eps E0r t)
    {T : Finset V} (hT : T ∈ S.A)
    (hY : ∀ j ∈ Icc 4 g, |((XT (Jf j) S T (j - 4)).card : ℝ) - fjc g E0r A0r J j (j - 4) t| ≤
      ejc B eps E0r A0r j (j - 4) t)
    (hZ : ((((edgeThr S T ∩ cfgThr ((Icc 4 g).biUnion Jf) S T).card +
      collide ((Icc 4 g).biUnion Jf) S T : ℕ) : ℝ) ≤ eedge B eps E0r t))
    (he1 : 1 ≤ eedge B eps E0r t) :
    |((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) - fthreat g E0r A0r J t| ≤
      ((g : ℝ) + 7) * eedge B eps E0r t := by
  set ee := eedge B eps E0r t
  have hU := tEdges_subset_uncov hI hAE T hT
  have hup := card_threats_le hI hCA hA3 hT
  have hlow := le_card_threats hI hCA hA3 hT
  rw [card_cthreat_eq_sum Jf g hCA T hsize] at hup hlow
  have hup' : ((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) + 3 ≤
      ∑ e ∈ tEdges T, ((Xe S e).card : ℝ) + ∑ j ∈ Icc 4 g, ((XT (Jf j) S T (j - 4)).card : ℝ) := by
    exact_mod_cast hup
  have hlow' : ∑ e ∈ tEdges T, ((Xe S e).card : ℝ) +
      ∑ j ∈ Icc 4 g, ((XT (Jf j) S T (j - 4)).card : ℝ) ≤
      ((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) + 3 +
        (((edgeThr S T ∩ cfgThr ((Icc 4 g).biUnion Jf) S T).card +
          collide ((Icc 4 g).biUnion Jf) S T : ℕ) : ℝ) := by
    have := hlow
    push_cast at this ⊢
    exact_mod_cast (by omega : ∑ e ∈ tEdges T, (Xe S e).card +
      ∑ j ∈ Icc 4 g, (XT (Jf j) S T (j - 4)).card ≤
      (threats ((Icc 4 g).biUnion Jf) S T).card + 3 +
        ((edgeThr S T ∩ cfgThr ((Icc 4 g).biUnion Jf) S T).card +
          collide ((Icc 4 g).biUnion Jf) S T))
  -- the edge sum
  have h3 := card_tEdges_three (hA3 T hT)
  have hE : |∑ e ∈ tEdges T, ((Xe S e).card : ℝ) - 3 * fedge g E0r A0r J t| ≤ 3 * ee := by
    have e1 : ∑ e ∈ tEdges T, ((Xe S e).card : ℝ) - 3 * fedge g E0r A0r J t =
        ∑ e ∈ tEdges T, (((Xe S e).card : ℝ) - fedge g E0r A0r J t) := by
      rw [sum_sub_distrib, sum_const, h3, nsmul_eq_mul]; push_cast; ring
    rw [e1]
    calc _ ≤ ∑ e ∈ tEdges T, |((Xe S e).card : ℝ) - fedge g E0r A0r J t| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _e ∈ tEdges T, ee := sum_le_sum fun e he => hX e (hU he)
      _ = 3 * ee := by rw [sum_const, h3, nsmul_eq_mul]; push_cast; ring
  -- the configuration sum
  have hcardI : (((Icc 4 g).card : ℕ) : ℝ) ≤ g := by
    rw [Nat.card_Icc]; exact_mod_cast (by omega : g + 1 - 4 ≤ g)
  have hC : |∑ j ∈ Icc 4 g, ((XT (Jf j) S T (j - 4)).card : ℝ) -
      ∑ j ∈ Icc 4 g, fjc g E0r A0r J j (j - 4) t| ≤ g * ee := by
    rw [← sum_sub_distrib]
    calc _ ≤ ∑ j ∈ Icc 4 g, |((XT (Jf j) S T (j - 4)).card : ℝ) - fjc g E0r A0r J j (j - 4) t| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Icc 4 g, ee := sum_le_sum fun j hj => (hY j hj).trans (le_of_eq (ejc_top j t))
      _ = ((Icc 4 g).card : ℝ) * ee := by rw [sum_const, nsmul_eq_mul]
      _ ≤ g * ee := mul_le_mul_of_nonneg_right hcardI (by linarith)
  unfold fthreat
  rw [abs_le] at hE hC ⊢
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  constructor <;> nlinarith

/-- **Condition (A) for the edge statistics at a good state.** -/
theorem edge_good_drift (Jf : ℕ → Finset (Finset (Finset V))) {g B : ℕ}
    {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (E0 : Finset (Finset V)) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) {S : PState V}
    (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (hU : ((uncov E0 S).card : ℝ) = E0r - 3 * t)
    (htr : OnTraj Jf E0 g B E0r A0r eps J t S) (hcr : CrudeA Jf g E0r A0r C eps Wn S)
    {e : Finset V} (he : e ∈ uncov E0 S) {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∑ T ∈ S.A \ Xe S e,
      (statE (fun i : ℕ => fedge g E0r A0r J i) (fun i : ℕ => eedge B eps E0r i) s e (t + 1)
          (stepT ((Icc 4 g).biUnion Jf) S T) -
        statE (fun i : ℕ => fedge g E0r A0r J i) (fun i : ℕ => eedge B eps E0r i) s e t S) ≤ 0 := by
  have hS2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA := cADisj_of_inv hI hS2
  have he2 := hE0 e (mem_sdiff.1 he).1
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  have he1 : 1 ≤ eedge B eps E0r t := le_trans hp.heps (eedge_ge hp.hE ht0 ht3 (by linarith [hp.heps]))
  have hKt := Kthr_ge (g := g) hp.hC
  have hthr : ∀ T ∈ Xe S e, |((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) -
      fthreat g E0r A0r J t| ≤ ((g : ℝ) + 7) * eedge B eps E0r t := by
    intro T hT
    have hTA := (mem_filter.1 hT).1
    exact threat_traj Jf E0 hI hCA hA3 hAE hsize htr.1 hTA
      (fun j hj => htr.2 T hTA j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega))
      ((hcr.1 T hTA).trans (eedge_ge hp.hE ht0 ht3 (by linarith [hp.heps]))) he1
  have hpE : E0r * pt E0r t = E0r - 3 * t := by
    unfold pt; field_simp [hp.hE.ne']
  have ha : |3 * (S.A.card : ℝ) - E0r * pt E0r t * fedge g E0r A0r J t| ≤
      E0r * pt E0r t * eedge B eps E0r t := by
    have := three_a_bound E0 S hE0 hA3 (tEdges_subset_uncov hI hAE) htr.1
    rwa [hU, ← hpE] at this
  have hD18 : 18 ≤ E0r * Pmin := by
    have := hp.hD; have : (0 : ℝ) ≤ g := Nat.cast_nonneg _; linarith
  obtain ⟨h1, h2⟩ := edge_drift_traj ((Icc 4 g).biUnion Jf) S he2 hS2 hp.hE hp.hA hp.hC hp.hJ0
    hp.hJ (t := (t : ℝ)) ht0 htE hp.hPm hPP hp.heps hp.hef hp.hAE hD18
    (by positivity) hp.hBe (htr.1 e he) hthr ha
  have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  unfold statE
  simp only [hc]
  rcases hs with rfl | rfl
  · refine le_trans (le_of_eq (sum_congr rfl fun T _ => ?_)) h1; ring
  · refine le_trans (le_of_eq (sum_congr rfl fun T _ => ?_)) h2; ring

/-- **Condition (A) for the configuration statistics at a good state.** -/
theorem cfg_good_drift (Jf : ℕ → Finset (Finset (Finset V))) {g B : ℕ}
    {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (E0 : Finset (Finset V)) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) {S : PState V}
    (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (hU : ((uncov E0 S).card : ℝ) = E0r - 3 * t)
    (htr : OnTraj Jf E0 g B E0r A0r eps J t S) (hcr : CrudeA Jf g E0r A0r C eps Wn S)
    {T : Finset V} (hTA : T ∈ S.A) {j c : ℕ} (hj : j ∈ Icc 4 g) (hcj : c + 4 ≤ j)
    {s : ℝ} (hs : s = 1 ∨ s = -1) :
    ∑ Ts ∈ keepT ((Icc 4 g).biUnion Jf) S T,
      (statC (Jf j) (fun i : ℕ => fjc g E0r A0r J j c i)
          (fun i : ℕ => ejc B eps E0r A0r j c i) s T c (t + 1)
          (stepT ((Icc 4 g).biUnion Jf) S Ts) -
        statC (Jf j) (fun i : ℕ => fjc g E0r A0r J j c i)
          (fun i : ℕ => ejc B eps E0r A0r j c i) s T c t S) ≤ 0 := by
  have hS2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA := cADisj_of_inv hI hS2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 ht3 (by linarith [hp.heps])
  have he1 : 1 ≤ eedge B eps E0r t := le_trans hp.heps hee
  have hthr : ∀ T' ∈ S.A, |((threats ((Icc 4 g).biUnion Jf) S T').card : ℝ) -
      fthreat g E0r A0r J t| ≤ ((g : ℝ) + 7) * eedge B eps E0r t := by
    intro T' hT'
    exact threat_traj Jf E0 hI hCA hA3 hAE hsize htr.1 hT'
      (fun j hj => htr.2 T' hT' j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega))
      ((hcr.1 T' hT').trans hee) he1
  have hpE : E0r * pt E0r t = E0r - 3 * t := by
    unfold pt; field_simp [hp.hE.ne']
  have ha : |3 * (S.A.card : ℝ) - E0r * pt E0r t * fedge g E0r A0r J t| ≤
      E0r * pt E0r t * eedge B eps E0r t := by
    have := three_a_bound E0 S hE0 hA3 (tEdges_subset_uncov hI hAE) htr.1
    rwa [hU, ← hpE] at this
  have hjg := (mem_Icc.1 hj).2
  have hZb0 : 0 ≤ 3 * rlow g C * eps * (A0r / E0r) ^ (j - 3 - c) :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)
      (by linarith [hp.heps])) (pow_nonneg (div_pos hp.hA hp.hE).le _)
  obtain ⟨h1, h2⟩ := cfg_drift_traj ((Icc 4 g).biUnion Jf) (Jf j) hCA hS2 hTA hcj
    (hsize j hj) hp.hE hp.hA hp.hC hp.hJ0 hp.hJ hjg (t := (t : ℝ)) ht0 htE hp.hPm hPP
    hp.heps hp.hef hp.hAE hp.hD hp.hEeps (by positivity) hp.hWn0 hp.hWn
    hZb0
    le_rfl hp.hB1 (hp.hBc j hj c hcj) (htr.2 T hTA j hj c hcj)
    (fun hc1 => htr.2 T hTA j hj (c - 1) (by omega)) hthr (hcr.2.1 T hTA j hj c hcj)
    (fun hc1 => hcr.2.2 T hTA j hj c hc1 hcj) ha
  have hc : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  unfold statC
  simp only [hc]
  rcases hs with rfl | rfl
  · refine le_trans (le_of_eq (sum_congr rfl fun T _ => ?_)) h1; ring
  · refine le_trans (le_of_eq (sum_congr rfl fun T _ => ?_)) h2; ring

end KSSS.Process
