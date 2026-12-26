/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessGood

/-!
# §8: condition (B) at the good states of the process

The expected absolute one-step change of a tracked statistic, in the state-level form used by
`edge_exit` / `cfg_exit` (`hexp`), with explicit time-independent constants:

* **`edge_exp_good`**: `Σ_{T ∈ 𝒳_e} |𝒯_T ∖ 𝒳_e| ≤ s_edge |𝒜|`,
  `s_edge = 27 (K_thr + (g+7)/2) (A0/E0)/E0` (the paper's `O(n^{−1})`);
* `gain_loss_le`: `gain + loss ≤ (j−2−c) |𝔛_{T,j,c−1}| + (j−3−c) |𝔛_{T,j,c}| (F_thr + K e + 1)`;
* **`cfg_exp_good`**: `gain + loss ≤ s_{j,c} |𝒜|`,
  `s_{j,c} = (2(j−2−c) + 6(j−3−c)(K_thr + (g+7)/2 + 1/2)) (K_1 + 3/2) (A0/E0)^{j−3−c} / (E0 p_min³ e^{−g²C})`
  (the paper's `O(n^{j−5−c+O(β)})`).
-/

@[expose] public section

namespace KSSS.Process

open Finset KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- `s_edge`. -/
noncomputable def sxEdge (g : ℕ) (C E0 A0 : ℝ) : ℝ :=
  27 * (Kthr g C + ((g : ℝ) + 7) / 2) * (A0 / E0) / E0

/-- `s_{j,c}`. -/
noncomputable def sxCfg (g : ℕ) (C E0 A0 Pmin : ℝ) (j c : ℕ) : ℝ :=
  (2 * ((j - 2 - c : ℕ) : ℝ) + 6 * ((j - 3 - c : ℕ) : ℝ) * (Kthr g C + ((g : ℝ) + 7) / 2 + 1 / 2)) *
    ((Kone g C + 3 / 2) * (A0 / E0) ^ (j - 3 - c)) / (E0 * Pmin ^ 3 * rlow g C)

/-! ### Plain-variable arithmetic -/

theorem arith_sx_edge {Sm X f e Fth K Kt a P E0 D Asz : ℝ} (hSm : Sm ≤ X * (Fth + K * e))
    (hX : X ≤ f + e) (hFK : 0 ≤ Fth + K * e) (he0 : 0 ≤ e) (hef : 2 * e ≤ f) (hF : Fth ≤ Kt * f)
    (hK : 0 ≤ K) (hKt : 0 ≤ Kt) (hA : D * f - D * e ≤ 3 * Asz) (hf3 : f ≤ 3 * a * P)
    (hD : D = E0 * P) (hE : 0 < E0) (hP : 0 < P) (ha : 0 < a) :
    Sm ≤ 27 * (Kt + K / 2) * a / E0 * Asz := by
  set Q := Kt + K / 2 with hQ
  have hQ0 : 0 ≤ Q := by positivity
  have hf0 : 0 ≤ f := by linarith
  have h1 : Fth + K * e ≤ Q * f := by
    have : K * e ≤ K * (f / 2) := mul_le_mul_of_nonneg_left (by linarith) hK
    rw [hQ]; nlinarith
  have h2 : Sm ≤ 3 / 2 * f * (Q * f) := by
    calc Sm ≤ X * (Fth + K * e) := hSm
      _ ≤ (f + e) * (Fth + K * e) := mul_le_mul_of_nonneg_right hX hFK
      _ ≤ (3 / 2 * f) * (Fth + K * e) := mul_le_mul_of_nonneg_right (by linarith) hFK
      _ ≤ 3 / 2 * f * (Q * f) := mul_le_mul_of_nonneg_left h1 (by linarith)
  have hD0 : 0 ≤ D := by rw [hD]; positivity
  have h3 : D * f / 6 ≤ Asz := by
    have : D * e ≤ D * (f / 2) := mul_le_mul_of_nonneg_left (by linarith) hD0
    nlinarith
  have hc0 : 0 ≤ 27 * Q * a / E0 := by positivity
  have h4 : 27 * Q * a / E0 * (D * f / 6) = 9 / 2 * Q * a * P * f := by
    rw [hD]; field_simp; ring
  have h5 : 3 / 2 * f * (Q * f) ≤ 9 / 2 * Q * a * P * f := by
    have : Q * f * f ≤ Q * f * (3 * a * P) := mul_le_mul_of_nonneg_left hf3 (by positivity)
    nlinarith
  calc Sm ≤ 3 / 2 * f * (Q * f) := h2
    _ ≤ 9 / 2 * Q * a * P * f := h5
    _ = 27 * Q * a / E0 * (D * f / 6) := h4.symm
    _ ≤ 27 * Q * a / E0 * Asz := mul_le_mul_of_nonneg_left h3 hc0

theorem arith_sx_cfg {G Lo al be Z Y Fth K e f Q' W a E0 Pm r D Asz : ℝ}
    (hGL : G + Lo ≤ al * Z + Y * be * (Fth + K * e + 1)) (hal : 0 ≤ al) (hbe : 0 ≤ be)
    (hZ : Z ≤ W * a) (hY : Y ≤ W) (hW : 0 ≤ W) (hFK : Fth + K * e + 1 ≤ Q' * f)
    (hFK0 : 0 ≤ Fth + K * e + 1) (hQ' : 0 ≤ Q') (hf : 0 ≤ f) (hA : D * f / 6 ≤ Asz)
    (hDf : 3 * a * (E0 * Pm ^ 3 * r) ≤ D * f) (hDk : E0 * Pm ^ 3 * r ≤ D)
    (hk : 0 < E0 * Pm ^ 3 * r) :
    G + Lo ≤ (2 * al + 6 * be * Q') * W / (E0 * Pm ^ 3 * r) * Asz := by
  set k := E0 * Pm ^ 3 * r with hk'
  have h1 : al * Z ≤ al * (W * a) := mul_le_mul_of_nonneg_left hZ hal
  have h2 : Y * be * (Fth + K * e + 1) ≤ W * be * (Q' * f) := by
    calc Y * be * (Fth + K * e + 1) ≤ W * be * (Fth + K * e + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hY hbe) hFK0
      _ ≤ W * be * (Q' * f) := mul_le_mul_of_nonneg_left hFK (by positivity)
  have hc0 : 0 ≤ (2 * al + 6 * be * Q') * W / k := by positivity
  have h3 : (2 * al + 6 * be * Q') * W / k * (D * f / 6) =
      al * W * (D * f / k) / 3 + be * Q' * W * f * (D / k) := by
    field_simp; ring
  have h4 : 3 * a ≤ D * f / k := by rw [le_div_iff₀ hk]; linarith
  have h5 : 1 ≤ D / k := by rw [le_div_iff₀ hk]; linarith
  have h6 : al * (W * a) ≤ al * W * (D * f / k) / 3 := by
    have := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ al * W)
    nlinarith
  have h7 : W * be * (Q' * f) ≤ be * Q' * W * f * (D / k) := by
    have := mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ be * Q' * W * f)
    nlinarith
  calc G + Lo ≤ al * Z + Y * be * (Fth + K * e + 1) := hGL
    _ ≤ al * W * (D * f / k) / 3 + be * Q' * W * f * (D / k) := by linarith
    _ = (2 * al + 6 * be * Q') * W / k * (D * f / 6) := h3.symm
    _ ≤ (2 * al + 6 * be * Q') * W / k * Asz := mul_le_mul_of_nonneg_left hA hc0

/-! ### Condition (B) for edges -/

set_option maxHeartbeats 1600000 in
/-- **Condition (B) for the edge statistics at a good state.** -/
theorem edge_exp_good (Jf : ℕ → Finset (Finset (Finset V))) {g B : ℕ}
    {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (E0 : Finset (Finset V)) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) {S : PState V}
    (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (hU : ((uncov E0 S).card : ℝ) = E0r - 3 * t)
    (htr : OnTraj Jf E0 g B E0r A0r eps J t S) (hcr : CrudeA Jf g E0r A0r C eps Wn S)
    {e : Finset V} (he : e ∈ uncov E0 S) :
    ∑ T ∈ Xe S e, ((threats ((Icc 4 g).biUnion Jf) S T \ Xe S e).card : ℝ) ≤
      sxEdge g C E0r A0r * S.A.card := by
  have hS2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA := cADisj_of_inv hI hS2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 ht3 (by linarith [hp.heps])
  have he1 : 1 ≤ eedge B eps E0r t := le_trans hp.heps hee
  have hthr : ∀ T ∈ S.A, |((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) -
      fthreat g E0r A0r J t| ≤ ((g : ℝ) + 7) * eedge B eps E0r t := by
    intro T hTA
    exact threat_traj Jf E0 hI hCA hA3 hAE hsize htr.1 hTA
      (fun j hj => htr.2 T hTA j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega))
      ((hcr.1 T hTA).trans hee) he1
  have hpE : E0r * pt E0r t = E0r - 3 * t := by
    unfold pt; field_simp [hp.hE.ne']
  have ha : |3 * (S.A.card : ℝ) - E0r * pt E0r t * fedge g E0r A0r J t| ≤
      E0r * pt E0r t * eedge B eps E0r t := by
    have := three_a_bound E0 S hE0 hA3 (tEdges_subset_uncov hI hAE) htr.1
    rwa [hU, ← hpE] at this
  have hP : 0 < pt E0r t := pt_pos hp.hE ht3
  have hP1 : pt E0r t ≤ 1 := pt_le_one hp.hE ht0
  have ha' : 0 < A0r / E0r := div_pos hp.hA hp.hE
  have hrr : rlow g C ≤ Real.exp (-rho g A0r J t) :=
    exp_neg_rho_ge hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3.le
  have hr1 : Real.exp (-rho g A0r J t) ≤ 1 := exp_neg_rho_le hp.hA hp.hJ0 ht0
  have hfe_eq := fedge_eq (g := g) (E0 := E0r) (A0 := A0r) (J := J) t
  have hef' : 2 * eedge B eps E0r t ≤ fedge g E0r A0r J t := by
    rw [show eedge B eps E0r t = eps / pt E0r t ^ B from rfl, hfe_eq]
    exact ratio_ef ha' hp.hPm hPP hrr (Real.exp_pos _) hp.hef
  have hthr_le := fthreat_le hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3
  have hge := fedge_le_fthreat hp.hE hp.hA hp.hJ0 ht0 ht3.le
  have hf3 : fedge g E0r A0r J t ≤ 3 * (A0r / E0r) * pt E0r t := by
    rw [hfe_eq]
    have : pt E0r t ^ 2 * Real.exp (-rho g A0r J t) ≤ pt E0r t := by
      have h1 : pt E0r t ^ 2 ≤ pt E0r t := by nlinarith
      calc pt E0r t ^ 2 * Real.exp (-rho g A0r J t) ≤ pt E0r t ^ 2 * 1 :=
            mul_le_mul_of_nonneg_left hr1 (by positivity)
        _ ≤ pt E0r t := by linarith
    calc 3 * (A0r / E0r) * pt E0r t ^ 2 * Real.exp (-rho g A0r J t) =
        3 * (A0r / E0r) * (pt E0r t ^ 2 * Real.exp (-rho g A0r J t)) := by ring
      _ ≤ 3 * (A0r / E0r) * pt E0r t := mul_le_mul_of_nonneg_left this (by positivity)
  have hKt := Kthr_ge (g := g) hp.hC
  have hXe : ((Xe S e).card : ℝ) ≤ fedge g E0r A0r J t + eedge B eps E0r t := by
    have := (abs_le.1 (htr.1 e he)).2; linarith
  have hsum : ∑ T ∈ Xe S e, ((threats ((Icc 4 g).biUnion Jf) S T \ Xe S e).card : ℝ) ≤
      ((Xe S e).card : ℝ) * (fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t) := by
    calc _ ≤ ∑ _T ∈ Xe S e, (fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t) := by
          refine sum_le_sum fun T hT => ?_
          have h1 : ((threats ((Icc 4 g).biUnion Jf) S T \ Xe S e).card : ℝ) ≤
              (threats ((Icc 4 g).biUnion Jf) S T).card := by
            exact_mod_cast card_le_card sdiff_subset
          have h2 := (abs_le.1 (hthr T (mem_filter.1 hT).1)).2
          linarith
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hFK0 : 0 ≤ fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t := by
    have : 0 ≤ fedge g E0r A0r J t := fedge_nonneg hp.hE hp.hA t
    have : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    nlinarith
  have hA' : E0r * pt E0r t * fedge g E0r A0r J t - E0r * pt E0r t * eedge B eps E0r t ≤
      3 * (S.A.card : ℝ) := by
    have := (abs_le.1 ha).1; linarith
  have hthr_le' : fthreat g E0r A0r J t ≤ Kthr g C * fedge g E0r A0r J t := hthr_le
  have h := arith_sx_edge hsum hXe hFK0 (by linarith) hef' hthr_le' (by positivity)
    (by linarith) hA' hf3 rfl hp.hE hP ha'
  unfold sxEdge
  exact h

/-! ### Condition (B) for configurations -/

/-- The gain and loss terms of a configuration statistic, in terms of the counts. -/
theorem gain_loss_le (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T : Finset V} (hTA : T ∈ S.A) {j c : ℕ} (hcj : c + 4 ≤ j)
    (hF : ∀ E ∈ F, E.card = j - 2) {Fth K e : ℝ}
    (hthr : ∀ T' ∈ S.A, ((threats 𝔍 S T').card : ℝ) ≤ Fth + K * e) :
    gainTot 𝔍 F S T c + lossTot 𝔍 F S T c ≤
      ((j - 2 - c : ℕ) : ℝ) * (if 1 ≤ c then ((XT F S T (c - 1)).card : ℝ) else 0) +
        ((XT F S T c).card : ℝ) * ((j - 3 - c : ℕ) : ℝ) * (Fth + K * e + 1) := by
  have hG : gainTot 𝔍 F S T c ≤
      ((j - 2 - c : ℕ) : ℝ) * (if 1 ≤ c then ((XT F S T (c - 1)).card : ℝ) else 0) := by
    unfold gainTot
    split_ifs with hc
    · calc ∑ E ∈ XT F S T (c - 1), (((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card)
          ≤ ∑ _E ∈ XT F S T (c - 1), ((j - 2 - c : ℕ) : ℝ) := by
            refine sum_le_sum fun E hE => ?_
            have h1' := card_freeA F hCA hE
            rw [hF E (mem_filter.1 hE).1] at h1'
            have h2' : (freeA S E).card = (j - 2 - c) + 1 := by omega
            rw [h2']
            push_cast
            linarith [(Nat.cast_nonneg _ : (0 : ℝ) ≤ (badSet 𝔍 S T E).card)]
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    · rw [mul_zero]
  have hL : lossTot 𝔍 F S T c ≤
      ((XT F S T c).card : ℝ) * ((j - 3 - c : ℕ) : ℝ) * (Fth + K * e + 1) := by
    unfold lossTot
    calc ∑ E ∈ XT F S T c, ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ)
        ≤ ∑ _E ∈ XT F S T c, ((j - 3 - c : ℕ) : ℝ) * (Fth + K * e + 1) := by
          refine sum_le_sum fun E hE => ?_
          have hTE : T ∈ E := (mem_filter.1 hE).2.1
          have hTf : T ∈ freeA S E := mem_freeA.2 ⟨hTE, hTA⟩
          have h1' := card_freeA F hCA hE
          rw [hF E (mem_filter.1 hE).1] at h1'
          have hW : ((freeA S E).erase T).card = j - 3 - c := by
            rw [card_erase_of_mem hTf]; omega
          have hup : ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) ≤
              ((∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card + 1) : ℕ) : ℝ) := by
            exact_mod_cast loss_le 𝔍 S T E
          push_cast at hup
          calc ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ)
              ≤ ∑ T' ∈ (freeA S E).erase T, (((threats 𝔍 S T').card : ℝ) + 1) := hup
            _ ≤ ∑ _T' ∈ (freeA S E).erase T, (Fth + K * e + 1) := by
                refine sum_le_sum fun T' hT' => ?_
                have := hthr T' (mem_freeA.1 (mem_erase.1 hT').2).2
                linarith
            _ = _ := by rw [sum_const, nsmul_eq_mul, hW]
      _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
  linarith

set_option maxHeartbeats 1600000 in
/-- **Condition (B) for the configuration statistics at a good state.** -/
theorem cfg_exp_good (Jf : ℕ → Finset (Finset (Finset V))) {g B : ℕ}
    {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (E0 : Finset (Finset V)) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2) {S : PState V}
    (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (hU : ((uncov E0 S).card : ℝ) = E0r - 3 * t)
    (htr : OnTraj Jf E0 g B E0r A0r eps J t S) (hcr : CrudeA Jf g E0r A0r C eps Wn S)
    {T : Finset V} (hTA : T ∈ S.A) {j c : ℕ} (hj : j ∈ Icc 4 g) (hcj : c + 4 ≤ j) :
    gainTot ((Icc 4 g).biUnion Jf) (Jf j) S T c + lossTot ((Icc 4 g).biUnion Jf) (Jf j) S T c ≤
      sxCfg g C E0r A0r Pmin j c * S.A.card := by
  have hS2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA := cADisj_of_inv hI hS2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  have hjg := (mem_Icc.1 hj).2
  have hA0 := hp.hA
  have hE0r := hp.hE
  have hPm0 := hp.hPm
  have hC0 := hp.hC
  have heps0 : (0 : ℝ) ≤ eps := by linarith [hp.heps]
  have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 ht3 (by linarith [hp.heps])
  have he1 : 1 ≤ eedge B eps E0r t := le_trans hp.heps hee
  have hthr : ∀ T ∈ S.A, |((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) -
      fthreat g E0r A0r J t| ≤ ((g : ℝ) + 7) * eedge B eps E0r t := by
    intro T hTA
    exact threat_traj Jf E0 hI hCA hA3 hAE hsize htr.1 hTA
      (fun j hj => htr.2 T hTA j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega))
      ((hcr.1 T hTA).trans hee) he1
  have hpE : E0r * pt E0r t = E0r - 3 * t := by
    unfold pt; field_simp [hp.hE.ne']
  have ha : |3 * (S.A.card : ℝ) - E0r * pt E0r t * fedge g E0r A0r J t| ≤
      E0r * pt E0r t * eedge B eps E0r t := by
    have := three_a_bound E0 S hE0 hA3 (tEdges_subset_uncov hI hAE) htr.1
    rwa [hU, ← hpE] at this
  have hP : 0 < pt E0r t := pt_pos hp.hE ht3
  have hP1 : pt E0r t ≤ 1 := pt_le_one hp.hE ht0
  have hPm1 : Pmin ≤ 1 := hPP.trans hP1
  have ha' : 0 < A0r / E0r := div_pos hp.hA hp.hE
  have hrr : rlow g C ≤ Real.exp (-rho g A0r J t) :=
    exp_neg_rho_ge hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3.le
  have hr1 : Real.exp (-rho g A0r J t) ≤ 1 := exp_neg_rho_le hp.hA hp.hJ0 ht0
  have hr0 : 0 < rlow g C := Real.exp_pos _
  have hrl1 : rlow g C ≤ 1 := hrr.trans hr1
  have hfe_eq := fedge_eq (g := g) (E0 := E0r) (A0 := A0r) (J := J) t
  have hef' : 2 * eedge B eps E0r t ≤ fedge g E0r A0r J t := by
    rw [show eedge B eps E0r t = eps / pt E0r t ^ B from rfl, hfe_eq]
    exact ratio_ef ha' hp.hPm hPP hrr (Real.exp_pos _) hp.hef
  have hthr_le := fthreat_le hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3
  have hKt := Kthr_ge (g := g) hp.hC
  have hK1 : 0 ≤ Kone g C := by unfold Kone; have := hp.hC; positivity
  -- `f_edge ≤ 3a` and `f_edge ≥ 3 a p_min² r0`
  have hP2 : pt E0r t ^ 2 * Real.exp (-rho g A0r J t) ≤ 1 :=
    mul_le_one₀ (pow_le_one₀ hP.le hP1) (Real.exp_pos _).le hr1
  have hf3 : fedge g E0r A0r J t ≤ 3 * (A0r / E0r) := by
    rw [hfe_eq]
    calc 3 * (A0r / E0r) * pt E0r t ^ 2 * Real.exp (-rho g A0r J t) =
        3 * (A0r / E0r) * (pt E0r t ^ 2 * Real.exp (-rho g A0r J t)) := by ring
      _ ≤ 3 * (A0r / E0r) * 1 := mul_le_mul_of_nonneg_left hP2 (by positivity)
      _ = 3 * (A0r / E0r) := mul_one _
  have hflo : 3 * (A0r / E0r) * (Pmin ^ 2 * rlow g C) ≤ fedge g E0r A0r J t := by
    rw [hfe_eq]
    have h1 : Pmin ^ 2 ≤ pt E0r t ^ 2 := pow_le_pow_left₀ hp.hPm.le hPP 2
    have h2 : Pmin ^ 2 * rlow g C ≤ pt E0r t ^ 2 * Real.exp (-rho g A0r J t) :=
      mul_le_mul h1 hrr hr0.le (by positivity)
    calc 3 * (A0r / E0r) * (Pmin ^ 2 * rlow g C) ≤
        3 * (A0r / E0r) * (pt E0r t ^ 2 * Real.exp (-rho g A0r J t)) :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = _ := by ring
  have hf0 : 0 ≤ fedge g E0r A0r J t := by linarith
  -- `e_edge ≤ (3/2) a`
  have hee32 : eedge B eps E0r t ≤ 3 / 2 * (A0r / E0r) := by linarith
  have hm1 : 1 ≤ (j - 3 - c) := by omega
  -- `|𝔛_{T,j,c}| ≤ (K1 + 3/2) a^(j - 3 - c)`
  have hey : ejc B eps E0r A0r j c t ≤ 3 / 2 * (A0r / E0r) ^ (j - 3 - c) := by
    have e1 : ejc B eps E0r A0r j c t =
        eedge B eps E0r t * (pt E0r t ^ 2 * (A0r / E0r)) ^ ((j - 3 - c) - 1) := by
      unfold ejc; rw [show j - 4 - c = (j - 3 - c) - 1 by omega, mul_div_assoc]
    have h1 : (pt E0r t ^ 2 * (A0r / E0r)) ^ ((j - 3 - c) - 1) ≤ (A0r / E0r) ^ ((j - 3 - c) - 1) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : pt E0r t ^ 2 ≤ 1 := pow_le_one₀ hP.le hP1
      nlinarith
    rw [e1]
    calc eedge B eps E0r t * (pt E0r t ^ 2 * (A0r / E0r)) ^ ((j - 3 - c) - 1)
        ≤ 3 / 2 * (A0r / E0r) * (A0r / E0r) ^ ((j - 3 - c) - 1) :=
          mul_le_mul hee32 h1 (by positivity) (by positivity)
      _ = 3 / 2 * (A0r / E0r) ^ (j - 3 - c) := by
          rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hm1]
  have hfy : fjc g E0r A0r J j c t ≤ Kone g C * (A0r / E0r) ^ (j - 3 - c) := by
    have h := fjc_le hp.hE hp.hA hp.hC hp.hJ0 hp.hJ hcj hjg ht0 ht3.le
    have h1 : pt E0r t ^ (3 * (j - 3 - c)) ≤ 1 := pow_le_one₀ hP.le hP1
    calc fjc g E0r A0r J j c t ≤ 2 ^ g * (g : ℝ) * C * (A0r / E0r) ^ (j - 3 - c) * pt E0r t ^ (3 * (j - 3 - c)) := h
      _ ≤ 2 ^ g * (g : ℝ) * C * (A0r / E0r) ^ (j - 3 - c) * 1 :=
          mul_le_mul_of_nonneg_left h1 (by have := hp.hC; positivity)
      _ = Kone g C * (A0r / E0r) ^ (j - 3 - c) := by unfold Kone; ring
  have hY : ((XT (Jf j) S T c).card : ℝ) ≤ (Kone g C + 3 / 2) * (A0r / E0r) ^ (j - 3 - c) := by
    have := (abs_le.1 (htr.2 T hTA j hj c hcj)).2
    linarith
  -- `|𝔛_{T,j,c−1}| ≤ (K1 + 3/2) a^{(j - 3 - c)+1}`
  have hZ : (if 1 ≤ c then ((XT (Jf j) S T (c - 1)).card : ℝ) else 0) ≤
      (Kone g C + 3 / 2) * (A0r / E0r) ^ (j - 3 - c) * (A0r / E0r) := by
    split_ifs with hc
    · have h0 := (abs_le.1 (htr.2 T hTA j hj (c - 1) (by omega))).2
      have hez : ejc B eps E0r A0r j (c - 1) t ≤ 3 / 2 * (A0r / E0r) ^ (j - 3 - c) * (A0r / E0r) := by
        rw [ejc_pred hc hcj]
        have h1 : pt E0r t ^ 2 * A0r / E0r ≤ A0r / E0r := by
          rw [mul_div_assoc]
          have : pt E0r t ^ 2 ≤ 1 := pow_le_one₀ hP.le hP1
          nlinarith
        have hey0 : 0 ≤ ejc B eps E0r A0r j c t := by
          unfold ejc eedge; have := hp.heps; positivity
        exact mul_le_mul hey h1 (by positivity) (by positivity)
      have hfz : fjc g E0r A0r J j (c - 1) t ≤ Kone g C * (A0r / E0r) ^ (j - 3 - c) * (A0r / E0r) := by
        have h := fjc_le (c := c - 1) hp.hE hp.hA hp.hC hp.hJ0 hp.hJ (by omega) hjg ht0 ht3.le
        rw [show j - 3 - (c - 1) = (j - 3 - c) + 1 by omega] at h
        have h1 : pt E0r t ^ (3 * ((j - 3 - c) + 1)) ≤ 1 := pow_le_one₀ hP.le hP1
        calc fjc g E0r A0r J j (c - 1) t ≤
            2 ^ g * (g : ℝ) * C * (A0r / E0r) ^ ((j - 3 - c) + 1) * pt E0r t ^ (3 * ((j - 3 - c) + 1)) := h
          _ ≤ 2 ^ g * (g : ℝ) * C * (A0r / E0r) ^ ((j - 3 - c) + 1) * 1 :=
              mul_le_mul_of_nonneg_left h1 (by have := hp.hC; positivity)
          _ = Kone g C * (A0r / E0r) ^ (j - 3 - c) * (A0r / E0r) := by unfold Kone; ring
      linarith
    · positivity
  -- the gain/loss bound
  have hthr' : ∀ T' ∈ S.A, ((threats ((Icc 4 g).biUnion Jf) S T').card : ℝ) ≤
      fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t :=
    fun T' hT' => by have := (abs_le.1 (hthr T' hT')).2; linarith
  have hGL := gain_loss_le ((Icc 4 g).biUnion Jf) (Jf j) hCA hTA hcj (hsize j hj) hthr'
  have hFK : fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t + 1 ≤
      (Kthr g C + ((g : ℝ) + 7) / 2 + 1 / 2) * fedge g E0r A0r J t := by
    have h1 : ((g : ℝ) + 7) * eedge B eps E0r t ≤ ((g : ℝ) + 7) * (fedge g E0r A0r J t / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : fthreat g E0r A0r J t ≤ Kthr g C * fedge g E0r A0r J t := hthr_le
    linarith
  have hFK0 : 0 ≤ fthreat g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t + 1 := by
    have := fedge_le_fthreat (g := g) (J := J) hp.hE hp.hA hp.hJ0 ht0 ht3.le
    have : (0 : ℝ) ≤ ((g : ℝ) + 7) * eedge B eps E0r t := by positivity
    linarith
  have hA6 : E0r * pt E0r t * fedge g E0r A0r J t / 6 ≤ (S.A.card : ℝ) := by
    have h1 := (abs_le.1 ha).1
    have h2 : E0r * pt E0r t * eedge B eps E0r t ≤ E0r * pt E0r t * (fedge g E0r A0r J t / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have := hp.hE; positivity)
    linarith
  have hk : 0 < E0r * Pmin ^ 3 * rlow g C := by have := hp.hE; have := hp.hPm; positivity
  have hDf : 3 * (A0r / E0r) * (E0r * Pmin ^ 3 * rlow g C) ≤
      E0r * pt E0r t * fedge g E0r A0r J t := by
    have h1 : E0r * Pmin ≤ E0r * pt E0r t := mul_le_mul_of_nonneg_left hPP hp.hE.le
    have h2 := mul_le_mul h1 hflo (by positivity) (by have := hp.hE; positivity)
    calc 3 * (A0r / E0r) * (E0r * Pmin ^ 3 * rlow g C) =
        E0r * Pmin * (3 * (A0r / E0r) * (Pmin ^ 2 * rlow g C)) := by ring
      _ ≤ _ := h2
  have hDk : E0r * Pmin ^ 3 * rlow g C ≤ E0r * pt E0r t := by
    have h1 : Pmin ^ 3 * rlow g C ≤ Pmin := by
      have h2 : Pmin ^ 2 ≤ 1 := pow_le_one₀ hp.hPm.le hPm1
      calc Pmin ^ 3 * rlow g C ≤ Pmin ^ 3 * 1 :=
            mul_le_mul_of_nonneg_left hrl1 (by positivity)
        _ = Pmin * Pmin ^ 2 := by ring
        _ ≤ Pmin * 1 := mul_le_mul_of_nonneg_left h2 hPm0.le
        _ = Pmin := mul_one _
    have := mul_le_mul_of_nonneg_left (h1.trans hPP) hp.hE.le
    calc E0r * Pmin ^ 3 * rlow g C = E0r * (Pmin ^ 3 * rlow g C) := by ring
      _ ≤ _ := this
  have h := arith_sx_cfg hGL (Nat.cast_nonneg _) (Nat.cast_nonneg _) hZ hY
    (by positivity) hFK hFK0 (by positivity) hf0 hA6 hDf hDk hk
  unfold sxCfg
  exact h

end KSSS.Process
