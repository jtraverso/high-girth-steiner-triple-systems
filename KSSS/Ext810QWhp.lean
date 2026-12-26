/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QState

/-!
# §8.4, Prop. 8.10(2): the good event and the probabilistic core

* `CrudeQ`: the crude bounds used by Prop. 8.10(2): for all distinct available `T, T'`,
  `|cfgThr T ∩ cfgThr T'| ≤ W` (this covers the pairs sharing an edge `xu`, issue 48), and one choice
  `T* ⊉ e` threatens `eu` for at most `Z` vertices `u ∈ Y_Q` (the paper's `Z̃_{e,T*}`);
* `statQ`, `GoodQ`;
* **`ext2_state`**: (A), (B), (C) at a good state;
* **`ext2_whp`**: if the conclusion of Theorem 8.4 and `CrudeQ` hold up to `L`, then
  `||Y_Q(t)| − |U| p(t)^{|V(Q)|} e^{−|Q|ρ(t)}| ≤ e₀/p(t)^K` for every `t` with `3t ≤ (1 − p_min)|E|`
  and `Q ⊆ E(t)`, except with probability `2(L+1) exp(−λ²/(4C(λ + 2Ls)))`, `λ = e₀/2`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- The crude bounds of Prop. 8.10(2). -/
def CrudeQ (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (U : Finset V) (W Z : ℝ)
    (S : PState V) : Prop :=
  (∀ T ∈ S.A, ∀ T' ∈ S.A, T ≠ T' → ((cfgThr 𝔍 S T ∩ cfgThr 𝔍 S T').card : ℝ) ≤ W) ∧
  (∀ e ∈ Q, ∀ T ∈ S.A, ¬ e ⊆ T →
    (((YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e))).card : ℝ) ≤ Z)

/-- The statistic `s(|Y_Q| − |U|φ(t)) − e₀/p(t)^K`. -/
noncomputable def statQ (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 Q : Finset (Finset V))
    (g : ℕ) (U : Finset V) (e0 s : ℝ) (K t : ℕ) (S : PState V) : ℝ :=
  s * (((YQ Q U S).card : ℝ) - U.card * phiQ g (vset Q).card Q.card E0.card A0.card
    (fun j => ((Jf j).card : ℝ)) t) - e0 / pt E0.card t ^ K

/-- The good event for `Y_Q` (the paper's `t < τ̃_stop`, with `Q ⊆ E(t)`). -/
def GoodQ (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 Q : Finset (Finset V)) (g : ℕ)
    (δ h pmin e0 : ℝ) (K : ℕ) (W Z : ℝ) (U : Finset V) (t : ℕ) (S : PState V) : Prop :=
  ConclAt Jf E0 A0 g δ h t S ∧ (uncov E0 S).card + 3 * t = E0.card ∧
    Inv ((Icc 4 g).biUnion Jf) S ∧ S.A ⊆ A0 ∧ 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card ∧
    Q ⊆ uncov E0 S ∧
    |((YQ Q U S).card : ℝ) - U.card * phiQ g (vset Q).card Q.card E0.card A0.card
      (fun j => ((Jf j).card : ℝ)) t| ≤ e0 / pt E0.card t ^ K ∧
    CrudeQ ((Icc 4 g).biUnion Jf) Q U W Z S

theorem rho_zero' {g : ℕ} {A0 : ℝ} {J : ℕ → ℝ} : rho g A0 J 0 = 0 := by
  unfold rho
  refine sum_eq_zero fun j hj => ?_
  have hj4 := (mem_Icc.1 hj).1
  rw [zero_pow (by omega)]; ring

theorem phiQ_zero {g m : ℕ} {q E0 A0 : ℝ} {J : ℕ → ℝ} (hE : E0 ≠ 0) :
    phiQ g m q E0 A0 J ((0 : ℕ) : ℝ) = 1 := by
  unfold phiQ
  rw [pt_zero hE, Nat.cast_zero, rho_zero']; simp

/-- The steps keeping `Q` uncovered are the choices outside `𝒳_Q`. -/
theorem filter_uncov_eq (𝔍 : Finset (Finset (Finset V))) {E0 Q : Finset (Finset V)} {S : PState V}
    (hQ2 : ∀ e ∈ Q, e.card = 2) (hQE : Q ⊆ uncov E0 S) :
    S.A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 S T)) = S.A \ XQ Q S := by
  ext T
  simp only [mem_filter, mem_sdiff, XQ, not_and, not_exists]
  constructor
  · rintro ⟨hT, hsub⟩
    exact ⟨hT, fun _ e he heT => (mem_uncov_stepT 𝔍 E0 S (hQ2 e he) (hQE he)).1 (hsub he) heT⟩
  · rintro ⟨hT, hno⟩
    exact ⟨hT, fun e he => (mem_uncov_stepT 𝔍 E0 S (hQ2 e he) (hQE he)).2 (hno hT e he)⟩

set_option maxHeartbeats 8000000 in
/-- **(A), (B), (C) for `Y_Q` at a good state.** -/
theorem ext2_state (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 Q : Finset (Finset V)) {g : ℕ}
    {δ h pmin e0 W Z C : ℝ} {K : ℕ} (U : Finset V)
    (hE2 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hQ2 : ∀ e ∈ Q, e.card = 2)
    (hlin : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1)
    (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hpmin : 0 < pmin) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (h0 : 0 ≤ h) (hW0 : 0 ≤ W) (hC : 0 ≤ C)
    (hJ : ∀ j ∈ Icc 4 g, ((Jf j).card : ℝ) ≤
      C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    (hK : 20 * cQ g (vset Q).card Q.card C ≤ K) (hδu : δ * U.card ≤ e0) (he0u : e0 ≤ U.card)
    (hcu : cQ g (vset Q).card Q.card C * U.card ≤ E0.card * pmin * e0)
    (hOv : 20 * U.card * (3 * Q.card + ovQ (vset Q).card Q.card h W) ≤
      K * (pmin ^ 2 * Real.exp (-((g : ℝ) ^ 2 * C)) * (3 * (A0.card : ℝ) / E0.card)) * e0)
    (h15 : 15 * (Q.card : ℝ) ≤ E0.card * pmin) {t : ℕ} {S : PState V}
    (hG : GoodQ Jf E0 A0 Q g δ h pmin e0 K W Z U t S) :
    0 < S.A.card ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT ((Icc 4 g).biUnion Jf) S T)),
      (statQ Jf E0 A0 Q g U e0 s K (t + 1) (stepT ((Icc 4 g).biUnion Jf) S T) -
        statQ Jf E0 A0 Q g U e0 s K t S) ≤ 0) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT ((Icc 4 g).biUnion Jf) S T)),
      |statQ Jf E0 A0 Q g U e0 s K (t + 1) (stepT ((Icc 4 g).biUnion Jf) S T) -
        statQ Jf E0 A0 Q g U e0 s K t S| ≤
      sbQ U.card (cQ g (vset Q).card Q.card C) K E0.card pmin
        (3 * K * e0 / (E0.card * pmin ^ (K + 1))) * S.A.card) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ T ∈ S.A, Q ⊆ uncov E0 (stepT ((Icc 4 g).biUnion Jf) S T) →
      |statQ Jf E0 A0 Q g U e0 s K (t + 1) (stepT ((Icc 4 g).biUnion Jf) S T) -
        statQ Jf E0 A0 Q g U e0 s K t S| ≤
      CbQ (3 + Q.card * Z) U.card (cQ g (vset Q).card Q.card C) E0.card pmin
        (3 * K * e0 / (E0.card * pmin ^ (K + 1)))) := by
  classical
  obtain ⟨hcl, hU, hinv, hAA, htc, hQE, hYb, hcr⟩ := hG
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set J : ℕ → ℝ := fun j => ((Jf j).card : ℝ) with hJdef
  set m := (vset Q).card with hm
  set q := Q.card with hq
  set c := cQ g m q C with hc
  set E : ℝ := (E0.card : ℝ) with hEdef
  set A0r : ℝ := (A0.card : ℝ) with hA0def
  have hE : (0 : ℝ) < E := by rw [hEdef]; exact_mod_cast hE0
  have hE1 : (1 : ℝ) ≤ E := by rw [hEdef]; exact_mod_cast hE0
  have hA0r : (0 : ℝ) < A0r := by rw [hA0def]; exact_mod_cast hA0
  have hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j := fun j _ => Nat.cast_nonneg _
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hcast : ((t + 1 : ℕ) : ℝ) = (t : ℝ) + 1 := by push_cast; ring
  -- `p(t)`
  set P := pt E t with hPdef
  set P' := pt E ((t + 1 : ℕ) : ℝ) with hP'def
  have hqp : P' = P - 3 / E := pt_succ hE.ne' t
  have hPm' : pmin ≤ P' := by
    rw [hP'def]; unfold pt; rw [le_div_iff₀ hE]; push_cast; linarith
  have hP1 : P ≤ 1 := by rw [hPdef]; unfold pt; rw [div_le_one hE]; linarith
  have hP'0 : 0 < P' := lt_of_lt_of_le hpmin hPm'
  have hPP' : P' ≤ P := by rw [hqp]; have : 0 < 3 / E := by positivity
                           linarith
  have hP0 : 0 < P := lt_of_lt_of_le hP'0 hPP'
  have hPm : pmin ≤ P := hPm'.trans hPP'
  have hEP : E * P / 3 = E / 3 - t := by rw [hPdef]; unfold pt; field_simp
  have h3t : 3 * (t : ℝ) ≤ E := by
    have : 0 ≤ pmin * E := by positivity
    linarith
  have h3t1 : 3 * ((t : ℝ) + 1) ≤ E := by
    have : 0 ≤ pmin * E := by positivity
    linarith
  -- `F`, `F_thr`
  set F := fedge g E A0r J t with hFdef
  set Fth := fthreat g E A0r J t with hFthdef
  have hF : 0 < F := by
    rw [hFdef]; unfold fedge
    exact mul_pos (mul_pos (pow_pos hP0 2) (Real.exp_pos _)) (by positivity)
  set r1 := rhoD g A0r J t with hr1
  have hr10 : 0 ≤ r1 := rhoD_nonneg hA0r hJ0 ht0
  have hr1le : r1 ≤ (g : ℝ) ^ 3 * C / E := rhoD_le hE hA0r hC hJ0 hJ ht0 h3t
  have hΦ : Fth - 3 * F = F * (E * P / 3) * r1 := by
    have h1 : Fth = 3 * F + A0r * qt g E A0r J t * r1 := by
      rw [hFthdef]; unfold fthreat; rw [sum_fjc_last hA0r.ne']
    have h2 := A0_q_eq (g := g) (A0 := A0r) (J := J) hE.ne' (t : ℝ)
    rw [h1, ← h2]; ring
  have hFth : 3 * F ≤ Fth := by
    have : 0 ≤ F * (E * P / 3) * r1 := by positivity
    linarith
  -- sizes
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => hA03 T (hAA hT)
  have h3 := three_card_A_eq E0 hE2 hA3 (fun T hT => hA0E T (hAA hT)) hinv.1
  obtain ⟨hAlo, hAhi⟩ := card_A_near h3 hU hcl.1
  have ha1 : (1 - δ) * F * (E * P / 3) ≤ (S.A.card : ℝ) := by rw [hEP]; linarith
  have ha2 : (S.A.card : ℝ) ≤ (1 + δ) * F * (E * P / 3) := by rw [hEP]; linarith
  have hApos : (0 : ℝ) < S.A.card := lt_of_lt_of_le (by
    have : 0 < 1 - δ := by linarith
    have : 0 < E * P / 3 := by positivity
    positivity) ha1
  -- the filter is `𝒜 ∖ 𝒳_Q`
  have hfilt := filter_uncov_eq 𝔍 hQ2 hQE
  have hXQsub : XQ Q S ⊆ S.A := filter_subset _ _
  have hA' : (((S.A \ XQ Q S).card : ℕ) : ℝ) = S.A.card - (XQ Q S).card := by
    rw [card_sdiff_of_subset hXQsub, Nat.cast_sub (card_le_card hXQsub)]
  have hxq : ((XQ Q S).card : ℝ) ≤ q * (1 + δ) * F := by
    have h1 : ((XQ Q S).card : ℝ) ≤ ∑ e ∈ Q, ((Xe S e).card : ℝ) := by
      exact_mod_cast (card_le_card (XQ_subset Q S)).trans card_biUnion_le
    have h2 : ∑ e ∈ Q, ((Xe S e).card : ℝ) ≤ ∑ _e ∈ Q, (1 + δ) * F :=
      sum_le_sum fun e he => by linarith [(abs_le.1 (hcl.1 e (hQE he))).2]
    rw [sum_const, nsmul_eq_mul] at h2
    linarith
  -- `Y`, `φ`
  set u : ℝ := (U.card : ℝ) with hudef
  set y : ℝ := ((YQ Q U S).card : ℝ) with hydef
  have hyu : y ≤ u := by rw [hydef, hudef]; exact_mod_cast card_filter_le _ _
  set φ := phiQ g m q E A0r J t with hφdef
  set φ' := phiQ g m q E A0r J ((t + 1 : ℕ) : ℝ) with hφ'def
  have hφ0 : 0 ≤ φ := by rw [hφdef]; unfold phiQ; positivity
  have hφ1 : φ ≤ 1 := by
    rw [hφdef]; unfold phiQ
    have h1 : P ^ m ≤ 1 := pow_le_one₀ hP0.le hP1
    have h2 : Real.exp (-((q : ℝ) * rho g A0r J t)) ≤ 1 := by
      rw [Real.exp_le_one_iff]
      have := rho_nonneg' (g := g) hA0r hJ0 ht0
      have : 0 ≤ (q : ℝ) * rho g A0r J t := by positivity
      linarith
    calc P ^ m * Real.exp (-((q : ℝ) * rho g A0r J t)) ≤ 1 * 1 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le zero_le_one
      _ = 1 := by ring
  -- the constant `c`
  set X := 3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C with hX
  have hX0 : 0 ≤ X := by positivity
  have hcX : (X + 1) ^ 2 ≤ c := by
    rw [hc]; unfold cQ; rw [← hX]
    have : 0 ≤ (q : ℝ) * (g : ℝ) ^ 4 * C := by positivity
    linarith
  have hc1 : 1 ≤ c := le_trans (by nlinarith) hcX
  have hXc : X + 1 ≤ c := le_trans (by nlinarith) hcX
  have hqc : (q : ℝ) ≤ c := by
    have : (q : ℝ) ≤ X := by
      have : 0 ≤ 3 * (m : ℝ) + 5 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C := by positivity
      linarith
    linarith
  -- `Λ`
  set Λ := (m : ℝ) * (3 / (E * P)) + q * r1 with hΛdef
  have hEP0 : 0 < E * P := mul_pos hE hP0
  have hqr1 : (q : ℝ) * r1 ≤ (q : ℝ) * (g : ℝ) ^ 3 * C / (E * P) := by
    have h1 : r1 ≤ (g : ℝ) ^ 3 * C / (E * P) := by
      refine hr1le.trans (div_le_div_of_nonneg_left (by positivity) hEP0 ?_)
      exact mul_le_of_le_one_right hE.le hP1
    have := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ q by positivity)
    linarith [this, show (q : ℝ) * ((g : ℝ) ^ 3 * C / (E * P)) =
      (q : ℝ) * (g : ℝ) ^ 3 * C / (E * P) by ring]
  have hΛ0 : 0 ≤ Λ := by
    rw [hΛdef]; exact add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _) hr10)
  have hΛ : Λ ≤ c / (E * P) := by
    have h1 : Λ ≤ (3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C) / (E * P) := by
      rw [hΛdef, add_div, show 3 * (m : ℝ) / (E * P) = (m : ℝ) * (3 / (E * P)) by ring]
      linarith
    refine h1.trans (div_le_div_of_nonneg_right ?_ hEP0.le)
    have : 0 ≤ 6 * (q : ℝ) + q * (g : ℝ) ^ 4 * C := by positivity
    linarith
  have hMr : (m : ℝ) * F + q * (Fth - 3 * F) = F * (E * P / 3) * Λ := by
    rw [hΦ, hΛdef]; first | (field_simp; done) | (field_simp; ring)
  -- `φ'`
  have hstep := phiQ_step (g := g) (J := J) hE hA0r hC hJ0 hJ m (show (0 : ℝ) ≤ q by positivity)
    ht0 h3t1
  rw [← hcast] at hstep
  set D2 := (g : ℝ) ^ 4 * C / E ^ 2 with hD2
  have hD20 : 0 ≤ D2 := by rw [hD2]; positivity
  set err2 := ((m : ℝ) * (3 / (E * P)) + q * (r1 + D2)) ^ 2 + q * D2 with herr2def
  have hφ' : |φ' - φ * (1 - Λ)| ≤ φ * err2 := by
    have e1 : 1 - Λ = 1 - (m : ℝ) * (3 / (E * pt E t)) - q * rhoD g A0r J t := by
      rw [hΛdef, hPdef, hr1]; ring
    rw [e1]; exact hstep
  have hD2le : D2 ≤ (g : ℝ) ^ 4 * C / (E * P) ^ 2 := by
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    exact pow_le_pow_left₀ hEP0.le (mul_le_of_le_one_right hE.le hP1) 2
  have hD2le' : D2 ≤ (g : ℝ) ^ 4 * C / (E * P) := by
    refine div_le_div_of_nonneg_left (by positivity) hEP0 ?_
    rw [sq]; exact mul_le_mul (le_refl E) (hP1.trans hE1) hP0.le hE.le
  have herr20 : 0 ≤ err2 := add_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hD20)
  have herr2 : err2 ≤ c / (E * P) ^ 2 := by
    have h1 : (m : ℝ) * (3 / (E * P)) + q * (r1 + D2) ≤
        (3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) / (E * P) := by
      have k1 : (q : ℝ) * D2 ≤ (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P) := by
        have := mul_le_mul_of_nonneg_left hD2le' (show (0 : ℝ) ≤ q by positivity)
        linarith [show (q : ℝ) * ((g : ℝ) ^ 4 * C / (E * P)) = (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P)
          by ring]
      have e : (3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) / (E * P) =
          (m : ℝ) * (3 / (E * P)) + (q : ℝ) * (g : ℝ) ^ 3 * C / (E * P) +
            (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P) := by ring
      rw [e]
      have : (q : ℝ) * (r1 + D2) = q * r1 + q * D2 := by ring
      linarith
    have h2 : ((m : ℝ) * (3 / (E * P)) + q * (r1 + D2)) ^ 2 ≤
        ((3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) / (E * P)) ^ 2 :=
      pow_le_pow_left₀ (add_nonneg (by positivity) (mul_nonneg (Nat.cast_nonneg _)
        (add_nonneg hr10 hD20))) h1 2
    have h3 : (q : ℝ) * D2 ≤ (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P) ^ 2 := by
      have := mul_le_mul_of_nonneg_left hD2le (show (0 : ℝ) ≤ q by positivity)
      linarith [show (q : ℝ) * ((g : ℝ) ^ 4 * C / (E * P) ^ 2) =
        (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P) ^ 2 by ring]
    have h4 : ((3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) / (E * P)) ^ 2 +
        (q : ℝ) * (g : ℝ) ^ 4 * C / (E * P) ^ 2 =
        ((3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) ^ 2 +
          (q : ℝ) * (g : ℝ) ^ 4 * C) / (E * P) ^ 2 := by
      rw [div_pow, ← add_div]
    have h5 : (3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C) ^ 2 +
        (q : ℝ) * (g : ℝ) ^ 4 * C ≤ c := by
      rw [hc]; unfold cQ
      have k : 3 * (m : ℝ) + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C ≤ X + 1 := by
        have : 0 ≤ 6 * (q : ℝ) := by positivity
        linarith
      have k2 := pow_le_pow_left₀ (by positivity) k 2
      rw [← hX]; linarith
    calc err2 ≤ _ := by rw [herr2def]; linarith
      _ = _ := h4
      _ ≤ c / (E * P) ^ 2 := div_le_div_of_nonneg_right h5 (by positivity)
  -- the rates
  set D := ∑ w ∈ YQ Q U S, (((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S w)).card : ℝ) with hDdef
  set err1 := δ * ((m : ℝ) * F + q * (Fth + 3 * F)) + 3 * q + ovQ m q h W with herr1def
  have hov0 : 0 ≤ ovQ m q h W := by unfold ovQ; positivity
  have herr10 : 0 ≤ err1 := by
    have : 0 ≤ Fth + 3 * F := by linarith
    rw [herr1def]
    exact add_nonneg (add_nonneg (mul_nonneg hδ0 (add_nonneg (mul_nonneg (Nat.cast_nonneg _) hF.le)
      (mul_nonneg (Nat.cast_nonneg _) this))) (by positivity)) hov0
  have hD : |D - y * (F * (E * P / 3) * Λ)| ≤ y * err1 := by
    rw [← hMr, hDdef, hydef]
    have h1 : ∀ w ∈ YQ Q U S, |(((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S w)).card : ℝ) -
        ((m : ℝ) * F + q * (Fth - 3 * F))| ≤ err1 := fun w hw =>
      rate_near hinv hAA hA0E hA3 hQ2 hQE hlin h0 hW0 hcl.2.2.2 hcr.1 hδ0 hcl.1 hcl.2.1 hw
    have e : ∑ w ∈ YQ Q U S, (((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S w)).card : ℝ) -
        ((YQ Q U S).card : ℝ) * ((m : ℝ) * F + q * (Fth - 3 * F)) =
        ∑ w ∈ YQ Q U S, ((((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S w)).card : ℝ) -
          ((m : ℝ) * F + q * (Fth - 3 * F))) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [e]
    calc _ ≤ ∑ w ∈ YQ Q U S, |(((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S w)).card : ℝ) -
          ((m : ℝ) * F + q * (Fth - 3 * F))| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _w ∈ YQ Q U S, err1 := sum_le_sum h1
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have herr1 : err1 ≤ δ * F * c + (3 * q + ovQ m q h W) := by
    have h1 : (m : ℝ) * F + q * (Fth + 3 * F) ≤ F * c := by
      have k1 : Fth + 3 * F = 6 * F + F * (E * P / 3) * r1 := by linarith
      have k2 : F * (E * P / 3) * r1 ≤ F * ((g : ℝ) ^ 3 * C / 3) := by
        have : (E * P / 3) * r1 ≤ (g : ℝ) ^ 3 * C / 3 := by
          have h' : E * P * r1 ≤ (g : ℝ) ^ 3 * C := by
            have := mul_le_mul_of_nonneg_left hr1le (show 0 ≤ E * P by positivity)
            have e : E * P * ((g : ℝ) ^ 3 * C / E) = P * ((g : ℝ) ^ 3 * C) := by field_simp
            have : P * ((g : ℝ) ^ 3 * C) ≤ (g : ℝ) ^ 3 * C :=
              mul_le_of_le_one_left (by positivity) hP1
            linarith
          linarith
        have := mul_le_mul_of_nonneg_left this hF.le
        linarith
      rw [k1]
      have k3 : (m : ℝ) * F + q * (6 * F + F * ((g : ℝ) ^ 3 * C / 3)) ≤ F * c := by
        have : (m : ℝ) + q * (6 + (g : ℝ) ^ 3 * C / 3) ≤ c := by
          have : (m : ℝ) + q * (6 + (g : ℝ) ^ 3 * C / 3) ≤ X := by
            have : 0 ≤ 2 * (m : ℝ) + q * (g : ℝ) ^ 3 * C * (2 / 3) + q * (g : ℝ) ^ 4 * C := by
              positivity
            linarith
          linarith
        have := mul_le_mul_of_nonneg_left this hF.le
        linarith
      have k4 : (q : ℝ) * (F * (E * P / 3) * r1) ≤ q * (F * ((g : ℝ) ^ 3 * C / 3)) :=
        mul_le_mul_of_nonneg_left k2 (by positivity)
      linarith
    have := mul_le_mul_of_nonneg_left h1 hδ0
    rw [herr1def]; linarith
  -- `ẽ`
  set et := e0 / P ^ K with hetdef
  set dE := e0 / P' ^ K - e0 / P ^ K with hdEdef
  have he00 : 0 ≤ e0 := le_trans (by positivity) hδu
  have het : e0 ≤ et := by
    rw [hetdef, le_div_iff₀ (pow_pos hP0 K)]
    exact mul_le_of_le_one_right he00 (pow_le_one₀ hP0.le hP1)
  have hdE : (K : ℝ) * (3 / (E * P)) * et ≤ dE := by
    have := pow_step_ge (E0 := E) hE he00 K (t := (t : ℝ)) (by rw [← hcast]; exact hP'0)
    rw [← hcast] at this
    rw [hdEdef, hetdef]
    have e : (K : ℝ) * (3 / (E * P)) * (e0 / P ^ K) = 3 * (K : ℝ) * (e0 / pt E t ^ K) / (E * pt E t) := by
      rw [hPdef]; ring
    rw [e]; exact this
  have hdEm : dE ≤ 3 * K * e0 / (E * pmin ^ (K + 1)) := by
    have h1 := inv_pow_sub_le hP'0 hPP' K
    rw [hqp] at h1
    have h2 : (K : ℝ) * (P - (P - 3 / E)) / (P - 3 / E) ^ (K + 1) ≤
        3 * K / (E * pmin ^ (K + 1)) := by
      rw [show P - (P - 3 / E) = 3 / E by ring, ← hqp]
      rw [div_le_div_iff₀ (pow_pos hP'0 _) (by positivity)]
      have : pmin ^ (K + 1) ≤ P' ^ (K + 1) := pow_le_pow_left₀ hpmin.le hPm' _
      have e : (K : ℝ) * (3 / E) * (E * pmin ^ (K + 1)) = 3 * K * pmin ^ (K + 1) := by
        field_simp
      rw [e]
      have : 0 ≤ 3 * (K : ℝ) := by positivity
      nlinarith
    rw [hqp] at hdEdef
    have h3 : dE = e0 * (1 / (P - 3 / E) ^ K - 1 / P ^ K) := by rw [hdEdef]; ring
    rw [h3]
    calc e0 * (1 / (P - 3 / E) ^ K - 1 / P ^ K) ≤ e0 * (3 * K / (E * pmin ^ (K + 1))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) he00
      _ = 3 * K * e0 / (E * pmin ^ (K + 1)) := by ring
  -- the drops
  have hA2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hsumD : ∑ T ∈ S.A \ XQ Q S,
      (((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S T)).card) = D := sum_YQ_drop 𝔍 Q U hA2
  have hd0 : ∀ T ∈ S.A \ XQ Q S, 0 ≤ ((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S T)).card :=
    fun T hT => by rw [card_YQ_drop 𝔍 Q U hA2 (mem_sdiff.1 hT).1]; positivity
  have hdZ : ∀ T ∈ S.A \ XQ Q S, ((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S T)).card ≤
      3 + q * Z := by
    intro T hT
    obtain ⟨hTA, hTX⟩ := mem_sdiff.1 hT
    rw [card_YQ_drop 𝔍 Q U hA2 hTA]
    have h1 := YQ_drop_le 𝔍 Q U S (hA3 T hTA)
    have h1' : (((YQ Q U S).filter (fun u => T ∈ KQ 𝔍 Q S u)).card : ℝ) ≤
        3 + ∑ e ∈ Q, (((YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e))).card : ℝ) := by
      exact_mod_cast h1
    have h2 : ∑ e ∈ Q, (((YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e))).card : ℝ) ≤
        ∑ _e ∈ Q, Z := sum_le_sum fun e he =>
      hcr.2 e he T hTA (fun heT => hTX (mem_filter.2 ⟨hTA, e, he, heT⟩))
    rw [sum_const, nsmul_eq_mul] at h2
    linarith
  -- assemble
  have hOv' : 20 * u * (3 * q + ovQ m q h W) ≤ K * F * e0 := by
    have hFmin : pmin ^ 2 * Real.exp (-((g : ℝ) ^ 2 * C)) * (3 * A0r / E) ≤ F := by
      rw [hFdef]; unfold fedge
      have k1 : pmin ^ 2 ≤ P ^ 2 := pow_le_pow_left₀ hpmin.le hPm 2
      have k2 : Real.exp (-((g : ℝ) ^ 2 * C)) ≤ Real.exp (-rho g A0r J t) :=
        Real.exp_le_exp.2 (by linarith [rho_le (g := g) hE hA0r hC hJ0 hJ ht0 h3t])
      have k3 : 0 ≤ 3 * A0r / E := by positivity
      have : pmin ^ 2 * Real.exp (-((g : ℝ) ^ 2 * C)) ≤ P ^ 2 * Real.exp (-rho g A0r J t) :=
        mul_le_mul k1 k2 (Real.exp_pos _).le (by positivity)
      rw [← hPdef]
      exact mul_le_mul_of_nonneg_right this k3
    have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hFmin
      (show (0 : ℝ) ≤ K by positivity)) he00
    linarith
  have hyf : |y - u * φ| ≤ et := hYb
  have key := ext2_core (S.A \ XQ Q S)
    (fun T => ((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S T)).card)
    hF hE hPm hpmin hδ0 hδ ha1 ha2 (Nat.cast_nonneg _) hxq hA' (Nat.cast_nonneg _) hyu hφ0 hφ1 hyf
    het he0u hD herr10 herr1 hΛ0 hΛ hφ' herr20 herr2 hc1 hqc (Nat.cast_nonneg _) hK hδu hcu hOv'
    h15 hdE hdEm hsumD hd0 hdZ
  have hterm : ∀ (s : ℝ) (T : Finset V), statQ Jf E0 A0 Q g U e0 s K (t + 1) (stepT 𝔍 S T) -
      statQ Jf E0 A0 Q g U e0 s K t S =
        -s * (((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S T)).card) -
          (s * (u * (φ' - φ)) + dE) := by
    intro s T
    unfold statQ
    rw [hdEdef, hP'def, hPdef, hφ'def, hφdef]
    ring
  refine ⟨by exact_mod_cast hApos, fun s hs => ?_, fun s hs => ?_, fun s hs T hT hQT => ?_⟩
  · rw [hfilt, sum_congr rfl fun T _ => hterm s T]; exact key.1 s hs
  · rw [hfilt, sum_congr rfl fun T _ => congrArg abs (hterm s T)]; exact key.2.1 s hs
  · have hT' : T ∈ S.A \ XQ Q S := by rw [← hfilt]; exact mem_filter.2 ⟨hT, hQT⟩
    rw [hterm s T]; exact key.2.2 s hs T hT'

end KSSS.Process
