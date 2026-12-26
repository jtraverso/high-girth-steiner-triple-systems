/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QCore

/-!
# §8.4, Prop. 8.10(2): conditions (A), (B), (C) at a good state, and the probabilistic core

* `rate_near`: the rate of a vertex `u ∈ Y_Q` from the conclusion of Theorem 8.4;
* `ext2_core`: (A), (B), (C) for a finite family of decrements (plain variables);
* **`ext2_state`**: (A), (B), (C) at a good state (`GoodQ`);
* **`ext2_whp`**: the probabilistic core of Prop. 8.10(2).
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- The constant of the rates: `(3m + 6q + qg³C + qg⁴C + 1)² + qg⁴C`. -/
noncomputable def cQ (g m q : ℕ) (C : ℝ) : ℝ :=
  (3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C + 1) ^ 2 + q * (g : ℝ) ^ 4 * C

/-- The variance parameter. -/
noncomputable def sbQ (u c Kr E pmin dmax : ℝ) : ℝ :=
  4 * u * (c + Kr) / (E * pmin) + u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax

/-- The increment bound. -/
noncomputable def CbQ (Zc u c E pmin dmax : ℝ) : ℝ :=
  Zc + u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax

/-- **(A), (B), (C) for `Y_Q` in plain variables.** -/
theorem ext2_core {ι : Type*} (A' : Finset ι) (d : ι → ℝ)
    {F E P δ a xq y u φ φ' et e0 D Λ err1 err2 c Ov Kr dE dmax pmin q Zc : ℝ}
    (hF : 0 < F) (hE : 0 < E) (hPm : pmin ≤ P) (hpm : 0 < pmin) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (ha1 : (1 - δ) * F * (E * P / 3) ≤ a) (ha2 : a ≤ (1 + δ) * F * (E * P / 3))
    (hxq0 : 0 ≤ xq) (hxq : xq ≤ q * (1 + δ) * F) (hA' : (A'.card : ℝ) = a - xq)
    (hy0 : 0 ≤ y) (hyu : y ≤ u) (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 1) (hyf : |y - u * φ| ≤ et)
    (het : e0 ≤ et) (he0u : e0 ≤ u) (hD : |D - y * (F * (E * P / 3) * Λ)| ≤ y * err1)
    (herr0 : 0 ≤ err1) (herr1 : err1 ≤ δ * F * c + Ov) (hΛ0 : 0 ≤ Λ) (hΛ : Λ ≤ c / (E * P))
    (hφ' : |φ' - φ * (1 - Λ)| ≤ φ * err2) (herr20 : 0 ≤ err2) (herr2 : err2 ≤ c / (E * P) ^ 2)
    (hc1 : 1 ≤ c) (hqc : q ≤ c) (hq0 : 0 ≤ q) (hK : 20 * c ≤ Kr) (hδu : δ * u ≤ e0)
    (hcu : c * u ≤ E * pmin * e0) (hOvb : 20 * u * Ov ≤ Kr * F * e0) (h15 : 15 * q ≤ E * pmin)
    (hdE : Kr * (3 / (E * P)) * et ≤ dE) (hdEm : dE ≤ dmax)
    (hsum : ∑ i ∈ A', d i = D) (hd0 : ∀ i ∈ A', 0 ≤ d i) (hdZ : ∀ i ∈ A', d i ≤ Zc) :
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ i ∈ A', (-s * d i - (s * (u * (φ' - φ)) + dE)) ≤ 0) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      ∑ i ∈ A', |-s * d i - (s * (u * (φ' - φ)) + dE)| ≤ sbQ u c Kr E pmin dmax * a) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ i ∈ A',
      |-s * d i - (s * (u * (φ' - φ)) + dE)| ≤ CbQ Zc u c E pmin dmax) := by
  have hP : 0 < P := lt_of_lt_of_le hpm hPm
  have hEP : 0 < E * P := mul_pos hE hP
  have hEpm : 0 < E * pmin := mul_pos hE hpm
  have hEPm : E * pmin ≤ E * P := mul_le_mul_of_nonneg_left hPm hE.le
  have hu0 : 0 ≤ u := hy0.trans hyu
  have hc0 : 0 ≤ c := by linarith
  have hKr0 : 0 ≤ Kr := by linarith
  have he00 : 0 ≤ e0 := le_trans (mul_nonneg hδ0 hu0) hδu
  have het0 : 0 ≤ et := he00.trans het
  have hdE0 : 0 ≤ dE := le_trans (by positivity) hdE
  -- `|u (φ' − φ)|`
  have hinc : |u * (φ' - φ)| ≤ u * c / (E * pmin) + u * c / (E * pmin) ^ 2 := by
    have e1 : u * (φ' - φ) = -(u * φ * Λ) + u * (φ' - φ * (1 - Λ)) := by ring
    have h1 : |u * (φ' - φ * (1 - Λ))| ≤ u * err2 := by
      rw [abs_mul, abs_of_nonneg hu0]
      exact mul_le_mul_of_nonneg_left (hφ'.trans (mul_le_of_le_one_left herr20 hφ1)) hu0
    have h2 : u * φ * Λ ≤ u * c / (E * pmin) := by
      have k1 : u * φ * Λ ≤ u * Λ := by
        have := mul_le_of_le_one_right hu0 hφ1
        exact mul_le_mul_of_nonneg_right this hΛ0
      have k2 : u * Λ ≤ u * (c / (E * P)) := mul_le_mul_of_nonneg_left hΛ hu0
      have k3 : c / (E * P) ≤ c / (E * pmin) := div_le_div_of_nonneg_left hc0 hEpm hEPm
      have k4 : u * (c / (E * P)) ≤ u * (c / (E * pmin)) := mul_le_mul_of_nonneg_left k3 hu0
      have e : u * (c / (E * pmin)) = u * c / (E * pmin) := by ring
      linarith
    have h3 : u * err2 ≤ u * c / (E * pmin) ^ 2 := by
      have k3 : c / (E * P) ^ 2 ≤ c / (E * pmin) ^ 2 :=
        div_le_div_of_nonneg_left hc0 (by positivity) (pow_le_pow_left₀ hEpm.le hEPm 2)
      have := mul_le_mul_of_nonneg_left (herr2.trans k3) hu0
      have e : u * (c / (E * pmin) ^ 2) = u * c / (E * pmin) ^ 2 := by ring
      linarith
    have h0 : 0 ≤ u * φ * Λ := by positivity
    rw [e1]
    calc |-(u * φ * Λ) + u * (φ' - φ * (1 - Λ))| ≤ |-(u * φ * Λ)| + |u * (φ' - φ * (1 - Λ))| :=
          abs_add_le _ _
      _ ≤ _ := by rw [abs_neg, abs_of_nonneg h0]; linarith
  have hX : ∀ s : ℝ, s = 1 ∨ s = -1 →
      |s * (u * (φ' - φ)) + dE| ≤ u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax := by
    intro s hs
    have : |s * (u * (φ' - φ))| = |u * (φ' - φ)| := by
      rcases hs with rfl | rfl <;> simp
    calc _ ≤ |s * (u * (φ' - φ))| + |dE| := abs_add_le _ _
      _ ≤ _ := by rw [this, abs_of_nonneg hdE0]; linarith
  have habs : ∀ s : ℝ, s = 1 ∨ s = -1 → ∀ i ∈ A',
      |-s * d i - (s * (u * (φ' - φ)) + dE)| ≤ d i + |s * (u * (φ' - φ)) + dE| := by
    intro s hs i hi
    have hd := hd0 i hi
    have : |-s * d i| = d i := by rcases hs with rfl | rfl <;> simp [abs_of_nonneg hd]
    calc _ ≤ |-s * d i| + |s * (u * (φ' - φ)) + dE| := abs_sub _ _
      _ = _ := by rw [this]
  refine ⟨fun s hs => ?_, fun s hs => ?_, fun s hs i hi => ?_⟩
  · rw [sum_sub_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul, hA']
    exact drift2_arith hF hE hPm hpm hδ0 hδ ha1 ha2 hxq0 hxq hy0 hyu hφ0 hφ1 hyf het hD herr0 herr1
      hΛ0 hΛ hφ' herr20 herr2 hc1 hqc hq0 hK hδu hcu hOvb h15 hdE hs
  · -- (B)
    have ha'0 : 0 ≤ a - xq := by rw [← hA']; positivity
    have hDb : D ≤ u * F * (c + Kr) := by
      have k1 : D ≤ y * (F * (E * P / 3) * Λ) + y * err1 := by linarith [(abs_le.1 hD).2]
      have k2 : F * (E * P / 3) * Λ ≤ F * c / 3 := by
        have h1 : F * (E * P / 3) * Λ ≤ F * (E * P / 3) * (c / (E * P)) :=
          mul_le_mul_of_nonneg_left hΛ (by positivity)
        have h2 : F * (E * P / 3) * (c / (E * P)) = F * c / 3 := by field_simp
        linarith
      have k3 : y * (F * (E * P / 3) * Λ) ≤ u * (F * c / 3) :=
        mul_le_mul hyu k2 (by positivity) hu0
      have k4 : y * err1 ≤ u * (δ * F * c + Ov) := mul_le_mul hyu herr1 herr0 hu0
      have k5 : u * Ov ≤ Kr * F * u / 20 := by
        have := mul_le_mul_of_nonneg_left he0u (show 0 ≤ Kr * F by positivity)
        linarith
      have k6 : u * (δ * F * c) ≤ u * (1 / 4 * F * c) := by
        have : δ * F * c ≤ 1 / 4 * F * c := by
          have := mul_le_mul_of_nonneg_right hδ (show 0 ≤ F * c by positivity)
          linarith
        exact mul_le_mul_of_nonneg_left this hu0
      have k7 : u * F * c * (1 / 3 + 1 / 4) ≤ u * F * c := by
        have : 0 ≤ u * F * c := by positivity
        linarith
      have k8 : Kr * F * u / 20 ≤ u * F * Kr := by
        have : 0 ≤ u * F * Kr := by positivity
        linarith
      linarith
    have hFa : u * F ≤ 4 * u * a / (E * pmin) := by
      have k1 : F * (E * pmin) / 4 ≤ a := by
        have h1 : δ * (F * (E * P / 3)) ≤ 1 / 4 * (F * (E * P / 3)) :=
          mul_le_mul_of_nonneg_right hδ (by positivity)
        have h2 : F * (E * pmin) ≤ F * (E * P) := mul_le_mul_of_nonneg_left hEPm hF.le
        linarith
      rw [le_div_iff₀ hEpm]
      have := mul_le_mul_of_nonneg_left k1 (show 0 ≤ 4 * u by positivity)
      linarith
    calc ∑ i ∈ A', |-s * d i - (s * (u * (φ' - φ)) + dE)|
        ≤ ∑ i ∈ A', (d i + (u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax)) :=
          sum_le_sum fun i hi => (habs s hs i hi).trans (by linarith [hX s hs])
      _ = D + (a - xq) * (u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax) := by
          rw [sum_add_distrib, hsum, sum_const, nsmul_eq_mul, hA']
      _ ≤ sbQ u c Kr E pmin dmax * a := by
          unfold sbQ
          have hX0 : 0 ≤ u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax := by
            have := hX s hs; linarith [abs_nonneg (s * (u * (φ' - φ)) + dE)]
          have k1 : (a - xq) * (u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax) ≤
              a * (u * c / (E * pmin) + u * c / (E * pmin) ^ 2 + dmax) :=
            mul_le_mul_of_nonneg_right (by linarith) hX0
          have k2 : u * F * (c + Kr) ≤ 4 * u * a / (E * pmin) * (c + Kr) :=
            mul_le_mul_of_nonneg_right hFa (by linarith)
          have k3 : 4 * u * a / (E * pmin) * (c + Kr) = 4 * u * (c + Kr) / (E * pmin) * a := by
            ring
          linarith
  · -- (C)
    unfold CbQ
    have := habs s hs i hi
    have := hX s hs
    have := hdZ i hi
    linarith

/-! ### The rate at a state -/

section State

variable {𝔍 : Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {Q : Finset (Finset V)}
  {U : Finset V} {S : PState V}

/-- **The rate of `u ∈ Y_Q`** from the conclusion of Theorem 8.4. -/
theorem rate_near (hI : Inv 𝔍 S) (hAA : S.A ⊆ A0) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2) (hQE : Q ⊆ uncov E0 S)
    (hlin : ∀ 𝓔 ∈ 𝔍, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1) {h W : ℝ}
    (h0 : 0 ≤ h) (hW0 : 0 ≤ W)
    (hh : ∀ f ∈ uncov E0 S, ∀ T ∈ S.A, ¬ f ⊆ T → ((Xe S f ∩ threats 𝔍 S T).card : ℝ) ≤ h)
    (hW : ∀ T ∈ S.A, ∀ T' ∈ S.A, T ≠ T' → ((cfgThr 𝔍 S T ∩ cfgThr 𝔍 S T').card : ℝ) ≤ W)
    {F Fth δ : ℝ} (hδ0 : 0 ≤ δ)
    (hX : ∀ f ∈ uncov E0 S, |((Xe S f).card : ℝ) - F| ≤ δ * F)
    (hT : ∀ T ∈ S.A, |((threats 𝔍 S T).card : ℝ) - Fth| ≤ δ * Fth) {u : V} (hu : u ∈ YQ Q U S) :
    |(((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card : ℝ) -
        ((vset Q).card * F + Q.card * (Fth - 3 * F))| ≤
      δ * ((vset Q).card * F + Q.card * (Fth + 3 * F)) + 3 * Q.card +
        ovQ (vset Q).card Q.card h W := by
  have hCA : CADisj S := cADisj_of_inv hI fun T hT => by rw [hA3 T hT]; omega
  have huQ := not_mem_vset_of_YQ hA3 hQ2 hu
  have hue : ∀ e ∈ Q, u ∉ e := fun e he => not_mem_edge_of_YQ hA3 hQ2 hu he
  have heuA : ∀ e ∈ Q, insert u e ∈ S.A := (mem_YQ.1 hu).2
  have hxu : ∀ x ∈ vset Q, x ≠ u := fun x hx h' => huQ (h' ▸ hx)
  -- the edges `xu`
  have hS1 : ∀ x ∈ vset Q, |((Xe S {x, u}).card : ℝ) - F| ≤ δ * F := by
    intro x hx
    obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
    refine hX _ (mem_uncov_of_A hI hAA hA0E (heuA e he) (insert_subset (mem_insert_of_mem
      (by simpa using hxe)) (singleton_subset_iff.2 (mem_insert_self _ _)))
      (card_pair (hxu x hx)))
  have hS1lo : ((vset Q).card : ℝ) * ((1 - δ) * F) ≤ ∑ x ∈ vset Q, ((Xe S {x, u}).card : ℝ) := by
    have := sum_le_sum fun x hx => (by linarith [(abs_le.1 (hS1 x hx)).1] :
      (1 - δ) * F ≤ ((Xe S {x, u}).card : ℝ))
    rwa [sum_const, nsmul_eq_mul] at this
  have hS1hi : ∑ x ∈ vset Q, ((Xe S {x, u}).card : ℝ) ≤ ((vset Q).card : ℝ) * ((1 + δ) * F) := by
    have := sum_le_sum fun x hx => (by linarith [(abs_le.1 (hS1 x hx)).2] :
      ((Xe S {x, u}).card : ℝ) ≤ (1 + δ) * F)
    rwa [sum_const, nsmul_eq_mul] at this
  -- the configuration threats of `eu`
  have hS2 : ∀ e ∈ Q, |((cfgThr 𝔍 S (insert u e)).card : ℝ) - (Fth - 3 * F + 3)| ≤
      δ * (Fth + 3 * F) := by
    intro e he
    rw [card_cfgThr_eq hI hCA hA3 hlin (heuA e he)]
    have hf : ∀ f ∈ tEdges (insert u e), |((Xe S f).card : ℝ) - F| ≤ δ * F := fun f hf =>
      hX f (mem_uncov_of_A hI hAA hA0E (heuA e he) (mem_tEdges.1 hf).1 (mem_tEdges.1 hf).2)
    have h3 := card_tEdges_three (hA3 _ (heuA e he))
    have hlo : 3 * ((1 - δ) * F) ≤ ∑ f ∈ tEdges (insert u e), ((Xe S f).card : ℝ) := by
      have := sum_le_sum fun f hf' => (by linarith [(abs_le.1 (hf f hf')).1] :
        (1 - δ) * F ≤ ((Xe S f).card : ℝ))
      rw [sum_const, nsmul_eq_mul, h3] at this; exact_mod_cast this
    have hhi : ∑ f ∈ tEdges (insert u e), ((Xe S f).card : ℝ) ≤ 3 * ((1 + δ) * F) := by
      have := sum_le_sum fun f hf' => (by linarith [(abs_le.1 (hf f hf')).2] :
        ((Xe S f).card : ℝ) ≤ (1 + δ) * F)
      rw [sum_const, nsmul_eq_mul, h3] at this; exact_mod_cast this
    have ht := abs_le.1 (hT _ (heuA e he))
    rw [abs_le]; constructor <;> linarith
  have hS2lo : (Q.card : ℝ) * (Fth - 3 * F + 3 - δ * (Fth + 3 * F)) ≤
      ∑ e ∈ Q, ((cfgThr 𝔍 S (insert u e)).card : ℝ) := by
    have := sum_le_sum fun e he => (by linarith [(abs_le.1 (hS2 e he)).1] :
      Fth - 3 * F + 3 - δ * (Fth + 3 * F) ≤ ((cfgThr 𝔍 S (insert u e)).card : ℝ))
    rwa [sum_const, nsmul_eq_mul] at this
  have hS2hi : ∑ e ∈ Q, ((cfgThr 𝔍 S (insert u e)).card : ℝ) ≤
      (Q.card : ℝ) * (Fth - 3 * F + 3 + δ * (Fth + 3 * F)) := by
    have := sum_le_sum fun e he => (by linarith [(abs_le.1 (hS2 e he)).2] :
      ((cfgThr 𝔍 S (insert u e)).card : ℝ) ≤ Fth - 3 * F + 3 + δ * (Fth + 3 * F))
    rwa [sum_const, nsmul_eq_mul] at this
  have hup := rate_le (𝔍 := 𝔍) hI hA3 hQ2 hu
  have hup' : (((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card : ℝ) ≤
      ∑ x ∈ vset Q, ((Xe S {x, u}).card : ℝ) + ∑ e ∈ Q, ((cfgThr 𝔍 S (insert u e)).card : ℝ) := by
    exact_mod_cast hup
  have hlo := rate_ge hI hAA hA0E hA3 hQ2 hQE hlin h0 hW0 hh hW hu
  have hov : 0 ≤ ovQ (vset Q).card Q.card h W := by unfold ovQ; positivity
  rw [abs_le]; constructor <;> nlinarith

end State

end KSSS.Process
