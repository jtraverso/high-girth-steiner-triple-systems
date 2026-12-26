/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9StageBW

/-!
# §9, stage C (first part): inputs of Theorem 8.1 on the conditioned space

* **`wd_ID`**: the well-distributedness hypothesis of `isGood84_cond` for `𝒟 = 𝓘 ∪ 𝓓` from
  strong well-distributedness (`wd_resSet` with `Es = ∅`: a triangle of `𝒟` is in `𝓘` or in `𝓓`,
  and `N^{−1}, p·λ ≤ λ`), provided `4C ≤ B` (`B = n^{β₈₄}` in the application);
* **`jdeg_whp_pos`**: `jdeg_whp` with the ambient conditions on `G, 𝒜*` required only for
  outcomes of positive weight (as in `IterGood`);
* `markov_half`: the coins `e` for which the stage-B data fail with conditional probability
  `> 1/2` have probability at most twice the total failure probability.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Sec7 KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- **Well-distributedness of `𝓘 ∪ 𝓓`** in the form required by `isGood84_cond`. -/
theorem wd_ID {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k : ℕ} {p C b B : ℝ} {ν : Θ → ℝ}
    {I D : Θ → Finset (Finset V)} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hwd : StrongWD EG U k p C b ν I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (hB : 4 * C ≤ B) (Ds : Finset (Finset V)) (hDs : Ds.Nonempty) (hD3 : ∀ T ∈ Ds, T.card = 3) :
    2 * ∑ θ, ν θ * (if Ds ⊆ I θ ∪ D θ then 1 else 0) ≤
      B ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b) := by
  have h1 : ∑ θ, ν θ * (if Ds ⊆ I θ ∪ D θ then 1 else 0) ≤
      ∑ θ, ν θ * (if Ds ⊆ resSet EG (I θ) (D θ) then 1 else 0) := by
    refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (ite_one_zero_mono fun h x hx => ?_)
      (hν θ)
    rw [mem_resSet]; exact Or.inr (h hx)
  have h2 := wd_resSet hU hn hν h3 hwd hp0 hp1 hC hb Ds
  have hpi : ∏ x ∈ Ds, piB U k p x = ∏ T ∈ Ds, lamU U k T :=
    prod_congr rfl fun x hx => by
      unfold piB; rw [if_neg (by rw [hD3 x hx]; norm_num)]; rfl
  rw [hpi] at h2
  have hR : 0 ≤ ∏ T ∈ Ds, lamU U k T + b := add_nonneg (prod_nonneg fun T _ => lamU_nonneg T) hb
  have ht : 1 ≤ Ds.card := card_pos.2 hDs
  have h4 : 2 * (2 * C) ^ Ds.card ≤ B ^ Ds.card := by
    have e1 : (2 : ℝ) ≤ 2 ^ Ds.card := by
      calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ Ds.card := pow_le_pow_right₀ (by norm_num) ht
    calc 2 * (2 * C) ^ Ds.card ≤ 2 ^ Ds.card * (2 * C) ^ Ds.card :=
          mul_le_mul_of_nonneg_right e1 (by positivity)
      _ = (4 * C) ^ Ds.card := by rw [← mul_pow]; ring
      _ ≤ B ^ Ds.card := pow_le_pow_left₀ (by positivity) hB _
  calc 2 * ∑ θ, ν θ * (if Ds ⊆ I θ ∪ D θ then 1 else 0)
      ≤ 2 * ((2 * C) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b)) := by linarith
    _ = (2 * (2 * C) ^ Ds.card) * (∏ T ∈ Ds, lamU U k T + b) := by ring
    _ ≤ B ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b) := mul_le_mul_of_nonneg_right h4 hR

/-- **`jdeg_whp` with the ambient conditions required only at outcomes of positive weight.** -/
theorem jdeg_whp_pos {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g j : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p C b y ε γ β : ℝ} {s : ℕ} {ν : Θ → ℝ}
    {G As I D : Θ → Finset (Finset V)} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hwd : GWD EG U k p C b ν G I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 1 ≤ 2 * C) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hws : ∀ j' ∈ Icc 4 g, IsWellSpread U k j' y (((U k).card : ℝ) ^ β) (F j'))
    (hj : 4 ≤ j) (hyz : ((U k).card : ℝ) ^ β ≤ y * p ^ (3 * (j - 3)) * (U k).card)
    (hε0 : 0 ≤ ε)
    (hε : ε * (((U k).card ^ 2 + Fintype.card V ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1)
    (hbε : ∀ m ≤ 4 * g * s, (2 * C) ^ m * b ≤ ε ^ m) (hγ : 0 < γ)
    (hAs : ∀ θ, ν θ ≠ 0 → ∀ T ∈ As θ, tEdges T ⊆ G θ ∧ T ⊆ U k ∧ T.card = 3)
    (hG : ∀ θ, ν θ ≠ 0 → ∀ e ∈ G θ, e.card = 2) :
    ∑ θ, ν θ * (if Disjoint (G θ) (edgesOf (I θ ∪ D θ)) ∧ ∃ T ∈ As θ,
        (g : ℝ) * (2 * γ * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
          p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)))) <
        ((Jcfg g F (As θ) (I θ ∪ D θ) j).filter (T ∈ ·)).card then 1 else 0) ≤
      ((U k).card : ℝ) ^ 3 * g * (2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / γ ^ s) := by
  classical
  set As' : Θ → Finset (Finset V) := fun θ => if ν θ = 0 then ∅ else As θ
  set G' : Θ → Finset (Finset V) := fun θ => if ν θ = 0 then ∅ else G θ
  have hAs' : ∀ θ, ∀ T ∈ As' θ, tEdges T ⊆ G' θ ∧ T ⊆ U k ∧ T.card = 3 := by
    intro θ T hT
    by_cases h0 : ν θ = 0
    · simp [As', h0] at hT
    · simp only [As', G', h0, if_false] at hT ⊢
      exact hAs θ h0 T hT
  have hG' : ∀ θ, ∀ e ∈ G' θ, e.card = 2 := by
    intro θ e he
    by_cases h0 : ν θ = 0
    · simp [G', h0] at he
    · simp only [G', h0, if_false] at he
      exact hG θ h0 e he
  refine le_trans (le_of_eq (sum_congr rfl fun θ _ => ?_))
    (jdeg_whp (G := G') (As := As') hU hn hν h3 hwd.2 hp0 hp1 hC hb hy hws hj hyz hε0 hε hbε hγ
      hAs' hG' fun θ => by
        by_cases h0 : ν θ = 0
        · simp [G', h0]
        · simp only [G', h0, if_false]; exact hwd.1 θ h0)
  by_cases h0 : ν θ = 0
  · rw [h0, zero_mul, zero_mul]
  · congr 1
    exact ite_one_zero_congr (by simp only [As', G', h0, if_false])

/-- **Markov over the coins**: `Pr_e[Pr_x[Bad e x] > 1/2] ≤ 2 Σ_e Pr[e] Pr_x[Bad e x]`. -/
theorem markov_half {E X : Type*} [Fintype E] [Fintype X] (Pe : E → ℝ) (hPe : ∀ e, 0 ≤ Pe e)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (Bad : E → X → Prop) [∀ e x, Decidable (Bad e x)] :
    ∑ e, Pe e * (if 1 / 2 < ∑ x, μ x * (if Bad e x then 1 else 0) then 1 else 0) ≤
      2 * ∑ e, Pe e * ∑ x, μ x * (if Bad e x then 1 else 0) := by
  rw [mul_sum]
  refine sum_le_sum fun e _ => ?_
  have hS : 0 ≤ ∑ x, μ x * (if Bad e x then (1 : ℝ) else 0) :=
    sum_nonneg fun x _ => mul_nonneg (hμ x) (by split_ifs <;> norm_num)
  split_ifs with h
  · nlinarith [hPe e]
  · rw [mul_zero]; exact mul_nonneg (by norm_num) (mul_nonneg (hPe e) hS)

end KSSS.Sec9
