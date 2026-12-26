/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9RegE

/-!
# §9: conditioning the random data of Theorem 8.1 on a good event

The paper applies Theorem 8.1 to random data that are good only with high probability ("we may
assume that IG2–IG4 hold with probability 1 … we can simply condition", proof of Prop. 9.6). The
formal Definition 8.2 (`IsGood84`) asks the per-outcome conditions for every outcome of positive
weight, so the data are conditioned on the good event:

* `Out84`: the per-outcome fields of Definition 8.2 for one outcome `(𝒟, E, 𝒜, 𝔍)`;
* `sum_subtype_ind`: sums over the subtype `{θ // Good θ}` are sums of `f θ · 1_{Good}`;
* **`isGood84_cond`**: if `Pr[Good] ≥ 1/2`, every good outcome satisfies `Out84`, the families
  `𝔉_j^sup` are `n^β`-well-spread and `𝒟` is `(n^β, b)`-well-distributed with an extra factor `1/2`
  for nonempty sets, then the data restricted to `{θ // Good θ}` with the weights `ν θ / Pr[Good]`
  are good (`IsGood84`);
* `cond_back`: an event of conditional probability `≤ h` on the good event has probability
  `≤ h` jointly with the good event.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The per-outcome fields of Definition 8.2 (`IsGood84`). -/
structure Out84 (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (C β : ℝ)
    (D E0 A0 : Finset (Finset V)) (Jf : ℕ → Finset (Finset (Finset V))) : Prop where
  D_tri : ∀ T ∈ D, T.card = 3
  D_disj : ∀ T ∈ D, ∀ T' ∈ D, T ≠ T' → (T ∩ T').card ≤ 1
  E_edges : ∀ e ∈ E0, e.card = 2 ∧ e ⊆ U k
  E_disj : Disjoint E0 (edgesOf D)
  A_tri : ∀ T ∈ A0, T.card = 3 ∧ tEdges T ⊆ E0
  J_sub : ∀ j ∈ Icc 4 g, ∀ S ∈ Jf j, S ⊆ A0 ∧ S.card = j - 2
  J_lift : ∀ j ∈ Icc 4 g, ∀ S ∈ Jf j, ∃ j' ∈ Icc 4 g, ∃ S' ∈ F j', S ⊆ S' ∧ S' \ S ⊆ D
  deg_edge : ∀ e ∈ E0,
    |((A0.filter (fun T => e ⊆ T)).card : ℝ) - 3 * (A0.card : ℝ) / E0.card| ≤
      ((U k).card : ℝ) ^ (-1 / C) * (3 * (A0.card : ℝ) / E0.card)
  deg_cfg : ∀ T ∈ A0, ∀ j ∈ Icc 4 g,
    |(((Jf j).filter (fun S => T ∈ S)).card : ℝ) - ((j : ℝ) - 2) * (Jf j).card / A0.card| ≤
      ((U k).card : ℝ) ^ (-1 / C) * (A0.card : ℝ) ^ (j - 3) / (E0.card : ℝ) ^ (j - 3)
  A_large : ((U k).card : ℝ) ^ (1 - β) * E0.card ≤ A0.card
  E_large : ((U k).card : ℝ) ^ (2 - β) ≤ E0.card
  J_size : ∀ j ∈ Icc 4 g, ((Jf j).card : ℝ) ≤ C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3)
  antichain : ∀ S ∈ (Icc 4 g).biUnion Jf, ∀ S' ∈ (Icc 4 g).biUnion Jf, S' ⊆ S → S' = S

/-- Sums over the subtype of good outcomes. -/
theorem sum_subtype_ind {Θ : Type*} [Fintype Θ] (Good : Θ → Prop) [DecidablePred Good]
    (f : Θ → ℝ) : ∑ θ : {θ // Good θ}, f θ.1 = ∑ θ, f θ * (if Good θ then 1 else 0) := by
  rw [← Finset.sum_subtype (univ.filter Good) (fun x => by simp) f, sum_filter]
  refine sum_congr rfl fun θ _ => ?_
  split_ifs <;> simp

open Classical in
/-- **Conditioning on a good event** preserves goodness (Definition 8.2). -/
theorem isGood84_cond {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {ν : Θ → ℝ} {D E0 A0 : Θ → Finset (Finset V)}
    {Jf : Θ → ℕ → Finset (Finset (Finset V))} {C β b : ℝ} (Good : Θ → Prop)
    (hU : IsVortex U k) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (hP : 1 / 2 ≤ ∑ θ, ν θ * (if Good θ then 1 else 0))
    (hws : ∀ j, 4 ≤ j → j ≤ g →
      IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) (F j))
    (hb : 0 ≤ b) (hlam : ∀ T, 0 ≤ lamU U k T)
    (hwd : ∀ Ds : Finset (Finset V), Ds.Nonempty → (∀ T ∈ Ds, T.card = 3) →
      2 * ∑ θ, ν θ * (if Ds ⊆ D θ then 1 else 0) ≤
        (((U k).card : ℝ) ^ β) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b))
    (hout : ∀ θ, Good θ → ν θ ≠ 0 → Out84 U k g F C β (D θ) (E0 θ) (A0 θ) (Jf θ)) :
    IsGood84 U k g F (fun θ : {θ // Good θ} => ν θ.1 / ∑ θ, ν θ * (if Good θ then 1 else 0))
      (fun θ => D θ.1) (fun θ => E0 θ.1) (fun θ => A0 θ.1) (fun θ => Jf θ.1) C β b := by
  set P := ∑ θ, ν θ * (if Good θ then (1 : ℝ) else 0) with hPdef
  have hP0 : 0 < P := by linarith
  have hne : ∀ θ : {θ // Good θ}, ν θ.1 / P ≠ 0 → ν θ.1 ≠ 0 := fun θ h h0 => h (by rw [h0, zero_div])
  have ho : ∀ θ : {θ // Good θ}, ν θ.1 / P ≠ 0 → Out84 U k g F C β (D θ.1) (E0 θ.1) (A0 θ.1) (Jf θ.1) :=
    fun θ h => hout θ.1 θ.2 (hne θ h)
  refine ⟨hU, fun θ => div_nonneg (hν0 θ.1) hP0.le, ?_, hws, ?_, fun θ h => (ho θ h).D_tri,
    fun θ h => (ho θ h).D_disj, fun θ h => (ho θ h).E_edges, fun θ h => (ho θ h).E_disj,
    fun θ h => (ho θ h).A_tri, fun θ h => (ho θ h).J_sub, fun θ h => (ho θ h).J_lift,
    fun θ h => (ho θ h).deg_edge, fun θ h => (ho θ h).deg_cfg, fun θ h => (ho θ h).A_large,
    fun θ h => (ho θ h).E_large, fun θ h => (ho θ h).J_size, fun θ h => (ho θ h).antichain⟩
  · rw [sum_subtype_ind Good (fun θ => ν θ / P)]
    simp_rw [div_mul_eq_mul_div, ← sum_div]
    exact div_self hP0.ne'
  · intro Ds hDs
    have hR0 : 0 ≤ ∏ T ∈ Ds, lamU U k T + b := add_nonneg (prod_nonneg fun T _ => hlam T) hb
    rcases Ds.eq_empty_or_nonempty with hE | hDn
    · subst hE
      have h1 : ∑ θ : {θ // Good θ}, ν θ.1 / P * (if (∅ : Finset (Finset V)) ⊆ D θ.1 then 1 else 0) = 1 := by
        simp_rw [empty_subset, if_true, mul_one]
        rw [sum_subtype_ind Good (fun θ => ν θ / P)]
        simp_rw [div_mul_eq_mul_div, ← sum_div]
        exact div_self hP0.ne'
      rw [h1, card_empty, pow_zero, one_mul, prod_empty]
      linarith
    · have h1 : ∑ θ : {θ // Good θ}, ν θ.1 / P * (if Ds ⊆ D θ.1 then 1 else 0) =
          (∑ θ, ν θ * (if Ds ⊆ D θ then 1 else 0) * (if Good θ then 1 else 0)) / P := by
        rw [sum_subtype_ind Good (fun θ => ν θ / P * (if Ds ⊆ D θ then 1 else 0)), sum_div]
        refine sum_congr rfl fun θ _ => by ring
      have h2 : ∑ θ, ν θ * (if Ds ⊆ D θ then 1 else 0) * (if Good θ then 1 else 0) ≤
          ∑ θ, ν θ * (if Ds ⊆ D θ then (1 : ℝ) else 0) :=
        sum_le_sum fun θ _ => by
          have h0 : 0 ≤ ν θ * (if Ds ⊆ D θ then (1 : ℝ) else 0) :=
            mul_nonneg (hν0 θ) (by split_ifs <;> norm_num)
          split_ifs <;> simp_all
      rw [h1, div_le_iff₀ hP0]
      have h3 := hwd Ds hDn hDs
      have h4 : 0 ≤ (((U k).card : ℝ) ^ β) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b) := by
        have : 0 ≤ ((U k).card : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
        positivity
      nlinarith

open Classical in
/-- An event of conditional probability `≤ h` given the good event has probability `≤ h`
jointly with it. -/
theorem cond_back {Θ : Type*} [Fintype Θ] {ν : Θ → ℝ} (Good : Θ → Prop) (hν0 : ∀ θ, 0 ≤ ν θ)
    (hν1 : ∑ θ, ν θ = 1) (hP : 0 < ∑ θ, ν θ * (if Good θ then 1 else 0)) (Bad : Θ → Prop)
    {h : ℝ}
    (hb : ∑ θ : {θ // Good θ}, ν θ.1 / (∑ θ, ν θ * (if Good θ then 1 else 0)) *
      (if Bad θ.1 then 1 else 0) ≤ h) (h0 : 0 ≤ h) :
    ∑ θ, ν θ * (if Good θ ∧ Bad θ then 1 else 0) ≤ h := by
  set P := ∑ θ, ν θ * (if Good θ then (1 : ℝ) else 0)
  have hP1 : P ≤ 1 := by
    rw [← hν1]
    exact sum_le_sum fun θ _ => by
      have := hν0 θ; split_ifs <;> simp [this]
  have h1 : ∑ θ : {θ // Good θ}, ν θ.1 / P * (if Bad θ.1 then 1 else 0) =
      (∑ θ, ν θ * (if Good θ ∧ Bad θ then 1 else 0)) / P := by
    rw [sum_subtype_ind Good (fun θ => ν θ / P * (if Bad θ then 1 else 0)), sum_div]
    refine sum_congr rfl fun θ _ => ?_
    by_cases hg : Good θ <;> by_cases hB : Bad θ <;> simp [hg, hB] <;> ring
  rw [h1, div_le_iff₀ hP] at hb
  nlinarith

end KSSS.Sec9
