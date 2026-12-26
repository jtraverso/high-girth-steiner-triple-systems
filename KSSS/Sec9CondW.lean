/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Defs

/-!
# §9: conditioning random data on an event of probability at least `1/2`

The paper conditions twice in Prop. 9.6: on IG2–IG4 for the input (§9, after the statement) and,
implicitly, on the success event for the output (IG0 must hold surely, issue 63). For a finite
weight `ν` and an event `S` with `Z = Pr_ν[S] ≥ 1/2`, `condW ν S = ν·[S]/Z`:

* `condW_nonneg`, `condW_sum`, `condW_ne`, `condW_le` (`Pr_{ν|S}[E] ≤ 2 Pr_ν[E]`);
* **`strongWD_cond`**: strong well-distributedness survives with `C ↦ 2C`;
* **`iterGood_cond`**: iteration-goodness of the conditioned data from the ambient facts and IG0 on
  `S`, IG1 for `ν`, and `Pr_ν[¬(IG2 ∧ IG3 ∧ IG4)] ≤ ξ/2`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V]

section Cond

variable {Θ : Type*} [Fintype Θ]

open Classical in
/-- The mass of the event `S`. -/
noncomputable def massW (ν : Θ → ℝ) (S : Θ → Prop) : ℝ :=
  ∑ θ, ν θ * (if S θ then 1 else 0)

open Classical in
/-- The weight `ν` conditioned on `S`. -/
noncomputable def condW (ν : Θ → ℝ) (S : Θ → Prop) (θ : Θ) : ℝ :=
  if S θ then ν θ / massW ν S else 0

theorem massW_nonneg {ν : Θ → ℝ} (hν0 : ∀ θ, 0 ≤ ν θ) (S : Θ → Prop) : 0 ≤ massW ν S := by
  classical
  unfold massW
  exact sum_nonneg fun θ _ => mul_nonneg (hν0 θ) (by split_ifs <;> norm_num)

theorem condW_nonneg {ν : Θ → ℝ} (hν0 : ∀ θ, 0 ≤ ν θ) (S : Θ → Prop) (θ : Θ) :
    0 ≤ condW ν S θ := by
  classical
  unfold condW
  split_ifs
  · exact div_nonneg (hν0 θ) (massW_nonneg hν0 S)
  · exact le_rfl

theorem condW_sum {ν : Θ → ℝ} (S : Θ → Prop) (hZ : massW ν S ≠ 0) : ∑ θ, condW ν S θ = 1 := by
  classical
  have : ∑ θ, condW ν S θ = massW ν S / massW ν S := by
    unfold condW
    rw [massW, sum_div]
    refine sum_congr rfl fun θ _ => ?_
    split_ifs <;> simp [massW]
  rw [this, div_self hZ]

theorem condW_ne {ν : Θ → ℝ} {S : Θ → Prop} {θ : Θ} (h : condW ν S θ ≠ 0) : S θ ∧ ν θ ≠ 0 := by
  classical
  unfold condW at h
  by_cases hS : S θ
  · rw [if_pos hS] at h
    exact ⟨hS, fun h0 => h (by rw [h0, zero_div])⟩
  · rw [if_neg hS] at h; exact absurd rfl h

/-- **Conditioning at most doubles probabilities** when `Pr[S] ≥ 1/2`. -/
theorem condW_le {ν : Θ → ℝ} (hν0 : ∀ θ, 0 ≤ ν θ) {S : Θ → Prop} (hZ : 1 / 2 ≤ massW ν S)
    (f : Θ → ℝ) (hf : ∀ θ, 0 ≤ f θ) :
    ∑ θ, condW ν S θ * f θ ≤ 2 * ∑ θ, ν θ * f θ := by
  classical
  rw [mul_sum]
  refine sum_le_sum fun θ _ => ?_
  have hZ0 : 0 < massW ν S := by linarith
  unfold condW
  split_ifs
  · rw [div_mul_eq_mul_div, div_le_iff₀ hZ0]
    have h1 : 0 ≤ ν θ * f θ := mul_nonneg (hν0 θ) (hf θ)
    nlinarith
  · rw [zero_mul]; exact mul_nonneg (by norm_num) (mul_nonneg (hν0 θ) (hf θ))

open Classical in
/-- **Strong well-distributedness of conditioned data** (`C ↦ 2C`). -/
theorem strongWD_cond {EG : Finset (Finset V)} {U : ℕ → Finset V} {k : ℕ} {p C b : ℝ} {ν : Θ → ℝ}
    {I D : Θ → Finset (Finset V)} (h : StrongWD EG U k p C b ν I D) (hν0 : ∀ θ, 0 ≤ ν θ)
    {S : Θ → Prop} (hZ : 1 / 2 ≤ massW ν S) (hb : 0 ≤ b) :
    StrongWD EG U k p (2 * C) b (condW ν S) I D := by
  intro Is Ds Es hI hD hID hE hED
  have hZ0 : massW ν S ≠ 0 := by intro h0; rw [h0] at hZ; norm_num at hZ
  by_cases hn : Is.card + Ds.card + Es.card = 0
  · have hIs : Is = ∅ := card_eq_zero.1 (by omega)
    have hDs : Ds = ∅ := card_eq_zero.1 (by omega)
    have hEs : Es = ∅ := card_eq_zero.1 (by omega)
    subst hIs hDs hEs
    simp only [empty_subset, disjoint_empty_left, and_self, if_true, mul_one, card_empty,
      add_zero, pow_zero, prod_empty, inv_one, one_mul]
    rw [condW_sum S hZ0]
    linarith
  · have h0 := h Is Ds Es hI hD hID hE hED
    have hle := condW_le hν0 hZ
      (fun θ => if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then (1 : ℝ) else 0)
      (fun θ => by split_ifs <;> norm_num)
    set Y := p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) + b
    set n := Is.card + Ds.card + Es.card
    have hpos : 0 ≤ C ^ n * Y := le_trans (sum_nonneg fun θ _ => mul_nonneg (hν0 θ)
      (by split_ifs <;> norm_num)) h0
    have h2 : (2 : ℝ) ≤ 2 ^ n := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) (by omega)
    calc ∑ θ, condW ν S θ * (if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then 1 else 0)
        ≤ 2 * (C ^ n * Y) := hle.trans (by linarith)
      _ ≤ 2 ^ n * (C ^ n * Y) := mul_le_mul_of_nonneg_right h2 hpos
      _ = (2 * C) ^ n * Y := by rw [mul_pow, mul_assoc]

open Classical in
/-- `GWD` of conditioned data. -/
theorem GWD.cond {EG : Finset (Finset V)} {U : ℕ → Finset V} {k : ℕ} {p C b : ℝ} {ν : Θ → ℝ}
    {G I D : Θ → Finset (Finset V)} (h : GWD EG U k p C b ν G I D) (hν0 : ∀ θ, 0 ≤ ν θ)
    {S : Θ → Prop} (hZ : 1 / 2 ≤ massW ν S) (hb : 0 ≤ b) :
    GWD EG U k p (2 * C) b (condW ν S) G I D :=
  ⟨fun θ hθ => h.1 θ (condW_ne hθ).2, strongWD_cond h.2 hν0 hZ hb⟩

open Classical in
/-- **Iteration-goodness of conditioned data.** -/
theorem iterGood_cond {EG : Finset (Finset V)} {U : ℕ → Finset V} {ℓ g k : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {p q ξ C b : ℝ} {ν : Θ → ℝ} {G A I D : Θ → Finset (Finset V)} (hν0 : ∀ θ, 0 ≤ ν θ)
    {S : Θ → Prop} (hZ : 1 / 2 ≤ massW ν S)
    (hamb : ∀ θ, S θ → ν θ ≠ 0 → ((∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ T ∈ A θ, T.card = 3 ∧ tEdges T ⊆ G θ) ∧ (∀ T ∈ I θ ∪ D θ, T.card = 3)) ∧
      EvenDeg (G θ))
    (hwd : GWD EG U k p C b ν G I D) (hb : 0 ≤ b)
    (hfail : ∑ θ, ν θ * (if IG2 g F (I θ) (D θ) ∧ IterTyp U k ℓ (G θ) (A θ) p q ξ 4 ∧
      IG4 g F (G θ) (A θ) (I θ) (D θ) then 0 else 1) ≤ ξ / 2) :
    IterGood EG U ℓ g F k p q ξ (2 * C) b (condW ν S) G A I D := by
  have hZ0 : massW ν S ≠ 0 := by intro h0; rw [h0] at hZ; norm_num at hZ
  refine ⟨condW_nonneg hν0 S, condW_sum S hZ0, fun θ hθ => ?_, fun θ hθ => ?_,
    hwd.cond hν0 hZ hb, ?_⟩
  · obtain ⟨hS, hν⟩ := condW_ne hθ; exact (hamb θ hS hν).1
  · obtain ⟨hS, hν⟩ := condW_ne hθ; exact (hamb θ hS hν).2
  · refine (condW_le hν0 hZ _ fun θ => by split_ifs <;> norm_num).trans ?_
    linarith

end Cond

end KSSS.Sec9
