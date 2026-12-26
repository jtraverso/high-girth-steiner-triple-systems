/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9GreedyC

/-!
# §9.2, the consistency bound (9.1): abstract tools

The bound (9.1) is proved by splitting the event `𝒰 ⊆ ℛ` along the `3^t` partitions
`𝒯 = 𝒯⁰ ∪ 𝒯* ∪ 𝒯†` and multiplying, for each partition, the conditional bounds of the successive
layers of randomness: the initial data `θ` (IG1), the reserve coins (`(n^{−θ})^u`), the process
(A3, outside a bad event of the outcomes `(θ, R, e)`) and the greedy coins (B4). This file holds
the layer-independent tools:

* **`layer_bound`**: for a nested sum over `e`, `x`, process coins `ω` (law depending on `x`) and
  greedy coins `ω'`, `Pr[A(x) ∧ D(e, x, ω) ∧ E(e, x, ω, ω')] ≤ a·δ·ε + η` when
  `Pr[A] ≤ a`, `Pr[D | e, x] ≤ δ` on a good set of `(e, x)` whose complement has probability
  `≤ η`, and `Pr[E | e, x, ω] ≤ ε`;
* `prod_ind_le`: on a product `Θ × Ω`, `Pr[A(θ) ∧ B(θ, ω)] ≤ α β'`;
* `resR_sub_le`: `Pr[Es ⊆ R] ≤ r^{|Es|}` for the reserve;
* `ind_three_le`: the pointwise decomposition of `[𝒯 ⊆ 𝓓 ∪ 𝓜* ∪ 𝓜†]` along the partitions;
* `sum_pairs_le`: the number of partitions is at most `4^{|𝒯|}`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude

/-- **The layered bound** behind (9.1). -/
theorem layer_bound {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
    [∀ x, Fintype (Ωp x)] (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω)
    (hμp1 : ∀ x, ∑ ω, μp x ω = 1) (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (Ax : X → Prop) (Dp : E → ∀ x, Ωp x → Prop) (Eg : E → ∀ x, Ωp x → Ωg → Prop)
    (Good : E → X → Prop) [∀ x, Decidable (Ax x)] [∀ e x ω, Decidable (Dp e x ω)]
    [∀ e x ω ω', Decidable (Eg e x ω ω')] [∀ e x, Decidable (Good e x)] {a δ ε η : ℝ} (ha : ∑ x, μ x * (if Ax x then 1 else 0) ≤ a)
    (hδ0 : 0 ≤ δ) (hε0 : 0 ≤ ε)
    (hD : ∀ e x, Good e x → ∑ ω, μp x ω * (if Dp e x ω then 1 else 0) ≤ δ)
    (hE : ∀ e x ω, ∑ ω', μg ω' * (if Eg e x ω ω' then 1 else 0) ≤ ε)
    (hG : ∑ e, Pe e * ∑ x, μ x * (if Good e x then 0 else 1) ≤ η) :
    ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * ∑ ω', μg ω' *
      (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then 1 else 0) ≤ a * (δ * ε) + η := by
  have hω : ∀ e x ω, ∑ ω', μg ω' * (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0) ≤
      (if Dp e x ω then 1 else 0) * ε := by
    intro e x ω
    by_cases hd : Dp e x ω
    · rw [if_pos hd, one_mul]
      exact (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left
        (ite_one_zero_mono fun h => h.2.2) (hμg0 ω')).trans (hE e x ω)
    · rw [if_neg hd, zero_mul]
      exact le_of_eq (sum_eq_zero fun ω' _ => by rw [if_neg (fun h => hd h.2.1), mul_zero])
  have hω1 : ∀ e x ω, ∑ ω', μg ω' * (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0) ≤
      1 := by
    intro e x ω
    calc ∑ ω', μg ω' * (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0)
        ≤ ∑ ω', μg ω' := sum_le_sum fun ω' _ => mul_le_of_le_one_right (hμg0 ω') ind_le_one'
      _ = 1 := hμg1
  have hin : ∀ e x, ∑ ω, μp x ω * ∑ ω', μg ω' *
      (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0) ≤
      (if Ax x then 1 else 0) * (δ * ε) + (if Good e x then 0 else 1) := by
    intro e x
    by_cases hA : Ax x
    swap
    · have h0 : ∀ ω, ∑ ω', μg ω' *
          (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0) = 0 :=
        fun ω => sum_eq_zero fun ω' _ => by rw [if_neg (fun h => hA h.1), mul_zero]
      simp only [h0, mul_zero, sum_const_zero, if_neg hA, zero_mul, zero_add]
      split_ifs <;> norm_num
    rw [if_pos hA, one_mul]
    by_cases hg : Good e x
    · rw [if_pos hg, add_zero]
      calc ∑ ω, μp x ω * ∑ ω', μg ω' * (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0)
          ≤ ∑ ω, μp x ω * ((if Dp e x ω then 1 else 0) * ε) :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω e x ω) (hμp0 x ω)
        _ = (∑ ω, μp x ω * (if Dp e x ω then 1 else 0)) * ε := by
            rw [sum_mul]; exact sum_congr rfl fun ω _ => by ring
        _ ≤ δ * ε := mul_le_mul_of_nonneg_right (hD e x hg) hε0
    · rw [if_neg hg]
      calc ∑ ω, μp x ω * ∑ ω', μg ω' * (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0)
          ≤ ∑ ω, μp x ω * 1 :=
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hω1 e x ω) (hμp0 x ω)
        _ = 1 := by simp only [mul_one]; exact hμp1 x
        _ ≤ δ * ε + 1 := by nlinarith
  have hA0 : 0 ≤ ∑ x, μ x * (if Ax x then (1 : ℝ) else 0) :=
    sum_nonneg fun x _ => mul_nonneg (hμ0 x) ind_nonneg'
  calc ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * ∑ ω', μg ω' *
        (if Ax x ∧ Dp e x ω ∧ Eg e x ω ω' then (1 : ℝ) else 0)
      ≤ ∑ e, Pe e * ∑ x, μ x * ((if Ax x then 1 else 0) * (δ * ε) +
          (if Good e x then 0 else 1)) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hin e x) (hμ0 x)) (hPe0 e)
    _ = ∑ e, Pe e * ((∑ x, μ x * (if Ax x then 1 else 0)) * (δ * ε)) +
          ∑ e, Pe e * ∑ x, μ x * (if Good e x then 0 else 1) := by
        rw [← sum_add_distrib]
        refine sum_congr rfl fun e _ => ?_
        rw [← mul_add, sum_mul, ← sum_add_distrib]
        congr 1
        exact sum_congr rfl fun x _ => by ring
    _ ≤ ∑ e, Pe e * (a * (δ * ε)) + η := by
        refine add_le_add (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right ha (mul_nonneg hδ0 hε0)) (hPe0 e)) hG
    _ = a * (δ * ε) + η := by rw [← sum_mul, hPe1, one_mul]

/-- On a product space, `Pr[A(θ) ∧ B(θ, ω)] ≤ α β'`. -/
theorem prod_ind_le {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (A : Θ → Prop) (B : Θ → Ω → Prop) [∀ θ, Decidable (A θ)]
    [∀ θ ω, Decidable (B θ ω)] {α β' : ℝ}
    (hA : ∑ θ, ν θ * (if A θ then 1 else 0) ≤ α) (hβ0 : 0 ≤ β')
    (hB : ∀ θ, ∑ ω, P ω * (if B θ ω then 1 else 0) ≤ β') :
    ∑ x : Θ × Ω, ν x.1 * P x.2 * (if A x.1 ∧ B x.1 x.2 then 1 else 0) ≤ α * β' := by
  refine (sum_prod_le ν hν P _ (fun θ => (if A θ then 1 else 0) * β') fun θ _ => ?_).trans ?_
  · by_cases hθ : A θ
    · rw [if_pos hθ, one_mul]
      refine le_trans (le_of_eq (sum_congr rfl fun ω _ => ?_)) (hB θ)
      simp only [hθ, true_and]
    · rw [if_neg hθ, zero_mul]
      exact le_of_eq (sum_eq_zero fun ω _ => by simp [hθ])
  · calc ∑ θ, ν θ * ((if A θ then 1 else 0) * β') =
          (∑ θ, ν θ * (if A θ then 1 else 0)) * β' := by
          rw [sum_mul]; exact sum_congr rfl fun θ _ => by ring
      _ ≤ α * β' := mul_le_mul_of_nonneg_right hA hβ0

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- `Pr[Es ⊆ R] ≤ r^{|Es|}` for the reserve `R` (coins of probability `r` on crossing pairs). -/
theorem resR_sub_le {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V)) {r : ℝ} (h0 : 0 ≤ r)
    (h1 : r ≤ 1) (Es : Finset (Finset V)) :
    ∑ ω, pw (bernLaw (resPi U k r)) ω * (if Es ⊆ resR U k G ω then 1 else 0) ≤ r ^ Es.card := by
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hc := pProb_cylinder (isPMF_bernLaw hπ) Es (fun _ => true)
  unfold pProb pE at hc
  calc ∑ ω, pw (bernLaw (resPi U k r)) ω * (if Es ⊆ resR U k G ω then 1 else 0)
      ≤ ∑ ω, pw (bernLaw (resPi U k r)) ω * (if ∀ i ∈ Es, ω i = true then 1 else 0) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ite_one_zero_mono ?_)
          (pw_nonneg (isPMF_bernLaw hπ) ω)
        intro h e he
        exact (mem_filter.1 (h he)).2.2
    _ = ∏ i ∈ Es, bernLaw (resPi U k r) i true :=
        (sum_congr rfl fun ω _ => congrArg _ (ite_one_zero_congr Iff.rfl)).trans hc
    _ ≤ ∏ _i ∈ Es, r := by
        refine prod_le_prod₀ (fun i _ => (hπ i).1) fun i _ => ?_
        simp only [bernLaw, if_true]
        unfold resPi; split_ifs <;> linarith
    _ = r ^ Es.card := prod_const r

/-- The pointwise decomposition of `[𝒯 ⊆ 𝓓 ∪ 𝓜* ∪ 𝓜†]` along the partitions
`𝒯 = 𝒯⁰ ∪ 𝒯* ∪ 𝒯†` (with an extra "shape" condition holding at the canonical partition). -/
theorem ind_three_le {α : Type*} [DecidableEq α] (Ds D Ms Md : Finset α)
    (Shape : Finset α → Finset α → Prop) [∀ a b, Decidable (Shape a b)]
    (hsh : Ds ⊆ D ∪ Ms ∪ Md → Shape (Ds ∩ D) ((Ds \ (Ds ∩ D)) ∩ Ms)) :
    (if Ds ⊆ D ∪ Ms ∪ Md then (1 : ℝ) else 0) ≤
      ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset,
        (if Shape T0 T1 ∧ T0 ⊆ D ∧ T1 ⊆ Ms ∧ (Ds \ T0) \ T1 ⊆ Md then 1 else 0) := by
  have hnn : ∀ T0 T1 : Finset α,
      (0 : ℝ) ≤ if Shape T0 T1 ∧ T0 ⊆ D ∧ T1 ⊆ Ms ∧ (Ds \ T0) \ T1 ⊆ Md then 1 else 0 :=
    fun _ _ => ind_nonneg'
  by_cases h : Ds ⊆ D ∪ Ms ∪ Md
  · rw [if_pos h]
    set T0 := Ds ∩ D
    set T1 := (Ds \ T0) ∩ Ms
    have hT0 : T0 ∈ Ds.powerset := mem_powerset.2 inter_subset_left
    have hT1 : T1 ∈ (Ds \ T0).powerset := mem_powerset.2 inter_subset_left
    have hev : Shape T0 T1 ∧ T0 ⊆ D ∧ T1 ⊆ Ms ∧ (Ds \ T0) \ T1 ⊆ Md := by
      refine ⟨hsh h, inter_subset_right, inter_subset_right, fun x hx => ?_⟩
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
      rcases mem_union.1 (h hx3) with hx5 | hx5
      · rcases mem_union.1 hx5 with hx6 | hx6
        · exact absurd (mem_inter.2 ⟨hx3, hx6⟩) hx4
        · exact absurd (mem_inter.2 ⟨hx1, hx6⟩) hx2
      · exact hx5
    calc (1 : ℝ) = if Shape T0 T1 ∧ T0 ⊆ D ∧ T1 ⊆ Ms ∧ (Ds \ T0) \ T1 ⊆ Md then 1 else 0 := by
          rw [if_pos hev]
      _ ≤ ∑ T1' ∈ (Ds \ T0).powerset,
            (if Shape T0 T1' ∧ T0 ⊆ D ∧ T1' ⊆ Ms ∧ (Ds \ T0) \ T1' ⊆ Md then 1 else 0) :=
          single_le_sum (fun T1' _ => hnn T0 T1') hT1
      _ ≤ _ := single_le_sum (f := fun T0' => ∑ T1' ∈ (Ds \ T0').powerset,
            (if Shape T0' T1' ∧ T0' ⊆ D ∧ T1' ⊆ Ms ∧ (Ds \ T0') \ T1' ⊆ Md then (1 : ℝ) else 0))
            (fun T0' _ => sum_nonneg fun T1' _ => hnn T0' T1') hT0
  · rw [if_neg h]
    exact sum_nonneg fun T0 _ => sum_nonneg fun T1 _ => hnn T0 T1

/-- There are at most `4^{|𝒯|}` partitions `𝒯 = 𝒯⁰ ∪ 𝒯* ∪ 𝒯†`. -/
theorem sum_pairs_le {α : Type*} [DecidableEq α] (Ds : Finset α) (f : Finset α → Finset α → ℝ)
    {M : ℝ} (hM : ∀ a b, f a b ≤ M) (hM0 : 0 ≤ M) :
    ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset, f T0 T1 ≤ 4 ^ Ds.card * M := by
  have h1 : ∀ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset, f T0 T1 ≤ 2 ^ Ds.card * M := by
    intro T0 _
    calc ∑ T1 ∈ (Ds \ T0).powerset, f T0 T1 ≤ ∑ _T1 ∈ (Ds \ T0).powerset, M :=
          sum_le_sum fun T1 _ => hM T0 T1
      _ = 2 ^ (Ds \ T0).card * M := by rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
      _ ≤ 2 ^ Ds.card * M := by
          refine mul_le_mul_of_nonneg_right ?_ hM0
          exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)
  calc ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset, f T0 T1
      ≤ ∑ _T0 ∈ Ds.powerset, 2 ^ Ds.card * M := sum_le_sum h1
    _ = 4 ^ Ds.card * M := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast
        rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow]; ring

end KSSS.Sec9
