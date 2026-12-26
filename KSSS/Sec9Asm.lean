/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ProcC

/-!
# §9, stages A–C: tools for the assembly over `(θ, R, e)`

* **`asm_abstract`**: the probabilistic skeleton of the assembly. Coins `e` (law `Pe`) and an
  outcome `x` (law `μ`, here `x = (θ, R)`); a good event `Good e x` whose failure, averaged over
  `e`, is at most `η`; a bad set of coins (`𝔉^sup(e)` not well-spread) of probability `≤ ζ`; and
  for every coin outside it whose good event has probability `≥ 1/2`, the conclusion of Theorem 8.1
  fails jointly with the good event with probability `≤ h` (`stage_C`). Then the probability that
  the good event fails, or the conclusion fails, or `e` is bad, is at most `3η + ζ + h` (Markov over
  `e` in the form "a coin with failure `> 1/2` costs at most twice its failure").
* `sum_prod_fst`, `sum_prod_le`: sums over a product space `Θ × Ω` with weights `ν θ · μ ω`.
* `IsWellSpread.mono`: monotonicity of Definition 6.1 in `(y, z)`.
* **`as_card_bounds`**: at an outcome where stage A succeeded, `n ≤ |𝒜*| ≤ n³` (from
  `p n² ≤ 4|E(G*)|`, `p² q n |E(G*)| ≤ 24|𝒜*|` and the slacks `24 n^{1−β} ≤ p²qn`,
  `4 n^{2−β} ≤ p n²`), which makes `stageB_fail_unif` applicable.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg

theorem ind_nonneg' {P : Prop} [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

theorem ind_le_one' {P : Prop} [Decidable P] : (if P then (1 : ℝ) else 0) ≤ 1 := by
  split_ifs <;> norm_num

open Classical in
/-- **The skeleton of the assembly of stages A–C.** -/
theorem asm_abstract {E X : Type*} [Fintype E] [Fintype X] (Pe : E → ℝ) (hPe : ∀ e, 0 ≤ Pe e)
    (hPe1 : ∑ e, Pe e = 1) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (Good Fail : E → X → Prop) (EBad : E → Prop) {η ζ h : ℝ}
    (hη : ∑ e, Pe e * ∑ x, μ x * (if Good e x then 0 else 1) ≤ η)
    (hζ : ∑ e, Pe e * (if EBad e then 1 else 0) ≤ ζ)
    (hC : ∀ e, ¬ EBad e → 1 / 2 ≤ ∑ x, μ x * (if Good e x then 1 else 0) →
      ∑ x, μ x * (if Good e x ∧ Fail e x then 1 else 0) ≤ h) (h0 : 0 ≤ h) :
    ∑ e, Pe e * ∑ x, μ x * (if Good e x ∧ ¬ Fail e x ∧ ¬ EBad e then 0 else 1) ≤
      3 * η + ζ + h := by
  have hper : ∀ e, ∑ x, μ x * (if Good e x ∧ ¬ Fail e x ∧ ¬ EBad e then (0 : ℝ) else 1) ≤
      (if EBad e then 1 else 0) + 3 * ∑ x, μ x * (if Good e x then (0 : ℝ) else 1) + h := by
    intro e
    set a := ∑ x, μ x * (if Good e x then (0 : ℝ) else 1) with ha
    have ha0 : 0 ≤ a := sum_nonneg fun x _ => mul_nonneg (hμ x) (by split_ifs <;> norm_num)
    have hle1 : ∑ x, μ x * (if Good e x ∧ ¬ Fail e x ∧ ¬ EBad e then (0 : ℝ) else 1) ≤ 1 := by
      rw [← hμ1]
      exact sum_le_sum fun x _ => by
        have := hμ x; split_ifs <;> nlinarith
    by_cases hEB : EBad e
    · rw [if_pos hEB]; nlinarith
    rw [if_neg hEB]
    by_cases ha2 : 1 / 2 < a
    · nlinarith
    push_neg at ha2
    have hsplit : ∑ x, μ x * (if Good e x then (1 : ℝ) else 0) = 1 - a := by
      have e1 : ∑ x, μ x * (if Good e x then (1 : ℝ) else 0) + a = ∑ x, μ x := by
        rw [ha, ← sum_add_distrib]
        exact sum_congr rfl fun x _ => by split_ifs <;> ring
      linarith
    have hb := hC e hEB (by rw [hsplit]; linarith)
    have hpt : ∑ x, μ x * (if Good e x ∧ ¬ Fail e x ∧ ¬ EBad e then (0 : ℝ) else 1) =
        a + ∑ x, μ x * (if Good e x ∧ Fail e x then 1 else 0) := by
      rw [ha, ← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      by_cases hG : Good e x <;> by_cases hF : Fail e x <;> simp [hG, hF, hEB]
    rw [hpt]; linarith
  calc ∑ e, Pe e * ∑ x, μ x * (if Good e x ∧ ¬ Fail e x ∧ ¬ EBad e then (0 : ℝ) else 1)
      ≤ ∑ e, Pe e * ((if EBad e then 1 else 0) +
          3 * ∑ x, μ x * (if Good e x then (0 : ℝ) else 1) + h) :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hper e) (hPe e)
    _ = ∑ e, Pe e * (if EBad e then 1 else 0) +
          3 * ∑ e, Pe e * ∑ x, μ x * (if Good e x then (0 : ℝ) else 1) + h * ∑ e, Pe e := by
        have hq : ∀ e, Pe e * ((if EBad e then 1 else 0) +
            3 * ∑ x, μ x * (if Good e x then (0 : ℝ) else 1) + h) =
            Pe e * (if EBad e then 1 else 0) +
            3 * (Pe e * ∑ x, μ x * (if Good e x then (0 : ℝ) else 1)) + h * Pe e := fun e => by ring
        rw [sum_congr rfl fun e _ => hq e, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum]
    _ ≤ 3 * η + ζ + h := by rw [hPe1]; linarith

/-- Sums over a product space of a function of the first coordinate. -/
theorem sum_prod_fst {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] (ν : Θ → ℝ) (μ : Ω → ℝ)
    (hμ1 : ∑ ω, μ ω = 1) (f : Θ → ℝ) :
    ∑ x : Θ × Ω, ν x.1 * μ x.2 * f x.1 = ∑ θ, ν θ * f θ := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun θ _ => ?_
  calc ∑ ω, ν θ * μ ω * f θ = (∑ ω, μ ω) * (ν θ * f θ) := by
        rw [sum_mul]; exact sum_congr rfl fun ω _ => by ring
    _ = ν θ * f θ := by rw [hμ1, one_mul]

/-- A sum over a product space bounded fibrewise. -/
theorem sum_prod_le {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    (μ : Ω → ℝ) (f : Θ × Ω → ℝ) (B : Θ → ℝ) (hB : ∀ θ, ν θ ≠ 0 → ∑ ω, μ ω * f (θ, ω) ≤ B θ) :
    ∑ x : Θ × Ω, ν x.1 * μ x.2 * f x ≤ ∑ θ, ν θ * B θ := by
  rw [Fintype.sum_prod_type]
  refine sum_le_sum fun θ _ => ?_
  by_cases h0 : ν θ = 0
  · simp [h0]
  calc ∑ ω, ν θ * μ ω * f (θ, ω) = ν θ * ∑ ω, μ ω * f (θ, ω) := by
        rw [mul_sum]; exact sum_congr rfl fun ω _ => by ring
    _ ≤ ν θ * B θ := mul_le_mul_of_nonneg_left (hB θ h0) (hν θ)

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
/-- **Definition 6.1 is monotone** in `(y, z)`. -/
theorem IsWellSpread.mono {U : ℕ → Finset V} {k j : ℕ} {y z y' z' : ℝ}
    {𝔉 : Finset (Finset (Finset V))} (h : IsWellSpread U k j y z 𝔉) (hy : y ≤ y') (hz : z ≤ z') :
    IsWellSpread U k j y' z' 𝔉 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hP : ∀ t : ℕ → ℕ, 0 ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := fun t =>
    prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  refine ⟨h1, fun 𝓡 h𝓡 t => (h2 𝓡 h𝓡 t).trans ?_, fun T T' t => (h3 T T' t).trans ?_,
    fun hj T e he hT => (h4 hj T e he hT).trans hz, fun T t => (h5 T t).trans ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) (hP t)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) (hP t)
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (by positivity)) (hP t)

/-- **The size of `𝒜*`** at an outcome where stage A succeeded: `n ≤ |𝒜*| ≤ n³`. -/
theorem as_card_bounds {U : ℕ → Finset V} {k ℓ g : ℕ} {G A R As : Finset (Finset V)}
    {p q ξ K ε β C : ℝ} (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k)
    (hG : ∀ x ∈ G, x.card = 2 ∧ x ⊆ U k) (hA : ∀ t ∈ A, t.card = 3 ∧ tEdges t ⊆ G)
    (hR : ∀ x ∈ R, IsCross U k x) (hTyp : IterTyp U k ℓ G A p q ξ 4) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ 1 / 8) (hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8)
    (hreg : RegOut (Gstar U k G R) (Astar0 A (Gstar U k G R)) As (U k).card (p * √q))
    (hq0 : 0 < q) (hβ1 : β ≤ 1) (hsl : SlackB g K β ε C ((U k).card : ℝ) p q) :
    ((U k).card : ℝ) ≤ As.card ∧ (As.card : ℝ) ≤ ((U k).card : ℝ) ^ 3 := by
  obtain ⟨hn1, hp0, hp1, -, -, -, -, -, -, -, S5, S6, -, hN1'⟩ := hsl
  set n : ℝ := ((U k).card : ℝ) with hn
  set Gs := Gstar U k G R
  have hn0 : 0 < n := by linarith
  have hGs : ∀ x ∈ Gs, x ∈ G := fun x hx => (mem_Gstar.1 hx).1
  have hGs2 : ∀ x ∈ Gs, x.card = 2 := fun x hx => (hG x (hGs x hx)).1
  have hA' : ∀ t ∈ As, t.card = 3 ∧ tEdges t ⊆ Gs := by
    intro t ht
    obtain ⟨htA, hts⟩ := mem_filter.1 (hreg.1 ht)
    exact ⟨(hA t htA).1, hts⟩
  have hAs : ∀ t ∈ As, t.card = 3 ∧ t ⊆ U k := fun t ht =>
    ⟨(hA' t ht).1, tri_subset_U (fun x hx => hG x (hGs x hx)) hA' ht⟩
  have hmG := card_Gstar_ge hkℓ hsub hG hR hTyp
  have hm : p * n ^ 2 ≤ 4 * (Gs.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ p * n)
    have h2 := mul_le_mul_of_nonneg_right hξ (by positivity : (0 : ℝ) ≤ p * n * n)
    have h3 : (0 : ℝ) ≤ p * n * n := by positivity
    nlinarith
  have hm0 : 0 < (Gs.card : ℝ) := by
    have : 0 < p * n ^ 2 := by positivity
    linarith
  have hne : Gs.Nonempty := card_pos.1 (by exact_mod_cast hm0)
  have h24 : p ^ 2 * q * n * Gs.card ≤ 24 * (As.card : ℝ) := by
    have hav := avg_regOut hGs2 hA' hne hreg.2
    rw [mul_pow, Real.sq_sqrt hq0.le] at hav
    have hc : 0 ≤ p ^ 2 * q * n / 4 := by positivity
    have hlo := (abs_le.1 hav).1
    have h1 : n ^ (-(1 / 4 : ℝ)) * (p ^ 2 * q * n / 4) ≤ 1 / 2 * (p ^ 2 * q * n / 4) :=
      mul_le_mul_of_nonneg_right hN1' hc
    have h2 : p ^ 2 * q * n / 8 ≤ 3 * (As.card : ℝ) / Gs.card := by linarith
    rw [le_div_iff₀ hm0] at h2
    linarith
  have ha3 : (As.card : ℝ) ≤ n ^ 3 := by
    have hsub3 : As ⊆ (U k).powersetCard 3 := fun t ht =>
      mem_powersetCard.2 ⟨(hAs t ht).2, (hAs t ht).1⟩
    have h1 := card_le_card hsub3
    rw [card_powersetCard] at h1
    have h2 := Nat.choose_le_pow (U k).card 3
    rw [hn]; exact_mod_cast h1.trans h2
  refine ⟨?_, ha3⟩
  -- `96 n^{3 − 2β} ≤ (p² q n)(p n²) ≤ 96 |𝒜*|` and `n ≤ n^{3 − 2β}`
  have hprod : n ^ (1 - β) * n ^ (2 - β) = n ^ (3 - 2 * β) := by
    rw [← Real.rpow_add hn0]; ring_nf
  have hle : n ≤ n ^ (3 - 2 * β) := by
    calc n = n ^ (1 : ℝ) := (Real.rpow_one n).symm
      _ ≤ n ^ (3 - 2 * β) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hX : 0 ≤ n ^ (1 - β) := Real.rpow_nonneg hn0.le _
  have hY : 0 ≤ n ^ (2 - β) := Real.rpow_nonneg hn0.le _
  have hpq : 0 ≤ p ^ 2 * q * n := by positivity
  have h96 : 96 * n ^ (3 - 2 * β) ≤ (p ^ 2 * q * n) * (p * n ^ 2) := by
    rw [← hprod]
    have := mul_le_mul S5 S6 (by positivity) hpq
    linarith
  have h4 : (p ^ 2 * q * n) * (p * n ^ 2) ≤ (p ^ 2 * q * n) * (4 * Gs.card) :=
    mul_le_mul_of_nonneg_left hm hpq
  nlinarith

end KSSS.Sec9
