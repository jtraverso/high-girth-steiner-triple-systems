/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Core

/-!
# §9: the iteration step with the parameters fixed

* `x_bounds`: the exponents of the Chernoff-type errors are at least `n^e`;
* `eps_ok`: the shift `ε = n^{−P}` of Corollary 2.7;
* `StepConcl`: the conclusion of the iteration step.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

universe u v

theorem x_bounds {g : ℕ} {σ β θ ρ ν e c₀ n m p q q₀ D ξ : ℝ} (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g)
    (h : RegD n m p q q₀ D ρ ν e c₀) (hξ : ξ ≤ 1 / 2) :
    n ^ e ≤ (n ^ (-θ) * p ^ 3 * q ^ 2 * m / (64 * D)) ^ 2 /
      (2 * (n ^ (-θ) * m + n ^ (-θ) * p ^ 3 * q ^ 2 * m / (64 * D))) ∧
    n ^ e ≤ (n ^ (-θ)) ^ 3 * ((1 - ξ) * (p ^ 2 * q * m)) / 20 ∧
    n ^ e ≤ (⌊n ^ (-θ) * p * m / 4⌋₊ : ℝ) ^ (4 * e) / 240 := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have hn1 := h.hn
  have hD := h.hD
  have hD0 : 0 < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hp := h.p0
  have hp1 := h.p1 (by linarith [hE.hec, hE.he0] : 0 ≤ c₀)
  have hq := h.q0
  have hq1 := h.hq1
  have hm := h.m0
  have hDq := h.Dq
  set r : ℝ := n ^ (-θ) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hW0 : 0 < n ^ e := Real.rpow_pos_of_pos hn0 _
  refine ⟨?_, ?_, ?_⟩
  · set t : ℝ := r * p ^ 3 * q ^ 2 * m / (64 * D) with ht
    have ht0 : 0 < t := by positivity
    have htD : 64 * D * t = r * m * (p ^ 3 * q ^ 2) := by rw [ht]; field_simp
    have hpq1 : p ^ 3 * q ^ 2 ≤ 1 := by
      calc p ^ 3 * q ^ 2 ≤ 1 * 1 := mul_le_mul (pow_le_one₀ hp.le hp1) (pow_le_one₀ hq.le hq1)
            (by positivity) zero_le_one
        _ = 1 := one_mul 1
    have hrm : 0 < r * m := by positivity
    have htle : t ≤ r * m := by
      have h1 : r * m * (p ^ 3 * q ^ 2) ≤ r * m * 1 := mul_le_mul_of_nonneg_left hpq1 hrm.le
      nlinarith only [h1, htD, hD, ht0]
    have l16 := h.low θ 1 6
    have a16 := h.absorb (k := 21) (by norm_num) (a := e)
      (b := 1 - ρ - (1 : ℕ) * θ - (6 : ℕ) * ν) (by push_cast; linarith)
    simp only [pow_one] at l16
    rw [← hr] at l16
    have hq4 : 1 ≤ D ^ 4 * q ^ 4 := by rw [← mul_pow]; exact one_le_pow₀ hDq
    -- `n^e·4rm ≤ t²`
    have key : n ^ e * (4 * (r * m)) ≤ t ^ 2 := by
      have h2 : (64 * D) ^ 2 * t ^ 2 = (r * m) * ((r * p ^ 6 * m) * q ^ 4) := by
        rw [← mul_pow, htD]; ring
      have h3 : 2 ^ 15 * D ^ 6 ≤ D ^ 21 := by
        calc 2 ^ 15 * D ^ 6 ≤ D ^ 15 * D ^ 6 := mul_le_mul_of_nonneg_right (h.two 15) (by positivity)
          _ = D ^ 21 := by ring
      have h4 : D ^ 6 * (2 ^ 14 * n ^ e) ≤ r * p ^ 6 * m := by
        have := mul_le_mul_of_nonneg_right h3 hW0.le
        nlinarith only [this, l16, a16]
      have h5 : (64 * D) ^ 2 * (n ^ e * (4 * (r * m))) ≤ (64 * D) ^ 2 * t ^ 2 := by
        rw [h2]
        have h6 : D ^ 4 * (2 ^ 14 * D ^ 2 * n ^ e) ≤ D ^ 4 * ((r * p ^ 6 * m) * q ^ 4) := by
          calc D ^ 4 * (2 ^ 14 * D ^ 2 * n ^ e) = D ^ 6 * (2 ^ 14 * n ^ e) := by ring
            _ ≤ r * p ^ 6 * m := h4
            _ ≤ (r * p ^ 6 * m) * (D ^ 4 * q ^ 4) := le_mul_of_one_le_right (by positivity) hq4
            _ = D ^ 4 * ((r * p ^ 6 * m) * q ^ 4) := by ring
        have h7 := le_of_mul_le_mul_left h6 (by positivity)
        calc (64 * D) ^ 2 * (n ^ e * (4 * (r * m))) = (r * m) * (2 ^ 14 * D ^ 2 * n ^ e) := by ring
          _ ≤ (r * m) * ((r * p ^ 6 * m) * q ^ 4) := mul_le_mul_of_nonneg_left h7 hrm.le
      exact le_of_mul_le_mul_left h5 (by positivity)
    rw [le_div_iff₀ (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hW0.le) key
    linarith
  · have l32 := h.low θ 3 2
    have a32 := h.absorb (k := 8) (by norm_num) (a := e)
      (b := 1 - ρ - (3 : ℕ) * θ - (2 : ℕ) * ν) (by push_cast; linarith)
    rw [← hr] at l32
    have h1 : 80 * D ≤ D ^ 8 := by
      calc 80 * D ≤ D ^ 7 * D := mul_le_mul_of_nonneg_right (le_trans (by norm_num) (h.two 7)) hD0.le
        _ = D ^ 8 := by ring
    have h2 := mul_le_mul_of_nonneg_right h1 hW0.le
    have h3 : 1 ≤ 2 * D * ((1 - ξ) * q) := by nlinarith only [hDq, hξ]
    have hY0 : 0 < r ^ 3 * p ^ 2 * m := by positivity
    have h4 : 2 * D * (20 * n ^ e) ≤ 2 * D * (r ^ 3 * ((1 - ξ) * (p ^ 2 * q * m))) := by
      calc 2 * D * (20 * n ^ e) ≤ r ^ 3 * p ^ 2 * m := by nlinarith only [h2, l32, a32]
        _ ≤ (r ^ 3 * p ^ 2 * m) * (2 * D * ((1 - ξ) * q)) := le_mul_of_one_le_right hY0.le h3
        _ = 2 * D * (r ^ 3 * ((1 - ξ) * (p ^ 2 * q * m))) := by ring
    have h5 := le_of_mul_le_mul_left h4 (by positivity)
    rw [le_div_iff₀ (by norm_num)]; linarith
  · have f1 := rpm_ge hE hg h
    rw [← hr] at f1
    have hn12 : 1 ≤ n ^ (1 / 2 : ℝ) := Real.one_le_rpow hn1 (by norm_num)
    have h50 : (32 : ℝ) ≤ D ^ 50 := le_trans (by norm_num) (h.two 50)
    have hX : 32 * n ^ (1 / 2 : ℝ) ≤ r * p * m :=
      (mul_le_mul_of_nonneg_right h50 (by linarith)).trans f1
    obtain ⟨w1, -, -⟩ := w0_bounds (X := r * p * m) (by linarith)
    have h1 : n ^ (1 / 2 : ℝ) ≤ (⌊r * p * m / 4⌋₊ : ℝ) := by linarith
    have h2 : (n ^ e) ^ 2 ≤ (⌊r * p * m / 4⌋₊ : ℝ) ^ (4 * e) := by
      calc (n ^ e) ^ 2 = (n ^ (1 / 2 : ℝ)) ^ (4 * e) := by
            rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul hn0.le]; congr 1; push_cast; ring
        _ ≤ _ := Real.rpow_le_rpow (by linarith) h1 (by linarith [hE.he0])
    have h3 : (240 : ℝ) ≤ n ^ e := le_trans (le_trans (by norm_num) (h.two 60)) h.hDn
    rw [le_div_iff₀ (by norm_num)]
    nlinarith only [h2, h3, hW0]

/-- **The shift of Corollary 2.7.** -/
theorem eps_ok {n : ℝ} {N g M X a : ℕ} (hn : 9 ≤ n) (hN1 : 1 ≤ N) (hN : (N : ℝ) ≤ n ^ M)
    (hX : X ≤ 9 * N ^ 3) (ha : a ≤ 6 * g) :
    (n ^ (6 * g * (3 * M + 1)))⁻¹ * (X : ℝ) ^ a ≤ 1 := by
  have hn0 : 0 < n := by linarith
  have h1 : (X : ℝ) ≤ n ^ (3 * M + 1) := by
    calc (X : ℝ) ≤ 9 * (N : ℝ) ^ 3 := by exact_mod_cast hX
      _ ≤ 9 * (n ^ M) ^ 3 := by gcongr
      _ = 9 * n ^ (3 * M) := by rw [← pow_mul]; congr 2; ring
      _ ≤ n * n ^ (3 * M) := mul_le_mul_of_nonneg_right hn (by positivity)
      _ = n ^ (3 * M + 1) := by ring
  have h2 : (X : ℝ) ^ a ≤ n ^ (6 * g * (3 * M + 1)) := by
    calc (X : ℝ) ^ a ≤ (n ^ (3 * M + 1)) ^ a := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 a
      _ ≤ (n ^ (3 * M + 1)) ^ (6 * g) := pow_le_pow_right₀ (one_le_pow₀ (by linarith)) ha
      _ = n ^ (6 * g * (3 * M + 1)) := by rw [← pow_mul]; congr 1; ring
  rw [inv_mul_le_iff₀ (by positivity), mul_one]
  exact h2

/-- The conclusion of the iteration step: an extension `π : Z → Θ` of the probability space and a random
set of triangles `𝓜 ⊆ 𝒜` covering all edges of `G` outside `G[U_{k+1}]` with probability `≥ 1 − ξ'`, such that the
updated data, conditioned on this event, are iteration-good for stage `k + 1`. -/
def StepConcl {V : Type u} [Fintype V] [DecidableEq V] {Θ : Type v} [Fintype Θ]
    (EG : Finset (Finset V)) (U : ℕ → Finset V)
    (ℓ g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (k : ℕ) (p q ξ' C' b' : ℝ) (ν : Θ → ℝ)
    (G A I D : Θ → Finset (Finset V)) : Prop :=
  open Classical in
  ∃ (Z : Type (max u v)) (_ : Fintype Z) (ν' : Z → ℝ) (π : Z → Θ) (M : Z → Finset (Finset V)),
    (∀ z, 0 ≤ ν' z) ∧ (∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), ν' z = ν θ) ∧
    (∀ z, ν (π z) ≠ 0 → M z ⊆ A (π z)) ∧
    ∑ z, ν' z * (if CovOut (U (k + 1)) (G (π z)) (M z) then 0 else 1) ≤ ξ' ∧
    IterGood EG U ℓ g F (k + 1) p q ξ' C' b'
      (condW ν' (fun z => CovOut (U (k + 1)) (G (π z)) (M z)))
      (fun z => updG (U (k + 1)) (G (π z)) (M z))
      (fun z => updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
      (fun z => I (π z)) (fun z => D (π z) ∪ M z)

end KSSS.Sec9
