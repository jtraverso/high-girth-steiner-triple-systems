/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Discrepancy of typical graphs (Kwan–Sah–Sawhney–Simkin, Definition 5.1 and Lemma 5.2)

An `n`-vertex graph is `(p, ξ)`-typical if every vertex has `(1 ± ξ) p n` neighbours and every
pair of distinct vertices has `(1 ± ξ) p² n` common neighbours. Lemma 5.2: for disjoint vertex
sets `S, T`, `|e(S, T) - p |S| |T|| ≤ 2 (ξ^{1/2} p n + √(p n)) √(|S| |T|)`.

Here `e(S, T) = Σ_{s ∈ S} |N(s) ∩ T|` (for disjoint `S, T` this is the number of edges between
them). The proof is the paper's: Cauchy–Schwarz and double counting of common neighbours.
Disjointness is not needed for the inequality with this definition of `e(S, T)`.
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Number of neighbours of `v` in `T`. -/
def degIn (T : Finset V) (v : V) : ℕ := (T.filter (G.Adj v)).card

/-- Number of common neighbours. -/
def codeg (v w : V) : ℕ := (univ.filter (fun u => G.Adj u v ∧ G.Adj u w)).card

/-- `e(S, T) = Σ_{s ∈ S} |N(s) ∩ T|`. -/
def eST (S T : Finset V) : ℕ := ∑ s ∈ S, degIn G T s

/-- `(p, ξ)`-typicality (Definition 5.1). -/
def IsTypical (p ξ : ℝ) : Prop :=
  (∀ v, (1 - ξ) * p * Fintype.card V ≤ G.degree v ∧ (G.degree v : ℝ) ≤ (1 + ξ) * p * Fintype.card V) ∧
  ∀ v w, v ≠ w → (1 - ξ) * p ^ 2 * Fintype.card V ≤ codeg G v w ∧
    (codeg G v w : ℝ) ≤ (1 + ξ) * p ^ 2 * Fintype.card V

theorem sum_degIn (T : Finset V) : ∑ v, (degIn G T v : ℝ) = ∑ t ∈ T, (G.degree t : ℝ) := by
  have h1 : ∀ v, (degIn G T v : ℝ) = ∑ t ∈ T, if G.Adj v t then (1 : ℝ) else 0 := by
    intro v; unfold degIn; rw [sum_boole]
  have h2 : ∀ t, (G.degree t : ℝ) = ∑ v, if G.Adj v t then (1 : ℝ) else 0 := by
    intro t
    rw [sum_boole, ← G.card_neighborFinset_eq_degree]
    congr 2
    ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  simp_rw [h1, h2]
  exact sum_comm

theorem sum_degIn_sq (T : Finset V) : ∑ v, (degIn G T v : ℝ) ^ 2 =
    ∑ t ∈ T, (G.degree t : ℝ) + ∑ t₁ ∈ T, ∑ t₂ ∈ T.erase t₁, (codeg G t₁ t₂ : ℝ) := by
  have h1 : ∀ v, (degIn G T v : ℝ) ^ 2 =
      ∑ t₁ ∈ T, ∑ t₂ ∈ T, (if G.Adj v t₁ then (1 : ℝ) else 0) * (if G.Adj v t₂ then 1 else 0) := by
    intro v
    unfold degIn
    rw [sq, ← sum_boole, Finset.sum_mul_sum]
    all_goals simp
  have hdeg : ∀ t, (G.degree t : ℝ) = ∑ v, if G.Adj v t then (1 : ℝ) else 0 := by
    intro t
    rw [sum_boole, ← G.card_neighborFinset_eq_degree]
    congr 2
    ext v; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
  have hcod : ∀ t₁ t₂, (codeg G t₁ t₂ : ℝ) =
      ∑ v, (if G.Adj v t₁ then (1 : ℝ) else 0) * (if G.Adj v t₂ then 1 else 0) := by
    intro t₁ t₂
    unfold codeg
    rw [← sum_boole]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : G.Adj v t₁ <;> by_cases h2 : G.Adj v t₂ <;>
      simp [h1, h2]
  simp_rw [h1]
  rw [sum_comm]
  refine (sum_congr rfl fun t₁ ht₁ => ?_).trans sum_add_distrib
  rw [sum_comm, ← add_sum_erase _ _ ht₁]
  congr 1
  · rw [hdeg]
    refine sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  · refine sum_congr rfl fun t₂ _ => ?_
    rw [hcod]

variable {G}

/-- **Lemma 5.2.** In a `(p, ξ)`-typical graph (`p, ξ ∈ (0, 1)`), for all vertex sets `S, T`,
`|e(S, T) - p |S| |T|| ≤ 2 (ξ^{1/2} p n + √(p n)) √(|S| |T|)`. -/
theorem discrepancy {p ξ : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hξ0 : 0 < ξ) (hξ1 : ξ < 1)
    (hG : IsTypical G p ξ) (S T : Finset V) :
    |(eST G S T : ℝ) - p * S.card * T.card| ≤
      2 * (Real.sqrt ξ * p * Fintype.card V + Real.sqrt (p * Fintype.card V)) *
        Real.sqrt (S.card * T.card) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : ℝ := (S.card : ℝ) with hs
  set t : ℝ := (T.card : ℝ) with ht
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := Nat.cast_nonneg _
  have htn : t ≤ n := by rw [ht, hn]; exact_mod_cast card_le_univ T
  -- the deviation as a sum
  set a : V → ℝ := fun v => (degIn G T v : ℝ) - p * t with ha
  have hD : (eST G S T : ℝ) - p * s * t = ∑ v ∈ S, a v := by
    simp only [ha, eST, Nat.cast_sum, sum_sub_distrib, sum_const, nsmul_eq_mul, hs]
    ring
  -- Cauchy–Schwarz
  have hCS : (∑ v ∈ S, a v) ^ 2 ≤ s * ∑ v, a v ^ 2 := by
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [← hs]
    exact mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg (subset_univ _)
      fun v _ _ => sq_nonneg _) hs0
  -- expanding the square
  have hexp : ∑ v, a v ^ 2 = ∑ v, (degIn G T v : ℝ) ^ 2 - 2 * p * t * ∑ v, (degIn G T v : ℝ) +
      p ^ 2 * t ^ 2 * n := by
    have h1 : ∀ v, a v ^ 2 =
        (degIn G T v : ℝ) ^ 2 - 2 * p * t * (degIn G T v : ℝ) + p ^ 2 * t ^ 2 := by
      intro v; simp only [ha]; ring
    rw [sum_congr rfl (fun v _ => h1 v), sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
      card_univ, nsmul_eq_mul, ← hn]
    ring
  -- bounds from typicality
  have hdegU : ∑ t' ∈ T, (G.degree t' : ℝ) ≤ t * ((1 + ξ) * p * n) := by
    calc ∑ t' ∈ T, (G.degree t' : ℝ) ≤ ∑ _t' ∈ T, (1 + ξ) * p * n :=
          sum_le_sum fun v _ => (hG.1 v).2
      _ = t * ((1 + ξ) * p * n) := by rw [sum_const, nsmul_eq_mul]
  have hdegL : t * ((1 - ξ) * p * n) ≤ ∑ t' ∈ T, (G.degree t' : ℝ) := by
    calc t * ((1 - ξ) * p * n) = ∑ _t' ∈ T, (1 - ξ) * p * n := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ t' ∈ T, (G.degree t' : ℝ) := sum_le_sum fun v _ => (hG.1 v).1
  have hcodU : ∑ t₁ ∈ T, ∑ t₂ ∈ T.erase t₁, (codeg G t₁ t₂ : ℝ) ≤
      t * (t - 1) * ((1 + ξ) * p ^ 2 * n) := by
    calc ∑ t₁ ∈ T, ∑ t₂ ∈ T.erase t₁, (codeg G t₁ t₂ : ℝ)
        ≤ ∑ t₁ ∈ T, ∑ _t₂ ∈ T.erase t₁, (1 + ξ) * p ^ 2 * n :=
          sum_le_sum fun t₁ _ => sum_le_sum fun t₂ ht₂ =>
            (hG.2 t₁ t₂ (Ne.symm (ne_of_mem_erase ht₂))).2
      _ = ∑ t₁ ∈ T, (t - 1) * ((1 + ξ) * p ^ 2 * n) := by
          refine sum_congr rfl fun t₁ ht₁ => ?_
          rw [sum_const, card_erase_of_mem ht₁, nsmul_eq_mul, ht]
          rw [Nat.cast_sub (card_pos.2 ⟨t₁, ht₁⟩)]
          simp
      _ = t * (t - 1) * ((1 + ξ) * p ^ 2 * n) := by rw [sum_const, nsmul_eq_mul, ← ht]; ring
  have hsq : ∑ v, a v ^ 2 ≤ 2 * t * p * n + 3 * ξ * t ^ 2 * p ^ 2 * n := by
    rw [hexp, sum_degIn_sq, sum_degIn]
    have hpt : 0 ≤ 2 * p * t := by positivity
    have h1 : -(2 * p * t * ∑ t' ∈ T, (G.degree t' : ℝ)) ≤ -(2 * p * t * (t * ((1 - ξ) * p * n))) :=
      neg_le_neg (mul_le_mul_of_nonneg_left hdegL hpt)
    have h2 : t * ((1 + ξ) * p * n) * (1 - p) ≤ 2 * t * p * n := by
      have : 0 ≤ t * p * n := by positivity
      nlinarith
    nlinarith [hdegU, hcodU, h1, h2]
  -- combine
  have hmain : ((eST G S T : ℝ) - p * s * t) ^ 2 ≤ 2 * s * t * p * n + 3 * ξ * s * t * p ^ 2 * n ^ 2 := by
    rw [hD]
    refine hCS.trans ?_
    have h3 : 3 * ξ * t ^ 2 * p ^ 2 * n ≤ 3 * ξ * t * p ^ 2 * n ^ 2 := by
      have : 0 ≤ 3 * ξ * t * p ^ 2 * n := by positivity
      nlinarith
    nlinarith [mul_le_mul_of_nonneg_left (hsq.trans (add_le_add (le_refl _) h3)) hs0]
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine hmain.trans ?_
  have hξs := Real.sq_sqrt hξ0.le
  have hpn := Real.sq_sqrt (show 0 ≤ p * n by positivity)
  have hst := Real.sq_sqrt (show 0 ≤ s * t by positivity)
  have h0 : 0 ≤ Real.sqrt ξ * p * n * Real.sqrt (p * n) := by positivity
  calc 2 * s * t * p * n + 3 * ξ * s * t * p ^ 2 * n ^ 2
      ≤ 4 * (s * t) * (Real.sqrt ξ ^ 2 * p ^ 2 * n ^ 2 + Real.sqrt (p * n) ^ 2 +
          2 * (Real.sqrt ξ * p * n * Real.sqrt (p * n))) := by
        rw [hξs, hpn]
        have : 0 ≤ s * t * (Real.sqrt ξ * p * n * Real.sqrt (p * n)) := by positivity
        nlinarith [mul_nonneg (mul_nonneg hs0 ht0) hξ0.le, mul_nonneg hs0 ht0,
          mul_nonneg (mul_nonneg (mul_nonneg hs0 ht0) hξ0.le) (sq_nonneg (p * n))]
    _ = (2 * (Real.sqrt ξ * p * n + Real.sqrt (p * n)) * Real.sqrt (s * t)) ^ 2 := by
        rw [mul_pow, hst]; ring

end KSSS
