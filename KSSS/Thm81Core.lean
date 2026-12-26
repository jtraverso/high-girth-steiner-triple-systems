/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Thm81Arith
public import KSSS.Theorem84

/-!
# §8, proof of Theorem 8.1 at one outcome of the initial data

* `half_pow_le`: `2^{−⌊w⌋} ≤ h/3` if `h ≥ e^{−w/4}` and `w ≥ 12`;
* `trunc81`: the truncation `r = min(s, R)` of the proof of Theorem 8.1;
* `reg81`: the numerical conditions of (8.1) in the regime `n = w^{3P}`, `δ = w^{−3}`;
* `one_outcome81`: (8.1) and its evaluation at one outcome, `r₁, r₂` small;
* **`core81`**: at an outcome where the conclusion of Theorem 8.4 fails with probability `≤ h`,
  for all `τ ≤ τ_cut`, `Ds ⊆ 𝒜`, `Es ⊆ E`:
  `P(Ds ⊆ 𝒞(τ), Es ∩ E(𝒞(τ)) = ∅) ≤ (K|E|/|𝒜|)^{|Ds|} (K p(τ))^{|Es|} + 2h`, `K = 16 e^{2 + g²C}`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset Pseudorandom KSSS.Process KSSS.Traj

theorem exp_half_le_two : Real.exp (1 / 2) ≤ 2 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 1 = Real.exp (1 / 2) * Real.exp (1 / 2) := by
    rw [← Real.exp_add]; norm_num
  have h0 := Real.exp_pos (1 / 2)
  nlinarith

/-- `2^{−⌊w⌋} ≤ h/3`. -/
theorem half_pow_le {w h : ℝ} (hw : 12 ≤ w) (hh : Real.exp (-(w / 4)) ≤ h) :
    ((1 : ℝ) / 2) ^ ⌊w⌋₊ ≤ h / 3 := by
  set R := ⌊w⌋₊
  have hR : w - 1 ≤ R := by have := Nat.lt_floor_add_one w; linarith
  have h1 : (1 : ℝ) / 2 ≤ Real.exp (-(1 / 2)) := by
    rw [Real.exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (Real.exp_pos _) exp_half_le_two
  have h2 : ((1 : ℝ) / 2) ^ R ≤ Real.exp (-((R : ℝ) / 2)) := by
    calc ((1 : ℝ) / 2) ^ R ≤ Real.exp (-(1 / 2)) ^ R := pow_le_pow_left₀ (by norm_num) h1 R
      _ = Real.exp (-((R : ℝ) / 2)) := by rw [← Real.exp_nat_mul]; congr 1; ring
  have h3 : Real.exp (-((R : ℝ) / 2)) ≤ Real.exp (-((w - 1) / 2)) := Real.exp_le_exp.2 (by linarith)
  have h4 : 3 * Real.exp (-((w - 1) / 2)) ≤ Real.exp (-(w / 4)) := by
    have e : Real.exp (-(w / 4)) = Real.exp ((w - 2) / 4) * Real.exp (-((w - 1) / 2)) := by
      rw [← Real.exp_add]; congr 1; ring
    have : 3 ≤ Real.exp ((w - 2) / 4) := by
      have := Real.add_one_le_exp ((w - 2) / 4); linarith
    rw [e]; nlinarith [Real.exp_pos (-((w - 1) / 2))]
  linarith

/-- **The truncation** `r = min(s, R)` (proof of Theorem 8.1). -/
theorem trunc81 {α β : Type*} [DecidableEq α] [DecidableEq β] (Ds : Finset α) (Es : Finset β)
    {p a c h : ℝ} {R : ℕ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h0 : 0 ≤ h) (h1 : h ≤ 1)
    (hR : ((1 : ℝ) / 2) ^ R ≤ h / 3)
    (hP : ∀ Ds' ⊆ Ds, ∀ Es' ⊆ Es, Ds'.card ≤ R → Es'.card ≤ R →
      p ≤ a ^ Ds'.card * c ^ Es'.card + h) :
    p ≤ (2 * a) ^ Ds.card * (2 * c) ^ Es.card + 2 * h := by
  obtain ⟨D1, hD1, hD1c⟩ := exists_subset_card_eq (min_le_left Ds.card R)
  obtain ⟨E1, hE1, hE1c⟩ := exists_subset_card_eq (min_le_left Es.card R)
  have hr1 : min Ds.card R ≤ R := min_le_right _ _
  have hr2 : min Es.card R ≤ R := min_le_right _ _
  have b1 := hP D1 hD1 E1 hE1 (hD1c ▸ hr1) (hE1c ▸ hr2)
  have b2 := hP D1 hD1 ∅ (empty_subset _) (hD1c ▸ hr1) (by simp)
  have b3 := hP ∅ (empty_subset _) E1 hE1 (by simp) (hE1c ▸ hr2)
  have b4 := hP ∅ (empty_subset _) ∅ (empty_subset _) (by simp) (by simp)
  rw [hD1c, hE1c] at b1
  rw [hD1c, card_empty, pow_zero, mul_one] at b2
  rw [hE1c, card_empty, pow_zero, one_mul] at b3
  simp only [card_empty, pow_zero, mul_one] at b4
  have hu : p ≤ min a 1 ^ min Ds.card R * min c 1 ^ min Es.card R + h := by
    rcases le_total a 1 with ha1 | ha1 <;> rcases le_total c 1 with hc1 | hc1
    · rw [min_eq_left ha1, min_eq_left hc1]; exact b1
    · rw [min_eq_left ha1, min_eq_right hc1, one_pow, mul_one]; exact b2
    · rw [min_eq_right ha1, min_eq_left hc1, one_pow, one_mul]; exact b3
    · rw [min_eq_right ha1, min_eq_right hc1, one_pow, one_pow, mul_one]; exact b4
  have key : ∀ (x : ℝ) (s : ℕ), 0 ≤ x →
      min x 1 ^ min s R ≤ min (2 * x) 1 ^ s + h / 3 := by
    intro x s hx
    have hm0 : 0 ≤ min x 1 := le_min hx zero_le_one
    have hm1 : min x 1 ≤ 1 := min_le_right _ _
    have hm2 : 0 ≤ min (2 * x) 1 := le_min (by linarith) zero_le_one
    by_cases hs : s ≤ R
    · rw [min_eq_left hs]
      have : min x 1 ≤ min (2 * x) 1 := min_le_min (by linarith) le_rfl
      have := pow_le_pow_left₀ hm0 this s
      linarith
    · push_neg at hs
      rw [min_eq_right hs.le]
      by_cases h2x : 1 ≤ 2 * x
      · rw [min_eq_right h2x, one_pow]
        have := pow_le_one₀ (n := R) hm0 hm1
        linarith
      · push_neg at h2x
        rw [min_eq_left (show x ≤ 1 by linarith)]
        have : x ^ R ≤ (1 / 2) ^ R := pow_le_pow_left₀ hx (by linarith) R
        have := pow_nonneg hm2 s
        linarith
  have ku := key a Ds.card ha
  have kv := key c Es.card hc
  have hu0 : 0 ≤ min a 1 ^ min Ds.card R := pow_nonneg (le_min ha zero_le_one) _
  have hv0 : 0 ≤ min c 1 ^ min Es.card R := pow_nonneg (le_min hc zero_le_one) _
  have hu'0 : 0 ≤ min (2 * a) 1 ^ Ds.card := pow_nonneg (le_min (by linarith) zero_le_one) _
  have hv'0 : 0 ≤ min (2 * c) 1 ^ Es.card := pow_nonneg (le_min (by linarith) zero_le_one) _
  have hu'1 : min (2 * a) 1 ^ Ds.card ≤ 1 :=
    pow_le_one₀ (le_min (by linarith) zero_le_one) (min_le_right _ _)
  have hv'1 : min (2 * c) 1 ^ Es.card ≤ 1 :=
    pow_le_one₀ (le_min (by linarith) zero_le_one) (min_le_right _ _)
  have hprod : min a 1 ^ min Ds.card R * min c 1 ^ min Es.card R ≤
      (min (2 * a) 1 ^ Ds.card + h / 3) * (min (2 * c) 1 ^ Es.card + h / 3) :=
    mul_le_mul ku kv hv0 (by linarith)
  have hexp : (min (2 * a) 1 ^ Ds.card + h / 3) * (min (2 * c) 1 ^ Es.card + h / 3) ≤
      min (2 * a) 1 ^ Ds.card * min (2 * c) 1 ^ Es.card + h := by
    nlinarith [mul_le_mul_of_nonneg_left hu'1 h0, mul_le_mul_of_nonneg_left hv'1 h0,
      mul_le_mul_of_nonneg_left h1 h0]
  have hfin : min (2 * a) 1 ^ Ds.card * min (2 * c) 1 ^ Es.card ≤
      (2 * a) ^ Ds.card * (2 * c) ^ Es.card :=
    mul_le_mul (pow_le_pow_left₀ (le_min (by linarith) zero_le_one) (min_le_left _ _) _)
      (pow_le_pow_left₀ (le_min (by linarith) zero_le_one) (min_le_left _ _) _) hv'0
      (pow_nonneg (by linarith) _)
  linarith

/-- **The numerical conditions of (8.1)** in the regime `n = w^{3P}`, `δ = w^{−3}`,
`h = n^{1/2} = w^Q`, `p_min = 1/(2w³)`, `r₁, r₂ ≤ w`. -/
theorem reg81 {w E A τ rl : ℝ} {P Q r1 r2 : ℕ} (hw1 : 30 ≤ w) (hwP : 108 * (P : ℝ) ≤ w)
    (hwK : 16 / (3 * rl) ≤ w) (hrl : 0 < rl) (hQP : 2 * Q = 3 * P) (hQ : 15 ≤ Q)
    (hElo : w ^ (6 * P - 3) ≤ E) (hEhi : E ≤ w ^ (6 * P)) (hA : w ^ (3 * P - 3) * E ≤ A)
    (hτ : 1 / (2 * w ^ 3) ≤ (E - 3 * τ) / E) (hr1 : (r1 : ℝ) ≤ w) (hr2 : (r2 : ℝ) ≤ w) :
    ((r1 : ℝ) + r2) ^ 2 * w ^ Q ≤ 1 / w ^ 3 * (3 * (A / E) * (1 / (2 * w ^ 3)) ^ 2 * rl) ∧
    9 * (1 / w ^ 3) * ((r1 : ℝ) + r2) * Real.log (E / 3 + 1) ≤ 1 ∧
    (r1 : ℝ) * ((r2 : ℝ) + 3 * r1) ≤ E / 3 - τ + 1 ∧
    τ + 1 ≤ E / 3 := by
  have hw0 : 0 < w := by linarith
  have hw1' : 1 ≤ w := by linarith
  have hP : 10 ≤ P := by omega
  have hE0 : 0 < E := lt_of_lt_of_le (by positivity) hElo
  have hr10 : (0 : ℝ) ≤ r1 := Nat.cast_nonneg _
  have hr20 : (0 : ℝ) ≤ r2 := Nat.cast_nonneg _
  have hS : (r1 : ℝ) + r2 ≤ 2 * w := by linarith
  have hS0 : (0 : ℝ) ≤ r1 + r2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- the pair condition
    have hS2 : ((r1 : ℝ) + r2) ^ 2 ≤ 4 * w ^ 2 := by nlinarith
    have hdom : 16 / (3 * rl) * w ^ (Q + 11) ≤ w ^ (3 * P - 3) := dom hw1' hwK (by omega)
    have hdom' : 16 * w ^ (Q + 11) ≤ 3 * rl * w ^ (3 * P - 3) := by
      have e : 16 * w ^ (Q + 11) = 3 * rl * (16 / (3 * rl) * w ^ (Q + 11)) := by
        field_simp
      rw [e]; exact mul_le_mul_of_nonneg_left hdom (by positivity)
    have e1 : 1 / w ^ 3 * (3 * (A / E) * (1 / (2 * w ^ 3)) ^ 2 * rl) =
        3 * rl * A / (4 * E * w ^ 9) := by
      field_simp; ring
    rw [e1, le_div_iff₀ (by positivity)]
    calc ((r1 : ℝ) + r2) ^ 2 * w ^ Q * (4 * E * w ^ 9)
        ≤ 4 * w ^ 2 * w ^ Q * (4 * E * w ^ 9) := by gcongr
      _ = 16 * w ^ (Q + 11) * E := by ring
      _ ≤ 3 * rl * w ^ (3 * P - 3) * E := mul_le_mul_of_nonneg_right hdom' hE0.le
      _ ≤ 3 * rl * A := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hA (by positivity)
  · -- the logarithm
    have hL1 : Real.log (E / 3 + 1) ≤ Real.log E := by
      apply Real.log_le_log (by positivity)
      have : (30 : ℝ) ≤ E := le_trans (le_trans hw1 (by
        calc w = w ^ 1 := (pow_one w).symm
          _ ≤ w ^ (6 * P - 3) := pow_le_pow_right₀ hw1' (by omega))) hElo
      linarith
    have hL2 : Real.log E ≤ 6 * P * w := by
      calc Real.log E ≤ Real.log (w ^ (6 * P)) := Real.log_le_log hE0 hEhi
        _ = (6 * P : ℕ) * Real.log w := Real.log_pow _ _
        _ ≤ (6 * P : ℕ) * w := by
            apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
            have := Real.log_le_sub_one_of_pos hw0; linarith
        _ = 6 * P * w := by push_cast; ring
    have hL0 : 0 ≤ Real.log (E / 3 + 1) := Real.log_nonneg (by linarith)
    calc 9 * (1 / w ^ 3) * ((r1 : ℝ) + r2) * Real.log (E / 3 + 1)
        ≤ 9 * (1 / w ^ 3) * (2 * w) * (6 * P * w) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hS (by positivity)) (hL1.trans hL2) hL0
          positivity
      _ = 108 * P / w := by field_simp; ring
      _ ≤ 1 := by rw [div_le_one hw0]; exact hwP
  · -- the room left
    have hgap : E / (2 * w ^ 3) ≤ E - 3 * τ := by
      have := mul_le_mul_of_nonneg_left hτ hE0.le
      rw [mul_div_cancel₀ _ hE0.ne'] at this
      calc E / (2 * w ^ 3) = E * (1 / (2 * w ^ 3)) := by ring
        _ ≤ E - 3 * τ := this
    have hsplit : w ^ (6 * P - 3) = w ^ (6 * P - 6) * w ^ 3 := by
      rw [← pow_add]; congr 1; omega
    have hbig : 30 * w ^ 2 ≤ w ^ (6 * P - 6) := by
      calc 30 * w ^ 2 ≤ w * w ^ 2 := mul_le_mul_of_nonneg_right hw1 (by positivity)
        _ = w ^ 3 := by ring
        _ ≤ w ^ (6 * P - 6) := pow_le_pow_right₀ hw1' (by omega)
    have hroom : w ^ (6 * P - 6) / 2 ≤ E - 3 * τ := by
      refine le_trans ?_ hgap
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]
      have := mul_le_mul_of_nonneg_left hElo (show (0 : ℝ) ≤ 2 by norm_num)
      rw [hsplit] at this
      nlinarith
    have hw2 : 1 ≤ w ^ 2 := one_le_pow₀ hw1'
    have h4 : (r1 : ℝ) * ((r2 : ℝ) + 3 * r1) ≤ 4 * w ^ 2 := by nlinarith
    constructor <;> nlinarith

/-- `A(t) = (|E|/3 − t) f_edge(t) = |𝒜| p(t)³ e^{−ρ(t)}`. -/
theorem fe_ident {g : ℕ} {E A : ℝ} {J : ℕ → ℝ} (hE : 0 < E) (t : ℝ) :
    (E / 3 - t) * fedge g E A J t = A * ((E / 3 - t) / (E / 3)) ^ 3 * Real.exp (-rho g A J t) := by
  rw [fedge_eq]
  unfold pt
  field_simp

variable {V : Type*} [DecidableEq V] [Fintype V]

open Classical in
/-- **(8.1) and its evaluation at one outcome** (small `r₁ = |Ds|`, `r₂ = |Es|`). -/
theorem one_outcome81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    {C δ h pmin : ℝ} (Ds Es : Finset (Finset V)) {L τ : ℕ} (hτL : τ ≤ L)
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card) (hEs : Es ⊆ E0)
    (hE : (0 : ℝ) < E0.card) (hA : (0 : ℝ) < A0.card) (hC : 0 ≤ C)
    (hJ : ∀ j ∈ Icc 4 g,
      ((Jf j).card : ℝ) ≤ C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hh : 1 ≤ h) (hpm : 0 < pmin)
    (hp : ∀ t ≤ τ, pmin ≤ pt E0.card t)
    (P1 : ((Ds.card : ℝ) + Es.card) ^ 2 * h ≤
      δ * (3 * ((A0.card : ℝ) / E0.card) * pmin ^ 2 * rlow g C))
    (P2 : 9 * δ * ((Ds.card : ℝ) + Es.card) * Real.log ((E0.card : ℝ) / 3 + 1) ≤ 1)
    (P3 : (Ds.card : ℝ) * ((Es.card : ℝ) + 3 * Ds.card) ≤ (E0.card : ℝ) / 3 - τ + 1)
    (P4 : (τ : ℝ) + 1 ≤ (E0.card : ℝ) / 3) :
    pProb (unifP L A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) ∧
        Concl84 Jf E0 A0 g δ h ω) ≤
      Real.exp 2 * (16 * ((E0.card : ℝ) / 3) / (rlow g C * A0.card)) ^ Ds.card *
        (2 * (((E0.card : ℝ) / 3 - τ) / ((E0.card : ℝ) / 3))) ^ Es.card := by
  have hJ0 : ∀ j ∈ Icc 4 g, (0 : ℝ) ≤ ((Jf j).card : ℝ) := fun j _ => Nat.cast_nonneg _
  have hrl : 0 < rlow g C := Real.exp_pos _
  have hlo0 : 0 < 3 * ((A0.card : ℝ) / E0.card) * pmin ^ 2 * rlow g C := by
    have := div_pos hA hE
    positivity
  have hfe_lo : ∀ t < τ, 3 * ((A0.card : ℝ) / E0.card) * pmin ^ 2 * rlow g C ≤
      fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t := by
    intro t ht
    have ht' : (t : ℝ) + 1 ≤ τ := by exact_mod_cast ht
    have h3t : 3 * (t : ℝ) ≤ E0.card := by linarith
    have hpt := hp t ht.le
    rw [fedge_eq]
    have hr := exp_neg_rho_ge (g := g) (J := fun j => ((Jf j).card : ℝ)) hE hA hC hJ0 hJ
      (Nat.cast_nonneg t) h3t
    have hp2 : pmin ^ 2 ≤ pt E0.card t ^ 2 := pow_le_pow_left₀ hpm.le hpt 2
    have hAE' : 0 ≤ (A0.card : ℝ) / E0.card := div_nonneg hA.le hE.le
    calc 3 * ((A0.card : ℝ) / E0.card) * pmin ^ 2 * rlow g C
        ≤ 3 * ((A0.card : ℝ) / E0.card) * pt E0.card t ^ 2 * rlow g C := by
          apply mul_le_mul_of_nonneg_right _ hrl.le
          exact mul_le_mul_of_nonneg_left hp2 (by positivity)
      _ ≤ 3 * ((A0.card : ℝ) / E0.card) * pt E0.card t ^ 2 *
          Real.exp (-rho g A0.card (fun j => ((Jf j).card : ℝ)) t) :=
          mul_le_mul_of_nonneg_left hr (by positivity)
  have hprob := prob81 Jf E0 A0 g Ds Es hτL hA0 hAE hE2 hJ2 hEs hδ0 hδ hh (by linarith)
    (fun t ht => lt_of_lt_of_le hlo0 (hfe_lo t ht))
    (fun t ht => by
      have ht' : (t : ℝ) + 1 ≤ τ := by exact_mod_cast ht
      have h3t : 3 * (t : ℝ) ≤ E0.card := by linarith
      unfold fthreat
      have : 0 ≤ ∑ j ∈ Icc 4 g, fjc g E0.card A0.card (fun j => ((Jf j).card : ℝ)) j (j - 4) t :=
        sum_nonneg fun j hj => fjc_nonneg hE hA hJ0 hj (Nat.cast_nonneg t) h3t
      linarith)
    (fun t ht => P1.trans (mul_le_mul_of_nonneg_left (hfe_lo t ht) hδ0))
  refine hprob.trans ?_
  exact sum_prod_q81_le Ds τ Es.card hδ0 hδ P4 hA hrl
    (fun t _ => fe_ident hE t) (fun t ht => exp_neg_rho_ge (g := g) hE hA hC hJ0 hJ
      (Nat.cast_nonneg t) (by
        have ht' : (t : ℝ) + 1 ≤ τ := by exact_mod_cast ht
        linarith)) P2 P3

end KSSS.Regime
