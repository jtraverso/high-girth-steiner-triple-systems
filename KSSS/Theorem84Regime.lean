/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Inst84b
public import KSSS.Theorem84Core

/-!
# §8: Theorem 8.4 in the `n^β` regime, all quantities in `x = n^β`

**`theorem_8_4_regime`**: for `x` above an explicit constant (`Xreg`), `n = x^P`, `N ≤ x^{PM}`,
`b N^P ≤ 1`, and initial data that are good in the `x`-form (well-spread with `y = z = x`,
well-distributed with `w = x`, and for every outcome: `|E| ≥ x^{2P−1}`, `|𝒜| ≥ x^{P−1}|E|`,
`|𝔍_j| ≤ C_n|𝒜|^{j−2}/|E|^{j−3}`, degrees within `x^{−2R}` of their means), the probability over all
randomness that `Concl84` fails with `δ = 1/x`, `h = x^{C_nR}` and `L = τ_cut` is at most
`b^{1/(2g(6gPM+6))} + e^{−x}`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-- The constants `x` must dominate. -/
noncomputable def Xreg (g k Cn : ℕ) : ℝ :=
  ((KDrift g k Cn).map abs).sum + (|(2 : ℝ) ^ (2 * g + 1)| + |XE g k Cn| + |XC g k Cn| +
    |((g : ℝ) + 7) * 2 ^ (Bpar g Cn + 2) / (3 * rlow g Cn)| +
    |2 * (g : ℝ) * Kt4 g k / (3 * rlow g Cn)| + |16 / rlow g Cn| + |Kt3 g k| +
    |9 + 6 * Kt2 g k + Kt3 g k| + |(2 * (g : ℝ)) ^ (2 * g)| + |6 * (Ppar g Cn : ℝ) + 1| +
    |Real.exp 2| + |4 * (2 * (g : ℝ) ^ 2 + 4) * Real.exp 2| + |2 * (2 * (g : ℝ) ^ 2 + 4)| +
    |2 * (4 + 4 * (g : ℝ) ^ 2) * (Nat.factorial (5 * Ppar g Cn + 1 + 1) : ℝ)|)

theorem Xreg_facts {g k Cn : ℕ} {x : ℝ} (hx : Xreg g k Cn ≤ x) :
    ((KDrift g k Cn).map abs).sum ≤ x ∧ (2 : ℝ) ^ (2 * g + 1) ≤ x ∧ XE g k Cn ≤ x ∧
      XC g k Cn ≤ x ∧ ((g : ℝ) + 7) * 2 ^ (Bpar g Cn + 2) / (3 * rlow g Cn) ≤ x ∧
      2 * (g : ℝ) * Kt4 g k / (3 * rlow g Cn) ≤ x ∧ 16 / rlow g Cn ≤ x ∧ Kt3 g k ≤ x ∧
      9 + 6 * Kt2 g k + Kt3 g k ≤ x ∧ (2 * (g : ℝ)) ^ (2 * g) ≤ x ∧
      6 * (Ppar g Cn : ℝ) + 1 ≤ x ∧ Real.exp 2 ≤ x ∧
      4 * (2 * (g : ℝ) ^ 2 + 4) * Real.exp 2 ≤ x ∧ 2 * (2 * (g : ℝ) ^ 2 + 4) ≤ x ∧
      2 * (4 + 4 * (g : ℝ) ^ 2) * (Nat.factorial (5 * Ppar g Cn + 1 + 1) : ℝ) ≤ x := by
  unfold Xreg at hx
  have h0 : 0 ≤ ((KDrift g k Cn).map abs).sum := List.sum_nonneg fun y hy => by
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z
  have a1 := abs_nonneg ((2 : ℝ) ^ (2 * g + 1))
  have a2 := abs_nonneg (XE g k Cn)
  have a3 := abs_nonneg (XC g k Cn)
  have a4 := abs_nonneg (((g : ℝ) + 7) * 2 ^ (Bpar g Cn + 2) / (3 * rlow g Cn))
  have a5 := abs_nonneg (2 * (g : ℝ) * Kt4 g k / (3 * rlow g Cn))
  have a6 := abs_nonneg (16 / rlow g Cn)
  have a7 := abs_nonneg (Kt3 g k)
  have a8 := abs_nonneg (9 + 6 * Kt2 g k + Kt3 g k)
  have a9 := abs_nonneg ((2 * (g : ℝ)) ^ (2 * g))
  have a10 := abs_nonneg (6 * (Ppar g Cn : ℝ) + 1)
  have a11 := abs_nonneg (Real.exp 2)
  have a12 := abs_nonneg (4 * (2 * (g : ℝ) ^ 2 + 4) * Real.exp 2)
  have a13 := abs_nonneg (2 * (2 * (g : ℝ) ^ 2 + 4))
  have a14 := abs_nonneg (2 * (4 + 4 * (g : ℝ) ^ 2) * (Nat.factorial (5 * Ppar g Cn + 1 + 1) : ℝ))
  refine ⟨by linarith, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [le_abs_self ((2 : ℝ) ^ (2 * g + 1))]
  · linarith [le_abs_self (XE g k Cn)]
  · linarith [le_abs_self (XC g k Cn)]
  · linarith [le_abs_self (((g : ℝ) + 7) * 2 ^ (Bpar g Cn + 2) / (3 * rlow g Cn))]
  · linarith [le_abs_self (2 * (g : ℝ) * Kt4 g k / (3 * rlow g Cn))]
  · linarith [le_abs_self (16 / rlow g Cn)]
  · linarith [le_abs_self (Kt3 g k)]
  · linarith [le_abs_self (9 + 6 * Kt2 g k + Kt3 g k)]
  · linarith [le_abs_self ((2 * (g : ℝ)) ^ (2 * g))]
  · linarith [le_abs_self (6 * (Ppar g Cn : ℝ) + 1)]
  · linarith [le_abs_self (Real.exp 2)]
  · linarith [le_abs_self (4 * (2 * (g : ℝ) ^ 2 + 4) * Real.exp 2)]
  · linarith [le_abs_self (2 * (2 * (g : ℝ) ^ 2 + 4))]
  · linarith [le_abs_self (2 * (4 + 4 * (g : ℝ) ^ 2) * (Nat.factorial (5 * Ppar g Cn + 1 + 1) : ℝ))]

/-- `(L + 1)(2E + 2g²A) ≤ (4 + 4g²) x^{5P+1}`. -/
theorem prod_bound {x E A L G : ℝ} {P : ℕ} (hx : 1 ≤ x) (hL0 : 0 ≤ L) (hL : L ≤ E) (hE1 : 1 ≤ E)
    (hE : E ≤ x ^ (2 * P)) (hA0 : 0 ≤ A) (hA : A ≤ x ^ (P + 1) * E) (hG : 0 ≤ G) :
    (L + 1) * (2 * E + 2 * G * A) ≤ (4 + 4 * G) * x ^ (5 * P + 1) := by
  have h1 : L + 1 ≤ 2 * x ^ (2 * P) := by linarith
  have h2 : 2 * E + 2 * G * A ≤ 2 * x ^ (2 * P) + 2 * G * (x ^ (P + 1) * x ^ (2 * P)) := by
    have : A ≤ x ^ (P + 1) * x ^ (2 * P) := hA.trans (mul_le_mul_of_nonneg_left hE (by positivity))
    nlinarith
  have e1 : x ^ (P + 1) * x ^ (2 * P) = x ^ (3 * P + 1) := by rw [← pow_add]; congr 1; omega
  have h3 : x ^ (2 * P) * x ^ (2 * P) ≤ x ^ (5 * P + 1) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hx (by omega)
  have e2 : x ^ (2 * P) * x ^ (3 * P + 1) = x ^ (5 * P + 1) := by rw [← pow_add]; congr 1; omega
  rw [e1] at h2
  have h4 : 0 ≤ 2 * E + 2 * G * A := by positivity
  calc (L + 1) * (2 * E + 2 * G * A) ≤ (2 * x ^ (2 * P)) * (2 * E + 2 * G * A) :=
        mul_le_mul_of_nonneg_right h1 h4
    _ ≤ (2 * x ^ (2 * P)) * (2 * x ^ (2 * P) + 2 * G * x ^ (3 * P + 1)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 4 * (x ^ (2 * P) * x ^ (2 * P)) + 4 * G * (x ^ (2 * P) * x ^ (3 * P + 1)) := by ring
    _ ≤ 4 * x ^ (5 * P + 1) + 4 * G * x ^ (5 * P + 1) := by rw [e2]; gcongr
    _ = (4 + 4 * G) * x ^ (5 * P + 1) := by ring

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Theorem 8.4 in the `n^β` regime** (all quantities in `x = n^β`). -/
theorem theorem_8_4_regime {Θ : Type*} [Fintype Θ] {g : ℕ} (hg : 4 ≤ g) {Cn : ℕ} (hCn : 2 ≤ Cn)
    (k M : ℕ) {x : ℝ} (hx : Xreg g k Cn ≤ x)
    (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V)))
    (hU : IsVortex U k) (hn : ((U k).card : ℝ) = x ^ Ppar g Cn)
    (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j x x (F j))
    (hN : (Fintype.card V : ℝ) ≤ x ^ (Ppar g Cn * M))
    (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    {b : ℝ} (hb0 : 0 ≤ b) (hbN : b * (Fintype.card V : ℝ) ^ Ppar g Cn ≤ 1)
    (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V)))
    (jl : Θ → Finset (Finset V) → ℕ) (Sl : Θ → Finset (Finset V) → Finset (Finset V))
    (hD : ∀ U' : Finset (Finset V), ∑ θ, ν θ * (if U' ⊆ D θ then 1 else 0) ≤
      x ^ U'.card * (∏ T ∈ U', lamU U k T + b))
    (hind : ∀ θ, Induced U k g F (D θ) (A0 θ) ((Icc 4 g).biUnion (Jf θ)) (jl θ) (Sl θ))
    (hanti : ∀ θ, ∀ E ∈ (Icc 4 g).biUnion (Jf θ), ∀ E' ∈ (Icc 4 g).biUnion (Jf θ),
      E' ⊆ E → E' = E)
    (hsize : ∀ θ, ∀ j ∈ Icc 4 g, ∀ E ∈ Jf θ j, E.card = j - 2)
    (hE0 : ∀ θ, ∀ e ∈ E0 θ, e.card = 2) (hE0U : ∀ θ, ∀ e ∈ E0 θ, e ⊆ U k)
    (hA0E : ∀ θ, ∀ T ∈ A0 θ, tEdges T ⊆ E0 θ)
    (hEl : ∀ θ, x ^ (2 * Ppar g Cn - 1) ≤ (E0 θ).card)
    (hAl : ∀ θ, x ^ (Ppar g Cn - 1) * (E0 θ).card ≤ (A0 θ).card)
    (hJ : ∀ θ, ∀ j ∈ Icc 4 g, ((Jf θ j).card : ℝ) ≤
      (Cn : ℝ) * ((A0 θ).card : ℝ) ^ (j - 2) / ((E0 θ).card : ℝ) ^ (j - 3))
    (hdegE : ∀ θ, ∀ e ∈ E0 θ, |(((A0 θ).filter (fun T => e ⊆ T)).card : ℝ) -
      3 * (((A0 θ).card : ℝ) / (E0 θ).card)| ≤
        1 / x ^ (2 * Rpar g Cn) * (3 * (((A0 θ).card : ℝ) / (E0 θ).card)))
    (hdegC : ∀ θ, ∀ T ∈ A0 θ, ∀ j ∈ Icc 4 g,
      |(((Jf θ j).filter (fun E => T ∈ E)).card : ℝ) - ((j : ℝ) - 2) * (Jf θ j).card / (A0 θ).card| ≤
        1 / x ^ (2 * Rpar g Cn) * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 3)) :
    ∑ θ, ν θ * pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial)
        (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / x) (x ^ (Cn * Rpar g Cn)) ω) ≤
      b ^ (((2 * g * (6 * g * Ppar g Cn * M + 6) : ℕ) : ℝ)⁻¹) + Real.exp (-x) := by
  obtain ⟨hB2g, hBR, hRP, hdiv, hG⟩ := nat_facts hg hCn
  obtain ⟨hK0, hKe0, hKo0, hrl, hK20, hKW0, hKs0⟩ := consts_nonneg (g := g) (k := k) (Cn := Cn)
  obtain ⟨hxD, hx2, hxE, hxC, hxcl, hxK4, hx16, hxK3, hxtt, hx2g, hx6P, hxe2, hxKc, hx2Kc,
    hxfac⟩ := Xreg_facts hx
  have h512 : (512 : ℝ) ≤ 2 ^ (2 * g + 1) := by
    calc (512 : ℝ) = 2 ^ 9 := by norm_num
      _ ≤ 2 ^ (2 * g + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  set P := Ppar g Cn with hPdef
  set R := Rpar g Cn with hRdef
  set B := Bpar g Cn with hBdef
  have hP2 : 2 ≤ P := by omega
  -- sizes of one outcome
  have hEpos : ∀ θ, (1 : ℝ) ≤ (E0 θ).card := fun θ => le_trans (one_le_pow₀ hx1) (hEl θ)
  have hE0' : ∀ θ, (0 : ℝ) < (E0 θ).card := fun θ => by linarith [hEpos θ]
  have hnP : ((U k).card : ℝ) ^ 2 = x ^ (2 * P) := by rw [hn, ← pow_mul, mul_comm]
  have hEh : ∀ θ, ((E0 θ).card : ℝ) ≤ x ^ (2 * P) := fun θ => by
    rw [← hnP]; exact_mod_cast card_E0_le (hE0 θ) (hE0U θ)
  have hAh : ∀ θ, ((A0 θ).card : ℝ) ≤ x ^ (P + 1) * (E0 θ).card := fun θ => by
    have h1 : ((A0 θ).card : ℝ) ≤ (U k).card * (E0 θ).card := by
      exact_mod_cast card_A0_le (hind θ).htri (hA0E θ)
    rw [hn] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (xpow_le hx1 (by omega)) (Nat.cast_nonneg _))
  have hApos : ∀ θ, (0 : ℝ) < (A0 θ).card := fun θ =>
    lt_of_lt_of_le (by have := hE0' θ; positivity) (hAl θ)
  have hE6 : ∀ θ, 6 * x ≤ (E0 θ).card := fun θ => by
    have : 6 * x ≤ x ^ (2 * P - 1) := by
      calc 6 * x ≤ x * x := by nlinarith
        _ = x ^ 2 := by ring
        _ ≤ x ^ (2 * P - 1) := xpow_le hx1 (by omega)
    exact this.trans (hEl θ)
  have htc := fun θ => tcut_facts (by linarith : (2 : ℝ) ≤ x) (hE6 θ)
  have hJ0 : ∀ θ, ∀ j ∈ Icc 4 g, (0 : ℝ) ≤ ((Jf θ j).card : ℝ) := fun _ _ _ => Nat.cast_nonneg _
  have hp : ∀ θ, DriftParams g B (E0 θ).card (A0 θ).card Cn (epsR g Cn x) (1 / (2 * x))
      (WnR g k x) (fun j => ((Jf θ j).card : ℝ)) := fun θ =>
    driftParams_regime hg hCn hx1 hxD (hE0' θ) (hEl θ) (hAl θ) (hAh θ) (hJ0 θ) (hJ θ)
  -- the number of moments
  obtain ⟨T, hTdef⟩ : ∃ T, (allTri V).card = T := ⟨_, rfl⟩
  set εb : ℝ := 1 / (((T + 1 : ℕ) : ℝ) ^ (2 * g)) with hεb
  have hT1 : (0 : ℝ) < ((T + 1 : ℕ) : ℝ) := by positivity
  have hεb0 : 0 < εb := by positivity
  have hεb1 : εb ≤ 1 := by
    rw [hεb, div_le_one (by positivity)]
    exact one_le_pow₀ (by exact_mod_cast Nat.succ_le_succ (Nat.zero_le T))
  have hNn : x ≤ (Fintype.card V : ℝ) := by
    have h1 : (U k).card ≤ Fintype.card V := card_le_univ _
    have h2 : x ≤ x ^ P := by
      calc x = x ^ 1 := (pow_one x).symm
        _ ≤ x ^ P := xpow_le hx1 (by omega)
    calc x ≤ x ^ P := h2
      _ = (U k).card := hn.symm
      _ ≤ _ := by exact_mod_cast h1
  have hN1 : (1 : ℝ) ≤ Fintype.card V := hx1.trans hNn
  have hb1 : b ≤ 1 := by
    have : b ≤ b * (Fintype.card V : ℝ) ^ P := le_mul_of_one_le_right hb0 (one_le_pow₀ hN1)
    linarith
  set Xb : ℝ := 2 * x ^ 5 / εb with hXb
  have hXbe : Xb = 2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) := by
    rw [hXb, hεb]; push_cast; field_simp
  have hXb1 : 1 ≤ Xb := by
    rw [hXbe]
    have : (1 : ℝ) ≤ ((T : ℝ) + 1) ^ (2 * g) := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) T])
    have : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ hx1
    nlinarith
  set s := sSel g b Xb x with hsdef
  have hbε := hbe_of_sSel (g := g) (x := x) hb0 hb1 hεb0 hXb1
  -- the explicit theorem
  have hz : (1 : ℝ) ≤ x := hx1
  have hn1 : 1 ≤ (U k).card := by
    have : (1 : ℝ) ≤ (U k).card := by rw [hn]; exact one_le_pow₀ hx1
    exact_mod_cast this
  have hD5 : ∀ U' : Finset (Finset V), ∑ θ, ν θ * (if U' ⊆ D θ then 1 else 0) ≤
      (x ^ 5) ^ U'.card * (∏ T ∈ U', lamU U k T + b) := fun U' => by
    refine (hD U').trans ?_
    have h0 : 0 ≤ ∏ T ∈ U', lamU U k T + b :=
      add_nonneg (prod_nonneg fun T _ => lamU_nonneg T) hb0
    gcongr
    exact le_self_pow₀ hx1 (by norm_num)
  have hε : εb * (((allTri V).card + 1 : ℕ) : ℝ) ^ (2 * g) ≤ 1 := by
    rw [hTdef, hεb, div_mul_cancel₀ _ (by positivity)]
  have h3eps : th3 g k x (x ^ 5) (x ^ Gam g) ≤ epsR g Cn x := by
    rw [th3_eq]; unfold epsR
    exact reg_small (Q := Qe g) hx1 (by omega) hxK3
  have hWc : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
      (g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (U k).card (j - c + 1) +
        (if c + 5 ≤ j then
          (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * (((A0 θ).card : ℝ) / (E0 θ).card)) *
            ((g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (U k).card (j - c))
        else 9 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + 2 * th3 g k x (x ^ 5) (x ^ Gam g)) ≤
        WcR g k Cn x j c := by
    intro θ j hj c hc
    unfold WcR
    rw [hn]
    gcongr
    split_ifs
    · have : 0 ≤ (g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (x ^ P) (j - c) := by
        unfold th1; positivity
      have ha : ((A0 θ).card : ℝ) / (E0 θ).card ≤ x ^ (P + 1) := by
        rw [div_le_iff₀ (hE0' θ)]; exact hAh θ
      gcongr
    · exact le_rfl
  have hwL : ∀ θ, ((tcut x (E0 θ).card : ℕ) : ℝ) * (U k).card ≤
      x ^ 5 * (((A0 θ).card : ℝ) * (1 / (2 * x)) ^ 3 * rlow g Cn / 2) := fun θ => by
    rw [hn]
    exact reg_hwL hx1 hrl (hE0' θ) (hAl θ) (by omega) (Nat.cast_nonneg _) (htc θ).2.1 hx16
  have hw1 : (1 : ℝ) ≤ 2 * x ^ 5 := by have : (1 : ℝ) ≤ x ^ 5 := one_le_pow₀ hx1; linarith
  have hLt : ∀ θ, ∀ t < tcut x (E0 θ).card, 3 * ((t : ℝ) + 1) < (E0 θ).card ∧
      1 / (2 * x) ≤ pt (E0 θ).card t := fun θ t ht => ⟨(htc θ).2.2.2 t ht, (htc θ).2.2.1 t ht.le⟩
  have h34 := crude34_whp ν hν hU hn1 hg hz hF D E0 A0 Jf jl Sl
    (fun θ => tcut x (E0 θ).card) (fun θ j => ((Jf θ j).card : ℝ)) (fun _ => 1 / (2 * x))
    hind hsize hE0 hE0U hA0E hp hLt (w := x ^ 5) (b := b) (ε := εb) (γ := x ^ Gam g) (s := s)
    hw1 (by positivity) hb0 hεb0.le (by positivity) hwL hD5 hε hbε
  have hexpl := theorem_8_4_explicit ν hν hU hn1 hg hz hF D E0 A0 Jf jl Sl
    (fun θ => tcut x (E0 θ).card) (fun θ j => ((Jf θ j).card : ℝ)) (fun _ => 1 / (2 * x))
    hind hanti hsize hE0 hE0U hA0E hp (fun θ => (htc θ).1)
    (fun θ t ht => ⟨(htc θ).2.2.2 t ht, (htc θ).2.2.1 t ht.le⟩)
    (w := x ^ 5) (b := b) (ε := εb) (γ := x ^ Gam g) (s := s)
    hw1 (by positivity) hb0 hεb0.le (by positivity) hwL
    hD5 hε hbε h3eps le_rfl
    (fun θ j hj c h1 hcj => by
      rw [hn, th4_eq]; unfold epsR
      have hjg := (mem_Icc.1 hj).2
      have h := reg_bad (P := P) (R := R) (r := j - 3 - c) (Q := Qe g) (K := Kt4 g k) hx1 hrl (hE0' θ) (hAl θ)
        (by omega) (by omega) (by omega) hxK4
      rw [show j - 3 - c + 3 = j - c by omega] at h
      exact h)
    le_rfl hWc (fun j c => (WcR_pos (by omega) hx1 j c).le)
    (fun θ => DtER g Cn x (E0 θ).card (A0 θ).card)
    (fun _ => epsR g Cn x / 2)
    (fun θ j c => DtCR g Cn x (E0 θ).card (A0 θ).card j c)
    (fun θ j c => epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 4 - c) / 2)
    (fun θ => by
      unfold DtER epsR
      have hB0 : (0 : ℝ) < B := by have : 0 < B := by omega
                                   exact_mod_cast this
      have h1 : 0 ≤ (9 * Kthr g Cn + 3 * Kedge g Cn) * (((A0 θ).card : ℝ) / (E0 θ).card) /
          (E0 θ).card :=
        div_nonneg (mul_nonneg (by linarith) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
          (Nat.cast_nonneg _)
      have h2 : 0 < 3 * (B : ℝ) * x ^ (P - R) / ((E0 θ).card * (1 / (2 * x)) ^ (B + 1)) :=
        div_pos (mul_pos (mul_pos (by norm_num) hB0) (pow_pos hx0 _))
          (mul_pos (hE0' θ) (pow_pos (by positivity) _))
      linarith)
    (fun θ j c => by
      unfold DtCR epsR
      have hB0 : (0 : ℝ) < B := by have : 0 < B := by omega
                                   exact_mod_cast this
      have h1 : 0 ≤ ((g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn +
          |Ktay g Cn j c|) * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 3 - c) / (E0 θ).card :=
        div_nonneg (mul_nonneg (add_nonneg (add_nonneg (div_nonneg (mul_nonneg (Nat.cast_nonneg _)
          hKo0) hrl.le) (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _))
          hKo0) hK0)) (abs_nonneg _)) (pow_nonneg (div_nonneg (Nat.cast_nonneg _)
          (Nat.cast_nonneg _)) _)) (Nat.cast_nonneg _)
      have h2 : 0 < 3 * (B : ℝ) * (x ^ (P - R) * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 4 - c)) /
          ((E0 θ).card * (1 / (2 * x)) ^ (B + 1)) :=
        div_pos (mul_pos (mul_pos (by norm_num) hB0) (mul_pos (pow_pos hx0 _)
          (pow_pos (div_pos (hApos θ) (hE0' θ)) _)))
          (mul_pos (hE0' θ) (pow_pos (by positivity) _))
      linarith)
    (fun θ => by unfold epsR; positivity)
    (fun θ j c => by
      unfold epsR
      exact div_pos (mul_pos (pow_pos hx0 _) (pow_pos (div_pos (hApos θ) (hE0' θ)) _))
        (by norm_num))
    (fun θ i hi => inst_trE hx1 (hEpos θ) (hApos θ) (hJ0 θ) (hJ θ) ((htc θ).2.2.2 i hi)
      ((htc θ).2.2.1 (i + 1) hi))
    (fun θ j hj c hc i hi => inst_trC hg hCn hx1 (hEpos θ) (hApos θ) (hJ0 θ) (hJ θ) hj hc
      ((htc θ).2.2.2 i hi) ((htc θ).2.2.1 (i + 1) hi))
    (fun θ e he => inst_initE (by linarith) hCn hg (hE0' θ) (hApos θ).le (hAh θ) (hdegE θ e he))
    (fun θ T hT j hj c hc => inst_initC (by linarith) hCn hg (Jf θ j)
      (fun E hE => (hind θ).hA E (mem_biUnion.2 ⟨j, hj, hE⟩)) hc (hE0' θ) (hApos θ).le (hAh θ)
      rfl (hdegC θ T hT j hj))
  beta_reduce at hexpl h34
  -- the event inclusion
  have hQ1 : Qe g + 1 ≤ Cn * R := by
    have : R ≤ Cn * R := Nat.le_mul_of_pos_left R (by omega)
    omega
  have hWtt : 9 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + th3 g k x (x ^ 5) (x ^ Gam g) ≤
      x ^ (Cn * R) := by
    rw [th2_eq, th3_eq]
    have h1 : x ^ (Gam g + 1 + 5 * g) ≤ x ^ Qe g := xpow_le hx1 (by unfold Qe; omega)
    have h0 : 1 ≤ x ^ Qe g := one_le_pow₀ hx1
    have hd := dom hx1 hxtt (i := Qe g) (j := Cn * R) (by omega)
    have hK2 := Kt2_nonneg g k
    have e : Gam g + 2 + 10 * g = Qe g := rfl
    rw [e]
    have a1 : Kt2 g k * x ^ (Gam g + 1 + 5 * g) ≤ Kt2 g k * x ^ Qe g :=
      mul_le_mul_of_nonneg_left h1 hK2
    calc 9 + 6 * (Kt2 g k * x ^ (Gam g + 1 + 5 * g)) + Kt3 g k * x ^ Qe g ≤
        (9 + 6 * Kt2 g k + Kt3 g k) * x ^ Qe g := by linarith
      _ ≤ x ^ (Cn * R) := hd
  have hth3 : 0 ≤ th3 g k x (x ^ 5) (x ^ Gam g) := by
    rw [th3_eq]; exact mul_nonneg (Kt3_nonneg g k) (pow_nonneg hx0.le _)
  have hth2 : 0 ≤ th2 g k x (x ^ 5) (x ^ Gam g) := by
    rw [th2_eq]; exact mul_nonneg (Kt2_nonneg g k) (pow_nonneg hx0.le _)
  have hev : ∀ θ, pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial)
      (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / x) (x ^ (Cn * R)) ω) ≤
      pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial) (fun ω => ∃ t ≤ tcut x (E0 θ).card,
        ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card (epsR g Cn x)
          (fun j => ((Jf θ j).card : ℝ)) t (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) +
      pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial) (fun ω => ∃ t ≤ tcut x (E0 θ).card,
        (∀ i < t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card (epsR g Cn x)
          (fun j => ((Jf θ j).card : ℝ)) i (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
        ¬ Crude34 ((Icc 4 g).biUnion (Jf θ)) (E0 θ)
          (9 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + th3 g k x (x ^ 5) (x ^ Gam g))
          (3 + th2 g k x (x ^ 5) (x ^ Gam g)) (th3 g k x (x ^ 5) (x ^ Gam g))
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) := by
    intro θ
    have hPθ := isPMF_unifP (L := tcut x (E0 θ).card) (Nat.factorial_pos (A0 θ).card)
    refine (pProb_mono hPθ fun ω hω => ?_).trans (pProb_or_le hPθ _ _)
    by_contra hc
    push_neg at hc
    obtain ⟨hA, hB⟩ := hc
    apply hω
    have hL0 := (htc θ).1
    have hL3 : 3 * ((tcut x (E0 θ).card : ℕ) : ℝ) < (E0 θ).card := by
      have h := (htc θ).2.2.2 (tcut x (E0 θ).card - 1) (by omega)
      have e : ((tcut x (E0 θ).card - 1 : ℕ) : ℝ) + 1 = (tcut x (E0 θ).card : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      rw [e] at h; exact h
    refine concl_of_traj (hind θ) (hsize θ) (hA0E θ) (hp θ) (hLt θ) hL3
      ((htc θ).2.2.1 _ le_rfl) (by positivity) ?_ hWtt (by linarith) h3eps ω hA
      (fun t ht => hB t ht (fun i hi => hA i (by omega)))
    unfold epsR
    exact reg_claim hx1 hrl (by omega) (by omega) (hE0' θ) (hAl θ) hxcl
  -- the Freedman part
  have hexp : ∀ θ, ((tcut x (E0 θ).card : ℝ) + 1) *
      (∑ _k ∈ edgeIdx (E0 θ), Real.exp (-((epsR g Cn x / 2) ^ 2 /
        (2 * (2 * (WeR g k x + DtER g Cn x (E0 θ).card (A0 θ).card)) *
          (epsR g Cn x / 2 + 2 * ((tcut x (E0 θ).card : ℝ) *
            (sxEdge g Cn (E0 θ).card (A0 θ).card + DtER g Cn x (E0 θ).card (A0 θ).card)))))) +
      ∑ q ∈ cfgIdx (A0 θ) g, Real.exp (-((epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^
          (q.1.2.1 - 4 - q.1.2.2) / 2) ^ 2 /
        (2 * (2 * (WcR g k Cn x q.1.2.1 q.1.2.2 +
          DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2)) *
          (epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (q.1.2.1 - 4 - q.1.2.2) / 2 +
            2 * ((tcut x (E0 θ).card : ℝ) * (sxCfg g Cn (E0 θ).card (A0 θ).card (1 / (2 * x))
              q.1.2.1 q.1.2.2 + DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2))))))) ≤
      Real.exp (-x) / 2 := by
    intro θ
    have hLr0 : (0 : ℝ) ≤ (tcut x (E0 θ).card : ℝ) := Nat.cast_nonneg _
    have h1 : ∑ _k ∈ edgeIdx (E0 θ), Real.exp (-((epsR g Cn x / 2) ^ 2 /
        (2 * (2 * (WeR g k x + DtER g Cn x (E0 θ).card (A0 θ).card)) *
          (epsR g Cn x / 2 + 2 * ((tcut x (E0 θ).card : ℝ) *
            (sxEdge g Cn (E0 θ).card (A0 θ).card + DtER g Cn x (E0 θ).card (A0 θ).card)))))) ≤
        2 * (E0 θ).card * Real.exp (-(x ^ 2)) := by
      refine (sum_le_sum fun _ _ => expE_le hg hCn hx1 hxE (hEl θ) (hAh θ) (hApos θ).le hLr0
        (htc θ).2.1).trans ?_
      rw [sum_const, card_edgeIdx, nsmul_eq_mul]; push_cast; ring_nf; exact le_rfl
    have h2 : ∑ q ∈ cfgIdx (A0 θ) g, Real.exp (-((epsR g Cn x * (((A0 θ).card : ℝ) /
          (E0 θ).card) ^ (q.1.2.1 - 4 - q.1.2.2) / 2) ^ 2 /
        (2 * (2 * (WcR g k Cn x q.1.2.1 q.1.2.2 +
          DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2)) *
          (epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (q.1.2.1 - 4 - q.1.2.2) / 2 +
            2 * ((tcut x (E0 θ).card : ℝ) * (sxCfg g Cn (E0 θ).card (A0 θ).card (1 / (2 * x))
              q.1.2.1 q.1.2.2 + DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2)))))) ≤
        2 * (g : ℝ) ^ 2 * (A0 θ).card * Real.exp (-(x ^ 2)) := by
      refine (sum_le_sum (g := fun _ => Real.exp (-(x ^ 2))) fun q hq => ?_).trans ?_
      · have hq' : q.1.2 ∈ jcSet g := (mem_product.1 (mem_product.1 hq).1).2
        obtain ⟨hj, hc⟩ := mem_jcSet.1 hq'
        exact expC_le hg hCn hx1 hxC (hEl θ) (hAl θ) (hAh θ) hLr0 (htc θ).2.1 hj hc
      · rw [sum_const, nsmul_eq_mul]
        have := card_cfgIdx_le (A0 θ) g
        have h' : ((cfgIdx (A0 θ) g).card : ℝ) ≤ 2 * (g : ℝ) ^ 2 * (A0 θ).card := by
          exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h' (Real.exp_pos _).le
    have hpb := prod_bound (G := (g : ℝ) ^ 2) hx1 hLr0 (htc θ).2.1 (hEpos θ) (hEh θ)
      (hApos θ).le (hAh θ) (by positivity)
    have hx2' : (2 : ℝ) ≤ x := by linarith [hx2, h512]
    have hex := exp_tail (K := 4 + 4 * (g : ℝ) ^ 2) (5 * P + 1) hx2' (by positivity)
      (by simpa using hxfac)
    have hepos : 0 ≤ Real.exp (-(x ^ 2)) := (Real.exp_pos _).le
    calc _ ≤ ((tcut x (E0 θ).card : ℝ) + 1) * (2 * (E0 θ).card * Real.exp (-(x ^ 2)) +
          2 * (g : ℝ) ^ 2 * (A0 θ).card * Real.exp (-(x ^ 2))) := by gcongr
      _ = ((tcut x (E0 θ).card : ℝ) + 1) * (2 * (E0 θ).card + 2 * (g : ℝ) ^ 2 * (A0 θ).card) *
          Real.exp (-(x ^ 2)) := by ring
      _ ≤ (4 + 4 * (g : ℝ) ^ 2) * x ^ (5 * P + 1) * Real.exp (-(x ^ 2)) := by gcongr
      _ ≤ Real.exp (-x) / 2 := hex
  have hexpsum : ∑ θ, ν θ * (((tcut x (E0 θ).card : ℝ) + 1) *
      (∑ _k ∈ edgeIdx (E0 θ), Real.exp (-((epsR g Cn x / 2) ^ 2 /
        (2 * (2 * (WeR g k x + DtER g Cn x (E0 θ).card (A0 θ).card)) *
          (epsR g Cn x / 2 + 2 * ((tcut x (E0 θ).card : ℝ) *
            (sxEdge g Cn (E0 θ).card (A0 θ).card + DtER g Cn x (E0 θ).card (A0 θ).card)))))) +
      ∑ q ∈ cfgIdx (A0 θ) g, Real.exp (-((epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^
          (q.1.2.1 - 4 - q.1.2.2) / 2) ^ 2 /
        (2 * (2 * (WcR g k Cn x q.1.2.1 q.1.2.2 +
          DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2)) *
          (epsR g Cn x * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (q.1.2.1 - 4 - q.1.2.2) / 2 +
            2 * ((tcut x (E0 θ).card : ℝ) * (sxCfg g Cn (E0 θ).card (A0 θ).card (1 / (2 * x))
              q.1.2.1 q.1.2.2 + DtCR g Cn x (E0 θ).card (A0 θ).card q.1.2.1 q.1.2.2)))))))) ≤
      Real.exp (-x) / 2 := by
    calc _ ≤ ∑ θ, ν θ * (Real.exp (-x) / 2) :=
          sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hexp θ) (hν θ)
      _ = Real.exp (-x) / 2 := by rw [← sum_mul, hν1, one_mul]
  -- the crude part
  set Bnd := 2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ Gam g) ^ s with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  have hNcr : (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card +
      ((idx2 U k).card + (idx3 U k).card) : ℕ) : ℝ) ≤ (2 * (g : ℝ) ^ 2 + 4) * x ^ (6 * P) := by
    have h := card_idx_le U k g
    have h' : (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card +
        ((idx2 U k).card + (idx3 U k).card) : ℕ) : ℝ) ≤
        (((2 * g ^ 2 + 4) * (U k).card ^ 6 : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_pow, hn] at h'
    push_cast at h'
    rw [← pow_mul, mul_comm P 6] at h'
    push_cast
    exact h'
  have hcr : ∑ θ, ν θ * pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial)
      (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / x) (x ^ (Cn * R)) ω) ≤
      (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card +
        ((idx2 U k).card + (idx3 U k).card) : ℕ) : ℝ) * Bnd + Real.exp (-x) / 2 := by
    calc _ ≤ ∑ θ, (ν θ * pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial)
          (fun ω => ∃ t ≤ tcut x (E0 θ).card,
            ¬ OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card (epsR g Cn x)
              (fun j => ((Jf θ j).card : ℝ)) t (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) +
        ν θ * pProb (unifP (tcut x (E0 θ).card) (A0 θ).card.factorial)
          (fun ω => ∃ t ≤ tcut x (E0 θ).card,
            (∀ i < t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card (epsR g Cn x)
              (fun j => ((Jf θ j).card : ℝ)) i (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
            ¬ Crude34 ((Icc 4 g).biUnion (Jf θ)) (E0 θ)
              (9 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + th3 g k x (x ^ 5) (x ^ Gam g))
              (3 + th2 g k x (x ^ 5) (x ^ Gam g)) (th3 g k x (x ^ 5) (x ^ Gam g))
              (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω))) :=
          sum_le_sum fun θ _ => by rw [← mul_add]; exact mul_le_mul_of_nonneg_left (hev θ) (hν θ)
      _ = _ := sum_add_distrib
      _ ≤ ((((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card : ℕ) : ℝ) *
            Bnd + Real.exp (-x) / 2) +
          (((idx2 U k).card + (idx3 U k).card : ℕ) : ℝ) * Bnd := by
          refine add_le_add (hexpl.trans (add_le_add le_rfl hexpsum)) h34
      _ = _ := by push_cast; ring
  have eΓ : (x ^ Gam g) ^ s = (x ^ (Gam g - (2 * g + 1) + (2 * g + 1))) ^ s := by
    rw [Nat.sub_add_cancel (by omega)]
  have hN0 : (0 : ℝ) ≤ (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card +
      (idx4 U k g).card + ((idx2 U k).card + (idx3 U k).card) : ℕ) : ℝ) := Nat.cast_nonneg _
  have hs_le : (s : ℝ) ≤ x := by
    have h1 : (s : ℝ) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast sSel_le g b Xb x
    exact h1.trans (Nat.floor_le hx0.le)
  have hrp : 0 ≤ b ^ (((2 * g * (6 * g * P * M + 6) : ℕ) : ℝ)⁻¹) := Real.rpow_nonneg hb0 _
  rcases (sSel_le g b Xb x).lt_or_eq with hlt | heq
  · -- few moments: `b` is large
    have hmax := sSel_max hlt
    have hTN : (T : ℝ) ≤ (Fintype.card V : ℝ) ^ 3 := by
      rw [← hTdef]; unfold allTri
      rw [card_powersetCard, card_univ]; exact_mod_cast Nat.choose_le_pow _ _
    obtain ⟨hXc, hXN⟩ := Xb_le (T := T) (P := P) (M := M) hx2 (by omega) hNn hN hTN
    rw [← hXbe] at hXc hXN
    have hsl := s_lower hN1 (by linarith) hXN hb0 hbN hmax
    have hds := hds_of hg hP2 hdiv hsl
    have hB := crude_tail_B (d := Gam g - (2 * g + 1)) (P := P) hx1 hs_le hx2g hds
      (by positivity) hx2Kc hN0 hNcr
    rw [← eΓ] at hB
    have hα := pow_le_rpow_of_lt (D := 2 * g) (c := 6 * g * P * M + 6) (r := s + 1) hx1
      (by linarith) hXc (by positivity) hmax
    have he : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
    calc _ ≤ _ := hcr
      _ ≤ (1 / x) ^ (s + 1) + Real.exp (-x) / 2 := by rw [hBnd]; linarith
      _ ≤ _ := by linarith
  · -- many moments
    have hs1 : x - 1 ≤ (s : ℝ) := by
      have hs' : (s : ℝ) = (⌊x⌋₊ : ℝ) := by rw [hsdef]; exact_mod_cast heq
      rw [hs']; have := Nat.lt_floor_add_one x; linarith
    have hA := crude_tail_A (d := Gam g - (2 * g + 1)) (P := P) hx1 hs1 hs_le hx2g (by omega)
      hx6P hxe2 (by positivity) hxKc hN0 hNcr
    rw [← eΓ] at hA
    calc _ ≤ _ := hcr
      _ ≤ Real.exp (-x) / 2 + Real.exp (-x) / 2 := by rw [hBnd]; linarith
      _ ≤ _ := by linarith

end KSSS.Regime
