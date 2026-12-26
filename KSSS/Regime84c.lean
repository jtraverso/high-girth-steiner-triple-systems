/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Regime84b

/-!
# §8: the `n^β` regime of Theorem 8.4, the Freedman exponents at the level of one outcome

For one outcome of the initial data (`E = |E(0)|`, `a = |𝒜(0)|/|E(0)|`), with `ε = x^{P−R}`,
`p_min = 1/(2x)`, the increments of Freedman's inequality are

* edges: `Δ_E = K_a a/E + 3Bε/(E p_min^{B+1})` (`K_a = 9K_thr + 3K_edge`, `fedge_inc_le`,
  `powinv_inc_le`);
* configurations (`m = j − 3 − c`): `Δ_{j,c} = K_t a^m/E + 3B ε a^{m−1}/(E p_min^{B+1})`
  (`fjc_inc_le`, `powinv_inc_le` through `ejc_eq`);

and **`frE_plain`**, **`frC_plain`** show that the Freedman exponents
`λ²/(2(2(W + Δ))(λ + 2L(s + Δ)))` are `≥ x²` with `λ_E = ε/2`, `λ_{j,c} = ε a^{m−1}/2`, once `x`
dominates explicit constants (plain real variables; they feed `reg_frE`, `reg_frC`).
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

/-- `3BK/(E p_min^{B+1}) = 3B 2^{B+1} K x^{B+1}/E` for `p_min = 1/(2x)`. -/
theorem pm_eq {x E K : ℝ} (_hx : 0 < x) (B : ℕ) :
    3 * (B : ℝ) * K / (E * (1 / (2 * x)) ^ (B + 1)) =
      3 * (B : ℝ) * 2 ^ (B + 1) * (K * x ^ (B + 1)) / E := by
  rw [one_div_pow, mul_one_div, div_div_eq_mul_div, mul_pow]
  ring

/-- `x^i ≤ x^j` for `i ≤ j`. -/
theorem xpow_le {x : ℝ} (hx : 1 ≤ x) {i j : ℕ} (h : i ≤ j) : x ^ i ≤ x ^ j :=
  pow_le_pow_right₀ hx h

/-- **The edge exponent at one outcome.** -/
theorem frE_plain {x E A Lr We Ka Ks KWe : ℝ} {P R B Q : ℕ} (hx : 1 ≤ x)
    (hexp : Q + 2 * R + 4 ≤ P) (hBR : B + 2 ≤ R) (hE : x ^ (2 * P - 1) ≤ E)
    (hAh : A ≤ x ^ (P + 1) * E) (hA0 : 0 ≤ A) (hL0 : 0 ≤ Lr) (hLE : Lr ≤ E) (hWe0 : 0 < We)
    (hWe : We ≤ KWe * x ^ Q) (hKa : 0 ≤ Ka) (hKs : 0 ≤ Ks) (hKWe : 0 ≤ KWe)
    (hK : 16 * (KWe + Ka + 3 * (B : ℝ) * 2 ^ (B + 1)) *
      (1 / 2 + 2 * (Ks + Ka + 3 * (B : ℝ) * 2 ^ (B + 1))) ≤ x) :
    x ^ 2 ≤ (x ^ (P - R) / 2) ^ 2 / (2 * (2 * (We + (Ka * (A / E) / E +
      3 * (B : ℝ) * x ^ (P - R) / (E * (1 / (2 * x)) ^ (B + 1))))) *
      (x ^ (P - R) / 2 + 2 * (Lr * (Ks * (A / E) / E + (Ka * (A / E) / E +
        3 * (B : ℝ) * x ^ (P - R) / (E * (1 / (2 * x)) ^ (B + 1))))))) := by
  have hx0 : 0 < x := by linarith
  set K2 : ℝ := 3 * (B : ℝ) * 2 ^ (B + 1) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hE1 : 1 ≤ E := le_trans (one_le_pow₀ hx) hE
  have hE0 : 0 < E := by linarith
  rw [pm_eq hx0 B, ← pow_add]
  have hb : x ^ (P - R + (B + 1)) ≤ x ^ (P + 1) := xpow_le hx (by omega)
  have hb' : x ^ (P - R + (B + 1)) ≤ E := (xpow_le hx (by omega)).trans hE
  have ha : A / E ≤ x ^ (P + 1) := by rw [div_le_iff₀ hE0]; exact hAh
  have ha0 : 0 ≤ A / E := by positivity
  have haE : A / E ≤ E := ha.trans ((xpow_le hx (by omega)).trans hE)
  have h1 : Ka * (A / E) / E ≤ Ka := by
    rw [div_le_iff₀ hE0]; exact mul_le_mul_of_nonneg_left haE hKa
  have h2 : K2 * x ^ (P - R + (B + 1)) / E ≤ K2 := by
    rw [div_le_iff₀ hE0]; exact mul_le_mul_of_nonneg_left hb' hK20
  have hD0 : 0 ≤ Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E := by positivity
  have hxQ : 1 ≤ x ^ Q := one_le_pow₀ hx
  have hW : We + (Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E) ≤
      (KWe + Ka + K2) * x ^ Q := by
    have : Ka + K2 ≤ (Ka + K2) * x ^ Q := le_mul_of_one_le_right (by positivity) hxQ
    nlinarith
  have hY0 : 0 ≤ Lr * (Ks * (A / E) / E + (Ka * (A / E) / E +
      K2 * x ^ (P - R + (B + 1)) / E)) := by positivity
  have hLY : Lr * (Ks * (A / E) / E + (Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E)) ≤
      (Ks + Ka + K2) * x ^ (P + 1) := by
    have e : E * (Ks * (A / E) / E + (Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E)) =
        Ks * (A / E) + Ka * (A / E) + K2 * x ^ (P - R + (B + 1)) := by
      field_simp; ring
    calc Lr * (Ks * (A / E) / E + (Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E))
        ≤ E * (Ks * (A / E) / E + (Ka * (A / E) / E + K2 * x ^ (P - R + (B + 1)) / E)) :=
          mul_le_mul_of_nonneg_right hLE (by positivity)
      _ = Ks * (A / E) + Ka * (A / E) + K2 * x ^ (P - R + (B + 1)) := e
      _ ≤ Ks * x ^ (P + 1) + Ka * x ^ (P + 1) + K2 * x ^ (P + 1) := by gcongr
      _ = (Ks + Ka + K2) * x ^ (P + 1) := by ring
  have hlam : x ^ (P - R) ≤ x ^ (P + 1) := xpow_le hx (by omega)
  refine reg_frE hx hexp (by omega) (by positivity) hY0 hW ?_ hK (by positivity)
  nlinarith

/-- `a^{m'+1} ≤ (x^P)^{m'} E` and `x^{P−R+B+1} a^{m'} ≤ (x^P)^{m'} E` in the regime. -/
theorem am_le {x E a : ℝ} {P R B m' : ℕ} (hx : 1 ≤ x) (hm : m' + 3 ≤ P) (hRB : B + m' + 2 ≤ R)
    (hRP : R ≤ P) (hE : x ^ (2 * P - 1) ≤ E) (ha0 : 0 ≤ a) (ha : a ≤ x ^ (P + 1)) :
    a ^ (m' + 1) ≤ (x ^ P) ^ m' * E ∧ x ^ (P - R + (B + 1)) * a ^ m' ≤ (x ^ P) ^ m' * E := by
  have hx0 : 0 < x := by linarith
  have hpow : ∀ r : ℕ, a ^ r ≤ (x ^ P) ^ r * x ^ r := fun r => by
    rw [← mul_pow, ← pow_succ]; exact pow_le_pow_left₀ ha0 ha r
  have hPm : (x ^ P) ^ m' * x ^ (P + (m' + 1)) ≤ (x ^ P) ^ m' * E :=
    mul_le_mul_of_nonneg_left ((xpow_le hx (by omega)).trans hE) (by positivity)
  constructor
  · calc a ^ (m' + 1) ≤ (x ^ P) ^ (m' + 1) * x ^ (m' + 1) := hpow _
      _ = (x ^ P) ^ m' * x ^ (P + (m' + 1)) := by rw [pow_succ, pow_add]; ring
      _ ≤ _ := hPm
  · have h2 : (x ^ P) ^ m' * x ^ (P - R + (B + 1) + m') ≤ (x ^ P) ^ m' * E :=
      mul_le_mul_of_nonneg_left ((xpow_le hx (by omega)).trans hE) (by positivity)
    calc x ^ (P - R + (B + 1)) * a ^ m' ≤ x ^ (P - R + (B + 1)) * ((x ^ P) ^ m' * x ^ m') :=
          mul_le_mul_of_nonneg_left (hpow m') (by positivity)
      _ = (x ^ P) ^ m' * x ^ (P - R + (B + 1) + m') := by rw [pow_add]; ring
      _ ≤ _ := h2

/-- **The configuration exponent at one outcome** (`m = m' + 1 = j − 3 − c`). -/
theorem frC_plain {x E a Lr Wc sx Kt Ks KWc : ℝ} {P R B Q m' : ℕ} (hx : 1 ≤ x)
    (hexp : Q + 2 * R + (m' + 1) + 8 ≤ P) (hRB : B + m' + 2 ≤ R) (hRP : R ≤ P)
    (hE : x ^ (2 * P - 1) ≤ E) (ha1 : x ^ (P - 1) ≤ a) (ha2 : a ≤ x ^ (P + 1)) (hL0 : 0 ≤ Lr)
    (hLE : Lr ≤ E) (hWc0 : 0 < Wc) (hWc : Wc ≤ KWc * x ^ Q * (x ^ P) ^ m') (hsx0 : 0 ≤ sx)
    (hsx : E * sx ≤ Ks * x ^ 3 * a ^ (m' + 1)) (hKt : 0 ≤ Kt) (hKs : 0 ≤ Ks) (hKWc : 0 ≤ KWc)
    (hK : 16 * (KWc + Kt + 3 * (B : ℝ) * 2 ^ (B + 1)) *
      (1 / 2 + 2 * (Ks + Kt + 3 * (B : ℝ) * 2 ^ (B + 1))) ≤ x) :
    x ^ 2 ≤ (x ^ (P - R) * a ^ m' / 2) ^ 2 / (2 * (2 * (Wc + (Kt * a ^ (m' + 1) / E +
      3 * (B : ℝ) * (x ^ (P - R) * a ^ m') / (E * (1 / (2 * x)) ^ (B + 1))))) *
      (x ^ (P - R) * a ^ m' / 2 + 2 * (Lr * (sx + (Kt * a ^ (m' + 1) / E +
        3 * (B : ℝ) * (x ^ (P - R) * a ^ m') / (E * (1 / (2 * x)) ^ (B + 1))))))) := by
  have hx0 : 0 < x := by linarith
  set K2 : ℝ := 3 * (B : ℝ) * 2 ^ (B + 1) with hK2
  have hK20 : 0 ≤ K2 := by positivity
  have hE1 : 1 ≤ E := le_trans (one_le_pow₀ hx) hE
  have hE0 : 0 < E := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  rw [pm_eq hx0 B]
  have e1 : x ^ (P - R) * a ^ m' * x ^ (B + 1) = x ^ (P - R + (B + 1)) * a ^ m' := by
    rw [pow_add]; ring
  rw [e1]
  obtain ⟨hA1, hA2⟩ := am_le (B := B) (R := R) hx (by omega) hRB hRP hE ha0.le ha2
  have hxPm : 1 ≤ (x ^ P) ^ m' := one_le_pow₀ (one_le_pow₀ hx)
  have hxQ : 1 ≤ x ^ Q := one_le_pow₀ hx
  have hD1 : Kt * a ^ (m' + 1) / E ≤ Kt * (x ^ P) ^ m' := by
    rw [div_le_iff₀ hE0, mul_assoc]; exact mul_le_mul_of_nonneg_left hA1 hKt
  have hD2 : K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E ≤ K2 * (x ^ P) ^ m' := by
    rw [div_le_iff₀ hE0]; have := mul_le_mul_of_nonneg_left hA2 hK20; linarith
  have hD0 : 0 ≤ Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E := by
    positivity
  have hW : Wc + (Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E) ≤
      (KWc + Kt + K2) * x ^ Q * (x ^ P) ^ (m' + 1 - 1) := by
    rw [Nat.add_sub_cancel]
    have h3 : (Kt + K2) * (x ^ P) ^ m' ≤ (Kt + K2) * x ^ Q * (x ^ P) ^ m' := by
      have : 0 ≤ (Kt + K2) * (x ^ P) ^ m' := by positivity
      nlinarith
    nlinarith
  -- the `Y` term
  have hxa : x ^ (P - R + (B + 1)) ≤ a := (xpow_le hx (by omega)).trans ha1
  have hxR : x ^ (P - R) ≤ a := (xpow_le hx (by omega)).trans ha1
  have hx3 : 1 ≤ x ^ 3 := one_le_pow₀ hx
  have ham : 0 ≤ a ^ m' := by positivity
  have hY0 : 0 ≤ Lr * (sx + (Kt * a ^ (m' + 1) / E +
      K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E)) := by positivity
  have hEY : E * (sx + (Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E)) =
      E * sx + Kt * a ^ (m' + 1) + K2 * (x ^ (P - R + (B + 1)) * a ^ m') := by
    field_simp; ring
  have key : ∀ u : ℝ, u ≤ a → u * a ^ m' ≤ x ^ 3 * a ^ (m' + 1) := fun u hu => by
    calc u * a ^ m' ≤ a * a ^ m' := mul_le_mul_of_nonneg_right hu ham
      _ ≤ x ^ 3 * (a * a ^ m') := le_mul_of_one_le_left (by positivity) hx3
      _ = x ^ 3 * a ^ (m' + 1) := by ring
  have hk1 : Kt * a ^ (m' + 1) ≤ Kt * x ^ 3 * a ^ (m' + 1) := by
    have h0 : a ^ (m' + 1) ≤ x ^ 3 * a ^ (m' + 1) := le_mul_of_one_le_left (by positivity) hx3
    calc Kt * a ^ (m' + 1) ≤ Kt * (x ^ 3 * a ^ (m' + 1)) := mul_le_mul_of_nonneg_left h0 hKt
      _ = Kt * x ^ 3 * a ^ (m' + 1) := by ring
  have hk2 : K2 * (x ^ (P - R + (B + 1)) * a ^ m') ≤ K2 * x ^ 3 * a ^ (m' + 1) := by
    calc K2 * (x ^ (P - R + (B + 1)) * a ^ m') ≤ K2 * (x ^ 3 * a ^ (m' + 1)) :=
          mul_le_mul_of_nonneg_left (key _ hxa) hK20
      _ = K2 * x ^ 3 * a ^ (m' + 1) := by ring
  have hLY : Lr * (sx + (Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E)) ≤
      (Ks + Kt + K2) * x ^ 3 * a ^ (m' + 1) := by
    calc Lr * (sx + (Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E))
        ≤ E * (sx + (Kt * a ^ (m' + 1) / E + K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E)) :=
          mul_le_mul_of_nonneg_right hLE (by positivity)
      _ = E * sx + Kt * a ^ (m' + 1) + K2 * (x ^ (P - R + (B + 1)) * a ^ m') := hEY
      _ ≤ Ks * x ^ 3 * a ^ (m' + 1) + Kt * x ^ 3 * a ^ (m' + 1) + K2 * x ^ 3 * a ^ (m' + 1) := by
          linarith
      _ = (Ks + Kt + K2) * x ^ 3 * a ^ (m' + 1) := by ring
  have hlam : x ^ (P - R) * a ^ m' ≤ x ^ 3 * a ^ (m' + 1) := key _ hxR
  have hYb : x ^ (P - R) * a ^ m' / 2 + 2 * (Lr * (sx + (Kt * a ^ (m' + 1) / E +
      K2 * (x ^ (P - R + (B + 1)) * a ^ m') / E))) ≤
      (1 / 2 + 2 * (Ks + Kt + K2)) * x ^ 3 * a ^ (m' + 1) := by
    have e : (1 / 2 + 2 * (Ks + Kt + K2)) * x ^ 3 * a ^ (m' + 1) =
        x ^ 3 * a ^ (m' + 1) / 2 + 2 * ((Ks + Kt + K2) * x ^ 3 * a ^ (m' + 1)) := by ring
    rw [e]; linarith
  have h := reg_frC (m := m' + 1) (KW := KWc + Kt + K2)
    (KY := 1 / 2 + 2 * (Ks + Kt + K2)) hx (by omega) hexp hRP ha1 ha2 (by positivity) hY0 hW
    (by rw [Nat.add_sub_cancel]; exact hYb) hK (by positivity)
  rw [Nat.add_sub_cancel] at h
  exact h

/-- From `x² ≤ e` to `exp(−e) ≤ exp(−x²)`. -/
theorem exp_le_of {x e : ℝ} (h : x ^ 2 ≤ e) : Real.exp (-e) ≤ Real.exp (-(x ^ 2)) :=
  Real.exp_le_exp.2 (neg_le_neg h)

end KSSS.Regime
