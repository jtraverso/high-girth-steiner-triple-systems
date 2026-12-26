/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegimeTraj

/-!
# §8: the `n^β` regime of Theorem 8.4, plain-variable arithmetic

All quantities of the regime are monomials in `x = n^β` (`β = 1/P`, `n = x^P`):
`ε = n^{1−1/(2C)} = x^{P−R}` (`P = 2CR`), `p_min = 1/(2x)`, `w = x^5`, `z = x`, `γ = x^Γ`, and
`x^{P−1} ≤ |𝒜|/|E| ≤ x^{P+1}`, `x^{2P−1} ≤ |E| ≤ x^{2P}`. Every condition of the explicit
Theorem 8.4 becomes `K x^i ≤ x^j` with `i < j`, true once `x ≥ K` (`dom`).

* `dom`: `K x^i ≤ x^j` for `i < j`, `1 ≤ x`, `K ≤ x`;
* `th1_eq` … `th4_eq`: the thresholds of Lemma 8.6 as monomials;
* `reg_*`: the individual conditions (parameter relations of `DriftParams`, Lemma 8.6
  thresholds, initial conditions, Freedman exponents, the last claims of Theorem 8.4);
* `exp_tail`: `K x^m e^{−x²} ≤ e^{−x}/2`; `crude_tail_A`, `crude_tail_B`: the moment bound
  `N · 2(2gs)^{2gs}/γ^s` in the two regimes of `s`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

/-- **Monomial domination.** -/
theorem dom {x K : ℝ} (hx : 1 ≤ x) (hK : K ≤ x) {i j : ℕ} (hij : i < j) :
    K * x ^ i ≤ x ^ j := by
  have h0 : 0 ≤ x ^ i := by positivity
  calc K * x ^ i ≤ x * x ^ i := mul_le_mul_of_nonneg_right hK h0
    _ = x ^ (i + 1) := by ring
    _ ≤ x ^ j := pow_le_pow_right₀ hx hij

/-! ### The thresholds of Lemma 8.6 as monomials (`z = x`, `w = x^5`, `γ = x^Γ`) -/

/-- Constant of `th1`. -/
noncomputable def Kt1 (g k : ℕ) : ℝ := 2 * 2 ^ g * ((g : ℝ) + 1) ^ k * 2 ^ g
/-- Constant of `th2`. -/
noncomputable def Kt2 (g k : ℕ) : ℝ := 2 * (g : ℝ) * 2 ^ g * ((g : ℝ) + 1) ^ k * 2 ^ g
/-- Constant of `th3`. -/
noncomputable def Kt3 (g k : ℕ) : ℝ :=
  2 * (g : ℝ) ^ 3 * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * 2 ^ (2 * g)
/-- Constant of `th4`. -/
noncomputable def Kt4 (g k : ℕ) : ℝ :=
  2 * (g : ℝ) * 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * 2 ^ (2 * g)

theorem Kt1_nonneg (g k : ℕ) : 0 ≤ Kt1 g k := by unfold Kt1; positivity
theorem Kt2_nonneg (g k : ℕ) : 0 ≤ Kt2 g k := by unfold Kt2; positivity
theorem Kt3_nonneg (g k : ℕ) : 0 ≤ Kt3 g k := by unfold Kt3; positivity
theorem Kt4_nonneg (g k : ℕ) : 0 ≤ Kt4 g k := by unfold Kt4; positivity

theorem th1_eq (g k Γ : ℕ) (x n : ℝ) (m : ℕ) :
    th1 g k x (x ^ 5) (x ^ Γ) n m = Kt1 g k * x ^ (Γ + 1 + 5 * g) * n ^ m / n ^ 5 := by
  unfold th1 Kt1; ring

theorem th2_eq (g k Γ : ℕ) (x : ℝ) :
    th2 g k x (x ^ 5) (x ^ Γ) = Kt2 g k * x ^ (Γ + 1 + 5 * g) := by
  unfold th2 Kt2; ring

theorem th3_eq (g k Γ : ℕ) (x : ℝ) :
    th3 g k x (x ^ 5) (x ^ Γ) = Kt3 g k * x ^ (Γ + 2 + 10 * g) := by
  unfold th3 Kt3; ring

theorem th4_eq (g k Γ : ℕ) (x n : ℝ) (m : ℕ) :
    th4 g k x (x ^ 5) (x ^ Γ) n m = Kt4 g k * x ^ (Γ + 2 + 10 * g) * n ^ m / n ^ 3 := by
  unfold th4 Kt4; ring

/-! ### Ranges -/

theorem a_lo {x E0 A0 : ℝ} {P : ℕ} (hE : 0 < E0) (hA : x ^ (P - 1) * E0 ≤ A0) :
    x ^ (P - 1) ≤ A0 / E0 := by rw [le_div_iff₀ hE]; exact hA

theorem a_hi {x E0 A0 : ℝ} {P : ℕ} (hE : 0 < E0) (hA : A0 ≤ x ^ (P + 1) * E0) :
    A0 / E0 ≤ x ^ (P + 1) := by rw [div_le_iff₀ hE]; exact hA

/-! ### Parameter relations of `DriftParams` -/

theorem reg_hef {x E0 A0 rl : ℝ} {P R B : ℕ} (hx : 1 ≤ x) (hrl : 0 < rl) (hBR : B + 4 ≤ R)
    (hRP : R ≤ P) (hE : 0 < E0) (hA : x ^ (P - 1) * E0 ≤ A0) (hK : 2 ^ (B + 3) / (3 * rl) ≤ x) :
    2 * x ^ (P - R) ≤ 3 * (A0 / E0) * rl * (1 / (2 * x)) ^ (B + 2) := by
  have ha := a_lo hE hA
  have hd := dom hx hK (i := P - R + (B + 2)) (j := P - 1) (by omega)
  have hx0 : 0 < x := by linarith
  rw [div_pow, one_pow, mul_pow, ← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  calc 2 * x ^ (P - R) * (2 ^ (B + 2) * x ^ (B + 2)) =
      2 ^ (B + 3) / (3 * rl) * x ^ (P - R + (B + 2)) * (3 * rl) := by
        field_simp; ring
    _ ≤ x ^ (P - 1) * (3 * rl) := by gcongr
    _ ≤ A0 / E0 * (3 * rl) := by gcongr
    _ = 3 * (A0 / E0) * rl := by ring

/-- `(g+7) ε ≤ n^{−β} · 3 a r₀ p_min^{B+2}` (the first two claims of Theorem 8.4). -/
theorem reg_claim {x E0 A0 rl : ℝ} {P R B g : ℕ} (hx : 1 ≤ x) (hrl : 0 < rl) (hBR : B + 5 ≤ R)
    (hRP : R ≤ P) (hE : 0 < E0) (hA : x ^ (P - 1) * E0 ≤ A0)
    (hK : ((g : ℝ) + 7) * 2 ^ (B + 2) / (3 * rl) ≤ x) :
    ((g : ℝ) + 7) * x ^ (P - R) ≤ 1 / x * (3 * (A0 / E0) * rl * (1 / (2 * x)) ^ (B + 2)) := by
  have ha := a_lo hE hA
  have hd := dom hx hK (i := P - R + (B + 3)) (j := P - 1) (by omega)
  have hx0 : 0 < x := by linarith
  rw [div_pow, one_pow, mul_pow, ← div_eq_mul_one_div, one_div_mul_eq_div,
    le_div_iff₀ hx0, le_div_iff₀ (by positivity)]
  calc ((g : ℝ) + 7) * x ^ (P - R) * x * (2 ^ (B + 2) * x ^ (B + 2)) =
      ((g : ℝ) + 7) * 2 ^ (B + 2) / (3 * rl) * x ^ (P - R + (B + 3)) * (3 * rl) := by
        field_simp; ring
    _ ≤ x ^ (P - 1) * (3 * rl) := by gcongr
    _ ≤ A0 / E0 * (3 * rl) := by gcongr
    _ = 3 * (A0 / E0) * rl := by ring

theorem reg_hAE {x E0 A0 K : ℝ} {P R : ℕ} (hx : 1 ≤ x) (hRP : R + 3 ≤ 2 * P) (hE : 0 < E0)
    (hE0 : x ^ (2 * P - 1) ≤ E0) (hA : A0 ≤ x ^ (P + 1) * E0) (hK0 : 0 ≤ K) (hK : 3 * K ≤ x) :
    3 * K * A0 ≤ x ^ (P - R) * E0 ^ 2 := by
  have hd := dom hx hK (i := P + 1) (j := P - R + (2 * P - 1)) (by omega)
  calc 3 * K * A0 ≤ 3 * K * (x ^ (P + 1) * E0) := by
        have : 0 ≤ 3 * K := by linarith
        exact mul_le_mul_of_nonneg_left hA this
    _ = 3 * K * x ^ (P + 1) * E0 := by ring
    _ ≤ x ^ (P - R + (2 * P - 1)) * E0 := by gcongr
    _ = x ^ (P - R) * x ^ (2 * P - 1) * E0 := by ring
    _ ≤ x ^ (P - R) * E0 * E0 := by gcongr
    _ = x ^ (P - R) * E0 ^ 2 := by ring

theorem reg_hD {x E0 K : ℝ} {P : ℕ} (hx : 1 ≤ x) (hP : 2 ≤ P) (hE0 : x ^ (2 * P - 1) ≤ E0)
    (hK : 2 * K ≤ x) : K ≤ E0 * (1 / (2 * x)) := by
  have hd := dom hx hK (i := 1) (j := 2 * P - 1) (by omega)
  have hx0 : 0 < x := by linarith
  rw [← div_eq_mul_one_div, le_div_iff₀ (by positivity)]
  nlinarith

theorem reg_hEeps {x E0 A0 K : ℝ} {P R : ℕ} (hx : 1 ≤ x) (hRP : R + 3 ≤ 2 * P) (hE : 0 < E0)
    (hE0 : x ^ (2 * P - 1) ≤ E0) (hA : A0 ≤ x ^ (P + 1) * E0) (hK0 : 0 ≤ K) (hK : 6 + K ≤ x) :
    6 + K * (A0 / E0) ≤ x ^ (P - R) * E0 := by
  have ha := a_hi hE hA
  have hd := dom hx hK (i := P + 1) (j := P - R + (2 * P - 1)) (by omega)
  have h1 : (1 : ℝ) ≤ x ^ (P + 1) := one_le_pow₀ hx
  calc 6 + K * (A0 / E0) ≤ (6 + K) * x ^ (P + 1) := by nlinarith
    _ ≤ x ^ (P - R + (2 * P - 1)) := hd
    _ = x ^ (P - R) * x ^ (2 * P - 1) := by ring
    _ ≤ x ^ (P - R) * E0 := by gcongr

/-- `K x^Q ≤ x^{P−R}` (used for `g + W_n ≤ ε`, `th3 ≤ ε`, …). -/
theorem reg_small {x K : ℝ} {Q P R : ℕ} (hx : 1 ≤ x) (hQ : Q < P - R) (hK : K ≤ x) :
    K * x ^ Q ≤ x ^ (P - R) := dom hx hK hQ

/-- Lemma 8.6 thresholds `≤` failed gains (`hbad`), with `j − c = r + 3`. -/
theorem reg_bad {x E0 A0 rl K : ℝ} {P R Q r g : ℕ} (hx : 1 ≤ x) (hrl : 0 < rl) (hE : 0 < E0)
    (hA : x ^ (P - 1) * E0 ≤ A0) (hrg : r ≤ g) (hexp : Q + R + g + 1 ≤ P) (hRP : R ≤ P)
    (hK : 2 * (g : ℝ) * K / (3 * rl) ≤ x) :
    2 * ((g : ℝ) * (K * x ^ Q * (x ^ P) ^ (r + 3) / (x ^ P) ^ 3)) ≤
      3 * rl * x ^ (P - R) * (A0 / E0) ^ r := by
  have ha := a_lo hE hA
  have hx0 : 0 < x := by linarith
  have e1 : (x ^ P) ^ (r + 3) / (x ^ P) ^ 3 = x ^ (P * r) := by
    rw [pow_add, mul_div_assoc, div_self (by positivity), mul_one, ← pow_mul]
  rw [mul_div_assoc, e1]
  have hd := dom hx hK (i := Q + P * r + r) (j := P - R + P * r) (by
    have : P * r + r ≤ P * r + g := by omega
    omega)
  have hr : x ^ (P * r) ≤ (A0 / E0) ^ r * x ^ r := by
    calc x ^ (P * r) = (x ^ (P - 1)) ^ r * x ^ r := by
          rw [← pow_mul, ← pow_add]; congr 1
          rcases Nat.eq_zero_or_pos P with h | h
          · omega
          · rw [Nat.sub_mul, Nat.one_mul]; have : r ≤ P * r := Nat.le_mul_of_pos_left r h
            omega
      _ ≤ (A0 / E0) ^ r * x ^ r := by gcongr
  calc 2 * ((g : ℝ) * (K * x ^ Q * x ^ (P * r))) =
      (2 * (g : ℝ) * K / (3 * rl) * x ^ (Q + P * r + r)) * (3 * rl) / x ^ r := by
        field_simp; ring
    _ ≤ x ^ (P - R + P * r) * (3 * rl) / x ^ r := by gcongr
    _ = 3 * rl * x ^ (P - R) * (x ^ (P * r) / x ^ r) := by ring
    _ ≤ 3 * rl * x ^ (P - R) * (A0 / E0) ^ r := by
        gcongr
        rw [div_le_iff₀ (by positivity)]; exact hr

/-- `L n ≤ w |𝒜| p_min³ r₀/2` with `w = x^5`, `n = x^P`, `L ≤ E0`. -/
theorem reg_hwL {x E0 A0 rl L : ℝ} {P : ℕ} (hx : 1 ≤ x) (hrl : 0 < rl) (hE : 0 < E0)
    (hA : x ^ (P - 1) * E0 ≤ A0) (hP : 1 ≤ P) (hL0 : 0 ≤ L) (hL : L ≤ E0) (hK : 16 / rl ≤ x) :
    L * x ^ P ≤ x ^ 5 * (A0 * (1 / (2 * x)) ^ 3 * rl / 2) := by
  have hx0 : 0 < x := by linarith
  have hd := dom hx hK (i := P) (j := P + 1) (by omega)
  have e : x ^ 5 * (A0 * (1 / (2 * x)) ^ 3 * rl / 2) = A0 * x ^ 2 * rl / 16 := by
    field_simp; ring
  rw [e]
  have hxp : x ^ P = x ^ (P - 1) * x := by rw [← pow_succ]; congr 1; omega
  calc L * x ^ P ≤ E0 * x ^ P := by gcongr
    _ = (16 / rl * x ^ P) * (E0 * rl) / 16 := by field_simp
    _ ≤ x ^ (P + 1) * (E0 * rl) / 16 := by gcongr
    _ = x ^ (P - 1) * E0 * x ^ 2 * rl / 16 := by
        rw [show P + 1 = (P - 1) + 2 by omega, pow_add]; ring
    _ ≤ A0 * x ^ 2 * rl / 16 := by gcongr

/-! ### Initial conditions -/

/-- Edges: `3a·x^{−2R} ≤ ε − ε/2`. -/
theorem reg_initE {x a : ℝ} {P R : ℕ} (hx : 1 ≤ x) (hR : 2 ≤ R) (ha0 : 0 ≤ a)
    (ha : a ≤ x ^ (P + 1)) (hRP : R ≤ P) (hK : 6 ≤ x) :
    1 / x ^ (2 * R) * (3 * a) ≤ x ^ (P - R) - x ^ (P - R) / 2 := by
  have hx0 : 0 < x := by linarith
  have hd := dom hx hK (i := P + 1) (j := P - R + 2 * R) (by omega)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have e : (x ^ (P - R) - x ^ (P - R) / 2) * x ^ (2 * R) = x ^ (P - R + 2 * R) / 2 := by
    rw [pow_add]; ring
  rw [e]
  nlinarith

/-- Configurations: `x^{−2R} a^{m+1} ≤ ε a^m − ε a^m/2`. -/
theorem reg_initC {x a : ℝ} {P R : ℕ} (m : ℕ) (hx : 1 ≤ x) (hR : 2 ≤ R) (ha0 : 0 ≤ a)
    (ha : a ≤ x ^ (P + 1)) (hRP : R ≤ P) (hK : 2 ≤ x) :
    1 / x ^ (2 * R) * a ^ (m + 1) ≤ x ^ (P - R) * a ^ m - x ^ (P - R) * a ^ m / 2 := by
  have hx0 : 0 < x := by linarith
  have hd := dom hx hK (i := P + 1) (j := P - R + 2 * R) (by omega)
  rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
  have e : (x ^ (P - R) * a ^ m - x ^ (P - R) * a ^ m / 2) * x ^ (2 * R) =
      a ^ m * (x ^ (P - R + 2 * R) / 2) := by
    rw [pow_add]; ring
  rw [e, pow_succ]
  have ham : 0 ≤ a ^ m := by positivity
  have : a ≤ x ^ (P - R + 2 * R) / 2 := by linarith
  calc a ^ m * a ≤ a ^ m * (x ^ (P - R + 2 * R) / 2) := mul_le_mul_of_nonneg_left this ham

/-! ### Freedman exponents -/

/-- From `x² · 4W(λ + 2Y) ≤ λ²` to the exponent bound. -/
theorem exp_ge {lam W Y x : ℝ} (hlam : 0 < lam) (hW : 0 < W) (hY : 0 ≤ Y)
    (h : x ^ 2 * (4 * W * (lam + 2 * Y)) ≤ lam ^ 2) :
    x ^ 2 ≤ lam ^ 2 / (2 * (2 * W) * (lam + 2 * Y)) := by
  rw [le_div_iff₀ (by positivity)]; nlinarith

/-- The edge exponent: `W ≤ K_W x^Q`, `λ + 2Y ≤ K_Y x^{P+1}`, `λ = x^{P−R}/2`. -/
theorem reg_frE {x W Y KW KY : ℝ} {P R Q : ℕ} (hx : 1 ≤ x) (hexp : Q + 2 * R + 4 ≤ P)
    (hRP : R ≤ P) (hW0 : 0 < W) (hY0 : 0 ≤ Y) (hW : W ≤ KW * x ^ Q)
    (hY : x ^ (P - R) / 2 + 2 * Y ≤ KY * x ^ (P + 1)) (hK : 16 * KW * KY ≤ x)
    (hKW : 0 ≤ KW) :
    x ^ 2 ≤ (x ^ (P - R) / 2) ^ 2 / (2 * (2 * W) * (x ^ (P - R) / 2 + 2 * Y)) := by
  have hx0 : 0 < x := by linarith
  refine exp_ge (by positivity) hW0 hY0 ?_
  have hd := dom hx hK (i := 2 + Q + (P + 1)) (j := 2 * (P - R)) (by omega)
  have hKY : 0 ≤ KY * x ^ (P + 1) := le_trans (by positivity) hY
  calc x ^ 2 * (4 * W * (x ^ (P - R) / 2 + 2 * Y)) ≤
      x ^ 2 * (4 * (KW * x ^ Q) * (KY * x ^ (P + 1))) := by gcongr
    _ = (16 * KW * KY * x ^ (2 + Q + (P + 1))) / 4 := by ring
    _ ≤ x ^ (2 * (P - R)) / 4 := by gcongr
    _ = (x ^ (P - R) / 2) ^ 2 := by ring

/-- The configuration exponent (`m = j − 3 − c ≥ 1`, `λ = x^{P−R} a^{m−1}/2`). -/
theorem reg_frC {x a W Y KW KY : ℝ} {P R Q m : ℕ} (hx : 1 ≤ x) (hm : 1 ≤ m)
    (hexp : Q + 2 * R + m + 8 ≤ P) (hRP : R ≤ P) (ha1 : x ^ (P - 1) ≤ a) (ha2 : a ≤ x ^ (P + 1))
    (hW0 : 0 < W) (hY0 : 0 ≤ Y) (hW : W ≤ KW * x ^ Q * (x ^ P) ^ (m - 1))
    (hY : x ^ (P - R) * a ^ (m - 1) / 2 + 2 * Y ≤ KY * x ^ 3 * a ^ m) (hK : 16 * KW * KY ≤ x)
    (hKW : 0 ≤ KW) :
    x ^ 2 ≤ (x ^ (P - R) * a ^ (m - 1) / 2) ^ 2 /
      (2 * (2 * W) * (x ^ (P - R) * a ^ (m - 1) / 2 + 2 * Y)) := by
  have hx0 : 0 < x := by linarith
  have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha1
  refine exp_ge (by positivity) hW0 hY0 ?_
  obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hW hY ⊢
  have hKY : 0 ≤ KY * x ^ 3 * a ^ (m' + 1) := le_trans (by positivity) hY
  have hKY0 : 0 ≤ KY := by
    by_contra h
    push_neg at h
    have : KY * x ^ 3 * a ^ (m' + 1) < 0 := by
      have : 0 < x ^ 3 * a ^ (m' + 1) := by positivity
      nlinarith
    linarith
  have hd := dom hx hK (i := 2 + Q + P * m' + 3 + (P + 1)) (j := 2 * (P - R) + (P - 1) * m')
    (by
      have h1 : (P - 1) * m' + m' = P * m' := by
        rcases Nat.eq_zero_or_pos P with h | h
        · omega
        · rw [Nat.sub_mul, Nat.one_mul]; have : m' ≤ P * m' := Nat.le_mul_of_pos_left m' h
          omega
      omega)
  have hpow : (x ^ P) ^ m' = x ^ (P * m') := by rw [← pow_mul]
  have hA1 : x ^ ((P - 1) * m') ≤ a ^ m' := by rw [pow_mul]; gcongr
  calc x ^ 2 * (4 * W * (x ^ (P - R) * a ^ m' / 2 + 2 * Y)) ≤
      x ^ 2 * (4 * (KW * x ^ Q * (x ^ P) ^ m') * (KY * x ^ 3 * a ^ (m' + 1))) := by gcongr
    _ = (16 * KW * KY) * x ^ (2 + Q + P * m' + 3) * a * a ^ m' / 4 := by
        rw [hpow, pow_succ]; ring
    _ ≤ (16 * KW * KY) * x ^ (2 + Q + P * m' + 3) * x ^ (P + 1) * a ^ m' / 4 := by gcongr
    _ = (16 * KW * KY * x ^ (2 + Q + P * m' + 3 + (P + 1))) * a ^ m' / 4 := by ring
    _ ≤ x ^ (2 * (P - R) + (P - 1) * m') * a ^ m' / 4 := by gcongr
    _ = x ^ (2 * (P - R)) * x ^ ((P - 1) * m') * a ^ m' / 4 := by ring
    _ ≤ x ^ (2 * (P - R)) * a ^ m' * a ^ m' / 4 := by gcongr
    _ = (x ^ (P - R) * a ^ m' / 2) ^ 2 := by ring

/-- `K x^m e^{−x²} ≤ e^{−x}/2` for `x ≥ 2`, `x ≥ 2K(m+1)!`. -/
theorem exp_tail {x K : ℝ} (m : ℕ) (hx : 2 ≤ x) (hK0 : 0 ≤ K)
    (hK : 2 * K * (Nat.factorial (m + 1) : ℝ) ≤ x) :
    K * x ^ m * Real.exp (-(x ^ 2)) ≤ Real.exp (-x) / 2 := by
  have hx0 : 0 < x := by linarith
  have hf : (0 : ℝ) < Nat.factorial (m + 1) := by exact_mod_cast Nat.factorial_pos _
  have h1 := Real.pow_div_factorial_le_exp x hx0.le (m + 1)
  have h2 : 2 * K * x ^ m ≤ Real.exp x := by
    calc 2 * K * x ^ m = 2 * K * (Nat.factorial (m + 1) : ℝ) * x ^ m /
          (Nat.factorial (m + 1) : ℝ) := by field_simp
      _ ≤ x * x ^ m / (Nat.factorial (m + 1) : ℝ) := by gcongr
      _ = x ^ (m + 1) / (Nat.factorial (m + 1) : ℝ) := by ring
      _ ≤ Real.exp x := h1
  have h3 : Real.exp x * Real.exp (-(x ^ 2)) ≤ Real.exp (-x) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith
  have h4 : 0 ≤ Real.exp (-(x ^ 2)) := (Real.exp_pos _).le
  nlinarith

/-! ### The moment bound of Lemma 8.6 in the two regimes of `s` -/


/-- `(2gs)^{2gs}/x^{(d+2g+1)s} ≤ (1/x)^{ds}` for `s ≤ x`. -/
theorem moment_ratio {x : ℝ} {g d s : ℕ} (hx : 1 ≤ x) (hs : (s : ℝ) ≤ x)
    (hK : (2 * (g : ℝ)) ^ (2 * g) ≤ x) :
    ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s ≤ (1 / x) ^ (d * s) := by
  have hx0 : 0 < x := by linarith
  have h1 : ((2 * g * s : ℕ) : ℝ) ^ (2 * g) ≤ x ^ (2 * g + 1) := by
    push_cast
    calc (2 * (g : ℝ) * s) ^ (2 * g) = (2 * (g : ℝ)) ^ (2 * g) * (s : ℝ) ^ (2 * g) := by ring
      _ ≤ x * x ^ (2 * g) := by gcongr
      _ = x ^ (2 * g + 1) := by ring
  have h2 : ((2 * g * s : ℕ) : ℝ) ^ (2 * g) / x ^ (d + (2 * g + 1)) ≤ (1 / x) ^ d := by
    rw [div_le_iff₀ (by positivity), one_div_pow, pow_add]
    calc ((2 * g * s : ℕ) : ℝ) ^ (2 * g) ≤ x ^ (2 * g + 1) := h1
      _ = 1 / x ^ d * (x ^ d * x ^ (2 * g + 1)) := by field_simp
  rw [pow_mul (((2 * g * s : ℕ) : ℝ)) (2 * g) s, ← div_pow, pow_mul (1 / x) d s]
  exact pow_le_pow_left₀ (by positivity) h2 s

/-- Regime A of `s` (`s ≥ x − 1`): the moment bound is `≤ e^{−x}/2`. -/
theorem crude_tail_A {x Ncr Kc : ℝ} {g d s P : ℕ} (hx : 1 ≤ x) (hs1 : x - 1 ≤ s) (hs : (s : ℝ) ≤ x)
    (hK : (2 * (g : ℝ)) ^ (2 * g) ≤ x) (hd : 2 ≤ d) (hP : (6 * P : ℝ) + 1 ≤ x)
    (he2 : Real.exp 2 ≤ x) (hKc0 : 0 ≤ Kc) (hKc : 4 * Kc * Real.exp 2 ≤ x) (hN0 : 0 ≤ Ncr)
    (hN : Ncr ≤ Kc * x ^ (6 * P)) :
    Ncr * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s) ≤
      Real.exp (-x) / 2 := by
  have hx0 : 0 < x := by linarith
  have hr := moment_ratio (d := d) hx hs hK
  have hsP : 6 * P ≤ s := by
    have : (6 * P : ℝ) ≤ s := by linarith
    exact_mod_cast this
  have hix : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hix0 : 0 ≤ 1 / x := by positivity
  have h1 : (1 / x) ^ (d * s) ≤ (1 / x) ^ s * (1 / x) ^ s := by
    rw [← pow_add]; exact pow_le_pow_of_le_one hix0 hix (by nlinarith)
  have h2 : x ^ (6 * P) * (1 / x) ^ s ≤ 1 := by
    rw [one_div_pow, mul_one_div, div_le_one (by positivity)]
    exact pow_le_pow_right₀ hx hsP
  have h3 : (1 / x) ^ s ≤ Real.exp (-2 * s) := by
    have : 1 / x ≤ Real.exp (-2) := by
      rw [Real.exp_neg, ← one_div]; exact one_div_le_one_div_of_le (Real.exp_pos _) he2
    calc (1 / x) ^ s ≤ Real.exp (-2) ^ s := pow_le_pow_left₀ hix0 this s
      _ = Real.exp (-2 * s) := by rw [← Real.exp_nat_mul]; ring_nf
  have h4 : Real.exp (-2 * s) ≤ Real.exp (-2 * (x - 1)) := Real.exp_le_exp.2 (by linarith)
  have h5 : 4 * Kc * Real.exp 2 * Real.exp (-x) ≤ 1 := by
    have : x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
    rw [Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _)]
    linarith
  have e : Real.exp (-2 * (x - 1)) = Real.exp 2 * Real.exp (-x) * Real.exp (-x) := by
    rw [← Real.exp_add, ← Real.exp_add]; ring_nf
  have hR : 0 ≤ ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s := by positivity
  have hex : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  calc Ncr * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s)
      = 2 * Ncr * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s) := by ring
    _ ≤ 2 * (Kc * x ^ (6 * P)) * ((1 / x) ^ s * (1 / x) ^ s) := by
        gcongr
        exact hr.trans h1
    _ = 2 * Kc * (x ^ (6 * P) * (1 / x) ^ s) * (1 / x) ^ s := by ring
    _ ≤ 2 * Kc * 1 * Real.exp (-2 * (x - 1)) := by
        gcongr
        all_goals first | exact h3.trans h4 | exact h2 | positivity
    _ = (4 * Kc * Real.exp 2 * Real.exp (-x)) * Real.exp (-x) / 2 := by rw [e]; ring
    _ ≤ 1 * Real.exp (-x) / 2 := by gcongr
    _ = Real.exp (-x) / 2 := by ring

/-- Regime B of `s`: the moment bound is `≤ (1/x)^{s+1}`. -/
theorem crude_tail_B {x Ncr Kc : ℝ} {g d s P : ℕ} (hx : 1 ≤ x) (hs : (s : ℝ) ≤ x)
    (hK : (2 * (g : ℝ)) ^ (2 * g) ≤ x) (hds : s + 6 * P + 2 ≤ d * s) (hKc0 : 0 ≤ Kc)
    (hKc : 2 * Kc ≤ x) (hN0 : 0 ≤ Ncr) (hN : Ncr ≤ Kc * x ^ (6 * P)) :
    Ncr * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s) ≤
      (1 / x) ^ (s + 1) := by
  have hx0 : 0 < x := by linarith
  have hr := moment_ratio (d := d) hx hs hK
  have hix : 1 / x ≤ 1 := by rw [div_le_one hx0]; exact hx
  have hix0 : 0 ≤ 1 / x := by positivity
  have h1 : (1 / x) ^ (d * s) ≤ (1 / x) ^ (s + 1) * ((1 / x) ^ (6 * P) * (1 / x)) := by
    rw [← pow_succ, ← pow_add]; exact pow_le_pow_of_le_one hix0 hix (by omega)
  have h2 : 2 * Kc * x ^ (6 * P) * ((1 / x) ^ (6 * P) * (1 / x)) ≤ 1 := by
    rw [one_div_pow]
    have : x ^ (6 * P) * (1 / x ^ (6 * P) * (1 / x)) = 1 / x := by field_simp
    calc 2 * Kc * x ^ (6 * P) * (1 / x ^ (6 * P) * (1 / x)) = 2 * Kc * (1 / x) := by
          rw [mul_assoc, this]
      _ ≤ 1 := by rw [mul_one_div, div_le_one hx0]; exact hKc
  have hR : 0 ≤ ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s := by positivity
  have hp : 0 ≤ (1 / x) ^ (s + 1) := by positivity
  calc Ncr * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s)
      = 2 * Ncr * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / (x ^ (d + (2 * g + 1))) ^ s) := by ring
    _ ≤ 2 * (Kc * x ^ (6 * P)) * ((1 / x) ^ (s + 1) * ((1 / x) ^ (6 * P) * (1 / x))) := by
        gcongr
        exact hr.trans h1
    _ = (2 * Kc * x ^ (6 * P) * ((1 / x) ^ (6 * P) * (1 / x))) * (1 / x) ^ (s + 1) := by ring
    _ ≤ 1 * (1 / x) ^ (s + 1) := by gcongr
    _ = (1 / x) ^ (s + 1) := one_mul _

end KSSS.Regime
