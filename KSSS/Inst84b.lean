/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Inst84

/-!
# §8: the `n^β` regime of Theorem 8.4, increments and Freedman terms at one outcome

* **`inst_trE`**, **`inst_trC`**: `|Δf| + |Δe| ≤ DtER`, `≤ DtCR` (from `fedge_inc_le`,
  `fjc_inc_le`, `powinv_inc_le`, `ejc_eq`);
* `WcR_pos`, **`WcR_le`**: `0 < W_{j,c} ≤ K_W x^Q (x^P)^{j−4−c}`;
* **`expE_le`**, **`expC_le`**: every Freedman term of `theorem_8_4_explicit` is `≤ e^{−x²}`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

/-! ### Increments -/

/-- **The increment of the edge statistics.** -/
theorem inst_trE {g Cn : ℕ} {x E A : ℝ} {J : ℕ → ℝ} (hx : 1 ≤ x) (hE1 : 1 ≤ E) (hA : 0 < A)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j)
    (hJ : ∀ j ∈ Icc 4 g, J j ≤ (Cn : ℝ) * A ^ (j - 2) / E ^ (j - 3)) {i : ℕ}
    (htE : 3 * ((i : ℝ) + 1) < E) (hP : 1 / (2 * x) ≤ pt E ((i + 1 : ℕ) : ℝ)) :
    |fedge g E A J ((i + 1 : ℕ) : ℝ) - fedge g E A J (i : ℝ)| +
      |eedge (Bpar g Cn) (epsR g Cn x) E ((i + 1 : ℕ) : ℝ) -
        eedge (Bpar g Cn) (epsR g Cn x) E (i : ℝ)| ≤ DtER g Cn x E A := by
  have hE : 0 < E := by linarith
  have hx0 : 0 < x := by linarith
  push_cast at hP ⊢
  have h1 := fedge_inc_le (g := g) (J := J) hE hA (C := (Cn : ℝ)) (Nat.cast_nonneg _) hJ0 hJ
    (Nat.cast_nonneg i) htE hE1
  have h2 := powinv_inc_le hE (K := epsR g Cn x) (by unfold epsR; positivity) (Bpar g Cn)
    (t := (i : ℝ)) (Pm := 1 / (2 * x)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hP (B := Bpar g Cn) le_rfl
  unfold eedge DtER
  linarith

/-- **The increment of the configuration statistics.** -/
theorem inst_trC {g Cn : ℕ} (hg : 4 ≤ g) (hCn : 2 ≤ Cn) {x E A : ℝ} {J : ℕ → ℝ} (hx : 1 ≤ x)
    (hE1 : 1 ≤ E) (hA : 0 < A) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j)
    (hJ : ∀ j ∈ Icc 4 g, J j ≤ (Cn : ℝ) * A ^ (j - 2) / E ^ (j - 3)) {j c : ℕ} (hj : j ∈ Icc 4 g)
    (hcj : c + 4 ≤ j) {i : ℕ} (htE : 3 * ((i : ℝ) + 1) < E)
    (hP : 1 / (2 * x) ≤ pt E ((i + 1 : ℕ) : ℝ)) :
    |fjc g E A J j c ((i + 1 : ℕ) : ℝ) - fjc g E A J j c (i : ℝ)| +
      |ejc (Bpar g Cn) (epsR g Cn x) E A j c ((i + 1 : ℕ) : ℝ) -
        ejc (Bpar g Cn) (epsR g Cn x) E A j c (i : ℝ)| ≤ DtCR g Cn x E A j c := by
  have hE : 0 < E := by linarith
  have hx0 : 0 < x := by linarith
  have hjg := (mem_Icc.1 hj).2
  push_cast at hP ⊢
  have h1 := fjc_inc_le (g := g) (J := J) hE hA (C := (Cn : ℝ)) (Nat.cast_nonneg _) hJ0 hJ hcj
    hjg (Nat.cast_nonneg i) htE hE1
  have hB : 2 * (j - 4 - c) ≤ Bpar g Cn := by
    have := (nat_facts hg hCn).1; omega
  have hp1 : 0 < pt E ((i : ℝ) + 1) := lt_of_lt_of_le (by positivity) hP
  have hp0 : 0 < pt E (i : ℝ) := pt_pos hE (by linarith)
  rw [ejc_eq hB hp1.ne', ejc_eq hB hp0.ne']
  have h2 := powinv_inc_le hE (K := epsR g Cn x * (A / E) ^ (j - 4 - c))
    (by unfold epsR; positivity) (Bpar g Cn - 2 * (j - 4 - c))
    (t := (i : ℝ)) (Pm := 1 / (2 * x)) (by positivity)
    (by rw [div_le_one (by positivity)]; linarith) hP (B := Bpar g Cn) (Nat.sub_le _ _)
  have h3 : ((g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn +
      Ktay g Cn j c) * (A / E) ^ (j - 3 - c) / E ≤ ((g : ℝ) * Kone g Cn / rlow g Cn +
      3 * (g : ℝ) * Kone g Cn * Kthr g Cn + |Ktay g Cn j c|) * (A / E) ^ (j - 3 - c) / E :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by linarith [le_abs_self (Ktay g Cn j c)]) (by positivity)) hE.le
  unfold DtCR
  linarith

/-! ### `W_{j,c}` -/

theorem th1_shift {g k Γ : ℕ} {x : ℝ} (hx : 0 < x) (P r : ℕ) :
    th1 g k x (x ^ 5) (x ^ Γ) (x ^ P) (r + 5) = Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ r := by
  rw [th1_eq]
  have : (x ^ P) ^ 5 ≠ 0 := by positivity
  field_simp
  ring

theorem WcR_pos {g k Cn : ℕ} (hg : 1 ≤ g) {x : ℝ} (hx : 1 ≤ x) (j c : ℕ) :
    0 < WcR g k Cn x j c := by
  have hx0 : 0 < x := by linarith
  have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
  have hpos : 0 < (g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (x ^ Ppar g Cn) (j - c + 1) := by
    rw [th1_eq]; unfold Kt1; positivity
  have h1' : 0 ≤ (g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (x ^ Ppar g Cn) (j - c) := by
    rw [th1_eq]; unfold Kt1; positivity
  have h2 : 0 ≤ th2 g k x (x ^ 5) (x ^ Gam g) := by unfold th2; positivity
  have h3 : 0 ≤ th3 g k x (x ^ 5) (x ^ Gam g) := by unfold th3; positivity
  have hK : 0 ≤ Kthr g Cn := (consts_nonneg (g := g) (k := k) (Cn := Cn)).1
  unfold WcR
  split_ifs
  · have h4 : 0 ≤ 1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * x ^ (Ppar g Cn + 1) := by positivity
    have := mul_nonneg h4 h1'
    linarith
  · linarith

/-- **`W_{j,c} ≤ K_W x^Q (x^P)^{j−4−c}`.** -/
theorem WcR_le {g k Cn : ℕ} {x : ℝ} (hx : 1 ≤ x) {j c : ℕ} (hcj : c + 4 ≤ j) :
    WcR g k Cn x j c ≤ KWc g k Cn * x ^ Qe g * (x ^ Ppar g Cn) ^ (j - 4 - c) := by
  have hx0 : 0 < x := by linarith
  set P := Ppar g Cn
  set Γ := Gam g
  set m := j - 4 - c with hm
  have hK' : 0 ≤ Kthr g Cn + ((g : ℝ) + 7) / 2 := by
    have := (consts_nonneg (k := k) (g := g) (Cn := Cn)).1; positivity
  have hKt1 := Kt1_nonneg g k
  have hKt2 := Kt2_nonneg g k
  have hKt3 := Kt3_nonneg g k
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
  have hXm : 1 ≤ (x ^ P) ^ m := one_le_pow₀ (one_le_pow₀ hx)
  have hXm0 : 0 ≤ (x ^ P) ^ m := by positivity
  have hQ1 : x ^ (Γ + 1 + 5 * g) ≤ x ^ Qe g := xpow_le hx (by unfold Qe; omega)
  have hQ2 : x ^ (Γ + 2 + 5 * g) ≤ x ^ Qe g := xpow_le hx (by unfold Qe; omega)
  have hQ0 : 1 ≤ x ^ Qe g := one_le_pow₀ hx
  -- the first term
  have t1 : (g : ℝ) * th1 g k x (x ^ 5) (x ^ Γ) (x ^ P) (j - c + 1) ≤
      (g : ℝ) * Kt1 g k * x ^ Qe g * (x ^ P) ^ m := by
    rw [show j - c + 1 = m + 5 by omega, th1_shift hx0]
    have : Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m ≤ Kt1 g k * x ^ Qe g * (x ^ P) ^ m := by
      gcongr
    calc (g : ℝ) * (Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m) ≤
        (g : ℝ) * (Kt1 g k * x ^ Qe g * (x ^ P) ^ m) := mul_le_mul_of_nonneg_left this hg0
      _ = _ := by ring
  have t2 : (if c + 5 ≤ j then
      (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * x ^ (P + 1)) *
        ((g : ℝ) * th1 g k x (x ^ 5) (x ^ Γ) (x ^ P) (j - c))
      else 9 + 6 * th2 g k x (x ^ 5) (x ^ Γ) + 2 * th3 g k x (x ^ 5) (x ^ Γ)) ≤
      ((1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) + 9 + 6 * Kt2 g k +
        2 * Kt3 g k) * x ^ Qe g * (x ^ P) ^ m := by
    split_ifs with h5
    · obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      rw [show j - c = m' + 5 by omega, th1_shift hx0]
      have hxP1 : 1 ≤ x ^ (P + 1) := one_le_pow₀ hx
      have e : (x ^ P) ^ m = (x ^ P) ^ m' * x ^ P := by rw [hm', pow_succ]
      have h1 : 1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * x ^ (P + 1) ≤
          (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * x ^ (P + 1) := by nlinarith
      have h2 : x ^ (P + 1) * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m' ≤ x ^ Qe g * (x ^ P) ^ m := by
        rw [e]
        have : x ^ (P + 1) * x ^ (Γ + 1 + 5 * g) = x ^ (Γ + 2 + 5 * g) * x ^ P := by
          rw [← pow_add, ← pow_add]; congr 1; omega
        rw [this]
        calc x ^ (Γ + 2 + 5 * g) * x ^ P * (x ^ P) ^ m' =
            x ^ (Γ + 2 + 5 * g) * ((x ^ P) ^ m' * x ^ P) := by ring
          _ ≤ x ^ Qe g * ((x ^ P) ^ m' * x ^ P) := by gcongr
      have h0 : 0 ≤ (g : ℝ) * (Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m') := by positivity
      have hA : 0 ≤ (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) := by positivity
      calc (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * x ^ (P + 1)) *
            ((g : ℝ) * (Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m'))
          ≤ ((1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * x ^ (P + 1)) *
            ((g : ℝ) * (Kt1 g k * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m')) :=
            mul_le_mul_of_nonneg_right h1 h0
        _ = (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) *
            (x ^ (P + 1) * x ^ (Γ + 1 + 5 * g) * (x ^ P) ^ m') := by ring
        _ ≤ (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) *
            (x ^ Qe g * (x ^ P) ^ m) := by gcongr
        _ ≤ _ := by
            have : 0 ≤ (9 + 6 * Kt2 g k + 2 * Kt3 g k) * x ^ Qe g * (x ^ P) ^ m := by positivity
            nlinarith
    · rw [th2_eq, th3_eq]
      have e : Γ + 2 + 10 * g = Qe g := rfl
      rw [e]
      have h0 : 0 ≤ (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) := by
        positivity
      have hb : 9 + 6 * (Kt2 g k * x ^ (Γ + 1 + 5 * g)) + 2 * (Kt3 g k * x ^ Qe g) ≤
          (9 + 6 * Kt2 g k + 2 * Kt3 g k) * x ^ Qe g := by nlinarith
      have hb2 : (9 + 6 * Kt2 g k + 2 * Kt3 g k) * x ^ Qe g ≤
          (9 + 6 * Kt2 g k + 2 * Kt3 g k) * x ^ Qe g * (x ^ P) ^ m :=
        le_mul_of_one_le_right (by positivity) hXm
      have hb3 : 0 ≤ (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) *
          x ^ Qe g * (x ^ P) ^ m := by positivity
      nlinarith
  unfold WcR KWc
  have := add_le_add t1 t2
  calc _ ≤ _ := this
    _ = _ := by ring

/-! ### The Freedman terms -/

theorem Ktay_nonneg {g Cn j c : ℕ} (hj : 4 ≤ j) : 0 ≤ Ktay g Cn j c := by
  unfold Ktay
  have h4 : (4 : ℝ) ≤ j := by exact_mod_cast hj
  have : (0 : ℝ) ≤ (j : ℝ) - 2 := by linarith
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) this) (by positivity)) (by positivity)

/-- **The edge terms are `≤ e^{−x²}`.** -/
theorem expE_le {g k Cn : ℕ} (hg : 4 ≤ g) (hCn : 2 ≤ Cn) {x E A Lr : ℝ} (hx : 1 ≤ x)
    (hXE : XE g k Cn ≤ x) (hEl : x ^ (2 * Ppar g Cn - 1) ≤ E)
    (hAh : A ≤ x ^ (Ppar g Cn + 1) * E) (hA0 : 0 ≤ A) (hL0 : 0 ≤ Lr) (hLE : Lr ≤ E) :
    Real.exp (-((epsR g Cn x / 2) ^ 2 / (2 * (2 * (WeR g k x + DtER g Cn x E A)) *
      (epsR g Cn x / 2 + 2 * (Lr * (sxEdge g Cn E A + DtER g Cn x E A)))))) ≤
      Real.exp (-(x ^ 2)) := by
  obtain ⟨hB2g, hBR, hRP, -, -⟩ := nat_facts hg hCn
  obtain ⟨hK0, hKe0, -, -, hK20, -, -⟩ := consts_nonneg (g := g) (k := k) (Cn := Cn)
  have hx0 : 0 < x := by linarith
  apply exp_le_of
  have hWe : WeR g k x ≤ (3 + Kt2 g k) * x ^ Qe g := by
    unfold WeR; rw [th2_eq]
    have := Kt2_nonneg g k
    have h1 : x ^ (Gam g + 1 + 5 * g) ≤ x ^ Qe g := xpow_le hx (by unfold Qe; omega)
    have h0 : 1 ≤ x ^ Qe g := one_le_pow₀ hx
    nlinarith
  have hWe0 : 0 < WeR g k x := by
    unfold WeR; have : 0 ≤ th2 g k x (x ^ 5) (x ^ Gam g) := by unfold th2; positivity
    linarith
  unfold DtER epsR sxEdge
  exact frE_plain (Q := Qe g) hx (by omega) (by omega) hEl hAh hA0 hL0 hLE hWe0 hWe
    (by positivity) (by positivity) (by have := Kt2_nonneg g k; positivity) hXE

/-- **The configuration terms are `≤ e^{−x²}`.** -/
theorem expC_le {g k Cn : ℕ} (hg : 4 ≤ g) (hCn : 2 ≤ Cn) {x E A Lr : ℝ} (hx : 1 ≤ x)
    (hXC : XC g k Cn ≤ x) (hEl : x ^ (2 * Ppar g Cn - 1) ≤ E)
    (hAl : x ^ (Ppar g Cn - 1) * E ≤ A) (hAh : A ≤ x ^ (Ppar g Cn + 1) * E) (hL0 : 0 ≤ Lr)
    (hLE : Lr ≤ E) {j c : ℕ} (hj : j ∈ Icc 4 g) (hcj : c + 4 ≤ j) :
    Real.exp (-((epsR g Cn x * (A / E) ^ (j - 4 - c) / 2) ^ 2 /
      (2 * (2 * (WcR g k Cn x j c + DtCR g Cn x E A j c)) *
        (epsR g Cn x * (A / E) ^ (j - 4 - c) / 2 +
          2 * (Lr * (sxCfg g Cn E A (1 / (2 * x)) j c + DtCR g Cn x E A j c)))))) ≤
      Real.exp (-(x ^ 2)) := by
  obtain ⟨hB2g, hBR, hRP, -, -⟩ := nat_facts hg hCn
  obtain ⟨hK0, hKe0, hKo0, hrl, hK20, hKW0, hKs0⟩ := consts_nonneg (g := g) (k := k) (Cn := Cn)
  have hx0 : 0 < x := by linarith
  have hjg := (mem_Icc.1 hj).2
  have hj4 := (mem_Icc.1 hj).1
  have hE1 : 1 ≤ E := le_trans (one_le_pow₀ hx) hEl
  have hE : 0 < E := by linarith
  have ha1 : x ^ (Ppar g Cn - 1) ≤ A / E := by rw [le_div_iff₀ hE]; exact hAl
  have ha2 : A / E ≤ x ^ (Ppar g Cn + 1) := by rw [div_le_iff₀ hE]; exact hAh
  have ha0 : 0 < A / E := lt_of_lt_of_le (by positivity) ha1
  apply exp_le_of
  set m' := j - 4 - c with hm'
  have e3 : j - 3 - c = m' + 1 := by omega
  -- the `s` term
  have hsx0 : 0 ≤ sxCfg g Cn E A (1 / (2 * x)) j c := by
    unfold sxCfg
    have : 0 ≤ Kone g Cn + 3 / 2 := by linarith
    positivity
  have hsx : E * sxCfg g Cn E A (1 / (2 * x)) j c ≤ KsC g Cn * x ^ 3 * (A / E) ^ (m' + 1) := by
    unfold sxCfg KsC
    rw [show (A / E) ^ (j - 3 - c) = (A / E) ^ (m' + 1) by rw [e3]]
    have hc1 : ((j - 2 - c : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : j - 2 - c ≤ g)
    have hc2 : ((j - 3 - c : ℕ) : ℝ) ≤ g := by exact_mod_cast (by omega : j - 3 - c ≤ g)
    have hKK : 0 ≤ Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2 := by positivity
    have hcoef : 2 * ((j - 2 - c : ℕ) : ℝ) + 6 * ((j - 3 - c : ℕ) : ℝ) *
        (Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2) ≤
        2 * (g : ℝ) + 6 * (g : ℝ) * (Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2) := by
      have := mul_le_mul_of_nonneg_right hc2 hKK
      nlinarith
    have e : E * ((2 * ((j - 2 - c : ℕ) : ℝ) + 6 * ((j - 3 - c : ℕ) : ℝ) *
        (Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2)) * ((Kone g Cn + 3 / 2) * (A / E) ^ (m' + 1)) /
        (E * (1 / (2 * x)) ^ 3 * rlow g Cn)) =
        8 * (2 * ((j - 2 - c : ℕ) : ℝ) + 6 * ((j - 3 - c : ℕ) : ℝ) *
          (Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2)) * (Kone g Cn + 3 / 2) / rlow g Cn *
          x ^ 3 * (A / E) ^ (m' + 1) := by
      field_simp; ring
    rw [e]
    gcongr
  have hKt0 : 0 ≤ (g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn +
      |Ktay g Cn j c| := by positivity
  have hKt := Ktay_le_KtMax (Cn := Cn) hj hcj
  have hK : 16 * (KWc g k Cn + ((g : ℝ) * Kone g Cn / rlow g Cn +
      3 * (g : ℝ) * Kone g Cn * Kthr g Cn + |Ktay g Cn j c|) + 3 * (Bpar g Cn : ℝ) *
      2 ^ (Bpar g Cn + 1)) * (1 / 2 + 2 * (KsC g Cn + ((g : ℝ) * Kone g Cn / rlow g Cn +
      3 * (g : ℝ) * Kone g Cn * Kthr g Cn + |Ktay g Cn j c|) + 3 * (Bpar g Cn : ℝ) *
      2 ^ (Bpar g Cn + 1))) ≤ x := by
    refine le_trans ?_ hXC
    unfold XC
    unfold K2c at hK20 ⊢
    have hKM : 0 ≤ KtMax g Cn := hKt0.trans hKt
    gcongr <;> linarith
  unfold DtCR epsR
  rw [e3]
  exact frC_plain (Q := Qe g) hx (by omega) (by omega) (by omega) hEl ha1 ha2 hL0 hLE (WcR_pos (by omega) hx j c)
    (WcR_le hx hcj) hsx0 hsx hKt0 hKs0 hKW0 hK

end KSSS.Regime
