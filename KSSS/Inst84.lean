/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Concl84

/-!
# §8: the `n^β` regime of Theorem 8.4, instantiation at one outcome

The parameters of `theorem_8_4_explicit` in the regime (`x = n^β`, `n = x^P`): `ε = x^{P−R}`
(`epsR`), `W_n` (`WnR`), `W_e = 3 + th₂` (`WeR`), `W_{j,c}` (`WcR`, with `|𝒜|/|E| ≤ x^{P+1}`),
the increments `DtER`, `DtCR`, `λ_E = ε/2`, `λ_{j,c} = ε a^{j−4−c}/2`, `p_min = 1/(2x)`.

* time zero: `fedge_zero`, `eedge_zero`, `ejc_zero`, `fjc_zero_pos`, `fjc_zero_zero`,
  `XT_init_pos`, `XT_init_zero`; **`inst_initE`**, **`inst_initC`** (the initial conditions from
  goodness, with `n^{−1/C} ≤ x^{−2R}`);
* **`inst_trE`**, **`inst_trC`**: the trajectory increments are `≤ DtER`, `≤ DtCR`;
* `WcR_le`: `W_{j,c} ≤ K_W x^Q (x^P)^{j−4−c}`; **`expE_le`**, **`expC_le`**: the Freedman terms
  are `≤ e^{−x²}`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

/-! ### Parameters -/

/-- `ε = x^{P−R}`. -/
noncomputable def epsR (g Cn : ℕ) (x : ℝ) : ℝ := x ^ (Ppar g Cn - Rpar g Cn)

/-- `W_n`. -/
noncomputable def WnR (g k : ℕ) (x : ℝ) : ℝ :=
  (g : ℝ) ^ 2 * (12 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + th3 g k x (x ^ 5) (x ^ Gam g))

/-- `W_e = 3 + th₂`. -/
noncomputable def WeR (g k : ℕ) (x : ℝ) : ℝ := 3 + th2 g k x (x ^ 5) (x ^ Gam g)

/-- `W_{j,c}`. -/
noncomputable def WcR (g k Cn : ℕ) (x : ℝ) (j c : ℕ) : ℝ :=
  (g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (x ^ Ppar g Cn) (j - c + 1) +
    (if c + 5 ≤ j then
      (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2) * x ^ (Ppar g Cn + 1)) *
        ((g : ℝ) * th1 g k x (x ^ 5) (x ^ Gam g) (x ^ Ppar g Cn) (j - c))
    else 9 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + 2 * th3 g k x (x ^ 5) (x ^ Gam g))

/-- The increment of the edge statistics. -/
noncomputable def DtER (g Cn : ℕ) (x E A : ℝ) : ℝ :=
  (9 * Kthr g Cn + 3 * Kedge g Cn) * (A / E) / E +
    3 * (Bpar g Cn : ℝ) * epsR g Cn x / (E * (1 / (2 * x)) ^ (Bpar g Cn + 1))

/-- The increment of the configuration statistics. -/
noncomputable def DtCR (g Cn : ℕ) (x E A : ℝ) (j c : ℕ) : ℝ :=
  ((g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn + |Ktay g Cn j c|) *
      (A / E) ^ (j - 3 - c) / E +
    3 * (Bpar g Cn : ℝ) * (epsR g Cn x * (A / E) ^ (j - 4 - c)) /
      (E * (1 / (2 * x)) ^ (Bpar g Cn + 1))

/-! ### Constants -/

/-- `3B 2^{B+1}`. -/
noncomputable def K2c (g Cn : ℕ) : ℝ := 3 * (Bpar g Cn : ℝ) * 2 ^ (Bpar g Cn + 1)

/-- The constant of `W_{j,c}`. -/
noncomputable def KWc (g k Cn : ℕ) : ℝ :=
  (g : ℝ) * Kt1 g k + (1 + 3 * (Kthr g Cn + ((g : ℝ) + 7) / 2)) * ((g : ℝ) * Kt1 g k) + 9 +
    6 * Kt2 g k + 2 * Kt3 g k

/-- A bound for the Taylor constants of all `f_{j,c}`. -/
noncomputable def KtMax (g Cn : ℕ) : ℝ :=
  (g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn +
    ∑ q ∈ jcSet g, |Ktay g Cn q.1 q.2|

/-- The constant of `E s_{j,c}`. -/
noncomputable def KsC (g Cn : ℕ) : ℝ :=
  8 * (2 * (g : ℝ) + 6 * (g : ℝ) * (Kthr g Cn + ((g : ℝ) + 7) / 2 + 1 / 2)) *
    (Kone g Cn + 3 / 2) / rlow g Cn

/-- `x` must dominate this for the edge exponents. -/
noncomputable def XE (g k Cn : ℕ) : ℝ :=
  16 * ((3 + Kt2 g k) + (9 * Kthr g Cn + 3 * Kedge g Cn) + K2c g Cn) *
    (1 / 2 + 2 * (27 * (Kthr g Cn + ((g : ℝ) + 7) / 2) + (9 * Kthr g Cn + 3 * Kedge g Cn) +
      K2c g Cn))

/-- `x` must dominate this for the configuration exponents. -/
noncomputable def XC (g k Cn : ℕ) : ℝ :=
  16 * (KWc g k Cn + KtMax g Cn + K2c g Cn) * (1 / 2 + 2 * (KsC g Cn + KtMax g Cn + K2c g Cn))

theorem consts_nonneg {g k Cn : ℕ} :
    0 ≤ Kthr g Cn ∧ 0 ≤ Kedge g Cn ∧ 0 ≤ Kone g Cn ∧ 0 < rlow g Cn ∧ 0 ≤ K2c g Cn ∧
      0 ≤ KWc g k Cn ∧ 0 ≤ KsC g Cn := by
  have h1 : 0 ≤ Kthr g Cn := by have := Kthr_ge (g := g) (C := (Cn : ℝ)) (Nat.cast_nonneg _); linarith
  have h2 : 0 ≤ Kedge g Cn := by have := Kedge_ge (g := g) (C := (Cn : ℝ)) (Nat.cast_nonneg _); linarith
  have h3 : 0 ≤ Kone g Cn := by unfold Kone; positivity
  have h4 : 0 < rlow g Cn := Real.exp_pos _
  refine ⟨h1, h2, h3, h4, by unfold K2c; positivity, ?_, by unfold KsC; positivity⟩
  unfold KWc
  have := Kt1_nonneg g k; have := Kt2_nonneg g k; have := Kt3_nonneg g k
  positivity

theorem Ktay_le_KtMax {g Cn j c : ℕ} (hj : j ∈ Icc 4 g) (hc : c + 4 ≤ j) :
    (g : ℝ) * Kone g Cn / rlow g Cn + 3 * (g : ℝ) * Kone g Cn * Kthr g Cn + |Ktay g Cn j c| ≤
      KtMax g Cn := by
  unfold KtMax
  have h1 : (fun q : ℕ × ℕ => |Ktay g Cn q.1 q.2|) (j, c) ≤ ∑ q ∈ jcSet g, |Ktay g Cn q.1 q.2| :=
    single_le_sum (f := fun q : ℕ × ℕ => |Ktay g Cn q.1 q.2|)
      (fun _ _ => abs_nonneg _) (mem_jcSet.2 ⟨hj, hc⟩)
  have h3 : |Ktay g Cn j c| ≤ ∑ q ∈ jcSet g, |Ktay g Cn q.1 q.2| := h1
  linarith

/-! ### Time zero -/

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

theorem rho_zero : rho g A0 J 0 = 0 := by
  unfold rho
  refine sum_eq_zero fun j hj => ?_
  have : j - 3 ≠ 0 := by have := (mem_Icc.1 hj).1; omega
  rw [zero_pow this]; ring

theorem pt_zero (hE : E0 ≠ 0) : pt E0 0 = 1 := by unfold pt; field_simp; ring

theorem fedge_zero (hE : E0 ≠ 0) : fedge g E0 A0 J 0 = 3 * (A0 / E0) := by
  rw [fedge_eq, pt_zero hE, rho_zero]; simp

theorem eedge_zero {B : ℕ} {eps : ℝ} (hE : E0 ≠ 0) : eedge B eps E0 0 = eps := by
  unfold eedge; rw [pt_zero hE]; simp

theorem ejc_zero {B : ℕ} {eps : ℝ} {j c : ℕ} (hE : E0 ≠ 0) :
    ejc B eps E0 A0 j c 0 = eps * (A0 / E0) ^ (j - 4 - c) := by
  unfold ejc; rw [eedge_zero hE, pt_zero hE]; ring

theorem fjc_zero_pos {j c : ℕ} (hc : 1 ≤ c) : fjc g E0 A0 J j c 0 = 0 := by
  unfold fjc; rw [zero_div, zero_pow (by omega)]; ring

theorem fjc_zero_zero {j : ℕ} (hE : E0 ≠ 0) :
    fjc g E0 A0 J j 0 0 = ((j : ℝ) - 2) * J j / A0 := by
  unfold fjc qt; rw [pt_zero hE, rho_zero]; simp

variable {V : Type*} [DecidableEq V]

theorem XT_init_pos (F : Finset (Finset (Finset V))) (A : Finset (Finset V)) (T : Finset V)
    {c : ℕ} (hc : 1 ≤ c) : XT F ⟨∅, A⟩ T c = ∅ := by
  unfold XT
  refine filter_false_of_mem fun E _ h => ?_
  have := h.2.1
  simp only [notMem_empty, filter_false, card_empty] at this
  omega

theorem XT_init_zero (F : Finset (Finset (Finset V))) (A : Finset (Finset V)) (T : Finset V)
    (hFA : ∀ E ∈ F, E ⊆ A) : XT F ⟨∅, A⟩ T 0 = F.filter (fun E => T ∈ E) := by
  unfold XT
  refine filter_congr fun E hE => ?_
  simp only [notMem_empty, filter_false, card_empty, false_or, true_and]
  exact ⟨fun h => h.1, fun h => ⟨h, fun T' hT' => hFA E hE hT'⟩⟩

/-! ### Initial conditions -/

/-- **Initial condition, edges.** -/
theorem inst_initE {g Cn B : ℕ} {x : ℝ} (hx : 6 ≤ x) (hCn : 2 ≤ Cn) (hg : 4 ≤ g)
    {S : PState V} {e : Finset V} {E A : ℝ} (hE : 0 < E) (hA0 : 0 ≤ A)
    (hAh : A ≤ x ^ (Ppar g Cn + 1) * E)
    (hdeg : |((Xe S e).card : ℝ) - 3 * (A / E)| ≤ 1 / x ^ (2 * Rpar g Cn) * (3 * (A / E))) :
    |((Xe S e).card : ℝ) - fedge g E A J 0| ≤ eedge B (epsR g Cn x) E 0 - epsR g Cn x / 2 := by
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR2 : 2 ≤ Rpar g Cn := by
    have := (nat_facts hg hCn).2.1; omega
  rw [fedge_zero hE.ne', eedge_zero hE.ne']
  exact hdeg.trans (reg_initE (by linarith) hR2 (by positivity)
    (by rw [div_le_iff₀ hE]; exact hAh) (by omega) hx)

/-- **Initial condition, configurations.** -/
theorem inst_initC {g Cn B : ℕ} {x : ℝ} (hx : 6 ≤ x) (hCn : 2 ≤ Cn) (hg : 4 ≤ g)
    (F : Finset (Finset (Finset V))) {A0f : Finset (Finset V)} (hFA : ∀ E ∈ F, E ⊆ A0f)
    {T : Finset V} {j c : ℕ} (hcj : c + 4 ≤ j) {E A : ℝ} (hE : 0 < E) (hA0 : 0 ≤ A)
    (hAh : A ≤ x ^ (Ppar g Cn + 1) * E) (hJ : J j = (F.card : ℝ))
    (hdeg : |((F.filter (fun E => T ∈ E)).card : ℝ) - ((j : ℝ) - 2) * F.card / A| ≤
      1 / x ^ (2 * Rpar g Cn) * (A / E) ^ (j - 3)) :
    |((XT F ⟨∅, A0f⟩ T c).card : ℝ) - fjc g E A J j c 0| ≤
      ejc B (epsR g Cn x) E A j c 0 - epsR g Cn x * (A / E) ^ (j - 4 - c) / 2 := by
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR2 : 2 ≤ Rpar g Cn := by
    have := (nat_facts hg hCn).2.1; omega
  have ha : A / E ≤ x ^ (Ppar g Cn + 1) := by rw [div_le_iff₀ hE]; exact hAh
  rw [ejc_zero hE.ne']
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    rw [XT_init_zero F A0f T hFA, fjc_zero_zero hE.ne', hJ]
    have h := reg_initC (j - 4) (by linarith) hR2 (by positivity) ha (by omega) (by linarith)
      (P := Ppar g Cn)
    rw [show j - 4 + 1 = j - 3 by omega] at h
    exact hdeg.trans (by unfold epsR; rw [show j - 4 - 0 = j - 4 by omega]; linarith)
  · rw [XT_init_pos F A0f T h0, fjc_zero_pos h0, card_empty, Nat.cast_zero, sub_zero, abs_zero]
    have : 0 ≤ epsR g Cn x * (A / E) ^ (j - 4 - c) := by unfold epsR; positivity
    linarith

end KSSS.Regime
