/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Data.Nat.Choose.Basic

/-!
# §8: the trajectories of Definition 8.2 and their differential equations

The initial data enter only through the reals `E0 = |E(0)|`, `A0 = |𝒜(0)|` and `J j = |𝔍_j|`
(`4 ≤ j ≤ g`). With `p(t) = (E0 − 3t)/E0`, `ρ(t) = Σ_j (j−2) t^{j−3} J_j / A0^{j−2}`,
`q(t) = p(t)³ e^{−ρ(t)}`:

* `fjc j c t = C(j−3, c) (t/A0)^c q^{j−3−c} (j−2) J_j / A0`,
* `fedge t = p² e^{−ρ} · 3A0/E0`, `fthreat t = 3 fedge t + Σ_j fjc j (j−4) t`.

Main results (exact, the "direct computation" of Step 2 of the proof of Theorem 8.4):

* `fthreat_eq`: `fthreat = A0 q (9/(E0 p) + ρ')`;
* `hasDerivAt_fedge`: `fedge' = −3 (fthreat − fedge)/(E0 p)`;
* `hasDerivAt_fjc`: `fjc' = ((j−2−c) fjc_{c−1} − (j−3−c) fjc_c fthreat)/(A0 q)` for `1 ≤ c ≤ j−4`,
  and `fjc' = −(j−3) fjc_0 fthreat/(A0 q)` for `c = 0` (`hasDerivAt_fjc_zero`); note
  `A0 q = E0 p fedge/3` (`A0_q_eq`), the paper's denominator.
* `eedge_step_ge`, `ejc_step_ge`: the error thresholds `e_edge = ε p^{−B}`,
  `e_{j,c} = e_edge (p² A0/E0)^{j−4−c}` grow by at least `3B e_edge/(E0 p)`, resp.
  `3(B − 2(j−4−c)) e_{j,c}/(E0 p)`, per step (the paper: `Ω(B e/(p E0))` if `B ≥ 2g`).
-/

@[expose] public section

namespace KSSS.Traj

open Finset

/-- `p(t) = (E0 − 3t)/E0`. -/
noncomputable def pt (E0 t : ℝ) : ℝ := (E0 - 3 * t) / E0

/-- `ρ(t) = Σ_{j=4}^g (j−2) t^{j−3} J_j / A0^{j−2}`. -/
noncomputable def rho (g : ℕ) (A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * t ^ (j - 3) * J j / A0 ^ (j - 2)

/-- `ρ'(t) = Σ_{j=4}^g (j−2)(j−3) t^{j−4} J_j / A0^{j−2}`. -/
noncomputable def rhoD (g : ℕ) (A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * t ^ (j - 4) * J j / A0 ^ (j - 2)

/-- `q(t) = p(t)³ e^{−ρ(t)}`. -/
noncomputable def qt (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  pt E0 t ^ 3 * Real.exp (-rho g A0 J t)

/-- `f_{j,c}(t)`. -/
noncomputable def fjc (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (j c : ℕ) (t : ℝ) : ℝ :=
  ((j - 3).choose c : ℝ) * (t / A0) ^ c * qt g E0 A0 J t ^ (j - 3 - c) * (((j : ℝ) - 2) * J j / A0)

/-- `f_edge(t)`. -/
noncomputable def fedge (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  pt E0 t ^ 2 * Real.exp (-rho g A0 J t) * (3 * A0 / E0)

/-- `f_threat(t)`. -/
noncomputable def fthreat (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  3 * fedge g E0 A0 J t + ∑ j ∈ Icc 4 g, fjc g E0 A0 J j (j - 4) t

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

theorem hasDerivAt_pt (hE : E0 ≠ 0) (t : ℝ) : HasDerivAt (pt E0) (-3 / E0) t := by
  have h := ((hasDerivAt_id' t).const_mul 3).const_sub E0 |>.div_const E0
  unfold pt
  convert h using 1
  ring

theorem hasDerivAt_rho (t : ℝ) : HasDerivAt (rho g A0 J) (rhoD g A0 J t) t := by
  unfold rho rhoD
  refine HasDerivAt.fun_sum fun j hj => ?_
  have hj4 : 4 ≤ j := (mem_Icc.1 hj).1
  have h := (((hasDerivAt_pow (j - 3) t).const_mul ((j : ℝ) - 2)).mul_const (J j)).div_const
    (A0 ^ (j - 2))
  convert h using 1
  rw [show j - 3 - 1 = j - 4 by omega]
  ring

/-- The last term of `f_threat`: `f_{j,j−4} = A0 q · (j−2)(j−3) t^{j−4} J_j / A0^{j−2}`. -/
theorem fjc_last (hA : A0 ≠ 0) {j : ℕ} (hj : 4 ≤ j) (t : ℝ) :
    fjc g E0 A0 J j (j - 4) t =
      A0 * qt g E0 A0 J t * (((j : ℝ) - 2) * ((j - 3 : ℕ) : ℝ) * t ^ (j - 4) * J j / A0 ^ (j - 2)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
  unfold fjc
  rw [show 4 + k - 3 = k + 1 by omega, show 4 + k - 4 = k by omega, show k + 1 - k = 1 by omega,
    show 4 + k - 2 = k + 2 by omega, Nat.choose_succ_self_right, div_pow]
  field_simp
  push_cast
  ring

theorem sum_fjc_last (hA : A0 ≠ 0) (t : ℝ) :
    ∑ j ∈ Icc 4 g, fjc g E0 A0 J j (j - 4) t = A0 * qt g E0 A0 J t * rhoD g A0 J t := by
  unfold rhoD
  rw [mul_sum]
  exact sum_congr rfl fun j hj => fjc_last hA (mem_Icc.1 hj).1 t

/-- `f_threat = A0 q (9/(E0 p) + ρ')`. -/
theorem fthreat_eq (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) :
    fthreat g E0 A0 J t = A0 * qt g E0 A0 J t * (9 / (E0 * pt E0 t) + rhoD g A0 J t) := by
  unfold fthreat
  rw [sum_fjc_last hA]
  unfold fedge qt
  field_simp
  ring

/-- The paper's denominator: `E0 p f_edge / 3 = A0 q`. -/
theorem A0_q_eq (hE : E0 ≠ 0) (t : ℝ) :
    E0 * pt E0 t * fedge g E0 A0 J t / 3 = A0 * qt g E0 A0 J t := by
  unfold fedge qt
  field_simp

theorem hasDerivAt_q (hE : E0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) :
    HasDerivAt (qt g E0 A0 J)
      (qt g E0 A0 J t * (-9 / (E0 * pt E0 t) - rhoD g A0 J t)) t := by
  have h := ((hasDerivAt_pt hE t).fun_pow 3).fun_mul (hasDerivAt_rho (g := g) (A0 := A0) (J := J) t).neg.exp
  unfold qt
  convert h using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- **The edge trajectory equation**: `f_edge' = −3 (f_threat − f_edge)/(E0 p)`. -/
theorem hasDerivAt_fedge (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) :
    HasDerivAt (fedge g E0 A0 J)
      (-3 / (E0 * pt E0 t) * (fthreat g E0 A0 J t - fedge g E0 A0 J t)) t := by
  have h := (((hasDerivAt_pt hE t).fun_pow 2).fun_mul
    (hasDerivAt_rho (g := g) (A0 := A0) (J := J) t).neg.exp).mul_const (3 * A0 / E0)
  unfold fedge
  convert h using 1
  rw [fthreat_eq hE hA hp]
  simp only [Pi.neg_apply]
  unfold qt
  field_simp
  ring

theorem choose_id (c' m : ℕ) :
    ((c' + m + 2).choose (c' + 1) : ℝ) * ((c' + 1 : ℕ) : ℝ) =
      ((c' + m + 2).choose c' : ℝ) * ((m + 2 : ℕ) : ℝ) := by
  have := Nat.choose_succ_right_eq (c' + m + 2) c'
  rw [show c' + m + 2 - c' = m + 2 by omega] at this
  exact_mod_cast this

theorem hasDerivAt_fjc_aux (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0)
    (hq : qt g E0 A0 J t ≠ 0) (c' m : ℕ) :
    HasDerivAt (fjc g E0 A0 J (c' + m + 5) (c' + 1))
      ((((m + 2 : ℕ) : ℝ) * fjc g E0 A0 J (c' + m + 5) c' t -
        ((m + 1 : ℕ) : ℝ) * fjc g E0 A0 J (c' + m + 5) (c' + 1) t * fthreat g E0 A0 J t) /
        (A0 * qt g E0 A0 J t)) t := by
  have hch := choose_id c' m
  have h := (((((hasDerivAt_id' t).div_const A0).fun_pow (c' + 1)).const_mul
    ((c' + m + 2).choose (c' + 1) : ℝ)).fun_mul ((hasDerivAt_q (g := g) (A0 := A0) (J := J) hE
      hp).fun_pow (m + 1))).mul_const ((((c' + m + 5 : ℕ) : ℝ) - 2) * J (c' + m + 5) / A0)
  rw [fthreat_eq hE hA hp]
  unfold fjc
  simp only [show c' + m + 5 - 3 = c' + m + 2 by omega, show c' + m + 2 - (c' + 1) = m + 1 by omega,
    show c' + m + 2 - c' = m + 2 by omega] at h ⊢
  convert h using 1
  simp only [show c' + 1 - 1 = c' by omega, show m + 1 - 1 = m by omega]
  have e1 : ((c' + m + 2).choose c' : ℝ) * ((m + 2 : ℕ) : ℝ) =
      ((c' + m + 2).choose (c' + 1) : ℝ) * ((c' + 1 : ℕ) : ℝ) := hch.symm
  field_simp
  push_cast at e1 ⊢
  linear_combination (t / A0) ^ c' * qt g E0 A0 J t ^ (m + 2) *
    (((c' : ℝ) + m + 5 - 2) * J (c' + m + 5)) * E0 * pt E0 t * e1

/-- **The configuration trajectory equation** (`1 ≤ c ≤ j − 4`):
`f_{j,c}' = ((j−2−c) f_{j,c−1} − (j−3−c) f_{j,c} f_threat)/(A0 q)`. -/
theorem hasDerivAt_fjc (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0)
    (hq : qt g E0 A0 J t ≠ 0) {j c : ℕ} (hc1 : 1 ≤ c) (hcj : c + 4 ≤ j) :
    HasDerivAt (fjc g E0 A0 J j c)
      ((((j - 2 - c : ℕ) : ℝ) * fjc g E0 A0 J j (c - 1) t -
        ((j - 3 - c : ℕ) : ℝ) * fjc g E0 A0 J j c t * fthreat g E0 A0 J t) /
        (A0 * qt g E0 A0 J t)) t := by
  obtain ⟨c', rfl⟩ := Nat.exists_eq_add_of_le' hc1
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hcj
  have h := hasDerivAt_fjc_aux (g := g) (J := J) hE hA hp hq c' m
  rw [show m + (c' + 1 + 4) = c' + m + 5 by omega, show c' + 1 - 1 = c' by omega,
    show c' + m + 5 - 2 - (c' + 1) = m + 2 by omega,
    show c' + m + 5 - 3 - (c' + 1) = m + 1 by omega]
  exact h

/-- The case `c = 0`: `f_{j,0}' = −(j−3) f_{j,0} f_threat/(A0 q)`. -/
theorem hasDerivAt_fjc_zero (hE : E0 ≠ 0) (hA : A0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0)
    (hq : qt g E0 A0 J t ≠ 0) {j : ℕ} (hj : 4 ≤ j) :
    HasDerivAt (fjc g E0 A0 J j 0)
      (-(((j - 3 : ℕ) : ℝ) * fjc g E0 A0 J j 0 t * fthreat g E0 A0 J t) /
        (A0 * qt g E0 A0 J t)) t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := (((hasDerivAt_q (g := g) (A0 := A0) (J := J) hE hp).fun_pow (m + 1)).const_mul
    (((m + 4 - 3).choose 0 : ℝ) * (t / A0) ^ 0)).mul_const ((((m + 4 : ℕ) : ℝ) - 2) * J (m + 4) / A0)
  rw [fthreat_eq hE hA hp]
  unfold fjc
  simp only [show m + 4 - 3 = m + 1 by omega, show m + 1 - 0 = m + 1 by omega] at h ⊢
  convert h using 1
  · funext y; simp
  · simp only [show m + 1 - 1 = m by omega, Nat.choose_zero_right, pow_zero]
    field_simp
    push_cast
    ring

/-! ### Error thresholds -/

/-- `e_edge(t) = ε p(t)^{−B}`. -/
noncomputable def eedge (B : ℕ) (eps E0 t : ℝ) : ℝ := eps / pt E0 t ^ B

/-- `e_{j,c}(t) = e_edge(t) (p(t)² A0/E0)^{j−4−c}`. -/
noncomputable def ejc (B : ℕ) (eps E0 A0 : ℝ) (j c : ℕ) (t : ℝ) : ℝ :=
  eedge B eps E0 t * (pt E0 t ^ 2 * A0 / E0) ^ (j - 4 - c)

/-- Convexity of `x ↦ x^{−n}`: `x^{−n} − y^{−n} ≥ n (y − x)/y^{n+1}` for `0 < x ≤ y`. -/
theorem inv_pow_sub_ge {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (n : ℕ) :
    (n : ℝ) * (y - x) / y ^ (n + 1) ≤ 1 / x ^ n - 1 / y ^ n := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have h1 := one_add_mul_le_pow (show (-2 : ℝ) ≤ (y - x) / x by
    have : 0 ≤ (y - x) / x := div_nonneg (by linarith) hx.le
    linarith) n
  have h2 : 1 + (y - x) / x = y / x := by field_simp; ring
  rw [h2, div_pow] at h1
  have hxn : 0 < x ^ n := pow_pos hx n
  have hyn : 0 < y ^ n := pow_pos hy n
  have e1 : 1 / x ^ n - 1 / y ^ n = (y ^ n / x ^ n - 1) / y ^ n := by field_simp
  rw [e1]
  have hn : 0 ≤ (n : ℝ) * (y - x) := mul_nonneg (Nat.cast_nonneg n) (by linarith)
  calc (n : ℝ) * (y - x) / y ^ (n + 1) = ((n : ℝ) * (y - x) / y) / y ^ n := by
        rw [pow_succ]; field_simp
    _ ≤ ((n : ℝ) * (y - x) / x) / y ^ n := by
        gcongr
    _ ≤ (y ^ n / x ^ n - 1) / y ^ n := by
        gcongr
        have : (n : ℝ) * (y - x) / x = (n : ℝ) * ((y - x) / x) := by ring
        linarith

/-- One step of `K/p^n` grows by at least `3 n K p^{−n} / (E0 p)`. -/
theorem pow_step_ge (hE : 0 < E0) {K : ℝ} (hK : 0 ≤ K) (n : ℕ) {t : ℝ}
    (hp1 : 0 < pt E0 (t + 1)) :
    3 * (n : ℝ) * (K / pt E0 t ^ n) / (E0 * pt E0 t) ≤ K / pt E0 (t + 1) ^ n - K / pt E0 t ^ n := by
  have hpp : pt E0 (t + 1) = pt E0 t - 3 / E0 := by unfold pt; field_simp; ring
  have hle : pt E0 (t + 1) ≤ pt E0 t := by
    rw [hpp]; have : 0 < 3 / E0 := by positivity
    linarith
  have h := inv_pow_sub_ge hp1 hle n
  have hp0 : 0 < pt E0 t := lt_of_lt_of_le hp1 hle
  rw [hpp] at h
  have e1 : K / (pt E0 t - 3 / E0) ^ n - K / pt E0 t ^ n =
      K * (1 / (pt E0 t - 3 / E0) ^ n - 1 / pt E0 t ^ n) := by ring
  rw [hpp, e1]
  calc 3 * (n : ℝ) * (K / pt E0 t ^ n) / (E0 * pt E0 t) =
      K * ((n : ℝ) * (pt E0 t - (pt E0 t - 3 / E0)) / pt E0 t ^ (n + 1)) := by
        rw [pow_succ]; field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h hK

/-- **Growth of `e_edge`**: `Δ e_edge(t) ≥ 3B e_edge(t)/(E0 p(t))`. -/
theorem eedge_step_ge (hE : 0 < E0) {eps : ℝ} (heps : 0 ≤ eps) (B : ℕ) {t : ℝ}
    (hp1 : 0 < pt E0 (t + 1)) :
    3 * (B : ℝ) * eedge B eps E0 t / (E0 * pt E0 t) ≤ eedge B eps E0 (t + 1) - eedge B eps E0 t :=
  pow_step_ge hE heps B hp1

theorem ejc_eq {B : ℕ} {eps : ℝ} {j c : ℕ} (hB : 2 * (j - 4 - c) ≤ B) {t : ℝ} (hp : pt E0 t ≠ 0) :
    ejc B eps E0 A0 j c t = eps * (A0 / E0) ^ (j - 4 - c) / pt E0 t ^ (B - 2 * (j - 4 - c)) := by
  unfold ejc eedge
  obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hB
  rw [hr, show 2 * (j - 4 - c) + r - 2 * (j - 4 - c) = r by omega, pow_add, div_pow, mul_pow,
    ← pow_mul]
  field_simp
  rw [div_pow]
  ring

/-- **Growth of `e_{j,c}`**: `Δ e_{j,c}(t) ≥ 3(B − 2(j−4−c)) e_{j,c}(t)/(E0 p(t))`. -/
theorem ejc_step_ge (hE : 0 < E0) (hA : 0 ≤ A0) {eps : ℝ} (heps : 0 ≤ eps) {B j c : ℕ}
    (hB : 2 * (j - 4 - c) ≤ B) {t : ℝ} (hp1 : 0 < pt E0 (t + 1)) (hp0 : 0 < pt E0 t) :
    3 * ((B - 2 * (j - 4 - c) : ℕ) : ℝ) * ejc B eps E0 A0 j c t / (E0 * pt E0 t) ≤
      ejc B eps E0 A0 j c (t + 1) - ejc B eps E0 A0 j c t := by
  rw [ejc_eq hB hp0.ne', ejc_eq hB hp1.ne']
  exact pow_step_ge hE (by positivity) _ hp1

end KSSS.Traj
