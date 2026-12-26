/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.TrajectoryTaylor
public import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# §8, Step 2 for the configuration trajectories `f_{j,c}`: explicit Taylor bound

Write `m = j − 3 − c` and `f_{j,c}(t) = K t^c q(t)^m` with `K = C(j−3,c)/A0^c · (j−2)J_j/A0`
(`fjc_eq_K`), and `q' = q L`, `L = −9/(E0 p) − ρ'`, `L' = −27/(E0² p²) − ρ''`. Then (closed forms)

* `f_{j,c}' = K q^m (c t^{c−1} + m t^c L)` (`hasDerivAt_fjc'`),
* `f_{j,c}'' = K q^m (c(c−1) t^{c−2} + 2mc t^{c−1} L + m² t^c L² + m t^c L')` (`hasDerivAt_fjcD`).

Under goodness `0 ≤ J_j ≤ C A0^{j−2}/E0^{j−3}` and for `0 ≤ s ≤ E0/3`:
`|f_{j,c}''(s)| ≤ C(j−3,c)(j−2) C P (A0/E0)^m p(s)^{3m−2}/E0²` with
`P = c² + 2mc(9+R1) + m²(9+R1)² + m(27+R2)`, `R1 = g³C`, `R2 = g⁴C` (`abs_fjcDD_le`); hence
**`fjc_step`**: for `c + 4 ≤ j ≤ g`, `0 ≤ t`, `3(t+1) < E0`,
`|Δ f_{j,c}(t) − f_{j,c}'(t)| ≤ C(j−3,c)(j−2) C P (A0/E0)^m p(t)^{3m−2}/E0²`,
and `fjc_step_paper` with `f_{j,c}'` in the paper's form
`((j−2−c) f_{j,c−1} − (j−3−c) f_{j,c} f_threat)/(A0 q)` (`c ≥ 1`; `c = 0`: `fjc0_step_paper`).
(The paper: `|f_{j,c}''| = O((A0/E0)^{j−3−c}/(E0 p²))`; the bound here is sharper by `p^{3m}`.)
-/

@[expose] public section

namespace KSSS.Traj

open Finset

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

/-- `L = q'/q = −9/(E0 p) − ρ'`. -/
noncomputable def Lq (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  -9 / (E0 * pt E0 t) - rhoD g A0 J t

/-- `L' = −27/(E0² p²) − ρ''`. -/
noncomputable def LqD (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  -27 / (E0 ^ 2 * pt E0 t ^ 2) - rhoDD g A0 J t

/-- The constant `K = C(j−3,c)/A0^c · (j−2)J_j/A0`. -/
noncomputable def Kjc (A0 : ℝ) (J : ℕ → ℝ) (j c : ℕ) : ℝ :=
  ((j - 3).choose c : ℝ) / A0 ^ c * (((j : ℝ) - 2) * J j / A0)

/-- `f_{j,c}'` in closed form. -/
noncomputable def fjcD (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (j c : ℕ) (t : ℝ) : ℝ :=
  Kjc A0 J j c * qt g E0 A0 J t ^ (j - 3 - c) *
    ((c : ℝ) * t ^ (c - 1) + ((j - 3 - c : ℕ) : ℝ) * t ^ c * Lq g E0 A0 J t)

/-- `f_{j,c}''` in closed form. -/
noncomputable def fjcDD (g : ℕ) (E0 A0 : ℝ) (J : ℕ → ℝ) (j c : ℕ) (t : ℝ) : ℝ :=
  Kjc A0 J j c * qt g E0 A0 J t ^ (j - 3 - c) *
    ((c : ℝ) * ((c - 1 : ℕ) : ℝ) * t ^ (c - 1 - 1) +
      2 * ((j - 3 - c : ℕ) : ℝ) * c * t ^ (c - 1) * Lq g E0 A0 J t +
      ((j - 3 - c : ℕ) : ℝ) ^ 2 * t ^ c * Lq g E0 A0 J t ^ 2 +
      ((j - 3 - c : ℕ) : ℝ) * t ^ c * LqD g E0 A0 J t)

theorem fjc_eq_K (j c : ℕ) :
    fjc g E0 A0 J j c = fun t => Kjc A0 J j c * t ^ c * qt g E0 A0 J t ^ (j - 3 - c) := by
  funext t
  unfold fjc Kjc
  rw [div_pow]
  ring

theorem pow_deriv_eq (q L : ℝ) (m : ℕ) : (m : ℝ) * q ^ (m - 1) * (q * L) = m * q ^ m * L := by
  cases m with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, pow_succ]
    ring

theorem hasDerivAt_Lq (hE : E0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) :
    HasDerivAt (Lq g E0 A0 J) (LqD g E0 A0 J t) t := by
  have h1 := HasDerivAt.div (hasDerivAt_const t (-9 : ℝ))
    ((hasDerivAt_pt hE t).const_mul E0) (mul_ne_zero hE hp)
  have h := h1.sub (hasDerivAt_rhoD (g := g) (A0 := A0) (J := J) t)
  have hf : Lq g E0 A0 J = fun s => -9 / (E0 * pt E0 s) - rhoD g A0 J s := by
    funext s; rfl
  rw [hf]
  convert h using 1
  unfold LqD
  field_simp
  ring

theorem hasDerivAt_fjc' (hE : E0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) (j c : ℕ) :
    HasDerivAt (fjc g E0 A0 J j c) (fjcD g E0 A0 J j c t) t := by
  rw [fjc_eq_K]
  have h := ((hasDerivAt_pow c t).const_mul (Kjc A0 J j c)).mul
    ((hasDerivAt_q (g := g) (A0 := A0) (J := J) hE hp).pow (j - 3 - c))
  convert h using 1
  unfold fjcD
  have e := pow_deriv_eq (qt g E0 A0 J t) (-9 / (E0 * pt E0 t) - rhoD g A0 J t) (j - 3 - c)
  unfold Lq
  simp only [Pi.pow_apply]
  rw [e]
  ring

theorem hasDerivAt_fjcD (hE : E0 ≠ 0) {t : ℝ} (hp : pt E0 t ≠ 0) (j c : ℕ) :
    HasDerivAt (fjcD g E0 A0 J j c) (fjcDD g E0 A0 J j c t) t := by
  have hq := hasDerivAt_q (g := g) (A0 := A0) (J := J) hE hp
  have hL := hasDerivAt_Lq (g := g) (A0 := A0) (J := J) hE hp
  have h := ((hq.pow (j - 3 - c)).const_mul (Kjc A0 J j c)).mul
    (((hasDerivAt_pow (c - 1) t).const_mul (c : ℝ)).add
      (((hasDerivAt_pow c t).const_mul ((j - 3 - c : ℕ) : ℝ)).mul hL))
  have hf : fjcD g E0 A0 J j c = fun s => Kjc A0 J j c * qt g E0 A0 J s ^ (j - 3 - c) *
      ((c : ℝ) * s ^ (c - 1) + ((j - 3 - c : ℕ) : ℝ) * s ^ c * Lq g E0 A0 J s) := by
    funext s; rfl
  rw [hf]
  convert h using 1
  have e := pow_deriv_eq (qt g E0 A0 J t) (Lq g E0 A0 J t) (j - 3 - c)
  have e2 : qt g E0 A0 J t * (-9 / (E0 * pt E0 t) - rhoD g A0 J t) =
      qt g E0 A0 J t * Lq g E0 A0 J t := rfl
  simp only [Pi.pow_apply, Pi.mul_apply, Pi.add_apply]
  rw [e2, e]
  unfold fjcDD
  ring

/-! ### Bounds -/

theorem T1_le {E0 s : ℝ} (hs : 0 ≤ s) (hsE : s ≤ E0) (c : ℕ) :
    E0 ^ 2 * ((c : ℝ) * ((c - 1 : ℕ) : ℝ) * s ^ (c - 1 - 1)) ≤ (c : ℝ) ^ 2 * E0 ^ c := by
  have hE : 0 ≤ E0 := hs.trans hsE
  rcases c with _ | _ | k
  · simp
  · simp; exact hE
  · rw [show k + 1 + 1 - 1 - 1 = k by omega, show k + 1 + 1 - 1 = k + 1 by omega]
    have hsk : s ^ k ≤ E0 ^ k := pow_le_pow_left₀ hs hsE k
    push_cast
    have h1 : ((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) ≤ ((k : ℝ) + 1 + 1) ^ 2 := by nlinarith
    calc E0 ^ 2 * (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1) * s ^ k)
        = (((k : ℝ) + 1 + 1) * ((k : ℝ) + 1)) * (E0 ^ 2 * s ^ k) := by ring
      _ ≤ ((k : ℝ) + 1 + 1) ^ 2 * (E0 ^ 2 * E0 ^ k) := by
          gcongr
      _ = ((k : ℝ) + 1 + 1) ^ 2 * E0 ^ (k + 1 + 1) := by ring

theorem T2_le {E0 s : ℝ} (hs : 0 ≤ s) (hsE : s ≤ E0) (c : ℕ) :
    E0 * ((c : ℝ) * s ^ (c - 1)) ≤ (c : ℝ) * E0 ^ c := by
  rcases c with _ | k
  · simp
  · rw [show k + 1 - 1 = k by omega]
    have hsk : s ^ k ≤ E0 ^ k := pow_le_pow_left₀ hs hsE k
    have hE : 0 ≤ E0 := hs.trans hsE
    calc E0 * (((k + 1 : ℕ) : ℝ) * s ^ k) = ((k + 1 : ℕ) : ℝ) * (E0 * s ^ k) := by ring
      _ ≤ ((k + 1 : ℕ) : ℝ) * (E0 * E0 ^ k) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsk hE) (Nat.cast_nonneg _)
      _ = ((k + 1 : ℕ) : ℝ) * E0 ^ (k + 1) := by ring

/-- The bracket of `f_{j,c}''`, over plain variables. -/
theorem bracket_le {E0 s p L L' R1 R2 : ℝ} {c m : ℕ} (hE : 0 < E0) (hs : 0 ≤ s) (hsE : s ≤ E0)
    (hp : 0 < p) (hp1 : p ≤ 1) (hR1 : 0 ≤ R1) (hR2 : 0 ≤ R2)
    (hL : |L| ≤ (9 + R1) / (E0 * p)) (hL' : |L'| ≤ (27 + R2) / (E0 ^ 2 * p ^ 2)) :
    E0 ^ 2 * |(c : ℝ) * ((c - 1 : ℕ) : ℝ) * s ^ (c - 1 - 1) + 2 * (m : ℝ) * c * s ^ (c - 1) * L +
        (m : ℝ) ^ 2 * s ^ c * L ^ 2 + (m : ℝ) * s ^ c * L'| ≤
      E0 ^ c * ((c : ℝ) ^ 2 + 2 * m * c * (9 + R1) + (m : ℝ) ^ 2 * (9 + R1) ^ 2 + m * (27 + R2)) /
        p ^ 2 := by
  have hp2 : 0 < p ^ 2 := by positivity
  have hpp : p ^ 2 ≤ p := by nlinarith
  have hsc : s ^ c ≤ E0 ^ c := pow_le_pow_left₀ hs hsE c
  have hsc0 : 0 ≤ s ^ c := pow_nonneg hs c
  have hEc : 0 ≤ E0 ^ c := by positivity
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hc : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  set X1 := (c : ℝ) * ((c - 1 : ℕ) : ℝ) * s ^ (c - 1 - 1)
  have hX1 : 0 ≤ X1 := by positivity
  have hb1 : E0 ^ 2 * |X1| ≤ (c : ℝ) ^ 2 * E0 ^ c / p ^ 2 := by
    rw [abs_of_nonneg hX1]
    refine (T1_le hs hsE c).trans ?_
    rw [le_div_iff₀ hp2]
    have : p ^ 2 ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sq_nonneg (c : ℝ)) hEc]
  have hb2 : E0 ^ 2 * |2 * (m : ℝ) * c * s ^ (c - 1) * L| ≤
      2 * m * c * (9 + R1) * E0 ^ c / p ^ 2 := by
    have hcs : 0 ≤ (c : ℝ) * s ^ (c - 1) := by positivity
    have h2 := T2_le hs hsE c
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * (m : ℝ) * c * s ^ (c - 1))]
    have hL2 : E0 * |L| ≤ (9 + R1) / p := by
      rw [le_div_iff₀ hp]
      have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ E0 * p)
      rw [mul_div_cancel₀ _ (by positivity : E0 * p ≠ 0)] at this
      nlinarith [abs_nonneg L]
    calc E0 ^ 2 * (2 * (m : ℝ) * c * s ^ (c - 1) * |L|)
        = 2 * m * (E0 * ((c : ℝ) * s ^ (c - 1))) * (E0 * |L|) := by ring
      _ ≤ 2 * m * ((c : ℝ) * E0 ^ c) * ((9 + R1) / p) := by
          gcongr
      _ = 2 * m * c * (9 + R1) * E0 ^ c / p := by ring
      _ ≤ 2 * m * c * (9 + R1) * E0 ^ c / p ^ 2 := by
          gcongr
  have hb3 : E0 ^ 2 * |(m : ℝ) ^ 2 * s ^ c * L ^ 2| ≤ (m : ℝ) ^ 2 * (9 + R1) ^ 2 * E0 ^ c / p ^ 2 := by
    rw [abs_of_nonneg (by positivity)]
    have hL2 : E0 ^ 2 * L ^ 2 ≤ (9 + R1) ^ 2 / p ^ 2 := by
      have h0 : E0 * |L| ≤ (9 + R1) / p := by
        rw [le_div_iff₀ hp]
        have := mul_le_mul_of_nonneg_left hL (by positivity : (0 : ℝ) ≤ E0 * p)
        rw [mul_div_cancel₀ _ (by positivity : E0 * p ≠ 0)] at this
        nlinarith [abs_nonneg L]
      have h1 : (E0 * |L|) ^ 2 ≤ ((9 + R1) / p) ^ 2 :=
        pow_le_pow_left₀ (by positivity) h0 2
      rw [mul_pow, sq_abs, div_pow] at h1
      exact h1
    calc E0 ^ 2 * ((m : ℝ) ^ 2 * s ^ c * L ^ 2) = (m : ℝ) ^ 2 * s ^ c * (E0 ^ 2 * L ^ 2) := by ring
      _ ≤ (m : ℝ) ^ 2 * E0 ^ c * ((9 + R1) ^ 2 / p ^ 2) := by gcongr
      _ = (m : ℝ) ^ 2 * (9 + R1) ^ 2 * E0 ^ c / p ^ 2 := by ring
  have hb4 : E0 ^ 2 * |(m : ℝ) * s ^ c * L'| ≤ (m : ℝ) * (27 + R2) * E0 ^ c / p ^ 2 := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) * s ^ c)]
    have hL2 : E0 ^ 2 * |L'| ≤ (27 + R2) / p ^ 2 := by
      have := mul_le_mul_of_nonneg_left hL' (by positivity : (0 : ℝ) ≤ E0 ^ 2)
      calc E0 ^ 2 * |L'| ≤ E0 ^ 2 * ((27 + R2) / (E0 ^ 2 * p ^ 2)) := this
        _ = (27 + R2) / p ^ 2 := by field_simp
    calc E0 ^ 2 * ((m : ℝ) * s ^ c * |L'|) = (m : ℝ) * s ^ c * (E0 ^ 2 * |L'|) := by ring
      _ ≤ (m : ℝ) * E0 ^ c * ((27 + R2) / p ^ 2) := by gcongr
      _ = (m : ℝ) * (27 + R2) * E0 ^ c / p ^ 2 := by ring
  have htri : |X1 + 2 * (m : ℝ) * c * s ^ (c - 1) * L + (m : ℝ) ^ 2 * s ^ c * L ^ 2 +
      (m : ℝ) * s ^ c * L'| ≤ |X1| + |2 * (m : ℝ) * c * s ^ (c - 1) * L| +
      |(m : ℝ) ^ 2 * s ^ c * L ^ 2| + |(m : ℝ) * s ^ c * L'| := by
    have a1 := abs_add_le (X1 + 2 * (m : ℝ) * c * s ^ (c - 1) * L + (m : ℝ) ^ 2 * s ^ c * L ^ 2)
      ((m : ℝ) * s ^ c * L')
    have a2 := abs_add_le (X1 + 2 * (m : ℝ) * c * s ^ (c - 1) * L) ((m : ℝ) ^ 2 * s ^ c * L ^ 2)
    have a3 := abs_add_le X1 (2 * (m : ℝ) * c * s ^ (c - 1) * L)
    linarith
  have hE2 : 0 ≤ E0 ^ 2 := by positivity
  calc E0 ^ 2 * |X1 + 2 * (m : ℝ) * c * s ^ (c - 1) * L + (m : ℝ) ^ 2 * s ^ c * L ^ 2 +
        (m : ℝ) * s ^ c * L'|
      ≤ E0 ^ 2 * (|X1| + |2 * (m : ℝ) * c * s ^ (c - 1) * L| +
        |(m : ℝ) ^ 2 * s ^ c * L ^ 2| + |(m : ℝ) * s ^ c * L'|) :=
        mul_le_mul_of_nonneg_left htri hE2
    _ = E0 ^ 2 * |X1| + E0 ^ 2 * |2 * (m : ℝ) * c * s ^ (c - 1) * L| +
        E0 ^ 2 * |(m : ℝ) ^ 2 * s ^ c * L ^ 2| + E0 ^ 2 * |(m : ℝ) * s ^ c * L'| := by ring
    _ ≤ (c : ℝ) ^ 2 * E0 ^ c / p ^ 2 + 2 * m * c * (9 + R1) * E0 ^ c / p ^ 2 +
        (m : ℝ) ^ 2 * (9 + R1) ^ 2 * E0 ^ c / p ^ 2 + (m : ℝ) * (27 + R2) * E0 ^ c / p ^ 2 := by
        gcongr
    _ = _ := by ring

/-- `K E0^c ≤ C(j−3,c)(j−2) C (A0/E0)^{j−3−c}` from goodness. -/
theorem Kjc_mul_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} {j c : ℕ} (hcj : c + 4 ≤ j)
    (hJ0 : 0 ≤ J j) (hJ : J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3)) :
    Kjc A0 J j c * E0 ^ c ≤
      ((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C * (A0 / E0) ^ (j - 3 - c) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hcj
  unfold Kjc
  rw [show c + 4 + m - 2 = c + m + 2 by omega, show c + 4 + m - 3 = c + m + 1 by omega,
    show c + m + 1 - c = m + 1 by omega] at *
  have hj2 : (0 : ℝ) ≤ ((c + 4 + m : ℕ) : ℝ) - 2 := by push_cast; linarith [(Nat.cast_nonneg c : (0:ℝ) ≤ c), (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hch : (0 : ℝ) ≤ ((c + m + 1).choose c : ℝ) := Nat.cast_nonneg _
  have hJ' : J (c + 4 + m) / A0 ≤ C * A0 ^ (c + m + 1) / E0 ^ (c + m + 1) := by
    rw [div_le_iff₀ hA]
    calc J (c + 4 + m) ≤ C * A0 ^ (c + m + 2) / E0 ^ (c + m + 1) := hJ
      _ = C * A0 ^ (c + m + 1) / E0 ^ (c + m + 1) * A0 := by rw [pow_succ]; ring
  calc ((c + m + 1).choose c : ℝ) / A0 ^ c * ((((c + 4 + m : ℕ) : ℝ) - 2) * J (c + 4 + m) / A0) *
        E0 ^ c
      = ((c + m + 1).choose c : ℝ) * (((c + 4 + m : ℕ) : ℝ) - 2) * (E0 ^ c / A0 ^ c) *
          (J (c + 4 + m) / A0) := by ring
    _ ≤ ((c + m + 1).choose c : ℝ) * (((c + 4 + m : ℕ) : ℝ) - 2) * (E0 ^ c / A0 ^ c) *
          (C * A0 ^ (c + m + 1) / E0 ^ (c + m + 1)) := by gcongr
    _ = ((c + m + 1).choose c : ℝ) * (((c + 4 + m : ℕ) : ℝ) - 2) * C * (A0 / E0) ^ (m + 1) := by
        rw [div_pow, show c + m + 1 = c + (m + 1) by omega, pow_add, pow_add]
        field_simp
        ring

/-- **`|f_{j,c}''(s)|`** under goodness, for `0 ≤ s`, `3s ≤ E0`, `p(s) > 0`. -/
theorem abs_fjcDD_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hcj : c + 4 ≤ j) (hjg : j ≤ g) {s : ℝ} (hs : 0 ≤ s) (hsE : 3 * s ≤ E0)
    (hps : 0 < pt E0 s) :
    |fjcDD g E0 A0 J j c s| ≤ ((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C *
      (((c : ℝ) ^ 2 + 2 * ((j - 3 - c : ℕ) : ℝ) * c * (9 + (g : ℝ) ^ 3 * C) +
        ((j - 3 - c : ℕ) : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 +
        ((j - 3 - c : ℕ) : ℝ) * (27 + (g : ℝ) ^ 4 * C))) *
      (A0 / E0) ^ (j - 3 - c) * pt E0 s ^ (3 * (j - 3 - c) - 2) / E0 ^ 2 := by
  have hjm : j ∈ Icc 4 g := mem_Icc.2 ⟨by omega, hjg⟩
  set m := j - 3 - c with hm
  have hm1 : 1 ≤ m := by omega
  set p := pt E0 s
  have hp1 : p ≤ 1 := by
    show pt E0 s ≤ 1
    unfold pt; rw [div_le_one hE]; linarith
  have hR1 : 0 ≤ (g : ℝ) ^ 3 * C := by positivity
  have hR2 : 0 ≤ (g : ℝ) ^ 4 * C := by positivity
  have hrho := rho_nonneg (g := g) hA hJ0 hs
  have hr1 := rhoD_nonneg (g := g) hA hJ0 hs
  have hr1' := rhoD_le hE hA hC hJ0 hJ hs hsE
  have hr2 := rhoDD_nonneg (g := g) hA hJ0 hs
  have hr2' := rhoDD_le hE hA hC hJ0 hJ hs hsE
  have hL : |Lq g E0 A0 J s| ≤ (9 + (g : ℝ) ^ 3 * C) / (E0 * p) := by
    unfold Lq
    have h9 : 0 ≤ 9 / (E0 * p) := by positivity
    have hle : (g : ℝ) ^ 3 * C / E0 ≤ (g : ℝ) ^ 3 * C / (E0 * p) := by
      apply div_le_div_of_nonneg_left hR1 (by positivity)
      calc E0 * p ≤ E0 * 1 := by gcongr
        _ = E0 := mul_one E0
    rw [abs_le]
    constructor
    · have : (9 + (g : ℝ) ^ 3 * C) / (E0 * p) = 9 / (E0 * p) + (g : ℝ) ^ 3 * C / (E0 * p) := by
        rw [add_div]
      rw [this]
      show -(9 / (E0 * p) + (g : ℝ) ^ 3 * C / (E0 * p)) ≤ -9 / (E0 * p) - rhoD g A0 J s
      rw [neg_div]
      linarith
    · rw [neg_div]
      have : 0 ≤ (9 + (g : ℝ) ^ 3 * C) / (E0 * p) := by positivity
      linarith
  have hL' : |LqD g E0 A0 J s| ≤ (27 + (g : ℝ) ^ 4 * C) / (E0 ^ 2 * p ^ 2) := by
    unfold LqD
    have hle : (g : ℝ) ^ 4 * C / E0 ^ 2 ≤ (g : ℝ) ^ 4 * C / (E0 ^ 2 * p ^ 2) := by
      apply div_le_div_of_nonneg_left hR2 (by positivity)
      have : p ^ 2 ≤ 1 := by nlinarith
      calc E0 ^ 2 * p ^ 2 ≤ E0 ^ 2 * 1 := by gcongr
        _ = E0 ^ 2 := mul_one _
    have h27 : 0 ≤ 27 / (E0 ^ 2 * p ^ 2) := by positivity
    rw [abs_le]
    constructor
    · have : (27 + (g : ℝ) ^ 4 * C) / (E0 ^ 2 * p ^ 2) =
          27 / (E0 ^ 2 * p ^ 2) + (g : ℝ) ^ 4 * C / (E0 ^ 2 * p ^ 2) := by rw [add_div]
      rw [this, neg_div]
      show -(27 / (E0 ^ 2 * p ^ 2) + (g : ℝ) ^ 4 * C / (E0 ^ 2 * p ^ 2)) ≤
        -(27 / (E0 ^ 2 * pt E0 s ^ 2)) - rhoDD g A0 J s
      linarith
    · rw [neg_div]
      have : 0 ≤ (27 + (g : ℝ) ^ 4 * C) / (E0 ^ 2 * p ^ 2) := by positivity
      linarith
  have hbr := bracket_le (c := c) (m := m) hE hs (by linarith) hps hp1 hR1 hR2 hL hL'
  have hq0 : 0 ≤ qt g E0 A0 J s := by unfold qt; positivity
  have hq1 : qt g E0 A0 J s ≤ p ^ 3 := by
    unfold qt
    have : Real.exp (-rho g A0 J s) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    calc pt E0 s ^ 3 * Real.exp (-rho g A0 J s) ≤ pt E0 s ^ 3 * 1 := by gcongr
      _ = p ^ 3 := mul_one _
  have hqm : qt g E0 A0 J s ^ m ≤ p ^ (3 * m) := by
    rw [pow_mul]; exact pow_le_pow_left₀ hq0 hq1 m
  have hK0 : 0 ≤ Kjc A0 J j c := by
    unfold Kjc
    have : (0 : ℝ) ≤ (j : ℝ) - 2 := by
      have : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
      linarith
    have := hJ0 j hjm
    positivity
  have hKE := Kjc_mul_le hE hA hcj (hJ0 j hjm) (hJ j hjm)
  rw [← hm] at hKE
  set P := (c : ℝ) ^ 2 + 2 * (m : ℝ) * c * (9 + (g : ℝ) ^ 3 * C) +
    (m : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 + (m : ℝ) * (27 + (g : ℝ) ^ 4 * C)
  have hP : 0 ≤ P := by positivity
  set br := (c : ℝ) * ((c - 1 : ℕ) : ℝ) * s ^ (c - 1 - 1) + 2 * (m : ℝ) * c * s ^ (c - 1) *
    Lq g E0 A0 J s + (m : ℝ) ^ 2 * s ^ c * Lq g E0 A0 J s ^ 2 + (m : ℝ) * s ^ c * LqD g E0 A0 J s
  have hfe : fjcDD g E0 A0 J j c s = Kjc A0 J j c * qt g E0 A0 J s ^ m * br := rfl
  have hp32 : p ^ (3 * m) = p ^ (3 * m - 2) * p ^ 2 := by
    rw [← pow_add]; congr 1; omega
  have hE2 : 0 < E0 ^ 2 := by positivity
  have hp2 : 0 < p ^ 2 := by positivity
  have hbr' : |br| ≤ E0 ^ c * P / p ^ 2 / E0 ^ 2 := by
    rw [le_div_iff₀ hE2, mul_comm]; exact hbr
  rw [hfe, abs_mul, abs_mul, abs_of_nonneg hK0, abs_of_nonneg (pow_nonneg hq0 m)]
  calc Kjc A0 J j c * qt g E0 A0 J s ^ m * |br|
      ≤ Kjc A0 J j c * p ^ (3 * m) * (E0 ^ c * P / p ^ 2 / E0 ^ 2) := by gcongr
    _ = (Kjc A0 J j c * E0 ^ c) * P * (p ^ (3 * m) / p ^ 2) / E0 ^ 2 := by ring
    _ = (Kjc A0 J j c * E0 ^ c) * P * p ^ (3 * m - 2) / E0 ^ 2 := by
        rw [hp32, mul_div_cancel_right₀ _ hp2.ne']
    _ ≤ (((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C * (A0 / E0) ^ m) * P * p ^ (3 * m - 2) /
          E0 ^ 2 := by gcongr
    _ = _ := by ring

/-- **Step 2 for `f_{j,c}`** (explicit Taylor bound), `c + 4 ≤ j ≤ g`, `0 ≤ t`, `3(t+1) < E0`. -/
theorem fjc_step (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hcj : c + 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) :
    |fjc g E0 A0 J j c (t + 1) - fjc g E0 A0 J j c t - fjcD g E0 A0 J j c t| ≤
      ((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C *
      (((c : ℝ) ^ 2 + 2 * ((j - 3 - c : ℕ) : ℝ) * c * (9 + (g : ℝ) ^ 3 * C) +
        ((j - 3 - c : ℕ) : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 +
        ((j - 3 - c : ℕ) : ℝ) * (27 + (g : ℝ) ^ 4 * C))) *
      (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2 := by
  have hpos : ∀ s ∈ Set.Icc t (t + 1), 0 < pt E0 s := fun s hs => by
    unfold pt; apply div_pos _ hE; linarith [hs.2]
  refine taylor_step (fun s hs => hasDerivAt_fjc' hE.ne' (hpos s hs).ne' j c)
    (fun s hs => hasDerivAt_fjcD hE.ne' (hpos s hs).ne' j c) fun s hs => ?_
  refine (abs_fjcDD_le hE hA hC hJ0 hJ hcj hjg (le_trans ht hs.1) (by linarith [hs.2])
    (hpos s hs)).trans ?_
  have hR1 : 0 ≤ (g : ℝ) ^ 3 * C := by positivity
  have hR2 : 0 ≤ (g : ℝ) ^ 4 * C := by positivity
  have hj2 : (0 : ℝ) ≤ (j : ℝ) - 2 := by
    have : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
    linarith
  have hst : pt E0 s ≤ pt E0 t := by
    unfold pt; apply div_le_div_of_nonneg_right _ hE.le; linarith [hs.1]
  have hpow : pt E0 s ^ (3 * (j - 3 - c) - 2) ≤ pt E0 t ^ (3 * (j - 3 - c) - 2) :=
    pow_le_pow_left₀ (hpos s hs).le hst _
  gcongr

/-- The paper's form of Step 2 (`1 ≤ c`, `c + 4 ≤ j ≤ g`):
`|Δ f_{j,c} − ((j−2−c) f_{j,c−1} − (j−3−c) f_{j,c} f_threat)/(A0 q)| ≤ …`. -/
theorem fjc_step_paper (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hc1 : 1 ≤ c) (hcj : c + 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t)
    (htE : 3 * (t + 1) < E0) :
    |fjc g E0 A0 J j c (t + 1) - fjc g E0 A0 J j c t -
        ((((j - 2 - c : ℕ) : ℝ) * fjc g E0 A0 J j (c - 1) t -
          ((j - 3 - c : ℕ) : ℝ) * fjc g E0 A0 J j c t * fthreat g E0 A0 J t) /
          (A0 * qt g E0 A0 J t))| ≤
      ((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C *
      (((c : ℝ) ^ 2 + 2 * ((j - 3 - c : ℕ) : ℝ) * c * (9 + (g : ℝ) ^ 3 * C) +
        ((j - 3 - c : ℕ) : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 +
        ((j - 3 - c : ℕ) : ℝ) * (27 + (g : ℝ) ^ 4 * C))) *
      (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2 := by
  have hp : 0 < pt E0 t := by unfold pt; apply div_pos _ hE; linarith
  have hq : qt g E0 A0 J t ≠ 0 := by unfold qt; positivity
  have heq := (hasDerivAt_fjc' (g := g) (A0 := A0) (J := J) hE.ne' hp.ne' j c).unique
    (hasDerivAt_fjc hE.ne' hA.ne' hp.ne' hq hc1 hcj)
  rw [← heq]
  exact fjc_step hE hA hC hJ0 hJ hcj hjg ht htE

/-- The paper's form of Step 2 for `c = 0`: `f_{j,0}' = −(j−3) f_{j,0} f_threat/(A0 q)`. -/
theorem fjc0_step_paper (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j : ℕ} (hj : 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) :
    |fjc g E0 A0 J j 0 (t + 1) - fjc g E0 A0 J j 0 t -
        (-(((j - 3 : ℕ) : ℝ) * fjc g E0 A0 J j 0 t * fthreat g E0 A0 J t) /
          (A0 * qt g E0 A0 J t))| ≤
      ((j - 3).choose 0 : ℝ) * ((j : ℝ) - 2) * C *
      ((((0 : ℕ) : ℝ) ^ 2 + 2 * ((j - 3 - 0 : ℕ) : ℝ) * ((0 : ℕ) : ℝ) * (9 + (g : ℝ) ^ 3 * C) +
        ((j - 3 - 0 : ℕ) : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 +
        ((j - 3 - 0 : ℕ) : ℝ) * (27 + (g : ℝ) ^ 4 * C))) *
      (A0 / E0) ^ (j - 3 - 0) * pt E0 t ^ (3 * (j - 3 - 0) - 2) / E0 ^ 2 := by
  have hp : 0 < pt E0 t := by unfold pt; apply div_pos _ hE; linarith
  have hq : qt g E0 A0 J t ≠ 0 := by unfold qt; positivity
  have heq := (hasDerivAt_fjc' (g := g) (A0 := A0) (J := J) hE.ne' hp.ne' j 0).unique
    (hasDerivAt_fjc_zero hE.ne' hA.ne' hp.ne' hq hj)
  rw [← heq]
  exact fjc_step hE hA hC hJ0 hJ (by omega) hjg ht htE

end KSSS.Traj
