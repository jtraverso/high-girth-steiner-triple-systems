/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ProcB

/-!
# §9, stage B: a failure bound uniform in `|𝒜*|`

`stageB_fail` bounds the failure probability of the coupled rounds by
`Σ_{r<T} 3a^{r+2}e^{−(log a)²/342}` with `a = |𝒜*|`, which depends on the outcome. For
`n ≤ a ≤ n³` (stage A succeeded) this is at most `Σ_{r<T} 3n^{3(r+2)}e^{−(log n)²/342}`
(`fail_unif`, `stageB_fail_unif`), a bound depending only on `n = |U_k|`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset

/-- One term of `stageB_fail`, uniformly in `a ∈ [n, n³]`. -/
theorem fail_unif {a n : ℝ} (hn : 1 ≤ n) (ha : n ≤ a) (ha3 : a ≤ n ^ 3) (r : ℕ) :
    3 * a ^ (r + 2) * Real.exp (-(Real.log a ^ 2 / 342)) ≤
      3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342)) := by
  have ha0 : 0 ≤ a := by linarith
  have h1 : a ^ (r + 2) ≤ n ^ (3 * (r + 2)) := by
    rw [pow_mul]; exact pow_le_pow_left₀ ha0 ha3 _
  have hl0 : 0 ≤ Real.log n := Real.log_nonneg hn
  have hl : Real.log n ≤ Real.log a := Real.log_le_log (by linarith) ha
  have h2 : Real.exp (-(Real.log a ^ 2 / 342)) ≤ Real.exp (-(Real.log n ^ 2 / 342)) := by
    rw [Real.exp_le_exp]
    have := pow_le_pow_left₀ hl0 hl 2
    linarith
  have h3 : 0 ≤ Real.exp (-(Real.log a ^ 2 / 342)) := (Real.exp_pos _).le
  calc 3 * a ^ (r + 2) * Real.exp (-(Real.log a ^ 2 / 342))
      ≤ 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log a ^ 2 / 342)) := by gcongr
    _ ≤ 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342)) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)

/-- The bound of `stageB_fail`, uniformly in `a ∈ [n, n³]`. -/
theorem stageB_fail_unif {a n : ℝ} (hn : 1 ≤ n) (ha : n ≤ a) (ha3 : a ≤ n ^ 3) (T : ℕ) :
    ∑ r ∈ range T, 3 * a ^ (r + 2) * Real.exp (-(Real.log a ^ 2 / 342)) ≤
      ∑ r ∈ range T, 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342)) :=
  sum_le_sum fun r _ => fail_unif hn ha ha3 r

end KSSS.Sec9
