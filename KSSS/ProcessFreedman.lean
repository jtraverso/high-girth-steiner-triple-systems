/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessModel

/-!
# §8: frozen statistics of the process and Freedman's inequality

A tracked statistic of the proof of Theorem 8.4 is a time-dependent function `stat t S` of the
state, frozen as soon as an *activity condition* fails: `cond i S S'` says that the step
`i → i+1` from `S` to `S'` still counts (in the paper: `t < τ_stop` and `e` still uncovered after the
step, resp. `T` still available after the step). The frozen process is

`Y_k = stat 0 S_0 + Σ_{i<k} [cond i S_i S_{i+1}] (stat (i+1) S_{i+1} − stat i S_i)`

on the coordinate space `Fin L → Fin M`, `M = |𝒜(0)|!` (`frozenY`). It is adapted, and its one-step
conditional quantities are uniform averages over `T* ∈ 𝒜(i)` (`cond_exp_run`). Hence:

* **`frozen_freedman`**: if at every state the sum over `T* ∈ 𝒜` of the active increments is `≤ 0`
  (condition (A)), their average absolute value is `≤ s` (condition (B)) and each active increment is
  at most `C` in absolute value (condition (C)), then
  `P(Y_L − Y_0 ≥ λ) ≤ exp(−λ²/(4C(λ + 2Ls)))`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

open Classical in
/-- The active increment of a step from `S` to `S'` at time `i`. -/
noncomputable def actInc (stat : ℕ → PState V → ℝ) (cond : ℕ → PState V → PState V → Prop)
    (i : ℕ) (S S' : PState V) : ℝ :=
  if cond i S S' then stat (i + 1) S' - stat i S else 0

/-- The frozen statistic `Y_k`. -/
noncomputable def frozenY (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (stat : ℕ → PState V → ℝ) (cond : ℕ → PState V → PState V → Prop) (k : ℕ)
    (ω : Fin L → Fin M) : ℝ :=
  stat 0 (run 𝔍 A0 0 ω) +
    ∑ i ∈ range k, actInc stat cond i (run 𝔍 A0 i ω) (run 𝔍 A0 (i + 1) ω)

variable (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V))

theorem frozenY_succ {L M : ℕ} (stat : ℕ → PState V → ℝ)
    (cond : ℕ → PState V → PState V → Prop) (k : ℕ) (ω : Fin L → Fin M) :
    frozenY 𝔍 A0 stat cond (k + 1) ω = frozenY 𝔍 A0 stat cond k ω +
      actInc stat cond k (run 𝔍 A0 k ω) (run 𝔍 A0 (k + 1) ω) := by
  unfold frozenY
  rw [sum_range_succ]
  ring

theorem frozenY_adapted {L M : ℕ} (stat : ℕ → PState V → ℝ)
    (cond : ℕ → PState V → PState V → Prop) (k : ℕ) :
    Adapted k (frozenY (L := L) (M := M) 𝔍 A0 stat cond k) := by
  intro ω ω' h
  unfold frozenY
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hik : i + 1 ≤ k := by have := mem_range.1 hi; omega
  rw [(run_adapted 𝔍 A0 i).mono (by omega) ω ω' h,
    (run_adapted 𝔍 A0 (i + 1)).mono hik ω ω' h]

/-- One step of the frozen statistic after resampling the current coordinate. -/
theorem frozenY_update {L M : ℕ} (stat : ℕ → PState V → ℝ)
    (cond : ℕ → PState V → PState V → Prop) (i : Fin L) (ω : Fin L → Fin M) (a : Fin M) :
    frozenY 𝔍 A0 stat cond ((i : ℕ) + 1) (Function.update ω i a) =
      frozenY 𝔍 A0 stat cond i ω +
        actInc stat cond i (run 𝔍 A0 i ω) (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) := by
  rw [frozenY_succ, (frozenY_adapted 𝔍 A0 stat cond i).update i le_rfl ω a,
    (run_adapted 𝔍 A0 i).update i le_rfl ω a]

omit [DecidableEq V] in
theorem actInc_self_eq_zero (stat : ℕ → PState V → ℝ)
    (cond : ℕ → PState V → PState V → Prop) (hcondA : ∀ i S S', cond i S S' → 0 < S.A.card)
    (i : ℕ) {S : PState V} (hA : S.A.card = 0) (S' : PState V) :
    actInc stat cond i S S' = 0 := by
  unfold actInc
  rw [if_neg]
  intro h
  have := hcondA i S S' h
  omega

/-- **Freedman's inequality for a frozen statistic of the process.** -/
theorem frozen_freedman {L : ℕ} (hL : 0 < L) (stat : ℕ → PState V → ℝ)
    (cond : ℕ → PState V → PState V → Prop) {Cb sb lam : ℝ} (hCb : 0 < Cb) (hsb : 0 < sb)
    (hlam : 0 < lam) (hcondA : ∀ i S S', cond i S S' → 0 < S.A.card)
    (hdrift : ∀ (i : Fin L) (ω : Fin L → Fin A0.card.factorial),
      0 < (run 𝔍 A0 i ω).A.card →
      ∑ T ∈ (run 𝔍 A0 i ω).A, actInc stat cond i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T) ≤ 0)
    (hvar : ∀ (i : Fin L) (ω : Fin L → Fin A0.card.factorial),
      0 < (run 𝔍 A0 i ω).A.card →
      (1 / ((run 𝔍 A0 i ω).A.card : ℝ)) * ∑ T ∈ (run 𝔍 A0 i ω).A,
        |actInc stat cond i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T)| ≤ sb)
    (hinc : ∀ (i : Fin L) (ω : Fin L → Fin A0.card.factorial), ∀ T ∈ (run 𝔍 A0 i ω).A,
      |actInc stat cond i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T)| ≤ Cb) :
    pProb (unifP L A0.card.factorial)
        (fun ω => lam ≤ frozenY 𝔍 A0 stat cond L ω - frozenY 𝔍 A0 stat cond 0 ω) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * Cb) * (lam + 2 * ((L : ℝ) * sb))))) := by
  set M := A0.card.factorial with hMdef
  have hM : 0 < M := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hM
  set Y := frozenY (L := L) (M := M) 𝔍 A0 stat cond with hYdef
  have hY : ∀ k, Adapted k (Y k) := fun k => frozenY_adapted 𝔍 A0 stat cond k
  -- the increment of `Y` at step `i` is the active increment of the resampled step
  have hinc_eq : ∀ (i : Fin L) (ω : Fin L → Fin M) (a : Fin M),
      Y ((i : ℕ) + 1) (Function.update ω i a) - Y i ω =
        actInc stat cond i (run 𝔍 A0 i ω) (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) := by
    intro i ω a
    rw [hYdef, frozenY_update]
    ring
  have hsumP : ∀ i : Fin L, ∑ a : Fin M, unifP L M i a = 1 := hP.2
  have hdvd : ∀ (i : Fin L) (ω : Fin L → Fin M), 0 < (run 𝔍 A0 i ω).A.card →
      (run 𝔍 A0 i ω).A.card ∣ M := fun i ω h => card_A_dvd 𝔍 A0 ω i h
  -- (A): nonpositive drift
  have hsup : ∀ (i : Fin L) ω, drift (unifP L M) Y i ω ≤ 0 := by
    intro i ω
    have e1 : drift (unifP L M) Y i ω = ∑ a : Fin M, unifP L M i a *
        actInc stat cond i (run 𝔍 A0 i ω) (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) := by
      unfold drift
      have : ∀ a : Fin M, unifP L M i a * Y ((i : ℕ) + 1) (Function.update ω i a) =
          unifP L M i a * Y i ω + unifP L M i a * actInc stat cond i (run 𝔍 A0 i ω)
            (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) := by
        intro a; rw [← hinc_eq]; ring
      rw [sum_congr rfl fun a _ => this a, sum_add_distrib, ← sum_mul, hsumP i, one_mul]
      ring
    rw [e1]
    rcases Nat.eq_zero_or_pos (run 𝔍 A0 i ω).A.card with h0 | hpos
    · rw [cond_exp_run_empty 𝔍 A0 hM ω i _ h0, actInc_self_eq_zero stat cond hcondA i h0]
    · rw [cond_exp_run 𝔍 A0 hM ω i _ hpos (hdvd i ω hpos)]
      exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (hdrift i ω hpos)
  -- (C): bounded increments
  have hincB : ∀ (i : Fin L) ω, Alive (fun _ _ => True) i ω → ∀ a, unifP L M i a ≠ 0 →
      |Y ((i : ℕ) + 1) (Function.update ω i a) - Y i ω| ≤ Cb := by
    intro i ω _ a _
    rw [hinc_eq, run_succ_update]
    rcases Nat.eq_zero_or_pos (run 𝔍 A0 i ω).A.card with h0 | hpos
    · rw [actInc_self_eq_zero stat cond hcondA i h0, abs_zero]; exact hCb.le
    · obtain ⟨T, hT, hp⟩ := pick_some hpos ((a : Fin M) : ℕ)
      rw [step_of_pick hp]
      exact hinc i ω T hT
  -- (B): accumulated conditional absolute increments
  have hcai : ∀ (i : Fin L) ω, condAbsInc (unifP L M) Y i ω ≤ sb := by
    intro i ω
    unfold condAbsInc
    simp_rw [hinc_eq]
    rcases Nat.eq_zero_or_pos (run 𝔍 A0 i ω).A.card with h0 | hpos
    · rw [cond_exp_run_empty 𝔍 A0 hM ω i (fun S' => |actInc stat cond i (run 𝔍 A0 i ω) S'|) h0,
        actInc_self_eq_zero stat cond hcondA i h0, abs_zero]
      exact hsb.le
    · rw [cond_exp_run 𝔍 A0 hM ω i (fun S' => |actInc stat cond i (run 𝔍 A0 i ω) S'|) hpos
        (hdvd i ω hpos)]
      exact hvar i ω hpos
  have hacc : ∀ (i : Fin L) ω, Alive (fun _ _ => True) i ω →
      ∑ j : Fin L with j ≤ i, condAbsInc (unifP L M) Y j ω ≤ (L : ℝ) * sb := by
    intro i ω _
    calc ∑ j : Fin L with j ≤ i, condAbsInc (unifP L M) Y j ω
        ≤ ∑ j : Fin L with j ≤ i, sb := sum_le_sum fun j _ => hcai j ω
      _ = ((univ.filter (fun j : Fin L => j ≤ i)).card : ℝ) * sb := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (L : ℝ) * sb := by
          gcongr
          have := card_le_univ (univ.filter (fun j : Fin L => j ≤ i))
          rw [Fintype.card_fin] at this
          exact_mod_cast this
  have hs : 0 < (L : ℝ) * sb := by
    have : (0 : ℝ) < L := by exact_mod_cast hL
    positivity
  have hF := freedman_super hP hY (G := fun _ _ => True) (fun _ _ _ _ => rfl) Cb ((L : ℝ) * sb)
    lam hCb hs hlam hsup hincB hacc
  refine le_trans (pProb_mono hP fun ω hω => ⟨hω, fun _ => trivial⟩) hF

end KSSS.Process
