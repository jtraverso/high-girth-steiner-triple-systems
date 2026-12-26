/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessEdgeMart
public import KSSS.ProcessCfgMart

/-!
# §8: leaving the trajectory, and the union bound

The paper's argument "if some statistic leaves its trajectory at the first bad time `τ`, then the
frozen supermartingale has moved by at least `λ`" in exact form.

* `run_C_mono`, `run_A_anti`, `uncov_anti`: chosen triangles only grow, available triangles and
  uncovered edges only shrink;
* `frozenY_stopped`: if the activity condition holds exactly at the steps `i < τ`, then
  `Y_L = stat τ (S_τ)`;
* **`edge_exit`**, **`cfg_exit`**: for a fixed time `τ ≤ L`, the probability that the good event holds
  at all times `< τ`, the statistic is still active at `τ` (`e ∈ E(τ)`, resp. `T ∈ 𝒜(τ)`) and it is
  positive at `τ` (i.e. `X` has left `f ± ε` in the direction `s`) is at most the Freedman bound,
  provided the statistic starts at `≤ −λ`;
* `exit_union`: union bound over the `L + 1` times and a finite family of statistics;
* **`traj_of_no_exit`**: the first-bad-time induction: if no statistic exits while all earlier
  times are good, and the other good conditions (crude bounds, `t < τ_cut`) hold as long as the
  trajectory conditions have held, then all statistics stay on their trajectories up to `T_m`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

/-! ### Monotonicity along the run -/

theorem step_C_sub (𝔍 : Finset (Finset (Finset V))) (S : PState V) (a : ℕ) :
    S.C ⊆ (step 𝔍 S a).C := by
  unfold step
  rcases h : pick S.A a with _ | T
  · exact Subset.rfl
  · exact subset_insert _ _

theorem run_C_succ (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (t : ℕ) : (run 𝔍 A0 t ω).C ⊆ (run 𝔍 A0 (t + 1) ω).C := by
  simp only [run]
  split_ifs
  · exact step_C_sub 𝔍 _ _
  · exact Subset.rfl

theorem run_A_succ (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (t : ℕ) : (run 𝔍 A0 (t + 1) ω).A ⊆ (run 𝔍 A0 t ω).A := by
  simp only [run]
  split_ifs
  · exact step_A_subset 𝔍 _ _
  · exact Subset.rfl

theorem run_C_mono (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) {i k : ℕ} (h : i ≤ k) : (run 𝔍 A0 i ω).C ⊆ (run 𝔍 A0 k ω).C := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact ih.trans (run_C_succ 𝔍 A0 ω k)

theorem run_A_anti (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) {i k : ℕ} (h : i ≤ k) : (run 𝔍 A0 k ω).A ⊆ (run 𝔍 A0 i ω).A := by
  induction k, h using Nat.le_induction with
  | base => exact Subset.rfl
  | succ k _ ih => exact (run_A_succ 𝔍 A0 ω k).trans ih

theorem edgesOf_mono {C C' : Finset (Finset V)} (h : C ⊆ C') : edgesOf C ⊆ edgesOf C' := by
  intro e he
  obtain ⟨h2, T, hT, heT⟩ := mem_edgesOf.1 he
  exact mem_edgesOf.2 ⟨h2, T, h hT, heT⟩

theorem uncov_anti (𝔍 : Finset (Finset (Finset V))) (A0 E0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) {i k : ℕ} (h : i ≤ k) :
    uncov E0 (run 𝔍 A0 k ω) ⊆ uncov E0 (run 𝔍 A0 i ω) :=
  sdiff_subset_sdiff Subset.rfl (edgesOf_mono (run_C_mono 𝔍 A0 ω h))

/-! ### Stopped frozen statistics -/

/-- If the activity condition holds exactly at the steps `i < τ`, the frozen statistic at any
time `k` is the statistic at `min k τ`. -/
theorem frozenY_min {L M : ℕ} (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V))
    (stat : ℕ → PState V → ℝ) (cond : ℕ → PState V → PState V → Prop) (τ : ℕ)
    (ω : Fin L → Fin M)
    (hact : ∀ i < τ, cond i (run 𝔍 A0 i ω) (run 𝔍 A0 (i + 1) ω))
    (hin : ∀ i, τ ≤ i → ¬ cond i (run 𝔍 A0 i ω) (run 𝔍 A0 (i + 1) ω)) :
    ∀ k, frozenY 𝔍 A0 stat cond k ω = stat (min k τ) (run 𝔍 A0 (min k τ) ω)
  | 0 => by simp [frozenY]
  | k + 1 => by
    classical
    rw [frozenY_succ, frozenY_min 𝔍 A0 stat cond τ ω hact hin k]
    unfold actInc
    by_cases hk : k < τ
    · rw [if_pos (hact k hk), min_eq_left (by omega : k ≤ τ),
        min_eq_left (by omega : k + 1 ≤ τ)]
      ring
    · rw [if_neg (hin k (by omega)), min_eq_right (by omega : τ ≤ k),
        min_eq_right (by omega : τ ≤ k + 1)]
      ring

theorem frozenY_stopped {L M : ℕ} (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V))
    (stat : ℕ → PState V → ℝ) (cond : ℕ → PState V → PState V → Prop) {τ : ℕ} (hτ : τ ≤ L)
    (ω : Fin L → Fin M)
    (hact : ∀ i < τ, cond i (run 𝔍 A0 i ω) (run 𝔍 A0 (i + 1) ω))
    (hin : ∀ i, τ ≤ i → ¬ cond i (run 𝔍 A0 i ω) (run 𝔍 A0 (i + 1) ω)) :
    frozenY 𝔍 A0 stat cond L ω = stat τ (run 𝔍 A0 τ ω) := by
  rw [frozenY_min 𝔍 A0 stat cond τ ω hact hin L, min_eq_right hτ]

theorem frozenY_zero {L M : ℕ} (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V))
    (stat : ℕ → PState V → ℝ) (cond : ℕ → PState V → PState V → Prop) (ω : Fin L → Fin M) :
    frozenY 𝔍 A0 stat cond 0 ω = stat 0 ⟨∅, A0⟩ := by
  simp [frozenY, run]

/-! ### Exit at a fixed time -/

/-- **Exit of an edge statistic at time `τ`.** -/
theorem edge_exit (𝔍 : Finset (Finset (Finset V))) (A0 E0 : Finset (Finset V)) {L : ℕ}
    (hL : 0 < L) (Good : ℕ → PState V → Prop) {e : Finset V} (he2 : e.card = 2)
    (f eps : ℕ → ℝ) {s W sx Dt lam : ℝ} (hs : s = 1 ∨ s = -1) (hW : 0 ≤ W) (hsx : 0 ≤ sx)
    (hDt : 0 < Dt) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S → 0 < S.A.card ∧ e ∈ uncov E0 S ∧ ∀ T ∈ S.A, 2 ≤ T.card)
    (hdrift : ∀ i S, Good i S →
      ∑ T ∈ S.A \ Xe S e, (statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S) ≤ 0)
    (hinc : ∀ i S, Good i S → ∀ T ∈ S.A \ Xe S e,
      ((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S T) e).card ≤ W)
    (hexp : ∀ i S, Good i S →
      ∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ) ≤ sx * S.A.card)
    (htraj : ∀ i < L, |f (i + 1) - f i| + |eps (i + 1) - eps i| ≤ Dt)
    (hinit : statE f eps s e 0 ⟨∅, A0⟩ ≤ -lam) {τ : ℕ} (hτ : τ ≤ L) :
    pProb (unifP L A0.card.factorial)
        (fun ω => (∀ i < τ, Good i (run 𝔍 A0 i ω)) ∧ e ∈ uncov E0 (run 𝔍 A0 τ ω) ∧
          0 < statE f eps s e τ (run 𝔍 A0 τ ω)) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * (W + Dt)) * (lam + 2 * ((L : ℝ) * (sx + Dt)))))) := by
  have hP := isPMF_unifP (L := L) (Nat.factorial_pos A0.card)
  set G' : ℕ → PState V → Prop := fun i S => Good i S ∧ i < τ with hG'
  have hF := edge_freedman 𝔍 A0 E0 hL G' he2 f eps hs hW hsx hDt hlam
    (fun i S h => hGood i S h.1) (fun i S h => hdrift i S h.1) (fun i S h => hinc i S h.1)
    (fun i S h => hexp i S h.1) htraj
  refine le_trans (pProb_mono hP fun ω hω => ?_) hF
  obtain ⟨hgood, heτ, hpos⟩ := hω
  rw [frozenY_stopped 𝔍 A0 _ _ hτ ω (fun i hi => ⟨⟨hgood i hi, hi⟩,
      uncov_anti 𝔍 A0 E0 ω (by omega : i + 1 ≤ τ) heτ⟩) (fun i hi h => by
        have := h.1.2; omega),
    frozenY_zero]
  linarith

/-- **Exit of a configuration statistic at time `τ`.** -/
theorem cfg_exit (𝔍 F : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L : ℕ}
    (hL : 0 < L) (Good : ℕ → PState V → Prop) {T : Finset V} {c : ℕ}
    (f eps : ℕ → ℝ) {s W sx Dt lam : ℝ} (hs : s = 1 ∨ s = -1) (hW : 0 ≤ W) (hsx : 0 ≤ sx)
    (hDt : 0 < Dt) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S →
      0 < S.A.card ∧ T ∈ S.A ∧ CADisj S ∧ ∀ T' ∈ S.A, 2 ≤ T'.card)
    (hdrift : ∀ i S, Good i S →
      ∑ Ts ∈ keepT 𝔍 S T,
        (statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S) ≤ 0)
    (hinc : ∀ i S, Good i S → ∀ Ts ∈ keepT 𝔍 S T,
      |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| ≤ W)
    (hexp : ∀ i S, Good i S → gainTot 𝔍 F S T c + lossTot 𝔍 F S T c ≤ sx * S.A.card)
    (htraj : ∀ i < L, |f (i + 1) - f i| + |eps (i + 1) - eps i| ≤ Dt)
    (hinit : statC F f eps s T c 0 ⟨∅, A0⟩ ≤ -lam) {τ : ℕ} (hτ : τ ≤ L) :
    pProb (unifP L A0.card.factorial)
        (fun ω => (∀ i < τ, Good i (run 𝔍 A0 i ω)) ∧ T ∈ (run 𝔍 A0 τ ω).A ∧
          0 < statC F f eps s T c τ (run 𝔍 A0 τ ω)) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * (W + Dt)) * (lam + 2 * ((L : ℝ) * (sx + Dt)))))) := by
  have hP := isPMF_unifP (L := L) (Nat.factorial_pos A0.card)
  set G' : ℕ → PState V → Prop := fun i S => Good i S ∧ i < τ with hG'
  have hF := cfg_freedman 𝔍 F A0 hL G' f eps hs hW hsx hDt hlam
    (fun i S h => hGood i S h.1) (fun i S h => hdrift i S h.1) (fun i S h => hinc i S h.1)
    (fun i S h => hexp i S h.1) htraj
  refine le_trans (pProb_mono hP fun ω hω => ?_) hF
  obtain ⟨hgood, hTτ, hpos⟩ := hω
  rw [frozenY_stopped 𝔍 A0 _ _ hτ ω (fun i hi => ⟨⟨hgood i hi, hi⟩,
      run_A_anti 𝔍 A0 ω (by omega : i + 1 ≤ τ) hTτ⟩) (fun i hi h => by
        have := h.1.2; omega),
    frozenY_zero]
  linarith

/-! ### Union bound and the first-bad-time induction -/

/-- **Union bound** over the times `τ ≤ L` and a finite family of statistics. -/
theorem exit_union {κ : Type*} {L M : ℕ} (hM : 0 < M) (stats : Finset κ)
    (Bad : κ → ℕ → (Fin L → Fin M) → Prop) {b : ℝ}
    (h : ∀ k ∈ stats, ∀ τ ≤ L, pProb (unifP L M) (Bad k τ) ≤ b) :
    pProb (unifP L M) (fun ω => ∃ τ ∈ range (L + 1), ∃ k ∈ stats, Bad k τ ω) ≤
      ((L : ℝ) + 1) * stats.card * b := by
  have hP := isPMF_unifP (L := L) hM
  refine (pProb_exists_le hP (range (L + 1)) _).trans ?_
  calc ∑ τ ∈ range (L + 1), pProb (unifP L M) (fun ω => ∃ k ∈ stats, Bad k τ ω)
      ≤ ∑ τ ∈ range (L + 1), ∑ k ∈ stats, pProb (unifP L M) (Bad k τ) :=
        sum_le_sum fun τ _ => pProb_exists_le hP stats _
    _ ≤ ∑ τ ∈ range (L + 1), ∑ _k ∈ stats, b :=
        sum_le_sum fun τ hτ => sum_le_sum fun k hk =>
          h k hk τ (by have := mem_range.1 hτ; omega)
    _ = ((L : ℝ) + 1) * stats.card * b := by
        rw [sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul]
        push_cast; ring

/-- **The first-bad-time induction.** `act k t S` says that the statistic `k` is tracked at time
`t` (`e ∈ E(t)`, resp. `T ∈ 𝒜(t)`), `stat k t S ≤ 0` that it is on its trajectory. If no
statistic becomes positive at a time `τ ≤ T_m` before which all times were good, good follows from
"on trajectory" plus `Other` (crude bounds, `t < τ_cut`), and `Other` holds as long as all
statistics have been on their trajectories, then all statistics stay on their trajectories up to
`T_m`, and `Other` holds before `T_m`. (`Other t` may use that all earlier times were good.) -/
theorem traj_of_no_exit {σ κ : Type*} (S : ℕ → σ) (stats : Finset κ) (act : κ → ℕ → σ → Prop)
    (stat : κ → ℕ → σ → ℝ) (Other Good : ℕ → σ → Prop) (Tm : ℕ)
    (hG : ∀ i, (∀ k ∈ stats, act k i (S i) → stat k i (S i) ≤ 0) → Other i (S i) →
      Good i (S i))
    (hno : ¬ ∃ τ ∈ range (Tm + 1), ∃ k ∈ stats,
      (∀ i < τ, Good i (S i)) ∧ act k τ (S τ) ∧ 0 < stat k τ (S τ))
    (hother : ∀ t < Tm, (∀ i < t, Good i (S i)) →
      (∀ i ≤ t, ∀ k ∈ stats, act k i (S i) → stat k i (S i) ≤ 0) → Other t (S t)) :
    ∀ t ≤ Tm, (∀ k ∈ stats, act k t (S t) → stat k t (S t) ≤ 0) ∧ (t < Tm → Other t (S t)) := by
  intro t
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    intro ht
    have hprev : ∀ i < t, Good i (S i) := fun i hi =>
      hG i (ih i hi (by omega)).1 ((ih i hi (by omega)).2 (by omega))
    have htr : ∀ k ∈ stats, act k t (S t) → stat k t (S t) ≤ 0 := by
      intro k hk ha
      by_contra hc
      exact hno ⟨t, mem_range.2 (by omega), k, hk, hprev, ha, lt_of_not_ge hc⟩
    refine ⟨htr, fun hlt => hother t hlt hprev fun i hi => ?_⟩
    rcases Nat.lt_or_eq_of_le hi with h | rfl
    · exact (ih i h (by omega)).1
    · exact htr

end KSSS.Process
