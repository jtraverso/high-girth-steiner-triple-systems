/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.Freedman

/-!
# §8 foundations: adaptive uniform choices and Freedman for supermartingales

The generalized high-girth triple process chooses, at every step, a uniformly random triangle of
the current (history-dependent) set of available triangles. We realize it on the product space
`Fin L → Fin M` of the EGJ entry (independent uniform coordinates, revealed one per step):

* `pick A a`: the `(a mod |A|)`-th element of `A` in a fixed enumeration. If `|A|` divides `M`,
  every element of `A` is picked by exactly `M/|A|` values `a ∈ Fin M` (`card_pick`), so step `t`
  of the process, driven by coordinate `t`, is *exactly* uniform on the available set (take for
  `M` a common multiple of `1, …, |𝒜(0)|`).
* `freedman_super`: Freedman's inequality for a *supermartingale* `Y` adapted to the exposure
  filtration, obtained from the EGJ inequality `Pseudorandom.freedman_upper` through the Doob
  decomposition `Y = M + Σ drift` (`mart`, `isExposureMartingale_mart`): the increments of the
  martingale part are at most `2C` and its accumulated conditional absolute increments at most
  `2s`, hence `P(Y_n − Y_0 ≥ λ, all good) ≤ exp(−λ²/(4C(λ + 2s)))`.

These are the two probabilistic tools of the trajectory analysis (Theorem 8.4): the statistics
`|𝒳_e(t)| − f_edge(t) − e_edge(t)` (and the others) are supermartingales up to the stopping time.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

/-! ### Exact uniform adaptive choices -/

/-- For `m ∣ M`, exactly `M/m` elements of `Fin M` have residue `r < m` modulo `m`. -/
theorem card_mod_eq {M m r : ℕ} (hm : 0 < m) (hr : r < m) (hmM : m ∣ M) :
    ((univ : Finset (Fin M)).filter (fun a : Fin M => (a : ℕ) % m = r)).card = M / m := by
  obtain ⟨q, rfl⟩ := hmM
  rw [Nat.mul_div_cancel_left q hm]
  have hlt : ∀ i : Fin q, (i : ℕ) * m + r < m * q := fun i => by
    have := i.2
    nlinarith
  have key : (univ : Finset (Fin q)).card =
      ((univ : Finset (Fin (m * q))).filter (fun a : Fin (m * q) => (a : ℕ) % m = r)).card := by
    refine card_bij (fun i _ => (⟨(i : ℕ) * m + r, hlt i⟩ : Fin (m * q))) (fun i _ => ?_)
      (fun (i : Fin q) _ (i' : Fin q) _ h => ?_) (fun a ha => ?_)
    · refine mem_filter.2 ⟨mem_univ _, ?_⟩
      show ((i : ℕ) * m + r) % m = r
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hr]
    · have h' : (i : ℕ) * m + r = (i' : ℕ) * m + r := Fin.mk.inj_iff.1 h
      exact Fin.ext (Nat.eq_of_mul_eq_mul_right hm (by omega))
    · have har := (mem_filter.1 ha).2
      have ha2 := a.2
      refine ⟨⟨(a : ℕ) / m, ?_⟩, mem_univ _, Fin.ext ?_⟩
      · exact (Nat.div_lt_iff_lt_mul hm).2 (lt_of_lt_of_eq ha2 (Nat.mul_comm m q))
      · show (a : ℕ) / m * m + r = a
        have := Nat.div_add_mod (a : ℕ) m
        rw [har] at this
        rw [Nat.mul_comm]; exact this
  rw [← key, card_univ, Fintype.card_fin]

/-- The `(a mod |A|)`-th element of `A` in a fixed enumeration (`none` if `A = ∅`). -/
noncomputable def pick {β : Type*} (A : Finset β) (a : ℕ) : Option β :=
  if h : 0 < A.card then some (A.equivFin.symm ⟨a % A.card, Nat.mod_lt _ h⟩).1 else none

/-- **Exact uniformity of `pick`.** If `|A|` divides `M`, every `T ∈ A` is picked by exactly
`M/|A|` elements of `Fin M`. -/
theorem card_pick {β : Type*} [DecidableEq β] {A : Finset β} {M : ℕ} (hAM : A.card ∣ M) {T : β} (hT : T ∈ A) :
    ((univ : Finset (Fin M)).filter (fun a : Fin M => pick A a = some T)).card = M / A.card := by
  have hA : 0 < A.card := card_pos.2 ⟨T, hT⟩
  set r := ((A.equivFin ⟨T, hT⟩ : Fin A.card) : ℕ) with hr
  have hrlt : r < A.card := (A.equivFin ⟨T, hT⟩).2
  have heq : (univ : Finset (Fin M)).filter (fun a : Fin M => pick A a = some T) =
      (univ : Finset (Fin M)).filter (fun a : Fin M => (a : ℕ) % A.card = r) := by
    refine filter_congr fun a _ => ?_
    unfold pick
    rw [dif_pos hA]
    constructor
    · intro h
      have h1 : (A.equivFin.symm ⟨(a : ℕ) % A.card, Nat.mod_lt _ hA⟩) = ⟨T, hT⟩ :=
        Subtype.ext (Option.some.inj h)
      have h2 := congrArg A.equivFin h1
      rw [Equiv.apply_symm_apply] at h2
      rw [hr, ← h2]
    · intro h
      have h1 : (⟨(a : ℕ) % A.card, Nat.mod_lt _ hA⟩ : Fin A.card) = A.equivFin ⟨T, hT⟩ :=
        Fin.ext h
      rw [h1, Equiv.symm_apply_apply]
  rw [heq]
  exact card_mod_eq hA hrlt hAM

/-! ### The Doob decomposition and Freedman's inequality for supermartingales -/

section Super

variable {α : Type*} [Fintype α] {n : ℕ} {P : Fin n → α → ℝ}

/-- The drift `E[Y_{i+1} − Y_i | first i coordinates]`. -/
noncomputable def drift (P : Fin n → α → ℝ) (Y : ℕ → (Fin n → α) → ℝ) (i : Fin n)
    (ω : Fin n → α) : ℝ :=
  ∑ a, P i a * Y (i + 1) (Function.update ω i a) - Y i ω

/-- The martingale part `M_k = Y_k − Σ_{i<k} drift_i` of the Doob decomposition. -/
noncomputable def mart (P : Fin n → α → ℝ) (Y : ℕ → (Fin n → α) → ℝ) (k : ℕ)
    (ω : Fin n → α) : ℝ :=
  Y k ω - ∑ i : Fin n with i.val < k, drift P Y i ω

theorem drift_adapted {Y : ℕ → (Fin n → α) → ℝ} (hY : ∀ k, Adapted k (Y k)) (i : Fin n) :
    Adapted i (drift P Y i) := by
  intro ω ω' h
  unfold drift
  congr 1
  · refine sum_congr rfl fun a _ => ?_
    congr 1
    refine hY _ _ _ fun j hj => ?_
    by_cases hji : j = i
    · subst hji; simp
    · rw [Function.update_of_ne hji, Function.update_of_ne hji]
      exact h j (by have : (j : ℕ) ≠ i := fun h' => hji (Fin.ext h'); omega)
  · exact hY i ω ω' h

theorem drift_update {Y : ℕ → (Fin n → α) → ℝ} (hY : ∀ k, Adapted k (Y k)) {j i : Fin n}
    (hji : (j : ℕ) ≤ i) (ω : Fin n → α) (a : α) :
    drift P Y j (Function.update ω i a) = drift P Y j ω :=
  (drift_adapted hY j).update i hji ω a

theorem isExposureMartingale_mart (hP : IsPMF P) {Y : ℕ → (Fin n → α) → ℝ}
    (hY : ∀ k, Adapted k (Y k)) : IsExposureMartingale P (mart P Y) := by
  refine ⟨fun k ω ω' h => ?_, fun i ω => ?_⟩
  · unfold mart
    rw [hY k ω ω' h]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    have hik := (mem_filter.1 hi).2
    exact drift_adapted hY i ω ω' fun j hj => h j (by omega)
  · have hsplit : ∀ a, mart P Y (i + 1) (Function.update ω i a) =
        Y (i + 1) (Function.update ω i a) -
          (∑ j : Fin n with j.val < i.val, drift P Y j ω) - drift P Y i ω := by
      intro a
      unfold mart
      have hfil : (univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1)) =
          insert i (univ.filter (fun j : Fin n => (j : ℕ) < i)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h1 | h1
          · exact Or.inr h1
          · exact Or.inl (Fin.ext h1)
        · rintro (h1 | h1)
          · rw [h1]; omega
          · omega
      rw [hfil, sum_insert (by simp), drift_update hY le_rfl]
      have : ∑ j : Fin n with j.val < i.val, drift P Y j (Function.update ω i a) =
          ∑ j : Fin n with j.val < i.val, drift P Y j ω :=
        sum_congr rfl fun j hj => drift_update hY (le_of_lt (mem_filter.1 hj).2) ω a
      rw [this]; ring
    simp_rw [hsplit]
    have hsum : ∑ a, P i a * (Y (i + 1) (Function.update ω i a) -
        (∑ j : Fin n with j.val < i.val, drift P Y j ω) - drift P Y i ω) =
        ∑ a, P i a * Y (i + 1) (Function.update ω i a) -
          ((∑ j : Fin n with j.val < i.val, drift P Y j ω) + drift P Y i ω) := by
      rw [show (∑ a, P i a * Y (i + 1) (Function.update ω i a) -
          ((∑ j : Fin n with j.val < i.val, drift P Y j ω) + drift P Y i ω)) =
          ∑ a, P i a * Y (i + 1) (Function.update ω i a) -
          (∑ a, P i a) * ((∑ j : Fin n with j.val < i.val, drift P Y j ω) + drift P Y i ω) by
            rw [hP.2 i, one_mul]]
      rw [sum_mul, ← sum_sub_distrib]
      exact sum_congr rfl fun a _ => by ring
    rw [hsum]
    unfold mart drift
    ring

theorem abs_drift_le (hP : IsPMF P) (Y : ℕ → (Fin n → α) → ℝ) (i : Fin n) (ω : Fin n → α) :
    |drift P Y i ω| ≤ condAbsInc P Y i ω := by
  unfold drift condAbsInc
  have : ∑ a, P i a * Y (i + 1) (Function.update ω i a) - Y i ω =
      ∑ a, P i a * (Y (i + 1) (Function.update ω i a) - Y i ω) := by
    rw [show (∑ a, P i a * Y (i + 1) (Function.update ω i a) - Y i ω) =
        ∑ a, P i a * Y (i + 1) (Function.update ω i a) - (∑ a, P i a) * Y i ω by
          rw [hP.2 i, one_mul], sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun a _ => by ring
  rw [this]
  refine (abs_sum_le_sum_abs _ _).trans (le_of_eq (sum_congr rfl fun a _ => ?_))
  rw [abs_mul, abs_of_nonneg (hP.1 i a)]

theorem condAbsInc_mart_le (hP : IsPMF P) {Y : ℕ → (Fin n → α) → ℝ}
    (hY : ∀ k, Adapted k (Y k)) (i : Fin n) (ω : Fin n → α) :
    condAbsInc P (mart P Y) i ω ≤ 2 * condAbsInc P Y i ω := by
  have hinc : ∀ a, mart P Y (i + 1) (Function.update ω i a) - mart P Y i ω =
      (Y (i + 1) (Function.update ω i a) - Y i ω) - drift P Y i ω := by
    intro a
    have h1 := (isExposureMartingale_mart hP hY).2 i ω
    unfold mart
    have hfil : (univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1)) =
        insert i (univ.filter (fun j : Fin n => (j : ℕ) < i)) := by
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_insert]
      constructor
      · intro hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | h2
        · exact Or.inr h2
        · exact Or.inl (Fin.ext h2)
      · rintro (h2 | h2)
        · rw [h2]; omega
        · omega
    rw [hfil, sum_insert (by simp), drift_update hY le_rfl]
    have : ∑ j : Fin n with j.val < i.val, drift P Y j (Function.update ω i a) =
        ∑ j : Fin n with j.val < i.val, drift P Y j ω :=
      sum_congr rfl fun j hj => drift_update hY (le_of_lt (mem_filter.1 hj).2) ω a
    rw [this]; ring
  unfold condAbsInc
  simp_rw [hinc]
  have hd := abs_drift_le hP Y i ω
  unfold condAbsInc at hd
  calc ∑ a, P i a * |Y (i + 1) (Function.update ω i a) - Y i ω - drift P Y i ω|
      ≤ ∑ a, P i a * (|Y (i + 1) (Function.update ω i a) - Y i ω| + |drift P Y i ω|) :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (abs_sub _ _) (hP.1 i a)
    _ = ∑ a, P i a * |Y (i + 1) (Function.update ω i a) - Y i ω| + |drift P Y i ω| := by
        rw [show ∑ a, P i a * |Y (i + 1) (Function.update ω i a) - Y i ω| + |drift P Y i ω| =
            ∑ a, P i a * |Y (i + 1) (Function.update ω i a) - Y i ω| +
              (∑ a, P i a) * |drift P Y i ω| by rw [hP.2 i, one_mul], sum_mul, ← sum_add_distrib]
        exact sum_congr rfl fun a _ => by ring
    _ ≤ _ := by linarith

/-- **Freedman's inequality for supermartingales** (Doob decomposition + `freedman_upper`): if `Y`
is adapted with nonpositive drift, increments at most `C` and accumulated conditional absolute
increments at most `s` while the good events hold, then
`P(Y_n − Y_0 ≥ λ and all good) ≤ exp(−λ² / (2 (2C) (λ + 2s)))`. -/
theorem freedman_super (hP : IsPMF P) {Y : ℕ → (Fin n → α) → ℝ} (hY : ∀ k, Adapted k (Y k))
    {G : ℕ → (Fin n → α) → Prop} (hG : ∀ k, Adapted k (G k)) (C s lam : ℝ) (hC : 0 < C)
    (hs : 0 < s) (hlam : 0 < lam)
    (hsup : ∀ (i : Fin n) ω, drift P Y i ω ≤ 0)
    (hinc : ∀ (i : Fin n) ω, Alive G i ω → ∀ a, P i a ≠ 0 →
      |Y (i + 1) (Function.update ω i a) - Y i ω| ≤ C)
    (hacc : ∀ (i : Fin n) ω, Alive G i ω → ∑ j : Fin n with j ≤ i, condAbsInc P Y j ω ≤ s) :
    pProb P (fun ω => lam ≤ Y n ω - Y 0 ω ∧ ∀ i : Fin n, G i ω) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * C) * (lam + 2 * s)))) := by
  have hM := isExposureMartingale_mart hP hY
  have hincM : ∀ (i : Fin n) ω, Alive G i ω → ∀ a, P i a ≠ 0 →
      |mart P Y (i + 1) (Function.update ω i a) - mart P Y i ω| ≤ 2 * C := by
    intro i ω hω a ha
    have hd : |drift P Y i ω| ≤ C := by
      refine (abs_drift_le hP Y i ω).trans ?_
      unfold condAbsInc
      calc ∑ a, P i a * |Y (i + 1) (Function.update ω i a) - Y i ω| ≤ ∑ a, P i a * C := by
            refine sum_le_sum fun b _ => ?_
            by_cases hb : P i b = 0
            · rw [hb, zero_mul, zero_mul]
            · exact mul_le_mul_of_nonneg_left (hinc i ω hω b hb) (hP.1 i b)
        _ = C := by rw [← sum_mul, hP.2 i, one_mul]
    have heq : mart P Y (i + 1) (Function.update ω i a) - mart P Y i ω =
        (Y (i + 1) (Function.update ω i a) - Y i ω) - drift P Y i ω := by
      unfold mart
      have hfil : (univ.filter (fun j : Fin n => (j : ℕ) < (i : ℕ) + 1)) =
          insert i (univ.filter (fun j : Fin n => (j : ℕ) < i)) := by
        ext j
        simp only [mem_filter, mem_univ, true_and, mem_insert]
        constructor
        · intro hj
          rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h2 | h2
          · exact Or.inr h2
          · exact Or.inl (Fin.ext h2)
        · rintro (h2 | h2)
          · rw [h2]; omega
          · omega
      rw [hfil, sum_insert (by simp), drift_update hY le_rfl]
      have : ∑ j : Fin n with j.val < i.val, drift P Y j (Function.update ω i a) =
          ∑ j : Fin n with j.val < i.val, drift P Y j ω :=
        sum_congr rfl fun j hj => drift_update hY (le_of_lt (mem_filter.1 hj).2) ω a
      rw [this]; ring
    rw [heq]
    calc |Y (i + 1) (Function.update ω i a) - Y i ω - drift P Y i ω|
        ≤ |Y (i + 1) (Function.update ω i a) - Y i ω| + |drift P Y i ω| := abs_sub _ _
      _ ≤ C + C := add_le_add (hinc i ω hω a ha) hd
      _ = 2 * C := by ring
  have haccM : ∀ (i : Fin n) ω, Alive G i ω →
      ∑ j : Fin n with j ≤ i, condAbsInc P (mart P Y) j ω ≤ 2 * s := by
    intro i ω hω
    calc ∑ j : Fin n with j ≤ i, condAbsInc P (mart P Y) j ω
        ≤ ∑ j : Fin n with j ≤ i, 2 * condAbsInc P Y j ω :=
          sum_le_sum fun j _ => condAbsInc_mart_le hP hY j ω
      _ = 2 * ∑ j : Fin n with j ≤ i, condAbsInc P Y j ω := by rw [mul_sum]
      _ ≤ 2 * s := by linarith [hacc i ω hω]
  have hF := freedman_upper hP hM hG (2 * C) (2 * s) lam (by linarith) (by linarith) hlam hincM
    haccM
  refine le_trans (pProb_mono hP fun ω hω => ⟨?_, hω.2⟩) hF
  have hmn : mart P Y n ω - mart P Y 0 ω =
      Y n ω - Y 0 ω - ∑ i : Fin n with i.val < n, drift P Y i ω := by
    unfold mart
    have h0 : (univ.filter (fun i : Fin n => (i : ℕ) < 0)) = ∅ :=
      filter_eq_empty_iff.2 fun i _ => Nat.not_lt_zero _
    rw [h0, sum_empty]; ring
  have hdn : ∑ i : Fin n with i.val < n, drift P Y i ω ≤ 0 :=
    sum_nonpos fun i _ => hsup i ω
  rw [hmn]
  linarith [hω.1]

end Super

end KSSS.Process
