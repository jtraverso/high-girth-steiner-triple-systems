/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import PseudorandomLib.FiniteProb

/-!
# Sequential (adaptive) finite probability spaces

A process runs for `T` rounds. In round `r` the current state `s` is updated to
`upd r s (e r) (ω r)`, where `e r : γ` is an *external* input (drawn from a fixed law `Pe r`,
independently of everything else) and `ω r : β` is drawn from a law `L r s` that may depend on
the current state (an adaptive kernel). The joint weight of `(e, ω)` is
`Π_r Pe r (e r) · L r (s_r) (ω r)`; for every fixed `e` the weights `kw e ω = Π_r L r (s_r) (ω r)`
form a probability distribution on `ω` (`sum_kw`). If in every round and every state the
probability of a bad event is at most `ε r`, then the probability that a bad event ever occurs
is at most `Σ_r ε r` (`sum_bad`). Invariants are propagated along good runs by `st_inv`.

This is the model used for the coupled rounds of Lemma 4.2(3) (`RegCouple.lean`) and, in §9,
for the adaptive stages of the master iteration.
-/

@[expose] public section

namespace KSSS.Seq

open Finset

variable {σ γ β : Type*}

/-- The state after `r` rounds driven by the inputs `e` and the outcomes `ω`. -/
def st (init : σ) (upd : ℕ → σ → γ → β → σ) {T : ℕ} (e : Fin T → γ) (ω : Fin T → β) : ℕ → σ
  | 0 => init
  | r + 1 => if h : r < T then upd r (st init upd e ω r) (e ⟨r, h⟩) (ω ⟨r, h⟩)
      else st init upd e ω r

/-- The kernel weight of the outcomes `ω` given the inputs `e`. -/
noncomputable def kw (L : ℕ → σ → β → ℝ) (init : σ) (upd : ℕ → σ → γ → β → σ) {T : ℕ}
    (e : Fin T → γ) (ω : Fin T → β) : ℝ :=
  ∏ r : Fin T, L r (st init upd e ω r) (ω r)

theorem cons_val_succ {α : Type*} {T : ℕ} (y : α) (e : Fin T → α) (r : ℕ) (h : r + 1 < T + 1) :
    (Fin.cons y e : Fin (T + 1) → α) ⟨r + 1, h⟩ = e ⟨r, by omega⟩ :=
  Fin.cons_succ (α := fun _ => α) y e ⟨r, by omega⟩

theorem st_cons (init : σ) (upd : ℕ → σ → γ → β → σ) {T : ℕ} (y : γ) (x : β) (e : Fin T → γ)
    (ω : Fin T → β) (r : ℕ) :
    st init upd (Fin.cons y e : Fin (T + 1) → γ) (Fin.cons x ω : Fin (T + 1) → β) (r + 1) =
      st (upd 0 init y x) (fun r => upd (r + 1)) e ω r := by
  induction r with
  | zero => simp [st]
  | succ r ih =>
    rw [st]
    by_cases h : r < T
    · rw [dif_pos (by omega : r + 1 < T + 1), ih, st, dif_pos h, cons_val_succ, cons_val_succ]
    · rw [dif_neg (by omega : ¬ r + 1 < T + 1), ih, st, dif_neg h]

theorem st_ge (init : σ) (upd : ℕ → σ → γ → β → σ) {T : ℕ} (e : Fin T → γ) (ω : Fin T → β)
    {r : ℕ} (hr : T ≤ r) : st init upd e ω r = st init upd e ω T := by
  induction r, hr using Nat.le_induction with
  | base => rfl
  | succ r hr ih => rw [st, dif_neg (by omega), ih]

theorem kw_cons (L : ℕ → σ → β → ℝ) (init : σ) (upd : ℕ → σ → γ → β → σ) {T : ℕ} (y : γ)
    (x : β) (e : Fin T → γ) (ω : Fin T → β) :
    kw L init upd (Fin.cons y e : Fin (T + 1) → γ) (Fin.cons x ω : Fin (T + 1) → β) =
      L 0 init x * kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω := by
  unfold kw
  rw [Fin.prod_univ_succ]
  congr 1
  refine Fintype.prod_congr _ _ fun r => ?_
  rw [Fin.cons_succ, Fin.val_succ, st_cons]

theorem sum_cons {α : Type*} [Fintype α] {T : ℕ} (g : (Fin (T + 1) → α) → ℝ) :
    ∑ f, g f = ∑ y, ∑ f : Fin T → α, g (Fin.cons y f) := by
  rw [← (Fin.consEquiv (fun _ => α)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem kw_nonneg {L : ℕ → σ → β → ℝ} (hL : ∀ r s x, 0 ≤ L r s x) (init : σ)
    (upd : ℕ → σ → γ → β → σ) {T : ℕ} (e : Fin T → γ) (ω : Fin T → β) :
    0 ≤ kw L init upd e ω :=
  prod_nonneg fun r _ => hL _ _ _

/-- For every input sequence, the kernel weights sum to one. -/
theorem sum_kw [Fintype β] : ∀ (T : ℕ) (L : ℕ → σ → β → ℝ) (init : σ)
    (upd : ℕ → σ → γ → β → σ), (∀ r s, ∑ x, L r s x = 1) → ∀ e : Fin T → γ,
    ∑ ω, kw L init upd e ω = 1
  | 0, L, init, upd, _, e => by simp [kw]
  | T + 1, L, init, upd, hL, e => by
    rw [← Fin.cons_self_tail e, sum_cons]
    simp_rw [kw_cons]
    simp_rw [← mul_sum]
    simp_rw [sum_kw T (fun r => L (r + 1)) _ (fun r => upd (r + 1)) (fun r s => hL (r + 1) s)
      (Fin.tail e), mul_one]
    exact hL 0 init

/-- **The union bound along an adaptive process.** -/
theorem sum_bad [Fintype β] [Fintype γ] : ∀ (T : ℕ) (L : ℕ → σ → β → ℝ) (Pe : ℕ → γ → ℝ)
    (init : σ) (upd : ℕ → σ → γ → β → σ) (bad : ℕ → σ → γ → β → Prop) (ε : ℕ → ℝ),
    (∀ r s x, 0 ≤ L r s x) → (∀ r s, ∑ x, L r s x = 1) → (∀ r y, 0 ≤ Pe r y) →
    (∀ r, ∑ y, Pe r y = 1) →
    (∀ r s, ∑ y, ∑ x, Pe r y * L r s x * (open Classical in if bad r s y x then 1 else 0) ≤ ε r) →
    ∑ e : Fin T → γ, ∑ ω : Fin T → β, (∏ r : Fin _, Pe r (e r)) * kw L init upd e ω *
      (open Classical in if ∃ r : Fin T, bad r (st init upd e ω r) (e r) (ω r) then 1 else 0) ≤
      ∑ r ∈ range T, ε r
  | 0, L, Pe, init, upd, bad, ε, _, _, _, _, _ => by simp
  | T + 1, L, Pe, init, upd, bad, ε, hL0, hL1, hP0, hP1, hb => by
    classical
    have ih := sum_bad T (fun r => L (r + 1)) (fun r => Pe (r + 1))
    set ε' : ℕ → ℝ := fun r => ε (r + 1)
    -- pointwise bound on the indicator
    have hind : ∀ (y : γ) (x : β) (e : Fin T → γ) (ω : Fin T → β),
        (if ∃ r : Fin (T + 1), bad r (st init upd (Fin.cons y e : Fin (T + 1) → γ)
            (Fin.cons x ω : Fin (T + 1) → β) r) ((Fin.cons y e : Fin (T + 1) → γ) r)
            ((Fin.cons x ω : Fin (T + 1) → β) r) then (1 : ℝ) else 0) ≤
          (if bad 0 init y x then 1 else 0) +
          (if ∃ r : Fin T, bad ((r : ℕ) + 1) (st (upd 0 init y x) (fun r => upd (r + 1)) e ω r)
            (e r) (ω r) then 1 else 0) := by
      intro y x e ω
      split_ifs with h1 h2 h3 h3 <;> try norm_num
      exfalso
      obtain ⟨r, hr⟩ := h1
      refine Fin.cases ?_ (fun r hr => h3 ⟨r, ?_⟩) r hr
      · intro h0; exact h2 (by simpa [st] using h0)
      · simpa [Fin.cons_succ, st_cons] using hr
    calc ∑ e : Fin (T + 1) → γ, ∑ ω : Fin (T + 1) → β, (∏ r : Fin _, Pe r (e r)) * kw L init upd e ω *
          (if ∃ r : Fin (T + 1), bad r (st init upd e ω r) (e r) (ω r) then 1 else 0)
        = ∑ y, ∑ e : Fin T → γ, ∑ x, ∑ ω : Fin T → β,
            (Pe 0 y * L 0 init x) * ((∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) *
              kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω) *
            (if ∃ r : Fin (T + 1), bad r (st init upd (Fin.cons y e : Fin (T + 1) → γ)
              (Fin.cons x ω : Fin (T + 1) → β) r) ((Fin.cons y e : Fin (T + 1) → γ) r)
              ((Fin.cons x ω : Fin (T + 1) → β) r) then 1 else 0) := by
          rw [sum_cons]
          refine sum_congr rfl fun y _ => sum_congr rfl fun e _ => ?_
          rw [sum_cons]
          refine sum_congr rfl fun x _ => sum_congr rfl fun ω _ => ?_
          rw [kw_cons, Fin.prod_univ_succ]
          simp only [Fin.cons_zero, Fin.cons_succ, Fin.val_succ, Fin.val_zero]
          ring
      _ ≤ ∑ y, ∑ e : Fin T → γ, ∑ x, ∑ ω : Fin T → β,
            (Pe 0 y * L 0 init x) * ((∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) *
              kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω) *
            ((if bad 0 init y x then 1 else 0) +
              (if ∃ r : Fin T, bad ((r : ℕ) + 1) (st (upd 0 init y x) (fun r => upd (r + 1)) e ω r)
                (e r) (ω r) then 1 else 0)) := by
          refine sum_le_sum fun y _ => sum_le_sum fun e _ => sum_le_sum fun x _ =>
            sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hind y x e ω) ?_
          exact mul_nonneg (mul_nonneg (hP0 _ _) (hL0 _ _ _))
            (mul_nonneg (prod_nonneg fun r _ => hP0 _ _) (kw_nonneg (fun r => hL0 (r + 1)) _ _ _ _))
      _ = ∑ y, ∑ x, Pe 0 y * L 0 init x * (if bad 0 init y x then 1 else 0) *
            (∑ e : Fin T → γ, ∑ ω : Fin T → β, (∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) *
              kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω) +
          ∑ y, ∑ x, Pe 0 y * L 0 init x *
            (∑ e : Fin T → γ, ∑ ω : Fin T → β, (∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) *
              kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω *
              (if ∃ r : Fin T, bad ((r : ℕ) + 1) (st (upd 0 init y x) (fun r => upd (r + 1)) e ω r)
                (e r) (ω r) then 1 else 0)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun y _ => ?_
          rw [sum_comm, ← sum_add_distrib]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun e _ => ?_
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          refine sum_congr rfl fun ω _ => ?_
          ring
      _ ≤ ∑ y, ∑ x, Pe 0 y * L 0 init x * (if bad 0 init y x then 1 else 0) * 1 +
          ∑ y, ∑ x, Pe 0 y * L 0 init x * ∑ r ∈ range T, ε' r := by
          refine add_le_add (le_of_eq ?_) ?_
          · refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
            congr 1
            have h1 := sum_kw T (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1))
              (fun r s => hL1 (r + 1) s)
            have h2 : ∑ e : Fin T → γ, ∏ r : Fin T, Pe ((r : ℕ) + 1) (e r) = 1 := by
              rw [← Fintype.prod_sum (fun (r : Fin T) (a : γ) => Pe ((r : ℕ) + 1) a)]
              exact prod_eq_one fun r _ => hP1 _
            calc ∑ e : Fin T → γ, ∑ ω : Fin T → β, (∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) *
                  kw (fun r => L (r + 1)) (upd 0 init y x) (fun r => upd (r + 1)) e ω
                = ∑ e : Fin T → γ, (∏ r : Fin T, Pe ((r : ℕ) + 1) (e r)) := by
                  refine sum_congr rfl fun e _ => ?_
                  rw [← mul_sum, h1 e, mul_one]
              _ = 1 := h2
          · refine sum_le_sum fun y _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
              (mul_nonneg (hP0 _ _) (hL0 _ _ _))
            exact ih (upd 0 init y x) (fun r => upd (r + 1)) (fun r => bad (r + 1)) ε'
              (fun r => hL0 (r + 1)) (fun r => hL1 (r + 1)) (fun r => hP0 (r + 1))
              (fun r => hP1 (r + 1)) (fun r s => hb (r + 1) s)
      _ ≤ ε 0 + ∑ r ∈ range T, ε' r := by
          simp only [mul_one]
          refine add_le_add (hb 0 init) (le_of_eq ?_)
          have h : ∀ y, ∑ x, Pe 0 y * L 0 init x * ∑ r ∈ range T, ε' r =
              Pe 0 y * ∑ r ∈ range T, ε' r := by
            intro y; rw [← sum_mul, ← mul_sum, hL1, mul_one]
          rw [sum_congr rfl (fun y _ => h y), ← sum_mul, hP1, one_mul]
      _ = ∑ r ∈ range (T + 1), ε r := by
          rw [sum_range_succ']; ring

/-- Invariants along a run without bad rounds. -/
theorem st_inv (init : σ) (upd : ℕ → σ → γ → β → σ) (bad : ℕ → σ → γ → β → Prop)
    (J : ℕ → σ → Prop) (h0 : J 0 init)
    (hstep : ∀ r s y x, J r s → ¬ bad r s y x → J (r + 1) (upd r s y x)) {T : ℕ}
    (e : Fin T → γ) (ω : Fin T → β)
    (hω : ∀ r : Fin T, ¬ bad r (st init upd e ω r) (e r) (ω r)) :
    ∀ r ≤ T, J r (st init upd e ω r) := by
  intro r
  induction r with
  | zero => intro _; exact h0
  | succ r ih =>
    intro hr
    rw [st, dif_pos (by omega)]
    exact hstep _ _ _ _ (ih (by omega)) (hω ⟨r, by omega⟩)

/-- Invariants preserved by every update. -/
theorem st_always (init : σ) (upd : ℕ → σ → γ → β → σ) (J : σ → Prop) (h0 : J init)
    (hstep : ∀ r s y x, J s → J (upd r s y x)) {T : ℕ} (e : Fin T → γ) (ω : Fin T → β) :
    ∀ r, J (st init upd e ω r) := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ih =>
    rw [st]
    split_ifs
    · exact hstep _ _ _ _ ih
    · exact ih


/-- Invariants preserved by every update actually performed along the run. -/
theorem st_always' (init : σ) (upd : ℕ → σ → γ → β → σ) (J : σ → Prop) (h0 : J init) {T : ℕ}
    (e : Fin T → γ) (ω : Fin T → β)
    (hstep : ∀ r (h : r < T) s, J s → J (upd r s (e ⟨r, h⟩) (ω ⟨r, h⟩))) :
    ∀ r, J (st init upd e ω r) := by
  intro r
  induction r with
  | zero => exact h0
  | succ r ih =>
    rw [st]
    split_ifs with h
    · exact hstep r h _ ih
    · exact ih

end KSSS.Seq
