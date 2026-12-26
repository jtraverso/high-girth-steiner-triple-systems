/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Concl84
public import KSSS.Thm81Step
public import KSSS.ProcessCore

/-!
# §8.4: the extension statistic of Prop. 8.10(1) (vertex degrees into a set `U`)

For a vertex `v` and a set `U`, `Y(t) = {u ∈ U : uv ∈ E(t)}` (`Yv`). On the trajectory of
Theorem 8.4 (`ConclAt` with accuracy `δ`), `|Y(t)|` follows `f(t) = p(t)|U|` with the error
`ẽ(t) = e₀/p(t)²` (the paper's `p^{−B̃/8}`-type error, here with exponent `2`):

* `sum_Yv_drop`: `Σ_{T* ∈ 𝒜} (|Y| − |Y(after T*)|) = Σ_{u ∈ Y} |𝒳_{vu}|` (exact Step 1);
* `gen_exit`: Freedman's inequality for a statistic frozen when a good event fails, at a fixed
  exit time;
* `ext_drift_arith`, `inv_sq_step`: the arithmetic of conditions (A), (B), (C);
* `ext1_state`: (A), (B), (C) at a good state;
* **`ext1_whp`**: if the conclusion of Theorem 8.4 holds (accuracy `δ ≤ 1/4`, `8δ|U| ≤ e₀`) then,
  except with probability `2(L+1) exp(−λ²/(4C(λ + 2Ls)))` (`λ = e₀/2`), `||Y(t)| − p(t)|U|| ≤ e₀/p(t)²`
  for every `t` with `3t ≤ (1 − p_min)|E|`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- `Y(t)`: the vertices `u ∈ U` with `uv` still uncovered. -/
def Yv (E0 : Finset (Finset V)) (v : V) (U : Finset V) (S : PState V) : Finset V :=
  U.filter (fun u => ({v, u} : Finset V) ∈ uncov E0 S)

theorem uncov_stepT_sub (𝔍 : Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (S : PState V)
    (T : Finset V) : uncov E0 (stepT 𝔍 S T) ⊆ uncov E0 S := by
  intro e he
  exact mem_sdiff.2 ⟨(mem_sdiff.1 he).1,
    fun hc => (mem_sdiff.1 he).2 (edgesOf_mono (subset_insert T S.C) hc)⟩

theorem Yv_stepT (𝔍 : Finset (Finset (Finset V))) {E0 : Finset (Finset V)}
    (hE2 : ∀ e ∈ E0, e.card = 2) (v : V) (U : Finset V) (S : PState V) (T : Finset V) :
    Yv E0 v U (stepT 𝔍 S T) = (Yv E0 v U S).filter (fun u => ¬ ({v, u} : Finset V) ⊆ T) := by
  ext u
  simp only [Yv, mem_filter]
  constructor
  · rintro ⟨hu, he⟩
    have he' := uncov_stepT_sub 𝔍 E0 S T he
    exact ⟨⟨hu, he'⟩, (mem_uncov_stepT 𝔍 E0 S (hE2 _ (mem_sdiff.1 he').1) he').1 he⟩
  · rintro ⟨⟨hu, he⟩, hn⟩
    exact ⟨hu, (mem_uncov_stepT 𝔍 E0 S (hE2 _ (mem_sdiff.1 he).1) he).2 hn⟩

theorem card_Yv_drop (𝔍 : Finset (Finset (Finset V))) {E0 : Finset (Finset V)}
    (hE2 : ∀ e ∈ E0, e.card = 2) (v : V) (U : Finset V) (S : PState V) (T : Finset V) :
    ((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT 𝔍 S T)).card =
      ((Yv E0 v U S).filter (fun u => ({v, u} : Finset V) ⊆ T)).card := by
  rw [Yv_stepT 𝔍 hE2]
  have h := card_filter_add_card_filter_not (s := Yv E0 v U S)
    (fun u => ({v, u} : Finset V) ⊆ T)
  have h' : (((Yv E0 v U S).filter (fun u => ({v, u} : Finset V) ⊆ T)).card : ℝ) +
      ((Yv E0 v U S).filter (fun u => ¬ ({v, u} : Finset V) ⊆ T)).card = (Yv E0 v U S).card := by
    exact_mod_cast h
  linarith

theorem card_Yv_drop_le (𝔍 : Finset (Finset (Finset V))) {E0 : Finset (Finset V)}
    (hE2 : ∀ e ∈ E0, e.card = 2) (v : V) (U : Finset V) (S : PState V) {T : Finset V}
    (hT : T.card = 3) :
    ((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT 𝔍 S T)).card ≤ 3 := by
  rw [card_Yv_drop 𝔍 hE2]
  have hsub : (Yv E0 v U S).filter (fun u => ({v, u} : Finset V) ⊆ T) ⊆ T := fun u hu =>
    (mem_filter.1 hu).2 (mem_insert_of_mem (mem_singleton_self u))
  have := card_le_card hsub
  rw [hT] at this
  exact_mod_cast this

theorem Yv_drop_nonneg (𝔍 : Finset (Finset (Finset V))) {E0 : Finset (Finset V)}
    (hE2 : ∀ e ∈ E0, e.card = 2) (v : V) (U : Finset V) (S : PState V) (T : Finset V) :
    0 ≤ ((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT 𝔍 S T)).card := by
  rw [card_Yv_drop 𝔍 hE2]; positivity

/-- **Step 1 for `Y`**: the total decrease over all choices `T* ∈ 𝒜`. -/
theorem sum_Yv_drop (𝔍 : Finset (Finset (Finset V))) {E0 : Finset (Finset V)}
    (hE2 : ∀ e ∈ E0, e.card = 2) (v : V) (U : Finset V) (S : PState V) :
    ∑ T ∈ S.A, (((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT 𝔍 S T)).card) =
      ∑ u ∈ Yv E0 v U S, ((Xe S {v, u}).card : ℝ) := by
  rw [sum_congr rfl fun T _ => card_Yv_drop 𝔍 hE2 v U S T]
  have hN : ∑ T ∈ S.A, ((Yv E0 v U S).filter (fun u => ({v, u} : Finset V) ⊆ T)).card =
      ∑ u ∈ Yv E0 v U S, (Xe S {v, u}).card := by
    unfold Xe
    simp only [card_filter]
    exact sum_comm
  exact_mod_cast hN

/-! ### Freedman at a fixed exit time, for a statistic frozen by a good event -/

/-- Activity: the good event before the step, and the step is before `τ`. -/
def condG (Good : ℕ → PState V → Prop) (τ : ℕ) (i : ℕ) (S _S' : PState V) : Prop :=
  Good i S ∧ i < τ

/-- **Exit of a frozen statistic at time `τ`.** -/
theorem gen_exit (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L : ℕ} (hL : 0 < L)
    (Good : ℕ → PState V → Prop) (stat : ℕ → PState V → ℝ) {Cb sb lam : ℝ}
    (hCb : 0 < Cb) (hsb : 0 < sb) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S → 0 < S.A.card)
    (hdrift : ∀ i S, Good i S → ∑ T ∈ S.A, (stat (i + 1) (stepT 𝔍 S T) - stat i S) ≤ 0)
    (hvar : ∀ i S, Good i S →
      ∑ T ∈ S.A, |stat (i + 1) (stepT 𝔍 S T) - stat i S| ≤ sb * S.A.card)
    (hinc : ∀ i S, Good i S → ∀ T ∈ S.A, |stat (i + 1) (stepT 𝔍 S T) - stat i S| ≤ Cb)
    (hinit : stat 0 ⟨∅, A0⟩ ≤ -lam) {τ : ℕ} (hτ : τ ≤ L) :
    pProb (unifP L A0.card.factorial)
        (fun ω => (∀ i < τ, Good i (run 𝔍 A0 i ω)) ∧ 0 < stat τ (run 𝔍 A0 τ ω)) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * Cb) * (lam + 2 * ((L : ℝ) * sb))))) := by
  classical
  have hP := isPMF_unifP (L := L) (Nat.factorial_pos A0.card)
  have hF := frozen_freedman 𝔍 A0 hL stat (condG Good τ) hCb hsb hlam
    (fun i S S' h => hGood i S h.1)
    (fun i ω _ => by
      by_cases hc : Good i (run 𝔍 A0 i ω) ∧ (i : ℕ) < τ
      · have : ∀ T ∈ (run 𝔍 A0 i ω).A, actInc stat (condG Good τ) i (run 𝔍 A0 i ω)
            (stepT 𝔍 (run 𝔍 A0 i ω) T) =
              stat (i + 1) (stepT 𝔍 (run 𝔍 A0 i ω) T) - stat i (run 𝔍 A0 i ω) := by
          intro T _
          have hc' : condG Good τ i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T) := hc
          unfold actInc; rw [if_pos hc']
        rw [sum_congr rfl this]
        exact hdrift i _ hc.1
      · refine le_of_eq (sum_eq_zero fun T _ => ?_)
        have hc' : ¬ condG Good τ i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T) := hc
        unfold actInc; rw [if_neg hc'])
    (fun i ω hpos => by
      have hA : (0 : ℝ) < (run 𝔍 A0 i ω).A.card := by exact_mod_cast hpos
      by_cases hc : Good i (run 𝔍 A0 i ω) ∧ (i : ℕ) < τ
      · have : ∀ T ∈ (run 𝔍 A0 i ω).A, |actInc stat (condG Good τ) i (run 𝔍 A0 i ω)
            (stepT 𝔍 (run 𝔍 A0 i ω) T)| =
              |stat (i + 1) (stepT 𝔍 (run 𝔍 A0 i ω) T) - stat i (run 𝔍 A0 i ω)| := by
          intro T _
          have hc' : condG Good τ i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T) := hc
          unfold actInc; rw [if_pos hc']
        rw [sum_congr rfl this]
        have h := hvar i _ hc.1
        calc 1 / ((run 𝔍 A0 i ω).A.card : ℝ) *
              ∑ T ∈ (run 𝔍 A0 i ω).A,
                |stat (i + 1) (stepT 𝔍 (run 𝔍 A0 i ω) T) - stat i (run 𝔍 A0 i ω)|
            ≤ 1 / ((run 𝔍 A0 i ω).A.card : ℝ) * (sb * (run 𝔍 A0 i ω).A.card) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = sb := by field_simp
      · have : ∑ T ∈ (run 𝔍 A0 i ω).A, |actInc stat (condG Good τ) i (run 𝔍 A0 i ω)
            (stepT 𝔍 (run 𝔍 A0 i ω) T)| = 0 := by
          refine sum_eq_zero fun T _ => ?_
          have hc' : ¬ condG Good τ i (run 𝔍 A0 i ω) (stepT 𝔍 (run 𝔍 A0 i ω) T) := hc
          unfold actInc; rw [if_neg hc', abs_zero]
        rw [this, mul_zero]; exact hsb.le)
    (fun i ω T hT => by
      unfold actInc
      split_ifs with hc
      · exact hinc i _ hc.1 T hT
      · rw [abs_zero]; exact hCb.le)
  refine le_trans (pProb_mono hP fun ω hω => ?_) hF
  obtain ⟨hgood, hpos⟩ := hω
  rw [frozenY_stopped 𝔍 A0 stat (condG Good τ) hτ ω (fun i hi => ⟨hgood i hi, hi⟩)
      (fun i hi h => by have := h.2; omega), frozenY_zero]
  linarith

/-! ### Arithmetic -/

/-- Condition (A) for `Y`, in plain variables. -/
theorem ext_drift_arith {F δ y X a p u E e de s : ℝ} (hF : 0 < F) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hp : 0 < p) (hE : 0 < E) (hu : 0 ≤ u) (he0 : 0 ≤ e)
    (hX1 : (1 - δ) * F * y ≤ X) (hX2 : X ≤ (1 + δ) * F * y)
    (ha1 : (1 - δ) * F * (p * E / 3) ≤ a) (ha2 : a ≤ (1 + δ) * F * (p * E / 3))
    (hy : |y - p * u| ≤ e) (hde : 6 * e / (p * E) ≤ de) (hdel : 8 * δ * (p * u) ≤ e)
    (hs : s = 1 ∨ s = -1) :
    -s * X + a * (s * (3 * u / E) - de) ≤ 0 := by
  have hy1 := (abs_le.1 hy).1
  have hy2 := (abs_le.1 hy).2
  have hpE : 0 < p * E := mul_pos hp hE
  have hde0 : 0 ≤ de := le_trans (by positivity) hde
  have hlo : 0 ≤ (1 - δ) * F := mul_nonneg (by linarith) hF.le
  have hhi : 0 ≤ (1 + δ) * F := mul_nonneg (by linarith) hF.le
  have k1 : 2 * (1 - δ) * F * e ≤ a * de := by
    have h1 : (1 - δ) * F * (p * E / 3) * de ≤ a * de := mul_le_mul_of_nonneg_right ha1 hde0
    have h2 : (1 - δ) * F * (p * E / 3) * (6 * e / (p * E)) ≤ (1 - δ) * F * (p * E / 3) * de :=
      mul_le_mul_of_nonneg_left hde (by positivity)
    have h3 : (1 - δ) * F * (p * E / 3) * (6 * e / (p * E)) = 2 * (1 - δ) * F * e := by
      field_simp; ring
    linarith
  have hu3 : 0 ≤ 3 * u / E := by positivity
  have k2 : a * (3 * u / E) ≤ (1 + δ) * F * (p * u) := by
    have h1 := mul_le_mul_of_nonneg_right ha2 hu3
    have h2 : (1 + δ) * F * (p * E / 3) * (3 * u / E) = (1 + δ) * F * (p * u) := by
      field_simp
    linarith
  have k3 : (1 - δ) * F * (p * u) ≤ a * (3 * u / E) := by
    have h1 := mul_le_mul_of_nonneg_right ha1 hu3
    have h2 : (1 - δ) * F * (p * E / 3) * (3 * u / E) = (1 - δ) * F * (p * u) := by
      field_simp
    linarith
  have k4 : (1 - δ) * F * (p * u - e) ≤ (1 - δ) * F * y :=
    mul_le_mul_of_nonneg_left (by linarith) hlo
  have k5 : (1 + δ) * F * y ≤ (1 + δ) * F * (p * u + e) :=
    mul_le_mul_of_nonneg_left (by linarith) hhi
  have k6 : F * (8 * δ * (p * u)) ≤ F * e := mul_le_mul_of_nonneg_left hdel hF.le
  have hFe : 0 ≤ F * e := mul_nonneg hF.le he0
  have k7 : δ * (F * e) ≤ 1 / 4 * (F * e) := mul_le_mul_of_nonneg_right hδ hFe
  rcases hs with rfl | rfl
  · nlinarith
  · nlinarith

/-- The step of `1/p²`. -/
theorem inv_sq_step {p q : ℝ} (hq : 0 < q) (hqp : q ≤ p) :
    2 * (p - q) / p ^ 3 ≤ 1 / q ^ 2 - 1 / p ^ 2 ∧ 1 / q ^ 2 - 1 / p ^ 2 ≤ 2 * (p - q) / q ^ 3 := by
  have hp : 0 < p := lt_of_lt_of_le hq hqp
  have e1 : 1 / q ^ 2 - 1 / p ^ 2 = (p ^ 2 - q ^ 2) / (p ^ 2 * q ^ 2) := by
    field_simp
  rw [e1]
  have hpq : 0 ≤ p - q := by linarith
  constructor
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k : 0 ≤ (p - q) * p ^ 2 * ((p + q) * p - 2 * q ^ 2) :=
      mul_nonneg (mul_nonneg hpq (sq_nonneg p)) (by nlinarith)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have k : 0 ≤ (p - q) * q ^ 2 * (2 * p ^ 2 - (p + q) * q) :=
      mul_nonneg (mul_nonneg hpq (sq_nonneg q)) (by nlinarith)
    nlinarith

theorem pt_succ {E : ℝ} (hE : E ≠ 0) (t : ℕ) : pt E ((t + 1 : ℕ) : ℝ) = pt E t - 3 / E := by
  unfold pt; push_cast; field_simp; ring

theorem pt_zero {E : ℝ} (hE : E ≠ 0) : pt E ((0 : ℕ) : ℝ) = 1 := by
  unfold pt; push_cast; field_simp; ring

/-! ### The statistic and its good event -/

/-- The statistic `s(|Y| − p(t)|U|) − e₀/p(t)²`. -/
noncomputable def statY (E0 : Finset (Finset V)) (v : V) (U : Finset V) (e0 s : ℝ) (t : ℕ)
    (S : PState V) : ℝ :=
  s * (((Yv E0 v U S).card : ℝ) - pt E0.card t * U.card) - e0 / pt E0.card t ^ 2

/-- The good event for `Y` (the paper's `t < τ̃_stop`). -/
def GoodY (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    (δ h pmin e0 : ℝ) (v : V) (U : Finset V) (t : ℕ) (S : PState V) : Prop :=
  ConclAt Jf E0 A0 g δ h t S ∧ (uncov E0 S).card + 3 * t = E0.card ∧
    Inv ((Icc 4 g).biUnion Jf) S ∧ S.A ⊆ A0 ∧ 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card ∧
    |((Yv E0 v U S).card : ℝ) - pt E0.card t * U.card| ≤ e0 / pt E0.card t ^ 2

/-- The variance parameter of `Y`. -/
noncomputable def sbY (E pmin u e0 : ℝ) : ℝ :=
  5 * u / (pmin * E) + 3 * u / E + 6 * e0 / (E * pmin ^ 3)

/-- The increment bound of `Y`. -/
noncomputable def CbY (E pmin u e0 : ℝ) : ℝ := 3 + 3 * u / E + 6 * e0 / (E * pmin ^ 3)

/-- (A), (B), (C) for `Y` in plain variables (`d T` the decrease of `|Y|` when `T` is chosen). -/
theorem ext1_core {ι : Type*} (A : Finset ι) (d : ι → ℝ) {F δ y X p q u E e0 pmin de : ℝ}
    (hF : 0 < F) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4) (hE : 0 < E) (hu : 0 ≤ u) (hpmin : 0 < pmin)
    (hq : pmin ≤ q) (hqp : q = p - 3 / E) (hp1 : p ≤ 1) (hdel : 8 * δ * u ≤ e0)
    (hX1 : (1 - δ) * F * y ≤ X) (hX2 : X ≤ (1 + δ) * F * y)
    (ha1 : (1 - δ) * F * (p * E / 3) ≤ (A.card : ℝ))
    (ha2 : (A.card : ℝ) ≤ (1 + δ) * F * (p * E / 3))
    (hYb : |y - p * u| ≤ e0 / p ^ 2) (hyu : y ≤ u) (hy0 : 0 ≤ y)
    (hsum : ∑ T ∈ A, d T = X) (hd0 : ∀ T ∈ A, 0 ≤ d T) (hd3 : ∀ T ∈ A, d T ≤ 3)
    (hde : de = e0 / q ^ 2 - e0 / p ^ 2) :
    0 < (A.card : ℝ) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ T ∈ A, (-s * d T + (s * (3 * u / E) - de)) ≤ 0) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 →
      ∑ T ∈ A, |-s * d T + (s * (3 * u / E) - de)| ≤ sbY E pmin u e0 * A.card) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ T ∈ A, |-s * d T + (s * (3 * u / E) - de)| ≤ CbY E pmin u e0) := by
  have h3E : 0 < 3 / E := by positivity
  have hpq : q ≤ p := by rw [hqp]; linarith
  have hq0 : 0 < q := lt_of_lt_of_le hpmin hq
  have hp0 : 0 < p := lt_of_lt_of_le hq0 hpq
  have hpm : pmin ≤ p := hq.trans hpq
  have he0 : 0 ≤ e0 := le_trans (by positivity) hdel
  have hu3 : 0 ≤ 3 * u / E := by positivity
  obtain ⟨hst1, hst2⟩ := inv_sq_step hq0 hpq
  have hpq3 : p - q = 3 / E := by rw [hqp]; ring
  have hde_lo : 6 * (e0 / p ^ 2) / (p * E) ≤ de := by
    have h1 : e0 * (2 * (p - q) / p ^ 3) ≤ e0 * (1 / q ^ 2 - 1 / p ^ 2) :=
      mul_le_mul_of_nonneg_left hst1 he0
    have e1 : e0 * (2 * (p - q) / p ^ 3) = 6 * (e0 / p ^ 2) / (p * E) := by
      rw [hpq3]; field_simp; ring
    have e2 : e0 * (1 / q ^ 2 - 1 / p ^ 2) = de := by rw [hde]; ring
    linarith
  have hde_hi : de ≤ 6 * e0 / (E * pmin ^ 3) := by
    have h1 : e0 * (1 / q ^ 2 - 1 / p ^ 2) ≤ e0 * (2 * (p - q) / q ^ 3) :=
      mul_le_mul_of_nonneg_left hst2 he0
    have e2 : e0 * (1 / q ^ 2 - 1 / p ^ 2) = de := by rw [hde]; ring
    have e3 : e0 * (2 * (p - q) / q ^ 3) = 6 * e0 / (E * q ^ 3) := by
      rw [hpq3]; field_simp; ring
    have h4 : 6 * e0 / (E * q ^ 3) ≤ 6 * e0 / (E * pmin ^ 3) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hpmin.le hq 3) hE.le)
    linarith
  have hde0 : 0 ≤ de := le_trans (by positivity) hde_lo
  have hpE3 : 0 < p * E / 3 := by positivity
  have hFp : 0 ≤ F * (p * E / 3) := by positivity
  have hk : δ * (F * (p * E / 3)) ≤ 1 / 4 * (F * (p * E / 3)) :=
    mul_le_mul_of_nonneg_right hδ hFp
  have ha34 : 3 / 4 * (F * (p * E / 3)) ≤ (A.card : ℝ) := by linarith
  have hapos : 0 < (A.card : ℝ) := lt_of_lt_of_le (by positivity) ha34
  refine ⟨hapos, fun s hs => ?_, fun s hs => ?_, fun s hs T hT => ?_⟩
  · rw [sum_add_distrib, ← mul_sum, hsum, sum_const, nsmul_eq_mul]
    have hdel' : 8 * δ * (p * u) ≤ e0 / p ^ 2 := by
      have h1 : p * u ≤ u := mul_le_of_le_one_left hu hp1
      have h1' : 8 * δ * (p * u) ≤ 8 * δ * u := mul_le_mul_of_nonneg_left h1 (by positivity)
      have h2 : e0 ≤ e0 / p ^ 2 := by
        rw [le_div_iff₀ (by positivity)]
        exact mul_le_of_le_one_right he0 (pow_le_one₀ hp0.le hp1)
      linarith
    exact ext_drift_arith hF hδ0 hδ hp0 hE hu (by positivity) hX1 hX2 ha1 ha2 hYb hde_lo hdel' hs
  · have habs : ∀ T ∈ A, |-s * d T + (s * (3 * u / E) - de)| ≤ d T + (3 * u / E + de) := by
      intro T hT
      have := hd0 T hT
      rw [abs_le]
      rcases hs with rfl | rfl <;> constructor <;> linarith
    calc ∑ T ∈ A, |-s * d T + (s * (3 * u / E) - de)|
        ≤ ∑ T ∈ A, (d T + (3 * u / E + de)) := sum_le_sum habs
      _ = X + A.card * (3 * u / E + de) := by rw [sum_add_distrib, hsum, sum_const, nsmul_eq_mul]
      _ ≤ sbY E pmin u e0 * A.card := by
          unfold sbY
          have hk2 : δ * F ≤ 1 / 4 * F := mul_le_mul_of_nonneg_right hδ hF.le
          have h1 : X ≤ 5 / 4 * F * u := by
            have : (1 + δ) * F * y ≤ 5 / 4 * F * u :=
              mul_le_mul (by linarith) hyu hy0 (by positivity)
            linarith
          have h3 : 5 / 4 * F * u = 5 * u / (p * E) * (3 / 4 * (F * (p * E / 3))) := by
            field_simp
          have h4 : 5 * u / (p * E) ≤ 5 * u / (pmin * E) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity)
              (mul_le_mul_of_nonneg_right hpm hE.le)
          have h5 : 5 * u / (p * E) * (3 / 4 * (F * (p * E / 3))) ≤ 5 * u / (p * E) * A.card :=
            mul_le_mul_of_nonneg_left ha34 (by positivity)
          have h6 : 5 * u / (p * E) * A.card ≤ 5 * u / (pmin * E) * A.card :=
            mul_le_mul_of_nonneg_right h4 hapos.le
          have h7 : (A.card : ℝ) * de ≤ A.card * (6 * e0 / (E * pmin ^ 3)) :=
            mul_le_mul_of_nonneg_left hde_hi hapos.le
          linarith
  · have h0 := hd0 T hT
    have h3 := hd3 T hT
    unfold CbY
    rw [abs_le]
    rcases hs with rfl | rfl <;> constructor <;> linarith

/-- **(A), (B), (C) for `Y` at a good state.** -/
theorem ext1_state (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) {g : ℕ}
    {δ h pmin e0 : ℝ} (v : V) (U : Finset V)
    (hE2 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hpmin : 0 < pmin) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 4)
    (hdel : 8 * δ * U.card ≤ e0) {t : ℕ} {S : PState V}
    (hG : GoodY Jf E0 A0 g δ h pmin e0 v U t S) :
    0 < S.A.card ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ T ∈ S.A, (statY E0 v U e0 s (t + 1)
        (stepT ((Icc 4 g).biUnion Jf) S T) - statY E0 v U e0 s t S) ≤ 0) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∑ T ∈ S.A, |statY E0 v U e0 s (t + 1)
        (stepT ((Icc 4 g).biUnion Jf) S T) - statY E0 v U e0 s t S| ≤
          sbY E0.card pmin U.card e0 * S.A.card) ∧
    (∀ s : ℝ, s = 1 ∨ s = -1 → ∀ T ∈ S.A, |statY E0 v U e0 s (t + 1)
        (stepT ((Icc 4 g).biUnion Jf) S T) - statY E0 v U e0 s t S| ≤
          CbY E0.card pmin U.card e0) := by
  obtain ⟨hcl, hU, hinv, hAA, htc, hYb⟩ := hG
  have hE : (0 : ℝ) < E0.card := by exact_mod_cast hE0
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hqp := pt_succ hE.ne' t
  have hq : pmin ≤ pt E0.card ((t + 1 : ℕ) : ℝ) := by
    unfold pt; rw [le_div_iff₀ hE]; push_cast; linarith
  have hp1 : pt E0.card t ≤ 1 := by unfold pt; rw [div_le_one hE]; linarith
  have hp0 : 0 < pt (E0.card : ℝ) t := by
    have h3 : 0 < 3 / (E0.card : ℝ) := by positivity
    have : pt (E0.card : ℝ) ((t + 1 : ℕ) : ℝ) ≤ pt E0.card t := by rw [hqp]; linarith
    linarith
  have hpE : pt (E0.card : ℝ) t * E0.card / 3 = E0.card / 3 - t := by unfold pt; field_simp
  have hF : 0 < fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t := by
    unfold fedge
    exact mul_pos (mul_pos (pow_pos hp0 2) (Real.exp_pos _)) (by positivity)
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => hA03 T (hAA hT)
  have h3 := three_card_A_eq E0 hE2 hA3 (fun T hT => hA0E T (hAA hT)) hinv.1
  obtain ⟨hAlo, hAhi⟩ := card_A_near h3 hU hcl.1
  have ha1 : (1 - δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t *
      (pt E0.card t * E0.card / 3) ≤ (S.A.card : ℝ) := by
    rw [hpE]; linarith
  have ha2 : (S.A.card : ℝ) ≤ (1 + δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t *
      (pt E0.card t * E0.card / 3) := by
    rw [hpE]; linarith
  have hXu : ∀ w ∈ Yv E0 v U S, |((Xe S {v, w}).card : ℝ) -
      fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t| ≤
        δ * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t := fun w hw =>
    hcl.1 _ (mem_filter.1 hw).2
  have hX1 : (1 - δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t *
      ((Yv E0 v U S).card : ℝ) ≤ ∑ w ∈ Yv E0 v U S, ((Xe S {v, w}).card : ℝ) := by
    have : ∑ _w ∈ Yv E0 v U S, (1 - δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t ≤
        ∑ w ∈ Yv E0 v U S, ((Xe S {v, w}).card : ℝ) :=
      sum_le_sum fun w hw => by linarith [(abs_le.1 (hXu w hw)).1]
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hX2 : ∑ w ∈ Yv E0 v U S, ((Xe S {v, w}).card : ℝ) ≤
      (1 + δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t *
        ((Yv E0 v U S).card : ℝ) := by
    have : ∑ w ∈ Yv E0 v U S, ((Xe S {v, w}).card : ℝ) ≤
        ∑ _w ∈ Yv E0 v U S, (1 + δ) * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t :=
      sum_le_sum fun w hw => by linarith [(abs_le.1 (hXu w hw)).2]
    rw [sum_const, nsmul_eq_mul] at this
    linarith
  have hyu : ((Yv E0 v U S).card : ℝ) ≤ U.card := by exact_mod_cast card_filter_le _ _
  have hsumY := sum_Yv_drop ((Icc 4 g).biUnion Jf) hE2 v U S
  have hterm : ∀ (s : ℝ) (T : Finset V), statY E0 v U e0 s (t + 1)
      (stepT ((Icc 4 g).biUnion Jf) S T) - statY E0 v U e0 s t S =
        -s * (((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT ((Icc 4 g).biUnion Jf) S T)).card) +
          (s * (3 * U.card / E0.card) -
            (e0 / pt E0.card ((t + 1 : ℕ) : ℝ) ^ 2 - e0 / pt E0.card t ^ 2)) := by
    intro s T
    unfold statY
    rw [hqp]
    ring
  have key := ext1_core S.A
    (fun T => ((Yv E0 v U S).card : ℝ) - (Yv E0 v U (stepT ((Icc 4 g).biUnion Jf) S T)).card)
    hF hδ0 hδ hE (Nat.cast_nonneg _) hpmin hq hqp hp1 hdel hX1 hX2 ha1 ha2 hYb hyu
    (Nat.cast_nonneg _) hsumY (fun T _ => Yv_drop_nonneg _ hE2 v U S T)
    (fun T hT => card_Yv_drop_le _ hE2 v U S (hA3 T hT)) rfl
  refine ⟨by exact_mod_cast key.1, fun s hs => ?_, fun s hs => ?_, fun s hs T hT => ?_⟩
  · rw [sum_congr rfl fun T _ => hterm s T]; exact key.2.1 s hs
  · rw [sum_congr rfl fun T _ => congrArg abs (hterm s T)]; exact key.2.2.1 s hs
  · rw [hterm s T]; exact key.2.2.2 s hs T hT

/-- **Prop. 8.10(1), probabilistic core.** On the conclusion of Theorem 8.4 with accuracy
`δ ≤ 1/4`, if `8δ|U| ≤ e₀` and `||Y(0)| − |U|| ≤ e₀/2`, then `||Y(t)| − p(t)|U|| ≤ e₀/p(t)²` for every
`t` with `3t ≤ (1 − p_min)|E|`, except with probability `2(L + 1) exp(−λ²/(4C(λ + 2Ls)))`. -/
theorem ext1_whp (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) {g L : ℕ}
    {δ h pmin e0 : ℝ} (v : V) (U : Finset V)
    (hE2 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card)
    (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hL : 0 < L) (hpmin : 0 < pmin) (hδ0 : 0 ≤ δ)
    (hδ : δ ≤ 1 / 4) (hdel : 8 * δ * U.card ≤ e0) (he0 : 0 < e0)
    (hLt : (1 - pmin) * E0.card ≤ 3 * L)
    (hinit : |((Yv E0 v U ⟨∅, A0⟩).card : ℝ) - U.card| ≤ e0 / 2) :
    pProb (unifP L A0.card.factorial) (fun ω => Concl84 Jf E0 A0 g δ h ω ∧
        ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - pmin) * E0.card ∧
          e0 / pt E0.card t ^ 2 <
            |((Yv E0 v U (run ((Icc 4 g).biUnion Jf) A0 t ω)).card : ℝ) - pt E0.card t * U.card|) ≤
      ((L : ℝ) + 1) * (2 * Real.exp (-((e0 / 2) ^ 2 / (2 * (2 * CbY E0.card pmin U.card e0) *
        (e0 / 2 + 2 * ((L : ℝ) * sbY E0.card pmin U.card e0)))))) := by
  classical
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set M := A0.card.factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hM
  have hE : (0 : ℝ) < E0.card := by exact_mod_cast hE0
  have hu : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hCb : 0 < CbY E0.card pmin U.card e0 := by unfold CbY; positivity
  have hsb : 0 < sbY E0.card pmin U.card e0 := by unfold sbY; positivity
  set G := GoodY Jf E0 A0 g δ h pmin e0 v U with hGdef
  set Bad : Bool → ℕ → (Fin L → Fin M) → Prop := fun b τ ω =>
    (∀ i < τ, G i (run 𝔍 A0 i ω)) ∧ 0 < statY E0 v U e0 (sgn b) τ (run 𝔍 A0 τ ω) with hBad
  have hone : ∀ b ∈ (univ : Finset Bool), ∀ τ ≤ L, pProb (unifP L M) (Bad b τ) ≤
      Real.exp (-((e0 / 2) ^ 2 / (2 * (2 * CbY E0.card pmin U.card e0) *
        (e0 / 2 + 2 * ((L : ℝ) * sbY E0.card pmin U.card e0))))) := by
    intro b _ τ hτ
    have hs := sgn_cases b
    refine gen_exit 𝔍 A0 hL G (statY E0 v U e0 (sgn b)) hCb hsb (by positivity)
      (fun i S hS => (ext1_state Jf E0 A0 v U hE2 hA03 hA0E hE0 hA0 hpmin hδ0 hδ hdel hS).1)
      (fun i S hS => (ext1_state Jf E0 A0 v U hE2 hA03 hA0E hE0 hA0 hpmin hδ0 hδ hdel hS).2.1 _ hs)
      (fun i S hS => (ext1_state Jf E0 A0 v U hE2 hA03 hA0E hE0 hA0 hpmin hδ0 hδ hdel hS).2.2.1 _ hs)
      (fun i S hS => (ext1_state Jf E0 A0 v U hE2 hA03 hA0E hE0 hA0 hpmin hδ0 hδ hdel hS).2.2.2 _ hs)
      ?_ hτ
    unfold statY
    rw [pt_zero hE.ne', one_pow, div_one]
    rcases hs with h1 | h1 <;> rw [h1] <;> rw [abs_le] at hinit <;> linarith
  have hsub : ∀ ω : Fin L → Fin M, (Concl84 Jf E0 A0 g δ h ω ∧
      ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - pmin) * E0.card ∧
        e0 / pt E0.card t ^ 2 <
          |((Yv E0 v U (run 𝔍 A0 t ω)).card : ℝ) - pt E0.card t * U.card|) →
      ∃ τ ∈ range (L + 1), ∃ b ∈ (univ : Finset Bool), Bad b τ ω := by
    rintro ω ⟨hC, hex⟩
    let τ := Nat.find hex
    have hτ := Nat.find_spec hex
    have hmin : ∀ i < τ, ¬ (3 * (i : ℝ) ≤ (1 - pmin) * E0.card ∧
        e0 / pt E0.card i ^ 2 <
          |((Yv E0 v U (run 𝔍 A0 i ω)).card : ℝ) - pt E0.card i * U.card|) :=
      fun i hi => Nat.find_min hex hi
    have hτL : τ ≤ L := by
      have h1 : 3 * (τ : ℝ) ≤ 3 * L := hτ.1.trans hLt
      have : (τ : ℝ) ≤ L := by linarith
      exact_mod_cast this
    have hgood : ∀ i < τ, G i (run 𝔍 A0 i ω) := by
      intro i hi
      have hiL : i ≤ L := by omega
      have hi3 : 3 * ((i : ℝ) + 1) ≤ (1 - pmin) * E0.card := by
        have : ((i : ℝ) + 1) ≤ τ := by exact_mod_cast hi
        linarith [hτ.1]
      refine ⟨hC.2 i hiL, card_uncov_run 𝔍 A0 E0 hA03 hA0E hJ2 ω i
        ⟨hiL, fun s hs => card_pos.2 (hC.1 s (by omega))⟩, inv_run 𝔍 A0 hJ2 ω i,
        run_A_subset 𝔍 A0 ω i, hi3, ?_⟩
      by_contra hc
      exact hmin i hi ⟨by linarith, lt_of_not_ge hc⟩
    refine ⟨τ, mem_range.2 (by omega), ?_⟩
    have h2 := hτ.2
    rcases lt_abs.1 h2 with h3 | h3
    · refine ⟨true, mem_univ _, hgood, ?_⟩
      unfold statY; simp only [sgn, if_true]; linarith
    · refine ⟨false, mem_univ _, hgood, ?_⟩
      unfold statY; simp only [sgn]; norm_num; linarith
  refine (pProb_mono hP hsub).trans ?_
  have := exit_union' hM (univ : Finset Bool) Bad _ hone
  rw [sum_const, card_univ, Fintype.card_bool, nsmul_eq_mul] at this
  push_cast at this
  exact this

end KSSS.Process
