/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810Q

/-!
# §8.4, Prop. 8.10(2): the exit lemma and the trajectory `p^m e^{−qρ}`

* **`genQ_exit`**: Freedman's inequality at a fixed exit time `τ` for a statistic that is frozen
  when the good event fails or when an edge of `Q` is covered (issue 47);
* `rho_mono`, `rho_le`: `ρ` is nondecreasing on `t ≥ 0` and `ρ(t) ≤ g²C` on `[0, E0/3]`;
* `prod_step_arith`: `|(1 − α)^m e^{−qy} − (1 − mα − qy)| ≤ (mα + qy)²`;
* **`phiQ_step`**: for `φ(t) = p(t)^m e^{−qρ(t)}`,
  `|φ(t+1) − φ(t)(1 − 3m/(E0 p(t)) − qρ'(t))| ≤ φ(t)((3m/(E0 p) + q(ρ' + D₂))² + qD₂)` with
  `D₂ = g⁴C/E0²`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-! ### The exit lemma -/

/-- Activity: the good event before the step, the step is before `τ`, and `Q` is still
uncovered after the step. -/
def condQ (Good : ℕ → PState V → Prop) (τ : ℕ) (Q E0 : Finset (Finset V)) (i : ℕ)
    (S S' : PState V) : Prop :=
  Good i S ∧ i < τ ∧ Q ⊆ uncov E0 S'

/-- **Exit of a statistic frozen by a good event and by the covering of `Q`, at time `τ`.** -/
theorem genQ_exit (𝔍 : Finset (Finset (Finset V))) (A0 E0 Q : Finset (Finset V)) {L : ℕ}
    (hL : 0 < L) (Good : ℕ → PState V → Prop) (stat : ℕ → PState V → ℝ) {Cb sb lam : ℝ}
    (hCb : 0 < Cb) (hsb : 0 < sb) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S → 0 < S.A.card)
    (hdrift : ∀ i S, Good i S → ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 S T)),
      (stat (i + 1) (stepT 𝔍 S T) - stat i S) ≤ 0)
    (hvar : ∀ i S, Good i S → ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 S T)),
      |stat (i + 1) (stepT 𝔍 S T) - stat i S| ≤ sb * S.A.card)
    (hinc : ∀ i S, Good i S → ∀ T ∈ S.A, Q ⊆ uncov E0 (stepT 𝔍 S T) →
      |stat (i + 1) (stepT 𝔍 S T) - stat i S| ≤ Cb)
    (hinit : stat 0 ⟨∅, A0⟩ ≤ -lam) {τ : ℕ} (hτ : τ ≤ L) :
    pProb (unifP L A0.card.factorial)
        (fun ω => (∀ i < τ, Good i (run 𝔍 A0 i ω)) ∧ Q ⊆ uncov E0 (run 𝔍 A0 τ ω) ∧
          0 < stat τ (run 𝔍 A0 τ ω)) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * Cb) * (lam + 2 * ((L : ℝ) * sb))))) := by
  classical
  have hP := isPMF_unifP (L := L) (Nat.factorial_pos A0.card)
  set cond := condQ Good τ Q E0 with hcond
  have hsum : ∀ (i : ℕ) (S : PState V), Good i S → i < τ →
      ∑ T ∈ S.A, actInc stat cond i S (stepT 𝔍 S T) =
        ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 S T)),
          (stat (i + 1) (stepT 𝔍 S T) - stat i S) := by
    intro i S hG hi
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    unfold actInc
    by_cases hQ : Q ⊆ uncov E0 (stepT 𝔍 S T)
    · rw [if_pos (show cond i S (stepT 𝔍 S T) from ⟨hG, hi, hQ⟩), if_pos hQ]
    · rw [if_neg (fun h => hQ h.2.2), if_neg hQ]
  have hsumabs : ∀ (i : ℕ) (S : PState V), Good i S → i < τ →
      ∑ T ∈ S.A, |actInc stat cond i S (stepT 𝔍 S T)| =
        ∑ T ∈ S.A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 S T)),
          |stat (i + 1) (stepT 𝔍 S T) - stat i S| := by
    intro i S hG hi
    rw [sum_filter]
    refine sum_congr rfl fun T _ => ?_
    unfold actInc
    by_cases hQ : Q ⊆ uncov E0 (stepT 𝔍 S T)
    · rw [if_pos (show cond i S (stepT 𝔍 S T) from ⟨hG, hi, hQ⟩), if_pos hQ]
    · rw [if_neg (fun h => hQ h.2.2), if_neg hQ, abs_zero]
  have hzero : ∀ (i : ℕ) (S S' : PState V), ¬ (Good i S ∧ i < τ) →
      actInc stat cond i S S' = 0 := by
    intro i S S' h
    unfold actInc
    rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  have hF := frozen_freedman 𝔍 A0 hL stat cond hCb hsb hlam
    (fun i S S' h => hGood i S h.1)
    (fun i ω _ => by
      by_cases hc : Good i (run 𝔍 A0 i ω) ∧ (i : ℕ) < τ
      · rw [hsum i _ hc.1 hc.2]; exact hdrift i _ hc.1
      · exact le_of_eq (sum_eq_zero fun T _ => hzero i _ _ hc))
    (fun i ω hpos => by
      have hA : (0 : ℝ) < (run 𝔍 A0 i ω).A.card := by exact_mod_cast hpos
      by_cases hc : Good i (run 𝔍 A0 i ω) ∧ (i : ℕ) < τ
      · rw [hsumabs i _ hc.1 hc.2]
        have h := hvar i _ hc.1
        calc 1 / ((run 𝔍 A0 i ω).A.card : ℝ) *
              ∑ T ∈ (run 𝔍 A0 i ω).A.filter (fun T => Q ⊆ uncov E0 (stepT 𝔍 (run 𝔍 A0 i ω) T)),
                |stat (i + 1) (stepT 𝔍 (run 𝔍 A0 i ω) T) - stat i (run 𝔍 A0 i ω)|
            ≤ 1 / ((run 𝔍 A0 i ω).A.card : ℝ) * (sb * (run 𝔍 A0 i ω).A.card) :=
              mul_le_mul_of_nonneg_left h (by positivity)
          _ = sb := by field_simp
      · have : ∑ T ∈ (run 𝔍 A0 i ω).A, |actInc stat cond i (run 𝔍 A0 i ω)
            (stepT 𝔍 (run 𝔍 A0 i ω) T)| = 0 :=
          sum_eq_zero fun T _ => by rw [hzero i _ _ hc, abs_zero]
        rw [this, mul_zero]; exact hsb.le)
    (fun i ω T hT => by
      unfold actInc
      split_ifs with hc
      · exact hinc i _ hc.1 T hT hc.2.2
      · rw [abs_zero]; exact hCb.le)
  refine le_trans (pProb_mono hP fun ω hω => ?_) hF
  obtain ⟨hgood, hQτ, hpos⟩ := hω
  rw [frozenY_stopped 𝔍 A0 stat cond hτ ω
      (fun i hi => ⟨hgood i hi, hi, (uncov_anti 𝔍 A0 E0 ω (by omega : i + 1 ≤ τ)).trans' hQτ⟩)
      (fun i hi h => by have := h.2.1; omega), frozenY_zero]
  linarith

/-! ### The trajectory -/

/-- `φ(t) = p(t)^m e^{−qρ(t)}`. -/
noncomputable def phiQ (g m : ℕ) (q E0 A0 : ℝ) (J : ℕ → ℝ) (t : ℝ) : ℝ :=
  pt E0 t ^ m * Real.exp (-(q * rho g A0 J t))

variable {g : ℕ} {E0 A0 : ℝ} {J : ℕ → ℝ}

theorem rho_mono (hA : 0 < A0) (hJ : ∀ j ∈ Icc 4 g, 0 ≤ J j) {s s' : ℝ} (hs : 0 ≤ s)
    (hss : s ≤ s') : rho g A0 J s ≤ rho g A0 J s' := by
  unfold rho
  refine sum_le_sum fun j hj => ?_
  have hj4 := (mem_Icc.1 hj).1
  have h2 : (0 : ℝ) ≤ (j : ℝ) - 2 := by
    have : (4 : ℝ) ≤ j := by exact_mod_cast hj4
    linarith
  have hp := pow_le_pow_left₀ hs hss (j - 3)
  have hA' : 0 < A0 ^ (j - 2) := pow_pos hA _
  gcongr
  exact hJ j hj

theorem rho_nonneg' (hA : 0 < A0) (hJ : ∀ j ∈ Icc 4 g, 0 ≤ J j) {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ rho g A0 J s := by
  have h := rho_mono (g := g) hA hJ le_rfl hs
  have h0 : rho g A0 J 0 = 0 := by
    unfold rho
    refine sum_eq_zero fun j hj => ?_
    have hj4 := (mem_Icc.1 hj).1
    rw [zero_pow (by omega)]; ring
  linarith

/-- `ρ(t) ≤ g²C` on `[0, E0/3]`. -/
theorem rho_le (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {t : ℝ} (ht : 0 ≤ t) (htE : 3 * t ≤ E0) : rho g A0 J t ≤ (g : ℝ) ^ 2 * C := by
  unfold rho
  have hterm : ∀ j ∈ Icc 4 g, ((j : ℝ) - 2) * t ^ (j - 3) * J j / A0 ^ (j - 2) ≤ (g : ℝ) * C := by
    intro j hj
    obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
    have hjr : (j : ℝ) ≤ g := by exact_mod_cast hjg
    have h2 : (0 : ℝ) ≤ (j : ℝ) - 2 := by
      have : (4 : ℝ) ≤ j := by exact_mod_cast hj4
      linarith
    have htE' : t ^ (j - 3) ≤ E0 ^ (j - 3) := pow_le_pow_left₀ ht (by linarith) _
    have hA' : 0 < A0 ^ (j - 2) := pow_pos hA _
    have hE' : 0 < E0 ^ (j - 3) := pow_pos hE _
    have hJj := hJ j hj
    have k1 : t ^ (j - 3) * J j ≤ E0 ^ (j - 3) * (C * A0 ^ (j - 2) / E0 ^ (j - 3)) :=
      mul_le_mul htE' hJj (hJ0 j hj) hE'.le
    have k2 : E0 ^ (j - 3) * (C * A0 ^ (j - 2) / E0 ^ (j - 3)) = C * A0 ^ (j - 2) := by
      field_simp
    rw [div_le_iff₀ hA']
    calc ((j : ℝ) - 2) * t ^ (j - 3) * J j = ((j : ℝ) - 2) * (t ^ (j - 3) * J j) := by ring
      _ ≤ ((j : ℝ) - 2) * (C * A0 ^ (j - 2)) :=
          mul_le_mul_of_nonneg_left (k1.trans (le_of_eq k2)) h2
      _ ≤ (g : ℝ) * (C * A0 ^ (j - 2)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg hC hA'.le)
      _ = (g : ℝ) * C * A0 ^ (j - 2) := by ring
  calc ∑ j ∈ Icc 4 g, ((j : ℝ) - 2) * t ^ (j - 3) * J j / A0 ^ (j - 2)
      ≤ ∑ _j ∈ Icc 4 g, (g : ℝ) * C := sum_le_sum hterm
    _ = ((Icc 4 g).card : ℝ) * ((g : ℝ) * C) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (g : ℝ) * ((g : ℝ) * C) := by
        have : (Icc 4 g).card ≤ g := by rw [Nat.card_Icc]; omega
        have h' : ((Icc 4 g).card : ℝ) ≤ g := by exact_mod_cast this
        exact mul_le_mul_of_nonneg_right h' (mul_nonneg (Nat.cast_nonneg _) hC)
    _ = (g : ℝ) ^ 2 * C := by ring

/-- `e^{−z} ∈ [1 − z, 1 − z + z²]` for `z ≥ 0`. -/
theorem exp_neg_bounds {z : ℝ} (hz : 0 ≤ z) :
    1 - z ≤ Real.exp (-z) ∧ Real.exp (-z) ≤ 1 - z + z ^ 2 := by
  refine ⟨by linarith [Real.add_one_le_exp (-z)], ?_⟩
  have h1 : 1 + z ≤ Real.exp z := by linarith [Real.add_one_le_exp z]
  have h2 : Real.exp (-z) = 1 / Real.exp z := by rw [Real.exp_neg, one_div]
  rw [h2, div_le_iff₀ (Real.exp_pos z)]
  have h3 : 0 ≤ 1 - z + z ^ 2 := by nlinarith
  calc (1 : ℝ) ≤ (1 - z + z ^ 2) * (1 + z) := by nlinarith [pow_nonneg hz 3]
    _ ≤ (1 - z + z ^ 2) * Real.exp z := mul_le_mul_of_nonneg_left h1 h3

/-- `(1 − α)^m ∈ [1 − mα, 1 − mα + (mα)²]` for `0 ≤ α ≤ 1`. -/
theorem pow_one_sub_bounds {α : ℝ} (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (m : ℕ) :
    1 - m * α ≤ (1 - α) ^ m ∧ (1 - α) ^ m ≤ 1 - m * α + (m * α) ^ 2 := by
  constructor
  · have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -α by linarith) m
    rw [mul_neg, show (1 : ℝ) + -α = 1 - α by ring] at h
    linarith
  · have h1 : 1 - α ≤ Real.exp (-α) := by linarith [Real.add_one_le_exp (-α)]
    have h2 : (1 - α) ^ m ≤ Real.exp (-α) ^ m := pow_le_pow_left₀ (by linarith) h1 m
    rw [← Real.exp_nat_mul, show (m : ℝ) * -α = -(m * α) by ring] at h2
    exact h2.trans (exp_neg_bounds (by positivity)).2

/-- `|(1 − α)^m e^{−qy} − (1 − mα − qy)| ≤ (mα + qy)²`. -/
theorem prod_step_arith {α q y : ℝ} (ha0 : 0 ≤ α) (ha1 : α ≤ 1) (hq : 0 ≤ q) (hy : 0 ≤ y) (m : ℕ) :
    |(1 - α) ^ m * Real.exp (-(q * y)) - (1 - m * α - q * y)| ≤ (m * α + q * y) ^ 2 := by
  obtain ⟨u1l, u1h⟩ := pow_one_sub_bounds ha0 ha1 m
  obtain ⟨u2l, u2h⟩ := exp_neg_bounds (mul_nonneg hq hy)
  set u1 := (1 - α) ^ m
  set u2 := Real.exp (-(q * y))
  have hu1 : u1 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hu2 : u2 ≤ 1 := by
    rw [Real.exp_le_one_iff]; nlinarith [mul_nonneg hq hy]
  have hu10 : 0 ≤ u1 := pow_nonneg (by linarith) _
  have hu20 : 0 ≤ u2 := (Real.exp_pos _).le
  set a := (m : ℝ) * α
  set b := q * y
  have ha : 0 ≤ a := by positivity
  have hb : 0 ≤ b := by positivity
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.2 hu1) (sub_nonneg.2 hu2), mul_nonneg ha hb]
  · have k : (1 - u1) * (1 - u2) ≤ a * b :=
      mul_le_mul (by linarith) (by linarith) (by linarith) ha
    nlinarith [mul_nonneg ha hb]

/-- **The step of `φ = p^m e^{−qρ}`.** -/
theorem phiQ_step (hE : 0 < E0) (hA : 0 < A0) {C : ℝ} (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    (m : ℕ) {q : ℝ} (hq : 0 ≤ q) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) ≤ E0) :
    |phiQ g m q E0 A0 J (t + 1) - phiQ g m q E0 A0 J t *
        (1 - m * (3 / (E0 * pt E0 t)) - q * rhoD g A0 J t)| ≤
      phiQ g m q E0 A0 J t * ((m * (3 / (E0 * pt E0 t)) +
        q * (rhoD g A0 J t + (g : ℝ) ^ 4 * C / E0 ^ 2)) ^ 2 + q * ((g : ℝ) ^ 4 * C / E0 ^ 2)) := by
  set D2 := (g : ℝ) ^ 4 * C / E0 ^ 2 with hD2
  have hD20 : 0 ≤ D2 := by positivity
  have hp0 : 0 < pt E0 t := by unfold pt; rw [lt_div_iff₀ hE]; linarith
  set α := 3 / (E0 * pt E0 t) with hα
  have hEp : E0 * pt E0 t = E0 - 3 * t := by unfold pt; field_simp
  have ha0 : 0 ≤ α := by positivity
  have ha1 : α ≤ 1 := by
    rw [hα, div_le_one (by positivity), hEp]; linarith
  have hp1 : pt E0 (t + 1) = pt E0 t * (1 - α) := by
    have h1 : E0 - 3 * t ≠ 0 := by linarith
    have h2 : E0 ≠ 0 := hE.ne'
    rw [hα, hEp]; unfold pt; field_simp; ring
  -- the increment of `ρ`
  set y := rho g A0 J (t + 1) - rho g A0 J t with hy
  have hy0 : 0 ≤ y := by rw [hy]; linarith [rho_mono (g := g) hA hJ0 ht (by linarith : t ≤ t + 1)]
  have hTay : |rho g A0 J (t + 1) - rho g A0 J t - rhoD g A0 J t| ≤ D2 :=
    taylor_step (fun s _ => hasDerivAt_rho s) (fun s _ => hasDerivAt_rhoD s) (fun s hs => by
      have hs0 : 0 ≤ s := le_trans ht hs.1
      rw [abs_of_nonneg (rhoDD_nonneg hA hJ0 hs0)]
      exact rhoDD_le hE hA hC hJ0 hJ hs0 (by linarith [hs.2]))
  have hyr := abs_le.1 hTay
  have hr0 : 0 ≤ rhoD g A0 J t := rhoD_nonneg hA hJ0 ht
  -- the product form
  have hphi1 : phiQ g m q E0 A0 J (t + 1) =
      phiQ g m q E0 A0 J t * ((1 - α) ^ m * Real.exp (-(q * y))) := by
    unfold phiQ
    rw [hp1, mul_pow, hy, show -(q * rho g A0 J (t + 1)) = -(q * rho g A0 J t) +
      -(q * (rho g A0 J (t + 1) - rho g A0 J t)) by ring, Real.exp_add]
    ring
  have hphi0 : 0 ≤ phiQ g m q E0 A0 J t := by unfold phiQ; positivity
  have hkey := prod_step_arith ha0 ha1 hq hy0 m
  rw [hphi1, ← mul_sub, abs_mul, abs_of_nonneg hphi0]
  refine mul_le_mul_of_nonneg_left ?_ hphi0
  have hyup : y ≤ rhoD g A0 J t + D2 := by linarith [hyr.2]
  have e1 : (1 - α) ^ m * Real.exp (-(q * y)) - (1 - m * α - q * rhoD g A0 J t) =
      ((1 - α) ^ m * Real.exp (-(q * y)) - (1 - m * α - q * y)) - q * (y - rhoD g A0 J t) := by ring
  rw [e1]
  have h1 : |q * (y - rhoD g A0 J t)| ≤ q * D2 := by
    rw [abs_mul, abs_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (by rw [abs_le]; constructor <;> linarith) hq
  have h2 : (m * α + q * y) ^ 2 ≤ (m * α + q * (rhoD g A0 J t + D2)) ^ 2 := by
    have : m * α + q * y ≤ m * α + q * (rhoD g A0 J t + D2) := by
      have := mul_le_mul_of_nonneg_left hyup hq; linarith
    exact pow_le_pow_left₀ (by positivity) this 2
  calc _ ≤ |(1 - α) ^ m * Real.exp (-(q * y)) - (1 - m * α - q * y)| + |q * (y - rhoD g A0 J t)| :=
        abs_sub _ _
    _ ≤ _ := by linarith

end KSSS.Process
