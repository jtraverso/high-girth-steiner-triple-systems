/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessDriftState
public import KSSS.TrajectoryCompare

/-!
# §8, condition (A) with the trajectories plugged in

`edge_drift` and `cfg_drift` (`ProcessDriftState`) were proved for abstract reals `f, e, F_threat, …`
satisfying a list of comparison inequalities. Here the reals are the trajectories of
Definition 8.2 (`fedge`, `fthreat`, `fjc`) and the error thresholds `eedge`, `ejc`, and every
comparison inequality is derived (`TrajectoryCompare`) from goodness `0 ≤ J_j ≤ C A0^{j−2}/E0^{j−3}`
and explicit relations between `E0, A0, ε, p_min, B` (the paper's "`β` small, `B` large, `n` large").

* `fjc_step_unified`: Step 2 for `f_{j,c}` in the form used by `cfg_drift` (both `c = 0` and `c ≥ 1`);
* **`edge_drift_traj`**: condition (A) for `X_e^±`;
* **`cfg_drift_traj`**: condition (A) for `X_{T,j,c}^±`.

The constants: `r0 = e^{−g²C}` (`rlow`), `K1 = 2^g g C` (`Kone`), `f_threat ≤ (3 + g³C/3) f_edge`
(`Kthr`), the Taylor constants `Kedge`, `Ktay`, and `Bcfg` (the lower bound for `B − 2(j−4−c)`).
-/

@[expose] public section

namespace KSSS.Process

open Finset KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-! ### Constants -/

/-- `r0 = e^{−g²C}`, the lower bound for `e^{−ρ}` (`ρ ≤ g²C`). -/
noncomputable def rlow (g : ℕ) (C : ℝ) : ℝ := Real.exp (-((g : ℝ) ^ 2 * C))

/-- `K1 = 2^g g C`: `f_{j,c} ≤ K1 (A0/E0)^m p^{3m}`. -/
noncomputable def Kone (g : ℕ) (C : ℝ) : ℝ := 2 ^ g * (g : ℝ) * C

/-- `f_threat ≤ Kthr f_edge`. -/
noncomputable def Kthr (g : ℕ) (C : ℝ) : ℝ := 3 + (g : ℝ) ^ 3 * C / 3

/-- The Taylor constant of `f_edge` (`fedge_step`). -/
noncomputable def Kedge (g : ℕ) (C : ℝ) : ℝ :=
  ((g : ℝ) ^ 3 * C) ^ 2 + 12 * ((g : ℝ) ^ 3 * C) + 18 + (g : ℝ) ^ 4 * C

/-- The Taylor constant of `f_{j,c}` (`fjc_step`). -/
noncomputable def Ktay (g : ℕ) (C : ℝ) (j c : ℕ) : ℝ :=
  ((j - 3).choose c : ℝ) * ((j : ℝ) - 2) * C *
      (((c : ℝ) ^ 2 + 2 * ((j - 3 - c : ℕ) : ℝ) * c * (9 + (g : ℝ) ^ 3 * C) +
        ((j - 3 - c : ℕ) : ℝ) ^ 2 * (9 + (g : ℝ) ^ 3 * C) ^ 2 +
        ((j - 3 - c : ℕ) : ℝ) * (27 + (g : ℝ) ^ 4 * C)))

/-- The lower bound for the effective constant `B − 2(j−4−c)` of the configuration statistics
(`K` is the threat deviation in units of `e_edge`). -/
noncomputable def Bcfg (g : ℕ) (C K : ℝ) (j c : ℕ) : ℝ :=
  4 * (((j - 2 - c : ℕ) : ℝ) * (1 / (3 * rlow g C)) + ((j - 3 - c : ℕ) : ℝ) * Kthr g C +
    (((j - 3 - c : ℕ) : ℝ) * K + 1) * (Kone g C / (3 * rlow g C) + 1 / 2) +
    2 * (((j - 2 - c : ℕ) : ℝ) * (Kone g C / (9 * rlow g C ^ 2)) +
      ((j - 3 - c : ℕ) : ℝ) * Kthr g C * (Kone g C / (3 * rlow g C))) +
    Ktay g C j c + 1)

/-! ### More plain-variable inequalities -/

/-- The hypothesis `hk3` of `cfg_drift`. -/
theorem ratio_k3 {D f Fth e K K' : ℝ} (hf2 : 2 ≤ f) (hef : 2 * e ≤ f) (hF : Fth ≤ K' * f)
    (hK : 0 ≤ K) (hD : 12 * (1 + K' + K / 2) ≤ D) :
    3 * (1 + Fth + K * e) ≤ D * f / 4 := by
  have h1 : K * e ≤ K * (f / 2) := mul_le_mul_of_nonneg_left (by linarith) hK
  have h2 := mul_le_mul_of_nonneg_right hD (show (0 : ℝ) ≤ f by linarith)
  linarith

/-- `3(1 + F_threat + K e_edge) ≤ |E(t)| e_edge` (used for the hypothesis `h4` of `cfg_drift`). -/
theorem ratio_X {P E0 eps K K' f Fth a : ℝ} {B : ℕ} (hP : 0 < P) (hP1 : P ≤ 1) (hE : 0 < E0)
    (hB : 1 ≤ B) (heps : 0 ≤ eps) (hK : 6 * K ≤ E0 * P) (hF : Fth ≤ K' * f) (hK' : 0 ≤ K')
    (hf : f ≤ 3 * a) (hEe : 6 + 18 * K' * a ≤ eps * E0) :
    3 * (1 + Fth + K * (eps / P ^ B)) ≤ E0 * P * (eps / P ^ B) := by
  have hPB : P ^ B ≤ P := pow_le_of_le_one hP.le hP1 (by omega)
  have hPB0 : 0 < P ^ B := by positivity
  have he0 : 0 ≤ eps / P ^ B := by positivity
  have h1 : eps * E0 ≤ E0 * P * (eps / P ^ B) := by
    rw [show E0 * P * (eps / P ^ B) = eps * E0 * P / P ^ B by ring, le_div_iff₀ hPB0]
    exact mul_le_mul_of_nonneg_left hPB (by positivity)
  have h2 : K' * f ≤ K' * (3 * a) := mul_le_mul_of_nonneg_left hf hK'
  have h3 : K * (eps / P ^ B) ≤ (E0 * P / 6) * (eps / P ^ B) :=
    mul_le_mul_of_nonneg_right (by linarith) he0
  linarith

/-- The hypothesis `h3` of `cfg_drift`. -/
theorem ratio_h3 {β K e f ey fy Wn Q0 : ℝ} (hβ : 0 ≤ β) (hK : 0 ≤ K) (hef : 2 * e ≤ f)
    (hey : 0 ≤ ey) (hfy0 : 0 ≤ fy) (hβW : β + Wn ≤ e) (hfy : e * fy ≤ Q0 * f * ey) :
    (β * (K * e + 1) + Wn) * (fy + ey) ≤ (β * K + 1) * (Q0 + 1 / 2) * f * ey := by
  have hβK : 0 ≤ β * K := mul_nonneg hβ hK
  have a1 : (β * K) * (e * fy) ≤ (β * K) * (Q0 * f * ey) := mul_le_mul_of_nonneg_left hfy hβK
  have a2 : (β * K) * (e * ey) ≤ (β * K) * (f / 2 * ey) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by linarith) hey) hβK
  have a3 : (β + Wn) * fy ≤ e * fy := mul_le_mul_of_nonneg_right hβW hfy0
  have a4 : (β + Wn) * ey ≤ e * ey := mul_le_mul_of_nonneg_right hβW hey
  have a5 : e * ey ≤ f / 2 * ey := mul_le_mul_of_nonneg_right (by linarith) hey
  nlinarith

/-- The hypothesis `h4` of `cfg_drift`. -/
theorem ratio_h4 {α β fz fy Fth D e f ey K K' Qz Q0 : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hfz0 : 0 ≤ fz) (hfy0 : 0 ≤ fy) (hFth0 : 0 ≤ Fth) (hD : 0 ≤ D) (he0 : 0 ≤ e)
    (hX : 3 * (1 + Fth + K * e) ≤ D * e) (hF : Fth ≤ K' * f)
    (hz : e * fz ≤ Qz * f ^ 2 * ey) (hy : e * fy ≤ Q0 * f * ey) :
    (α * fz + β * fy * Fth) * (D * e + 3 * (1 + Fth + K * e)) ≤
      2 * (α * Qz + β * K' * Q0) * D * f ^ 2 * ey := by
  have hS : 0 ≤ α * fz + β * fy * Fth := by positivity
  have h1 : (α * fz + β * fy * Fth) * (D * e + 3 * (1 + Fth + K * e)) ≤
      (α * fz + β * fy * Fth) * (2 * D * e) := mul_le_mul_of_nonneg_left (by linarith) hS
  have hQ0 : 0 ≤ Q0 * f * ey := le_trans (mul_nonneg he0 hfy0) hy
  have h2 : (α * fz + β * fy * Fth) * e ≤ α * (Qz * f ^ 2 * ey) + β * (K' * f) * (Q0 * f * ey) := by
    have b1 : α * (e * fz) ≤ α * (Qz * f ^ 2 * ey) := mul_le_mul_of_nonneg_left hz hα
    have b2 : (β * Fth) * (e * fy) ≤ (β * Fth) * (Q0 * f * ey) :=
      mul_le_mul_of_nonneg_left hy (mul_nonneg hβ hFth0)
    have b3 : β * Fth * (Q0 * f * ey) ≤ β * (K' * f) * (Q0 * f * ey) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF hβ) hQ0
    nlinarith
  have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * D by linarith)
  nlinarith

/-! ### Step 2 for `f_{j,c}` in the form used by `cfg_drift` -/

theorem fjc_step_unified {g : ℕ} {E0 A0 C : ℝ} {J : ℕ → ℝ} (hE : 0 < E0) (hA : 0 < A0)
    (hC : 0 ≤ C) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j)
    (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    {j c : ℕ} (hcj : c + 4 ≤ j) (hjg : j ≤ g) {t : ℝ} (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) :
    |fjc g E0 A0 J j c (t + 1) - fjc g E0 A0 J j c t -
      3 * (((j - 2 - c : ℕ) : ℝ) * (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0) -
        ((j - 3 - c : ℕ) : ℝ) * fjc g E0 A0 J j c t * fthreat g E0 A0 J t) /
        (E0 * pt E0 t * fedge g E0 A0 J t)| ≤
      Ktay g C j c * (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2 := by
  have hP : 0 < pt E0 t := pt_pos hE (by linarith)
  have hf : 0 < fedge g E0 A0 J t := by rw [fedge_eq]; positivity
  have hq : A0 * qt g E0 A0 J t = E0 * pt E0 t * fedge g E0 A0 J t / 3 :=
    (A0_q_eq hE.ne' t).symm
  have key : ∀ X : ℝ, 3 * X / (E0 * pt E0 t * fedge g E0 A0 J t) =
      X / (A0 * qt g E0 A0 J t) := by
    intro X; rw [hq]; field_simp
  rw [key]
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · rw [if_neg (by norm_num), mul_zero, zero_sub]
    exact fjc0_step_paper hE hA hC hJ0 hJ (show 4 ≤ j by omega) hjg ht htE
  · rw [if_pos (show 1 ≤ c from hc)]
    exact fjc_step_paper hE hA hC hJ0 hJ hc hcj hjg ht htE

/-! ### Condition (A) with the trajectories -/

theorem Kthr_ge {g : ℕ} {C : ℝ} (hC : 0 ≤ C) : 3 ≤ Kthr g C := by
  unfold Kthr; have : 0 ≤ (g : ℝ) ^ 3 * C := by positivity
  linarith

theorem Kedge_ge {g : ℕ} {C : ℝ} (hC : 0 ≤ C) : 18 ≤ Kedge g C := by
  unfold Kedge
  have : 0 ≤ (g : ℝ) ^ 3 * C := by positivity
  have : 0 ≤ (g : ℝ) ^ 4 * C := by positivity
  nlinarith

theorem eedge_ge {B : ℕ} {eps E0 t : ℝ} (hE : 0 < E0) (ht : 0 ≤ t) (htE : 3 * t < E0)
    (heps : 0 ≤ eps) : eps ≤ eedge B eps E0 t := by
  have hP := pt_pos hE htE
  have hPB : pt E0 t ^ B ≤ 1 := pow_le_one₀ hP.le (pt_le_one hE ht)
  unfold eedge
  rw [le_div_iff₀ (by positivity)]
  exact mul_le_of_le_one_right heps hPB

/-- **Condition (A) for `X_e^±`, with trajectories.** -/
theorem edge_drift_traj (𝔍 : Finset (Finset (Finset V))) (S : PState V) {e : Finset V}
    (he2 : e.card = 2) (hS : ∀ T ∈ S.A, 2 ≤ T.card)
    {g B : ℕ} {E0 A0 C eps Pmin K t : ℝ} {J : ℕ → ℝ}
    (hE : 0 < E0) (hA : 0 < A0) (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) (hPm : 0 < Pmin) (hPP : Pmin ≤ pt E0 t)
    (heps : 1 ≤ eps) (hef : 2 * eps ≤ 3 * (A0 / E0) * rlow g C * Pmin ^ (B + 2))
    (hAE : 3 * Kedge g C * A0 ≤ eps * E0 ^ 2) (hD : 18 ≤ E0 * Pmin) (hK : 0 ≤ K)
    (hB : 26 * (Kthr g C - 1) + 6 * (K + 2) + 2 ≤ B)
    (hx : |((Xe S e).card : ℝ) - fedge g E0 A0 J t| ≤ eedge B eps E0 t)
    (hthr : ∀ T ∈ Xe S e,
      |((threats 𝔍 S T).card : ℝ) - fthreat g E0 A0 J t| ≤ K * eedge B eps E0 t)
    (ha : |3 * (S.A.card : ℝ) - E0 * pt E0 t * fedge g E0 A0 J t| ≤
      E0 * pt E0 t * eedge B eps E0 t) :
    ∑ Ts ∈ S.A \ Xe S e, ((((Xe (stepT 𝔍 S Ts) e).card : ℝ) - fedge g E0 A0 J (t + 1) -
        eedge B eps E0 (t + 1)) - (((Xe S e).card : ℝ) - fedge g E0 A0 J t - eedge B eps E0 t))
      ≤ 0 ∧
    ∑ Ts ∈ S.A \ Xe S e, ((-((Xe (stepT 𝔍 S Ts) e).card : ℝ) + fedge g E0 A0 J (t + 1) -
        eedge B eps E0 (t + 1)) - (-((Xe S e).card : ℝ) + fedge g E0 A0 J t - eedge B eps E0 t))
      ≤ 0 := by
  have ht3 : 3 * t < E0 := by linarith
  have hP : 0 < pt E0 t := pt_pos hE ht3
  have hP1 : pt E0 t ≤ 1 := pt_le_one hE ht
  have hP1' : 0 < pt E0 (t + 1) := pt_pos hE htE
  have hr0 : 0 < rlow g C := Real.exp_pos _
  have hrr : rlow g C ≤ Real.exp (-rho g A0 J t) := exp_neg_rho_ge hE hA hC hJ0 hJ ht ht3.le
  have hr1 : Real.exp (-rho g A0 J t) ≤ 1 := exp_neg_rho_le hA hJ0 ht
  have ha' : 0 < A0 / E0 := div_pos hA hE
  have hfe_eq := fedge_eq (g := g) (E0 := E0) (A0 := A0) (J := J) t
  have hee : eedge B eps E0 t = eps / pt E0 t ^ B := rfl
  have hKe := Kedge_ge (g := g) hC
  have h3a : 3 * (A0 / E0) ≤ eps * E0 := by
    rw [mul_div_assoc', div_le_iff₀ hE]
    nlinarith
  have he1 : 1 ≤ eedge B eps E0 t := le_trans heps (eedge_ge hE ht ht3 (by linarith))
  have hef' : 2 * eedge B eps E0 t ≤ fedge g E0 A0 J t := by
    rw [hee, hfe_eq]; exact ratio_ef ha' hPm hPP hrr hr0 hef
  have hthr_le : fthreat g E0 A0 J t ≤ Kthr g C * fedge g E0 A0 J t :=
    fthreat_le hE hA hC hJ0 hJ ht ht3
  have hge := fedge_le_fthreat hE hA hJ0 ht ht3.le
  have hdf : |fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t +
      3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) / (E0 * pt E0 t)| ≤
      3 * A0 * Kedge g C / E0 ^ 3 := by
    have e1 : fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t +
        3 * (fthreat g E0 A0 J t - fedge g E0 A0 J t) / (E0 * pt E0 t) =
        fedge g E0 A0 J (t + 1) - fedge g E0 A0 J t -
          (-3 / (E0 * pt E0 t) * (fthreat g E0 A0 J t - fedge g E0 A0 J t)) := by ring
    rw [e1]
    exact fedge_step hE hA hC hJ0 hJ ht htE
  have hR : E0 * pt E0 t * (3 * A0 * Kedge g C / E0 ^ 3) ≤ eedge B eps E0 t := by
    rw [hee]; exact ratio_Redge hA hP hP1 hE (by linarith) hAE
  have hfe : fedge g E0 A0 J t ≤ E0 * pt E0 t * eedge B eps E0 t := by
    rw [hee, hfe_eq]; exact ratio_fe ha' hP hP1 (Real.exp_pos _).le hr1 h3a
  have hde := eedge_step_ge hE (by linarith : (0 : ℝ) ≤ eps) B hP1'
  have hD' : 18 ≤ E0 * pt E0 t := le_trans hD (mul_le_mul_of_nonneg_left hPP hE.le)
  have hKt := Kthr_ge (g := g) hC
  exact edge_drift 𝔍 S he2 hS (f0 := fedge g E0 A0 J t) (f1 := fedge g E0 A0 J (t + 1))
    (e0 := eedge B eps E0 t) (e1 := eedge B eps E0 (t + 1)) (Fth := fthreat g E0 A0 J t)
    (D := E0 * pt E0 t) (R := 3 * A0 * Kedge g C / E0 ^ 3) (B := (B : ℝ)) (K := K)
    (K' := Kthr g C - 1) hx he1 hef' hthr ha hD' hge (by linarith) hdf hR hfe hde hB hK
    (by linarith)

set_option maxHeartbeats 1600000 in
/-- **Condition (A) for `X_{T,j,c}^±`, with trajectories** (`F = 𝔍_j`, `c + 4 ≤ j ≤ g`). The
state hypotheses: `|𝔛_{T,j,c}| = f_{j,c} ± e_{j,c}`, `|𝔛_{T,j,c−1}| = f_{j,c−1} ± e_{j,c−1}`,
`|𝒯_{T'}| = f_threat ± K e_edge` for all available `T'`, the redundancy terms bounded by `Wn`, `Zb`,
and `|3|𝒜| − |E(t)| f_edge| ≤ |E(t)| e_edge`. -/
theorem cfg_drift_traj (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {T : Finset V} (hTA : T ∈ S.A) {j c : ℕ} (hcj : c + 4 ≤ j)
    (hF : ∀ E ∈ F, E.card = j - 2)
    {g B : ℕ} {E0 A0 C eps Pmin K Wn Zb t : ℝ} {J : ℕ → ℝ}
    (hE : 0 < E0) (hA : 0 < A0) (hC : 0 ≤ C)
    (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j) (hJ : ∀ j ∈ Icc 4 g, J j ≤ C * A0 ^ (j - 2) / E0 ^ (j - 3))
    (hjg : j ≤ g) (ht : 0 ≤ t) (htE : 3 * (t + 1) < E0) (hPm : 0 < Pmin) (hPP : Pmin ≤ pt E0 t)
    (heps : 1 ≤ eps) (hef : 2 * eps ≤ 3 * (A0 / E0) * rlow g C * Pmin ^ (B + 2))
    (hAE : 3 * Kedge g C * A0 ≤ eps * E0 ^ 2) (hD : 12 * (1 + Kthr g C + K / 2) ≤ E0 * Pmin)
    (hEeps : 6 + 18 * Kthr g C * (A0 / E0) ≤ eps * E0)
    (hK : 0 ≤ K) (hWn0 : 0 ≤ Wn) (hWn : (g : ℝ) + Wn ≤ eps) (hZb0 : 0 ≤ Zb)
    (hZb : Zb ≤ 3 * rlow g C * eps * (A0 / E0) ^ (j - 3 - c))
    (hB1 : 2 * g ≤ B) (hB : Bcfg g C K j c ≤ ((B - 2 * (j - 4 - c) : ℕ) : ℝ))
    (hy : |((XT F S T c).card : ℝ) - fjc g E0 A0 J j c t| ≤ ejc B eps E0 A0 j c t)
    (hz : 1 ≤ c → |((XT F S T (c - 1)).card : ℝ) - fjc g E0 A0 J j (c - 1) t| ≤
      ejc B eps E0 A0 j (c - 1) t)
    (hthr : ∀ T' ∈ S.A,
      |((threats 𝔍 S T').card : ℝ) - fthreat g E0 A0 J t| ≤ K * eedge B eps E0 t)
    (herr : ∀ E ∈ XT F S T c, ((pairErr 𝔍 S E + 3 * (freeA S E).card ^ 2 : ℕ) : ℝ) ≤ Wn)
    (hbad : 1 ≤ c → (∑ E ∈ XT F S T (c - 1), ((badSet 𝔍 S T E).card : ℝ)) ≤ Zb)
    (ha : |3 * (S.A.card : ℝ) - E0 * pt E0 t * fedge g E0 A0 J t| ≤
      E0 * pt E0 t * eedge B eps E0 t) :
    ∑ Ts ∈ keepT 𝔍 S T, ((((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - fjc g E0 A0 J j c (t + 1) -
        ejc B eps E0 A0 j c (t + 1)) -
        (((XT F S T c).card : ℝ) - fjc g E0 A0 J j c t - ejc B eps E0 A0 j c t)) ≤ 0 ∧
    ∑ Ts ∈ keepT 𝔍 S T, ((-((XT F (stepT 𝔍 S Ts) T c).card : ℝ) + fjc g E0 A0 J j c (t + 1) -
        ejc B eps E0 A0 j c (t + 1)) -
        (-((XT F S T c).card : ℝ) + fjc g E0 A0 J j c t - ejc B eps E0 A0 j c t)) ≤ 0 := by
  have ht3 : 3 * t < E0 := by linarith
  have hP : 0 < pt E0 t := pt_pos hE ht3
  have hP1 : pt E0 t ≤ 1 := pt_le_one hE ht
  have hP1' : 0 < pt E0 (t + 1) := pt_pos hE htE
  have hr0 : 0 < rlow g C := Real.exp_pos _
  have hrr : rlow g C ≤ Real.exp (-rho g A0 J t) := exp_neg_rho_ge hE hA hC hJ0 hJ ht ht3.le
  have hr1 : Real.exp (-rho g A0 J t) ≤ 1 := exp_neg_rho_le hA hJ0 ht
  have ha' : 0 < A0 / E0 := div_pos hA hE
  have heps0 : (0 : ℝ) ≤ eps := by linarith
  have hj : j ∈ Icc 4 g := mem_Icc.2 ⟨by omega, hjg⟩
  have hm : 1 ≤ j - 3 - c := by omega
  have hB2 : 2 * (j - 4 - c) ≤ B := by omega
  have hBm : 2 * (j - 3 - c) ≤ B := by omega
  have hBpos : 1 ≤ B := by omega
  have hfe_eq := fedge_eq (g := g) (E0 := E0) (A0 := A0) (J := J) t
  have hee : eedge B eps E0 t = eps / pt E0 t ^ B := rfl
  have hey : ejc B eps E0 A0 j c t =
      eps / pt E0 t ^ B * (pt E0 t ^ 2 * (A0 / E0)) ^ (j - 3 - c - 1) := by
    unfold ejc eedge
    rw [show j - 3 - c - 1 = j - 4 - c by omega, mul_div_assoc]
  have hKe := Kedge_ge (g := g) hC
  have hKt := Kthr_ge (g := g) hC
  have hK1 : 0 ≤ Kone g C := by unfold Kone; positivity
  have he1 : 1 ≤ eedge B eps E0 t := le_trans heps (eedge_ge hE ht ht3 heps0)
  have hef' : 2 * eedge B eps E0 t ≤ fedge g E0 A0 J t := by
    rw [hee, hfe_eq]; exact ratio_ef ha' hPm hPP hrr hr0 hef
  have hf2 : 2 ≤ fedge g E0 A0 J t := by linarith
  have hthr_le : fthreat g E0 A0 J t ≤ Kthr g C * fedge g E0 A0 J t :=
    fthreat_le hE hA hC hJ0 hJ ht ht3
  have hge := fedge_le_fthreat hE hA hJ0 ht ht3.le
  have hey0 : 0 ≤ ejc B eps E0 A0 j c t := by rw [hey]; positivity
  have hfy0 := fjc_nonneg (c := c) hE hA hJ0 hj ht ht3.le
  have hfyle := fjc_le hE hA hC hJ0 hJ hcj hjg ht ht3.le
  -- e_edge f_{j,c} ≤ Q0 f_edge e_{j,c}
  have hR0 : eedge B eps E0 t * fjc g E0 A0 J j c t ≤
      Kone g C / (3 * rlow g C) * fedge g E0 A0 J t * ejc B eps E0 A0 j c t := by
    rw [hee, hfe_eq, hey]
    exact ratio_fy ha' hP hP1 hrr hr0 heps0 hK1 hm hfyle
  -- the previous level
  have hzR : eedge B eps E0 t * (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0) ≤
      Kone g C / (9 * rlow g C ^ 2) * fedge g E0 A0 J t ^ 2 * ejc B eps E0 A0 j c t := by
    by_cases hc : 1 ≤ c
    · rw [if_pos hc, hee, hfe_eq, hey]
      have hfz := fjc_le (c := c - 1) hE hA hC hJ0 hJ (by omega) hjg ht ht3.le
      rw [show j - 3 - (c - 1) = j - 3 - c + 1 by omega] at hfz
      exact ratio_fz ha' hP hP1 hrr hr0 heps0 hK1 hm hfz
    · rw [if_neg hc, mul_zero]
      have : 0 ≤ Kone g C / (9 * rlow g C ^ 2) := by positivity
      positivity
  have hfz0 : 0 ≤ (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0) := by
    split_ifs
    · exact fjc_nonneg hE hA hJ0 hj ht ht3.le
    · exact le_rfl
  have hz' : |(if 1 ≤ c then ((XT F S T (c - 1)).card : ℝ) else 0) -
      (if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0)| ≤
      (if 1 ≤ c then ejc B eps E0 A0 j (c - 1) t else 0) := by
    by_cases hc : 1 ≤ c
    · simp only [if_pos hc]; exact hz hc
    · simp only [if_neg hc, sub_zero, abs_zero, le_refl]
  have h1 : (if 1 ≤ c then ejc B eps E0 A0 j (c - 1) t else 0) ≤
      1 / (3 * rlow g C) * fedge g E0 A0 J t * ejc B eps E0 A0 j c t := by
    by_cases hc : 1 ≤ c
    · rw [if_pos hc, ejc_pred hc hcj, ← mul_div_assoc', hfe_eq]
      exact ratio_ez ha' hP hrr hr0 hey0
    · rw [if_neg hc]
      have : 0 ≤ fedge g E0 A0 J t := by linarith
      positivity
  have hX : 3 * (1 + fthreat g E0 A0 J t + K * eedge B eps E0 t) ≤
      E0 * pt E0 t * eedge B eps E0 t := by
    rw [hee]
    have hf3 : fedge g E0 A0 J t ≤ 3 * (A0 / E0) := by
      rw [hfe_eq]
      have h1 : pt E0 t ^ 2 * Real.exp (-rho g A0 J t) ≤ 1 :=
        mul_le_one₀ (pow_le_one₀ hP.le hP1) (Real.exp_pos _).le hr1
      calc 3 * (A0 / E0) * pt E0 t ^ 2 * Real.exp (-rho g A0 J t) =
          3 * (A0 / E0) * (pt E0 t ^ 2 * Real.exp (-rho g A0 J t)) := by ring
        _ ≤ 3 * (A0 / E0) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = 3 * (A0 / E0) := mul_one _
    have hK6 : 6 * K ≤ E0 * pt E0 t := by
      have := mul_le_mul_of_nonneg_left hPP hE.le
      linarith
    exact ratio_X hP hP1 hE hBpos heps0 hK6 hthr_le (by linarith) hf3 hEeps
  have hk3 : 3 * (1 + fthreat g E0 A0 J t + K * eedge B eps E0 t) ≤
      E0 * pt E0 t * fedge g E0 A0 J t / 4 :=
    ratio_k3 hf2 hef' hthr_le hK (le_trans hD (mul_le_mul_of_nonneg_left hPP hE.le))
  have hβ : (0 : ℝ) ≤ ((j - 3 - c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hα : (0 : ℝ) ≤ ((j - 2 - c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hβg : ((j - 3 - c : ℕ) : ℝ) ≤ g := by
    have : j - 3 - c ≤ g := by omega
    exact_mod_cast this
  have h3 : (((j - 3 - c : ℕ) : ℝ) * (K * eedge B eps E0 t + 1) + Wn) *
      (fjc g E0 A0 J j c t + ejc B eps E0 A0 j c t) ≤
      (((j - 3 - c : ℕ) : ℝ) * K + 1) * (Kone g C / (3 * rlow g C) + 1 / 2) *
        fedge g E0 A0 J t * ejc B eps E0 A0 j c t :=
    ratio_h3 hβ hK hef' hey0 hfy0
      (by linarith [eedge_ge (B := B) hE ht ht3 heps0]) hR0
  have h4 := ratio_h4 (α := ((j - 2 - c : ℕ) : ℝ)) (β := ((j - 3 - c : ℕ) : ℝ)) (K := K)
    hα hβ hfz0 hfy0 (by linarith) (by positivity) (by linarith) hX hthr_le hzR hR0
  have hKtay : 0 ≤ Ktay g C j c := by
    unfold Ktay
    have hj2 : (0 : ℝ) ≤ (j : ℝ) - 2 := by
      have : (4 : ℝ) ≤ j := by exact_mod_cast (show 4 ≤ j by omega)
      linarith
    positivity
  have haE : A0 / E0 ≤ eps * E0 := by
    rw [div_le_iff₀ hE]
    have h1 : 18 * A0 ≤ Kedge g C * A0 := mul_le_mul_of_nonneg_right hKe hA.le
    have h2 : eps * E0 ^ 2 = eps * E0 * E0 := by ring
    linarith
  have h5 : E0 * pt E0 t * (Ktay g C j c * (A0 / E0) ^ (j - 3 - c) *
      pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2) ≤ Ktay g C j c * ejc B eps E0 A0 j c t := by
    rw [hey]
    exact ratio_R5 ha' hP hP1 hE hKtay hm haE
  have h6 : Zb ≤ 1 * fedge g E0 A0 J t * ejc B eps E0 A0 j c t := by
    rw [one_mul, hfe_eq, hey]
    exact le_trans hZb (ratio_fey ha' hP hP1 hrr hr0 heps0 hm hBm)
  have hdf := fjc_step_unified hE hA hC hJ0 hJ hcj hjg ht htE
  have hde := ejc_step_ge hE hA.le heps0 hB2 hP1' hP
  have hf0 : 0 < fedge g E0 A0 J t := by linarith
  exact cfg_drift 𝔍 F hCA hS hTA hcj hF
    (z := if 1 ≤ c then ((XT F S T (c - 1)).card : ℝ) else 0) (f := fedge g E0 A0 J t)
    (Fth := fthreat g E0 A0 J t) (e := eedge B eps E0 t) (fy0 := fjc g E0 A0 J j c t)
    (fy1 := fjc g E0 A0 J j c (t + 1)) (ey0 := ejc B eps E0 A0 j c t)
    (ey1 := ejc B eps E0 A0 j c (t + 1))
    (fz := if 1 ≤ c then fjc g E0 A0 J j (c - 1) t else 0)
    (ez := if 1 ≤ c then ejc B eps E0 A0 j (c - 1) t else 0) (D := E0 * pt E0 t)
    (R := Ktay g C j c * (A0 / E0) ^ (j - 3 - c) * pt E0 t ^ (3 * (j - 3 - c) - 2) / E0 ^ 2)
    (B := ((B - 2 * (j - 4 - c) : ℕ) : ℝ)) (K := K) (K' := Kthr g C) (Wn := Wn) (Zb := Zb)
    (Q1 := 1 / (3 * rlow g C))
    (Q3 := (((j - 3 - c : ℕ) : ℝ) * K + 1) * (Kone g C / (3 * rlow g C) + 1 / 2))
    (Q4 := 2 * (((j - 2 - c : ℕ) : ℝ) * (Kone g C / (9 * rlow g C ^ 2)) +
      ((j - 3 - c : ℕ) : ℝ) * Kthr g C * (Kone g C / (3 * rlow g C))))
    (Q5 := Ktay g C j c) (Q6 := 1)
    rfl hy hz' hthr herr hbad hZb0 ha hdf hde (by positivity) hf0 (by linarith) (by linarith) hK
    (by linarith) hfy0 hfz0 hWn0 (Nat.cast_nonneg _) hk3 h1 hthr_le h3 h4 h5 h6 hB

end KSSS.Process
