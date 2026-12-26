/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypV
public import KSSS.Sec9A4
public import KSSS.Sec9UncX

/-!
# §9.3: the typicality event of the first layers, with high probability

On the nested space of `b2_whp` (coupling coins `e`, `(θ, R)`, process coins, greedy coins),
`TypEv` collects the random conditions that `typ_vertex` and `mcond_whp` need at every
`v ∈ Vs ⊆ U_k ∖ U_{k+1}`:

* the good event `gd` of stages A–B (`Good ∧ ¬A3fail`),
* the reserve counts `ResCnt v` (`res_counts_whp`),
* `|uncX v| ≤ thr_U` and `deg_L(v) ≤ thr_U` (`unc_term`, `deg_term`),
* `|linkOv u w| < thr_A` for all distinct `u, w ∈ U_{k+1}` (A4, `a4_whp`), which is the
  `Λ`-bound of `mcond_whp`,

with `thr_U = 2γ max(a₂|U_k|, 1)` and `thr_A = 2γ max((r + a₂)²|U_k ∖ U_{k+1}|, 1)`.

* `typ_split`: the pointwise union bound;
* **`typ_whp`**: `Pr[¬TypEv] ≤ η + |Vs|(1 + n₁ + n₁²)·2e^{−t²/(2(r n₁+t))} + 2|Vs|s^s/γ^s +
  n₁² s^s/γ^s`, `n₁ = |U_{k+1}|`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The typicality event of the first three layers, at an outcome `(G, A, R, 𝓜*)`. -/
def TypEv (U : ℕ → Finset V) (k : ℕ) (G A Ms : Finset (Finset V)) (R : Finset V → Bool)
    (gd : Prop) (Vs : Finset V) (r t thrU thrA : ℝ) : Prop :=
  gd ∧ (∀ v ∈ Vs, ResCnt U k G A R r t v) ∧
  (∀ v ∈ Vs, ((uncX U k (GsOf U k G R) Ms v).card : ℝ) ≤ thrU ∧
    ((degL (leftE U k G Ms) v).card : ℝ) ≤ thrU) ∧
  ∀ u ∈ U (k + 1), ∀ w ∈ U (k + 1), u ≠ w → ((linkOv U k G Ms u w).card : ℝ) < thrA

theorem one_le_sum_ind {ι : Type*} (s : Finset ι) (P : ι → Prop) {_ : DecidablePred P} {i : ι}
    (hi : i ∈ s) (hP : P i) : (1 : ℝ) ≤ ∑ j ∈ s, (if P j then 1 else 0) := by
  refine le_trans ?_ (single_le_sum (f := fun j => if P j then (1 : ℝ) else 0)
    (fun j _ => ite_nonneg01 _) hi)
  simp only [hP, if_true, le_refl]

theorem one_le_sum2_ind {ι κ : Type*} (s : Finset ι) (s' : Finset κ) (P : ι → κ → Prop)
    {_ : ∀ i j, Decidable (P i j)} {i : ι} {j : κ} (hi : i ∈ s) (hj : j ∈ s') (hP : P i j) :
    (1 : ℝ) ≤ ∑ a ∈ s, ∑ b ∈ s', (if P a b then 1 else 0) :=
  le_trans (one_le_sum_ind s' (P i) hj hP)
    (single_le_sum (f := fun a => ∑ b ∈ s', if P a b then (1 : ℝ) else 0)
      (fun _ _ => sum_nonneg fun _ _ => ite_nonneg01 _) hi)

open Classical in
/-- **The pointwise union bound** for `¬TypEv`. -/
theorem typ_split {U : ℕ → Finset V} {k : ℕ} {G A Ms : Finset (Finset V)} {R : Finset V → Bool}
    (gd : Prop) {_ : Decidable gd} (Vs : Finset V) (r t thrU thrA : ℝ) :
    (if TypEv U k G A Ms R gd Vs r t thrU thrA then (0 : ℝ) else 1) ≤
      (if gd then 0 else 1) + (if ∃ v ∈ Vs, ¬ ResCnt U k G A R r t v then 1 else 0) +
      ∑ v ∈ Vs, (if gd ∧ thrU < ((uncX U k (GsOf U k G R) Ms v).card : ℝ) then 1 else 0) +
      ∑ v ∈ Vs, (if gd ∧ thrU < ((degL (leftE U k G Ms) v).card : ℝ) then 1 else 0) +
      ∑ u ∈ U (k + 1), ∑ w ∈ U (k + 1),
        (if u ≠ w ∧ gd ∧ thrA ≤ ((linkOv U k G Ms u w).card : ℝ) then 1 else 0) := by
  have n0 : (0 : ℝ) ≤ if gd then 0 else 1 := by split_ifs <;> norm_num
  have n1 : (0 : ℝ) ≤ if ∃ v ∈ Vs, ¬ ResCnt U k G A R r t v then 1 else 0 := ite_nonneg01 _
  have n2 : (0 : ℝ) ≤ ∑ v ∈ Vs,
      (if gd ∧ thrU < ((uncX U k (GsOf U k G R) Ms v).card : ℝ) then 1 else 0) :=
    sum_nonneg fun _ _ => ite_nonneg01 _
  have n3 : (0 : ℝ) ≤ ∑ v ∈ Vs,
      (if gd ∧ thrU < ((degL (leftE U k G Ms) v).card : ℝ) then 1 else 0) :=
    sum_nonneg fun _ _ => ite_nonneg01 _
  have n4 : (0 : ℝ) ≤ ∑ u ∈ U (k + 1), ∑ w ∈ U (k + 1),
      (if u ≠ w ∧ gd ∧ thrA ≤ ((linkOv U k G Ms u w).card : ℝ) then 1 else 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite_nonneg01 _
  by_cases hT : TypEv U k G A Ms R gd Vs r t thrU thrA
  · rw [if_pos hT]; linarith
  rw [if_neg hT]
  by_cases hg : gd
  swap
  · rw [if_neg hg]; linarith
  by_cases hR : ∃ v ∈ Vs, ¬ ResCnt U k G A R r t v
  · rw [if_pos hR]; linarith
  have hR' : ∀ v ∈ Vs, ResCnt U k G A R r t v := by
    push_neg at hR; exact hR
  by_cases hU : ∀ v ∈ Vs, ((uncX U k (GsOf U k G R) Ms v).card : ℝ) ≤ thrU ∧
      ((degL (leftE U k G Ms) v).card : ℝ) ≤ thrU
  · have hL : ¬ ∀ u ∈ U (k + 1), ∀ w ∈ U (k + 1), u ≠ w →
        ((linkOv U k G Ms u w).card : ℝ) < thrA := fun h => hT ⟨hg, hR', hU, h⟩
    push_neg at hL
    obtain ⟨u, hu, w, hw, huw, hle⟩ := hL
    have h1 : (1 : ℝ) ≤ ∑ u ∈ U (k + 1), ∑ w ∈ U (k + 1),
        (if u ≠ w ∧ gd ∧ thrA ≤ ((linkOv U k G Ms u w).card : ℝ) then 1 else 0) :=
      one_le_sum2_ind _ _ _ hu hw ⟨huw, hg, hle⟩
    linarith
  push_neg at hU
  obtain ⟨v, hv, hvU⟩ := hU
  by_cases h1 : ((uncX U k (GsOf U k G R) Ms v).card : ℝ) ≤ thrU
  · have h2 : (1 : ℝ) ≤ ∑ v ∈ Vs,
        (if gd ∧ thrU < ((degL (leftE U k G Ms) v).card : ℝ) then 1 else 0) :=
      one_le_sum_ind _ _ hv ⟨hg, hvU h1⟩
    linarith
  · have h2 : (1 : ℝ) ≤ ∑ v ∈ Vs,
        (if gd ∧ thrU < ((uncX U k (GsOf U k G R) Ms v).card : ℝ) then 1 else 0) :=
      one_le_sum_ind _ _ hv ⟨hg, not_le.1 h1⟩
    linarith

open Classical in
/-- **The typicality event holds with high probability** on the nested space. -/
theorem typ_whp {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g T : ℕ}
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) (G A : Θ → Finset (Finset V))
    (Jf : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → ℕ →
      Finset (Finset (Finset V)))
    (Good : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop)
    {p q r β β8 K8 b α8 a2 η ε γ t : ℝ} {s : ℕ} (m : ℕ) (Vs : Finset V)
    (hVs : Vs ⊆ U k \ U (k + 1)) (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ht : 0 < t)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧ ∀ T ∈ A θ, tEdges T ⊆ G θ)
    (hGood : ∀ e x, ν x.1 ≠ 0 → Good e x →
      0 ≤ K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ∧
      K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ≤ a2)
    (hfail : ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
        (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x) then 0 else 1) ≤ η)
    (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεN : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α8 β8 ≤ ε ^ s) (hγ : 0 < γ) :
    nest (PeB U k β) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
          Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) =>
        pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
          (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω _ => if TypEv U k (G x.1) (A x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          x.2 (Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
            (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x)) Vs r t
          (2 * γ * max (a2 * (U k).card) 1)
          (2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1) then 0 else 1) ≤
      η + Vs.card * ((1 + (U (k + 1)).card + (U (k + 1)).card * (U (k + 1)).card) *
          (2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))))) +
        2 * Vs.card * ((s : ℝ) ^ s / γ ^ s) +
        (U (k + 1)).card * (U (k + 1)).card * ((s : ℝ) ^ s / γ ^ s) := by
  set E0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => GsOf U k (G x.1) x.2 with hE0d
  set A0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => AsOf U k (G x.1) (A x.1) p q x.2
    with hA0d
  set gd : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop :=
    fun e x => Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (E0 x) (A0 x) (Jf e x) with hgdd
  set B : ℝ := (s : ℝ) ^ s / γ ^ s with hBd
  have hB0 : 0 ≤ B := by positivity
  have hth : ∀ x, 0 ≤ resPi U k r x ∧ resPi U k r x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ pw (bernLaw (resPi U k r)) ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hμ : ∀ x : Θ × (Finset V → Bool), 0 ≤ ν x.1 * pw (bernLaw (resPi U k r)) x.2 :=
    fun x => mul_nonneg (hν0 x.1) (hP0 x.2)
  have hμ1 := sum_mu_one (Θ := Θ) hν1 hth
  have hpmfp : ∀ x : Θ × (Finset V → Bool),
      IsPMF (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) :=
    fun x => isPMF_unifP (Nat.factorial_pos _)
  have hpmfg : IsPMF (unifP m (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hPe0 := PeB_nonneg (U := U) (k := k) hn hβ1 (T := T)
  have hPe1 := sum_PeB (U := U) (k := k) hn hβ1 T
  have hνx : ∀ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 ≠ 0 →
      ν x.1 ≠ 0 := fun x hx h => hx (by rw [h, zero_mul])
  have hεW : ε * (((U k \ U (k + 1)).card + 1 : ℕ) : ℝ) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hε0) hεN
    exact_mod_cast Nat.add_le_add_right (card_le_univ _) 1
  -- step 1: the pointwise split
  refine le_trans (nest_mono hPe0 hμ (fun x ω => pw_nonneg (hpmfp x) ω) (pw_nonneg hpmfg)
    (g := fun e x ω _ =>
      (if gd e x then 0 else 1) +
      (if ∃ v ∈ Vs, ¬ ResCnt U k (G x.1) (A x.1) x.2 r t v then 1 else 0) +
      ∑ v ∈ Vs, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((uncX U k (E0 x) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) v).card : ℝ) then 1 else 0) +
      ∑ v ∈ Vs, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((degL (leftE U k (G x.1) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω)) v).card : ℝ)
        then 1 else 0) +
      ∑ u ∈ U (k + 1), ∑ w ∈ U (k + 1), (if u ≠ w ∧ gd e x ∧
        2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤
        ((linkOv U k (G x.1) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) u w).card : ℝ)
        then 1 else 0)) ?_) ?_
  · intro e x ω ω' _
    exact typ_split (U := U) (k := k) (G := G x.1) (A := A x.1) (R := x.2) (gd e x) Vs r t _ _
  rw [nest_add, nest_add, nest_add, nest_add]
  -- the good event
  have t1 : nest (PeB U k β (T := T))
      (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x _ _ => if gd e x then (0 : ℝ) else 1) ≤ η := by
    rw [nest_dep1 _ _ (fun x => sum_pw (hpmfp x)) (sum_pw hpmfg)]
    exact hfail
  -- the reserve counts
  have t2 : nest (PeB U k β (T := T))
      (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x _ _ => if ∃ v ∈ Vs, ¬ ResCnt U k (G x.1) (A x.1) x.2 r t v then (1 : ℝ) else 0) ≤
      Vs.card * ((1 + (U (k + 1)).card + (U (k + 1)).card * (U (k + 1)).card) *
          (2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))))) := by
    rw [nest_dep1 _ _ (fun x => sum_pw (hpmfp x)) (sum_pw hpmfg)]
    set Bres := Vs.card * ((1 + (U (k + 1)).card + (U (k + 1)).card * (U (k + 1)).card) *
          (2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))))) with hBres
    have hX : ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
        (if ∃ v ∈ Vs, ¬ ResCnt U k (G x.1) (A x.1) x.2 r t v then (1 : ℝ) else 0) ≤ Bres := by
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← mul_sum]
      refine le_trans (sum_le_sum fun θ _ => ?_) (le_of_eq (by rw [← sum_mul, hν1, one_mul]))
      by_cases hθ : ν θ = 0
      · rw [hθ, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hν0 θ)
      refine le_trans (le_of_eq ?_) (res_counts_whp (G θ) (A θ) (hamb θ hθ).2 hr0 hr1 ht Vs hVs)
      unfold pProb pE
      refine sum_congr rfl fun R _ => ?_
      beta_reduce
      split_ifs <;> rfl
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left hX (hPe0 e)).trans (le_of_eq ?_)
    rw [← sum_mul, hPe1, one_mul]
  -- `uncX`
  have t3 : nest (PeB U k β (T := T))
      (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω _ => ∑ v ∈ Vs, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((uncX U k (E0 x) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) v).card : ℝ)
        then (1 : ℝ) else 0)) ≤ Vs.card * B := by
    rw [nest_sum]
    refine le_trans (sum_le_sum (g := fun _ => B) fun v _ => ?_) (le_of_eq ?_)
    swap
    · rw [sum_const, nsmul_eq_mul]
    rw [nest_dep2 _ _ _ (sum_pw hpmfg)]
    refine sum2_le hPe0 hPe1 hμ hμ1 _ fun e x hx => ?_
    exact unc_term (gd e x) (fun h => ⟨h.2, hGood e x (hνx x hx) h.1⟩) v
      (fun f hf => ((hamb x.1 (hνx x hx)).1 f (mem_Gstar.1 hf).1).2) hε0 hε1 hεN hh hγ
  -- leftover degrees
  have t4 : nest (PeB U k β (T := T))
      (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω _ => ∑ v ∈ Vs, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((degL (leftE U k (G x.1) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω)) v).card : ℝ)
        then (1 : ℝ) else 0)) ≤ Vs.card * B := by
    rw [nest_sum]
    refine le_trans (sum_le_sum (g := fun _ => B) fun v _ => ?_) (le_of_eq ?_)
    swap
    · rw [sum_const, nsmul_eq_mul]
    rw [nest_dep2 _ _ _ (sum_pw hpmfg)]
    refine sum2_le hPe0 hPe1 hμ hμ1 _ fun e x hx => ?_
    have hθ := hνx x hx
    have hG2 : ∀ e ∈ G x.1, e.card = 2 := fun e he => ((hamb x.1 hθ).1 e he).1
    exact deg_term (Jf := Jf e x) (gd e x) (fun h => ⟨h.2, hGood e x hθ h.1⟩) v hG2
      (internal_mem_Gs x.2 hG2)
      (fun f hf => ((hamb x.1 hθ).1 f (mem_Gstar.1 hf).1).2) hε0 hε1 hεN hh hγ
  -- A4
  have t5 : nest (PeB U k β (T := T))
      (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω _ => ∑ u ∈ U (k + 1), ∑ w ∈ U (k + 1), (if u ≠ w ∧ gd e x ∧
        2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤
        ((linkOv U k (G x.1) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) u w).card : ℝ)
        then (1 : ℝ) else 0)) ≤ (U (k + 1)).card * (U (k + 1)).card * B := by
    rw [nest_sum]
    refine le_trans (sum_le_sum (g := fun _ => (U (k + 1)).card * B) fun u hu => ?_)
      (le_of_eq ?_)
    swap
    · rw [sum_const, nsmul_eq_mul, mul_assoc]
    rw [nest_sum]
    refine le_trans (sum_le_sum (g := fun _ => B) fun w hw => ?_) (le_of_eq ?_)
    swap
    · rw [sum_const, nsmul_eq_mul]
    by_cases huw : u = w
    · refine le_trans (le_of_eq ?_) hB0
      unfold nest
      refine sum_eq_zero fun e _ => ?_
      simp [huw]
    rw [nest_dep2 _ _ _ (sum_pw hpmfg)]
    have hX : ∀ e : Fin T → Finset (Finset V) → Bool,
        ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
          ∑ ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial,
            pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω *
            (if u ≠ w ∧ gd e x ∧
              2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤
              ((linkOv U k (G x.1) (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) u w).card : ℝ)
              then (1 : ℝ) else 0) ≤ B := by
      intro e
      rw [Fintype.sum_prod_type]
      simp only [mul_assoc, ← mul_sum]
      refine le_trans (sum_le_sum fun θ _ => ?_) (le_of_eq (by rw [← sum_mul, hν1, one_mul]))
      by_cases hθ : ν θ = 0
      · rw [hθ, zero_mul, zero_mul]
      refine mul_le_mul_of_nonneg_left ?_ (hν0 θ)
      have ha4 := a4_whp (g := g) (G := G θ) (A := A θ) (p := p) (q := q) (β8 := β8) (K8 := K8)
        (b := b) (α8 := α8) (fun R => Jf e (θ, R)) (fun R => gd e (θ, R))
        (fun R h => ⟨h.2, hGood e (θ, R) hθ h.1⟩) hr0 hr1 ha20 ha21 huw hu hw hε0 hε1 hεW hh hγ
      refine le_trans (le_of_eq ?_) ha4
      refine sum_congr rfl fun R _ => ?_
      congr 1
      refine sum_congr rfl fun ω _ => ?_
      simp only [huw, ne_eq, not_false_eq_true, true_and, mul_assoc]
      try rfl
    refine (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hX e) (hPe0 e)).trans (le_of_eq ?_)
    rw [← sum_mul, hPe1, one_mul]
  have e2 : (Vs.card : ℝ) * B + Vs.card * B = 2 * Vs.card * B := by ring
  linarith

end KSSS.Sec9
