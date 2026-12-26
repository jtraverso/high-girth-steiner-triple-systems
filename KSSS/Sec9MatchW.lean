/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9UncX
public import KSSS.Sec9D2F

/-!
# §9.3: the matching condition at every vertex, with high probability

On the five-layer space (stage-B coins, reserve and history, process, greedy `𝓜†`, sparsification
coins), the matching condition `MCond` (`|W_v| ≥ w₀`, deletion-graph degrees `≤ d`, and the
robust perfect matching of Lemma 5.4 in the sparsified link graph) holds at every
`v ∈ U_k ∖ U_{k+1}` except with probability at most

`Pr[¬Typ] + |Vs|ε + |Vs||W|·s^s/γ_t^s + |Vs||W|·Σ_j δ₂(j)`,

where `Typ` is an event of the first four layers (the typicality of the link graphs, the size of
`W_v`, the `Λ`-bound of A4, and the sparsification law), `ε` bounds the failure of Lemma 5.4 at a
typical link graph (`match_transport`), `s^s/γ_t^s` is the `D₁` tail (`d1_whp`) and `δ₂(j)` the
`D₂` tail at one vertex pair (`d2_whp`). The threshold is `d = 2γ_t max(π̄²Λ W_max, 1) + Σ_j thr₂(j)`
(`delG_deg_le`).

* `nest5_add`, `nest5_sum`, `nest5_dep4`, `nest5_fifth_le`: linearity and integration of the last
  layer;
* `mcond_point`: the pointwise union bound;
* **`mcond_whp`**.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

section Lin

variable {E X Ωg Ωs : Type*} [Fintype E] [Fintype X] [Fintype Ωg] [Fintype Ωs] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

theorem nest5_add (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f g : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) :
    nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => f e x ω ω' ω'' + g e x ω ω' ω'') =
      nest5 Pe μ μp μg μs f + nest5 Pe μ μp μg μs g := by
  simp only [nest5_flat, mul_add, sum_add_distrib]

theorem nest5_sum (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) {ι : Type*} (s : Finset ι)
    (F : ι → E → ∀ x, Ωp x → Ωg → Ωs → ℝ) :
    nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => ∑ i ∈ s, F i e x ω ω' ω'') =
      ∑ i ∈ s, nest5 Pe μ μp μg μs (F i) := by
  simp only [nest5_flat, mul_sum]
  exact sum_comm

/-- A function of the first four layers integrates to its four-layer expectation. -/
theorem nest5_dep4 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ)
    (hμs1 : ∀ e x ω ω', μ x ≠ 0 → ∑ ω'', μs e x ω ω' ω'' = 1) (h : E → ∀ x, Ωp x → Ωg → ℝ) :
    nest5 Pe μ μp μg μs (fun e x ω ω' _ => h e x ω ω') = nest Pe μ μp μg h := by
  unfold nest5 nest
  refine sum_congr rfl fun e _ => ?_
  congr 1
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : μ x = 0
  · rw [hx, zero_mul, zero_mul]
  congr 1
  refine sum_congr rfl fun ω _ => ?_
  congr 1
  refine sum_congr rfl fun ω' _ => ?_
  congr 1
  rw [← sum_mul, hμs1 e x ω ω' hx, one_mul]

/-- A bound on the last layer, uniform in the first four, is a bound on the whole space. -/
theorem nest5_fifth_le {Pe : E → ℝ} (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    {μ : X → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    {μp : ∀ x, Ωp x → ℝ} (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    {μg : Ωg → ℝ} (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) {c : ℝ}
    (h : ∀ e x ω ω', μ x ≠ 0 → ∑ ω'', μs e x ω ω' ω'' * f e x ω ω' ω'' ≤ c) :
    nest5 Pe μ μp μg μs f ≤ c := by
  have h1 := nest5_le hPe0 hμ0 hμp0 hμg0 μs f (fun _ _ _ _ => (1 : ℝ)) (c := c)
    (fun e x ω ω' hx => by rw [mul_one]; exact h e x ω ω' hx)
  rw [nest_dep1 Pe μ hμp1 hμg1 (fun _ _ => (1 : ℝ))] at h1
  simp only [mul_one, hμ1, hPe1] at h1
  exact h1

end Lin

theorem ite01_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 1 else 0 := by
  split_ifs <;> norm_num

theorem ite10_nonneg (P : Prop) [Decidable P] : (0 : ℝ) ≤ if P then 0 else 1 := by
  split_ifs <;> norm_num

open Classical in
/-- **The pointwise union bound** behind `mcond_whp`. -/
theorem mcond_point (A : Finset (Finset V)) (Wf : V → Finset V) (Vs Wall : Finset V) (w0 g : ℕ)
    (F : ℕ → Finset (Finset (Finset V))) (ω : V × Sym2 V → Bool) (Bs : Finset (Finset V))
    (thr1 : ℝ) (thr2 : ℕ → ℝ) (Ty : Prop)
    (hTy : Ty → ∀ v ∈ Vs, w0 ≤ (Wf v).card ∧ Wf v ⊆ Wall) :
    (if ∀ v ∈ Vs, MCond A Wf Vs w0 ω g F Bs (fun _ => thr1 + ∑ j ∈ Icc 4 g, thr2 j) v
      then (0 : ℝ) else 1) ≤
    (if Ty then 0 else 1) +
      ∑ v ∈ Vs, (if Ty ∧ ¬ RobustPM (rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k)))
        (thr1 + ∑ j ∈ Icc 4 g, thr2 j) then 1 else 0) +
      ∑ v ∈ Vs, ∑ a ∈ Wall,
        (if Ty ∧ a ∈ Wf v ∧ thr1 < ((D1nb A Wf Vs ω v a).card : ℝ) then 1 else 0) +
      ∑ v ∈ Vs, ∑ w ∈ Wall, ∑ j ∈ Icc 4 g,
        (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v w).card : ℝ) then 1 else 0) := by
  set d := thr1 + ∑ j ∈ Icc 4 g, thr2 j with hd
  have n0 : (0 : ℝ) ≤ if Ty then 0 else 1 := ite10_nonneg _
  have n1 : (0 : ℝ) ≤ ∑ v ∈ Vs, (if Ty ∧ ¬ RobustPM (rsub (linkG A v (Wf v))
      (fun k => ω (linkEmb A v (Wf v) k))) d then 1 else 0) :=
    sum_nonneg fun _ _ => ite01_nonneg _
  have n2 : (0 : ℝ) ≤ ∑ v ∈ Vs, ∑ a ∈ Wall,
      (if Ty ∧ a ∈ Wf v ∧ thr1 < ((D1nb A Wf Vs ω v a).card : ℝ) then 1 else 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite01_nonneg _
  have n3 : (0 : ℝ) ≤ ∑ v ∈ Vs, ∑ w ∈ Wall, ∑ j ∈ Icc 4 g,
      (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v w).card : ℝ) then 1 else 0) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite01_nonneg _
  by_cases hall : ∀ v ∈ Vs, MCond A Wf Vs w0 ω g F Bs (fun _ => d) v
  · rw [if_pos hall]; linarith
  rw [if_neg hall]
  by_cases hT : Ty
  swap
  · rw [if_neg hT]; linarith
  push_neg at hall
  obtain ⟨v, hv, hnot⟩ := hall
  obtain ⟨hw0, hWall⟩ := hTy hT v hv
  by_cases hR : RobustPM (rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k))) d
  · -- the degree condition fails
    have hdeg : ∃ a : ↥(Wf v), d < (((delG A Wf Vs w0 ω g F Bs v).neighborSet a).ncard : ℝ) := by
      by_contra hc
      push_neg at hc
      exact hnot ⟨hw0, hc, hR⟩
    obtain ⟨a, ha⟩ := hdeg
    have hle := delG_deg_le A Wf Vs w0 ω g F Bs v a
    have haW : a.1 ∈ Wall := hWall a.2
    by_cases h1 : thr1 < ((D1nb A Wf Vs ω v a.1).card : ℝ)
    · have hone : (1 : ℝ) ≤ ∑ v ∈ Vs, ∑ a ∈ Wall,
          (if Ty ∧ a ∈ Wf v ∧ thr1 < ((D1nb A Wf Vs ω v a).card : ℝ) then 1 else 0) := by
        refine le_trans ?_ (single_le_sum (f := fun v => ∑ a ∈ Wall,
          (if Ty ∧ a ∈ Wf v ∧ thr1 < ((D1nb A Wf Vs ω v a).card : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => sum_nonneg fun _ _ => ite01_nonneg _) hv)
        refine le_trans ?_ (single_le_sum (f := fun a =>
          (if Ty ∧ a ∈ Wf v ∧ thr1 < ((D1nb A Wf Vs ω v a).card : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => ite01_nonneg _) haW)
        rw [if_pos ⟨hT, a.2, h1⟩]
      rw [if_pos hT]; linarith
    · have hj : ∃ j ∈ Icc 4 g, thr2 j < ((d2nb A Wf w0 ω (F j) Bs v a.1).card : ℝ) := by
        by_contra hc
        push_neg at hc
        have := sum_le_sum hc
        push_neg at h1
        linarith
      obtain ⟨j, hjI, hj⟩ := hj
      have hone : (1 : ℝ) ≤ ∑ v ∈ Vs, ∑ w ∈ Wall, ∑ j ∈ Icc 4 g,
          (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v w).card : ℝ) then 1 else 0) := by
        refine le_trans ?_ (single_le_sum (f := fun v => ∑ w ∈ Wall, ∑ j ∈ Icc 4 g,
          (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v w).card : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ => ite01_nonneg _) hv)
        refine le_trans ?_ (single_le_sum (f := fun w => ∑ j ∈ Icc 4 g,
          (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v w).card : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => sum_nonneg fun _ _ => ite01_nonneg _) haW)
        refine le_trans ?_ (single_le_sum (f := fun j =>
          (if thr2 j < ((d2nb A Wf w0 ω (F j) Bs v a.1).card : ℝ) then (1 : ℝ) else 0))
          (fun _ _ => ite01_nonneg _) hjI)
        rw [if_pos hj]
      rw [if_pos hT]; linarith
  · have hone : (1 : ℝ) ≤ ∑ v ∈ Vs, (if Ty ∧ ¬ RobustPM (rsub (linkG A v (Wf v))
        (fun k => ω (linkEmb A v (Wf v) k))) d then 1 else 0) := by
      refine le_trans ?_ (single_le_sum (f := fun v => (if Ty ∧ ¬ RobustPM (rsub (linkG A v (Wf v))
        (fun k => ω (linkEmb A v (Wf v) k))) d then (1 : ℝ) else 0))
        (fun _ _ => ite01_nonneg _) hv)
      rw [if_pos ⟨hT, hR⟩]
    rw [if_pos hT]; linarith

section Main

variable {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

open Classical in
/-- **The matching condition holds at every vertex with high probability** (§9.3). -/
theorem mcond_whp (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (μ : X → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (μs : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → ℝ)
    (hμs0 : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (hμs1 : ∀ e x ω ω', μ x ≠ 0 → ∑ ω'', μs e x ω ω' ω'' = 1)
    (A : E → ∀ x, Ωp x → Ωg → Finset (Finset V)) (Wf : E → ∀ x, Ωp x → Ωg → V → Finset V)
    (Vs Wall : Finset V) (w0 g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → Finset (Finset V))
    (Typ : E → ∀ x, Ωp x → Ωg → Prop)
    {c γ πm Λ γt Wm ε : ℝ} {s : ℕ} (thr2 δ2 : ℕ → ℝ)
    (hTyp : ∀ e x ω ω', μ x ≠ 0 → Typ e x ω ω' →
      μs e x ω ω' = pw (bernLaw (spPi (A e x ω ω') (Wf e x ω ω') Vs c γ)) ∧
      (∀ i, 0 ≤ spPi (A e x ω ω') (Wf e x ω ω') Vs c γ i ∧
        spPi (A e x ω ω') (Wf e x ω ω') Vs c γ i ≤ 1) ∧
      (∀ i, spPi (A e x ω ω') (Wf e x ω ω') Vs c γ i ≤ πm) ∧
      ∀ v ∈ Vs, w0 ≤ (Wf e x ω ω' v).card ∧ ((Wf e x ω ω' v).card : ℝ) ≤ Wm ∧
        Wf e x ω ω' v ⊆ Wall ∧
        (∀ a ∈ Wf e x ω ω' v, ∀ b ∈ Wf e x ω ω' v, (((Vs.filter (fun v' => v' ≠ v ∧
          IsLinkEdge (A e x ω ω') v' (Wf e x ω ω' v') s(a, b))).card : ℕ) : ℝ) ≤ Λ) ∧
        pProb (bernLaw (fun _ : ↥(linkG (A e x ω ω') v (Wf e x ω ω' v)).edgeFinset =>
            spP c γ (Wf e x ω ω' v).card))
          (fun ζ => ¬ RobustPM (rsub (linkG (A e x ω ω') v (Wf e x ω ω' v)) ζ)
            (2 * γt * max (πm * (πm * Λ) * Wm) 1 + ∑ j ∈ Icc 4 g, thr2 j)) ≤ ε)
    (hd2 : ∀ v ∈ Vs, ∀ w ∈ Wall, ∀ j ∈ Icc 4 g, nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
        if thr2 j < ((d2nb (A e x ω ω') (Wf e x ω ω') w0 ω'' (F j) (Bs e x ω ω' ω'') v w).card : ℝ)
        then 1 else 0) ≤ δ2 j)
    (hw0 : 1 ≤ w0) (hε : 0 ≤ ε) (hγt : 0 < γt) :
    nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
        if ∀ v ∈ Vs, MCond (A e x ω ω') (Wf e x ω ω') Vs w0 ω'' g F (Bs e x ω ω' ω'')
          (fun _ => 2 * γt * max (πm * (πm * Λ) * Wm) 1 + ∑ j ∈ Icc 4 g, thr2 j) v
        then 0 else 1) ≤
      nest Pe μ μp μg (fun e x ω ω' => if Typ e x ω ω' then 0 else 1) + Vs.card * ε +
        Vs.card * Wall.card * ((s : ℝ) ^ s / γt ^ s) + Vs.card * Wall.card * ∑ j ∈ Icc 4 g, δ2 j := by
  set thr1 := 2 * γt * max (πm * (πm * Λ) * Wm) 1 with hthr1
  set d := thr1 + ∑ j ∈ Icc 4 g, thr2 j with hd
  have hRHS0 : 0 ≤ (s : ℝ) ^ s / γt ^ s := by positivity
  -- the pointwise bound
  have hpt := nest5_mono hPe0 hμ0 hμp0 hμg0 hμs0
    (f := fun e x ω ω' ω'' =>
        if ∀ v ∈ Vs, MCond (A e x ω ω') (Wf e x ω ω') Vs w0 ω'' g F (Bs e x ω ω' ω'')
          (fun _ => d) v then (0 : ℝ) else 1)
    (g := fun e x ω ω' ω'' => (if Typ e x ω ω' then 0 else 1) +
      ∑ v ∈ Vs, (if Typ e x ω ω' ∧ ¬ RobustPM (rsub (linkG (A e x ω ω') v (Wf e x ω ω' v))
        (fun k => ω'' (linkEmb (A e x ω ω') v (Wf e x ω ω' v) k))) d then 1 else 0) +
      ∑ v ∈ Vs, ∑ a ∈ Wall, (if Typ e x ω ω' ∧ a ∈ Wf e x ω ω' v ∧
        thr1 < ((D1nb (A e x ω ω') (Wf e x ω ω') Vs ω'' v a).card : ℝ) then 1 else 0) +
      ∑ v ∈ Vs, ∑ w ∈ Wall, ∑ j ∈ Icc 4 g, (if thr2 j <
        ((d2nb (A e x ω ω') (Wf e x ω ω') w0 ω'' (F j) (Bs e x ω ω' ω'') v w).card : ℝ)
        then 1 else 0))
    (fun e x ω ω' ω'' hx => mcond_point (A e x ω ω') (Wf e x ω ω') Vs Wall w0 g F ω''
      (Bs e x ω ω' ω'') thr1 thr2 (Typ e x ω ω') (fun hT v hv =>
        ⟨((hTyp e x ω ω' hx hT).2.2.2 v hv).1, ((hTyp e x ω ω' hx hT).2.2.2 v hv).2.2.1⟩))
  refine hpt.trans ?_
  rw [nest5_add, nest5_add, nest5_add, nest5_dep4 Pe μ μp μg μs hμs1
      (fun e x ω ω' => if Typ e x ω ω' then (0 : ℝ) else 1),
    nest5_sum, nest5_sum, nest5_sum]
  simp only [nest5_sum]
  -- Lemma 5.4 terms
  have h1 : ∀ v ∈ Vs, nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
      if Typ e x ω ω' ∧ ¬ RobustPM (rsub (linkG (A e x ω ω') v (Wf e x ω ω' v))
        (fun k => ω'' (linkEmb (A e x ω ω') v (Wf e x ω ω' v) k))) d then (1 : ℝ) else 0) ≤ ε := by
    intro v hv
    refine nest5_fifth_le hPe0 hPe1 hμ0 hμ1 hμp0 hμp1 hμg0 hμg1 μs _ fun e x ω ω' hx => ?_
    by_cases hT : Typ e x ω ω'
    · obtain ⟨hlaw, hπ, -, hv'⟩ := hTyp e x ω ω' hx hT
      have h54 := match_transport (A e x ω ω') (Wf e x ω ω') Vs hπ hv (hv' v hv).2.2.2.2
      refine le_trans (le_of_eq ?_) h54
      rw [hlaw]
      unfold pProb pE
      refine sum_congr rfl fun ζ _ => ?_
      simp only [hT, true_and]
      congr
    · refine le_trans (le_of_eq (sum_eq_zero fun ζ _ => ?_)) hε
      simp only [hT, false_and, if_false, mul_zero]
  -- `D₁` terms
  have h2 : ∀ v ∈ Vs, ∀ a ∈ Wall, nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
      if Typ e x ω ω' ∧ a ∈ Wf e x ω ω' v ∧
        thr1 < ((D1nb (A e x ω ω') (Wf e x ω ω') Vs ω'' v a).card : ℝ) then (1 : ℝ) else 0) ≤
      (s : ℝ) ^ s / γt ^ s := by
    intro v hv a _
    refine nest5_fifth_le hPe0 hPe1 hμ0 hμ1 hμp0 hμp1 hμg0 hμg1 μs _ fun e x ω ω' hx => ?_
    by_cases hT : Typ e x ω ω' ∧ a ∈ Wf e x ω ω' v
    · obtain ⟨hlaw, hπ, hπm, hv'⟩ := hTyp e x ω ω' hx hT.1
      obtain ⟨hw0v, hWm, -, hΛ, -⟩ := hv' v hv
      have hne : (Wf e x ω ω' v).Nonempty := card_pos.1 (by omega)
      have hπm0 : 0 ≤ πm := (hπ (v, s(a, a))).1.trans (hπm _)
      have hΛ0 : 0 ≤ Λ := by
        obtain ⟨b, hb⟩ := hne
        exact le_trans (Nat.cast_nonneg _) (hΛ a hT.2 b hb)
      have hd1 := d1_whp (A e x ω ω') (Wf e x ω ω') Vs (s := s) hπ hπm hΛ0 hne
        (hΛ a hT.2) hγt
      refine le_trans ?_ hd1
      rw [hlaw]
      unfold pProb pE
      refine sum_le_sum fun ζ _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg (isPMF_bernLaw hπ) ζ)
      have hmono : 2 * γt * max (πm * (πm * Λ) * (Fintype.card ↥(Wf e x ω ω' v))) 1 ≤ thr1 := by
        rw [hthr1, Fintype.card_coe]
        refine mul_le_mul_of_nonneg_left (max_le_max ?_ le_rfl) (by positivity)
        exact mul_le_mul_of_nonneg_left hWm (by positivity)
      by_cases hc : thr1 < ((D1nb (A e x ω ω') (Wf e x ω ω') Vs ζ v a).card : ℝ)
      · beta_reduce
        rw [if_pos ⟨hT.1, hT.2, hc⟩, if_pos (hmono.trans hc.le)]
      · beta_reduce
        rw [if_neg (fun h => hc h.2.2)]; exact ite01_nonneg _
    · refine le_trans (le_of_eq (sum_eq_zero fun ζ _ => ?_)) hRHS0
      rw [if_neg (fun h => hT ⟨h.1, h.2.1⟩), mul_zero]
  have hs1 := sum_le_sum h1
  have hs2 := sum_le_sum fun v hv => sum_le_sum (h2 v hv)
  have hs3 := sum_le_sum fun v hv => sum_le_sum fun w hw => sum_le_sum (hd2 v hv w hw)
  simp only [sum_const, nsmul_eq_mul] at hs1 hs2 hs3
  have e3 : (Vs.card : ℝ) * (Wall.card * ∑ j ∈ Icc 4 g, δ2 j) =
      Vs.card * Wall.card * ∑ j ∈ Icc 4 g, δ2 j := by ring
  have e2 : (Vs.card : ℝ) * (Wall.card * ((s : ℝ) ^ s / γt ^ s)) =
      Vs.card * Wall.card * ((s : ℝ) ^ s / γt ^ s) := by ring
  linarith

end Main

end KSSS.Sec9
