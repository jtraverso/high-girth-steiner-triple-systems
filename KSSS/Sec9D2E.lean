/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2D

/-!
# §9.3, `D₂` with high probability

* `nest5_mono`, `nest5_flat` (the five layers as one weighted finite space), `law5`,
  `prSub_law5`, `sum_filter_law5`;
* `spP_anti` (`m ↦ m^γ/(cm)` is non-increasing for `γ ≤ 1`), **`sp_coin_le`**: for the
  sparsification coins, `Pr[S ⊆ ⋃_v S_v] ≤ π̄^{|S|}` when `spP(|W_v|) ≤ π̄` for `|W_v| ≥ w₀`;
* **`d2_whp`**: for `v ∈ U_k ∖ U_{k+1}`, `w` and one family `𝔉 = 𝔉_j`, the number of
  `D₂`-neighbours of `w` in `S_v` exceeds `2γ(2K)^{6j}(k+2)8^j(j+1)^k y` with probability at most
  `2(6js)^{6js}/γ^s` (`d2nb_le` + `consist_ext` + `consist_lift` + `tail_Mcfg`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

section Flat

variable {E X Ωg Ωs : Type*} [Fintype E] [Fintype X] [Fintype Ωg] [Fintype Ωs] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

theorem nest5_mono {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    {μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ} (hμs : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    {f g : E → ∀ x, Ωp x → Ωg → Ωs → ℝ}
    (h : ∀ e x ω ω' ω'', μ x ≠ 0 → f e x ω ω' ω'' ≤ g e x ω ω' ω'') :
    nest5 Pe μ μp μg μs f ≤ nest5 Pe μ μp μg μs g := by
  unfold nest5
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hPe e)
  by_cases hx : μ x = 0
  · rw [hx, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (sum_le_sum fun ω'' _ =>
      mul_le_mul_of_nonneg_left (h e x ω ω' ω'' hx) (hμs e x ω ω' ω'')) (hμg ω')) (hμp x ω)) (hμ x)

/-- The weight of a point of the flattened five-layer space. -/
def w5 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (z : E × (Σ x, Ωp x × Ωg × Ωs)) : ℝ :=
  Pe z.1 * μ z.2.1 * μp z.2.1 z.2.2.1 * μg z.2.2.2.1 * μs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

theorem nest5_flat (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) :
    nest5 Pe μ μp μg μs f = ∑ z, w5 Pe μ μp μg μs z *
      f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 := by
  unfold nest5 w5
  simp only [Fintype.sum_prod_type, Fintype.sum_sigma, Finset.mul_sum]
  exact sum_congr rfl fun e _ => sum_congr rfl fun x _ => sum_congr rfl fun ω _ =>
    sum_congr rfl fun ω' _ => sum_congr rfl fun ω'' _ => by ring

theorem w5_nonneg {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    {μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ} (hμs : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (z : E × (Σ x, Ωp x × Ωg × Ωs)) : 0 ≤ w5 Pe μ μp μg μs z := by
  unfold w5
  have := hPe z.1; have := hμ z.2.1; have := hμp z.2.1 z.2.2.1; have := hμg z.2.2.2.1
  have := hμs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  positivity

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- The law of a random set on the five-layer space. -/
noncomputable def law5 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (F : E → ∀ x, Ωp x → Ωg → Ωs → Finset W)
    (R : Finset W) : ℝ :=
  ∑ z, w5 Pe μ μp μg μs z * (if F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 = R then 1 else 0)

theorem law5_nonneg {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    {μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ} (hμs : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (F : E → ∀ x, Ωp x → Ωg → Ωs → Finset W) (R : Finset W) :
    0 ≤ law5 Pe μ μp μg μs F R :=
  sum_nonneg fun z _ => mul_nonneg (w5_nonneg hPe hμ hμp hμg hμs z) ind_nonneg'

theorem prSub_law5 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (F : E → ∀ x, Ωp x → Ωg → Ωs → Finset W)
    (𝒰 : Finset W) :
    prSub (law5 Pe μ μp μg μs F) 𝒰 =
      nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => if 𝒰 ⊆ F e x ω ω' ω'' then 1 else 0) := by
  unfold prSub law5
  rw [sum_law, nest5_flat]

theorem sum_filter_law5 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (F : E → ∀ x, Ωp x → Ωg → Ωs → Finset W)
    (c : Finset W → Prop) [DecidablePred c] :
    ∑ R ∈ univ.filter c, law5 Pe μ μp μg μs F R =
      nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => if c (F e x ω ω' ω'') then 1 else 0) := by
  rw [sum_filter, nest5_flat]
  unfold law5
  rw [← sum_law (w5 Pe μ μp μg μs) (fun z => F z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)
    (fun R => if c R then 1 else 0)]
  exact sum_congr rfl fun R _ => by split_ifs <;> simp

end Flat

/-! ### The sparsification coins -/

/-- `m ↦ m^γ/(cm)` is non-increasing on `m ≥ 1` for `0 ≤ γ ≤ 1`. -/
theorem spP_anti {c γ : ℝ} (hc : 0 < c) (hγ1 : γ ≤ 1) {m0 m : ℕ} (hm0 : 1 ≤ m0)
    (hm : m0 ≤ m) : spP c γ m ≤ spP c γ m0 := by
  unfold spP
  have h0 : (1 : ℝ) ≤ m0 := by exact_mod_cast hm0
  have h1 : (m0 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0p : (0 : ℝ) < m0 := by linarith
  have hmp : (0 : ℝ) < m := by linarith
  have ht : (1 : ℝ) ≤ (m : ℝ) / m0 := by rw [le_div_iff₀ hm0p]; linarith
  have hr := Real.rpow_le_rpow_of_exponent_le ht hγ1
  rw [Real.rpow_one, Real.div_rpow hmp.le hm0p.le] at hr
  have hp0 : 0 < (m0 : ℝ) ^ γ := Real.rpow_pos_of_pos hm0p γ
  rw [div_le_div_iff₀ hp0 hm0p] at hr
  rw [div_le_div_iff₀ (mul_pos hc hmp) (mul_pos hc hm0p)]
  nlinarith

/-- **The coin bound for the sparsified link graphs.** -/
theorem sp_coin_le {U : ℕ → Finset V} {k : ℕ} {A : Finset (Finset V)} {Wf : V → Finset V}
    {Vs : Finset V} {c γ : ℝ} (hπ : ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1)
    (hVs : ∀ v ∈ Vs, v ∉ U (k + 1) ∧ Wf v ⊆ U (k + 1)) {w0 : ℕ} {pb : ℝ} (hpb0 : 0 ≤ pb)
    (hpb : ∀ v ∈ Vs, w0 ≤ (Wf v).card → spP c γ (Wf v).card ≤ pb) (S : Finset (Finset V)) :
    ∑ ω, pw (bernLaw (spPi A Wf Vs c γ)) ω * (if S ⊆ SpAll A Wf w0 ω Vs then 1 else 0) ≤
      pb ^ S.card := by
  classical
  set Cs := (univ : Finset (V × Sym2 V)).filter (fun i => i.1 ∈ Vs ∧ w0 ≤ (Wf i.1).card ∧
    ∀ y ∈ i.2, y ∈ U (k + 1)) with hCs
  set f : V × Sym2 V → Finset V := fun i => insert i.1 (univ.filter (fun y => y ∈ i.2)) with hf
  have hmemf : ∀ i y, y ∈ f i ↔ y = i.1 ∨ y ∈ i.2 := fun i y => by
    simp only [hf, mem_insert, mem_filter, mem_univ, true_and]
  refine coin_sub_le hπ Cs f ?_ hpb0 ?_ (fun ω => SpAll A Wf w0 ω Vs) ?_ S
  · intro i hi j hj hij
    have hi' := (mem_filter.1 (mem_coe.1 hi)).2
    have hj' := (mem_filter.1 (mem_coe.1 hj)).2
    have hi1 := hi'.1
    have hi3 := hi'.2.2
    have hj1 := hj'.1
    have hj3 := hj'.2.2
    have hij' : f i = f j := hij
    have e1 : i.1 = j.1 := by
      have : i.1 ∈ f j := hij' ▸ (hmemf i i.1).2 (Or.inl rfl)
      rcases (hmemf j i.1).1 this with h | h
      · exact h
      · exact absurd (hj3 _ h) (hVs i.1 hi1).1
    have e2 : i.2 = j.2 := by
      ext y
      constructor
      · intro hy
        have : y ∈ f j := hij' ▸ (hmemf i y).2 (Or.inr hy)
        rcases (hmemf j y).1 this with h | h
        · exact absurd (hi3 y hy) (h ▸ e1 ▸ (hVs i.1 hi1).1)
        · exact h
      · intro hy
        have : y ∈ f i := hij'.symm ▸ (hmemf j y).2 (Or.inr hy)
        rcases (hmemf i y).1 this with h | h
        · exact absurd (hj3 y hy) (h ▸ e1.symm ▸ (hVs j.1 hj1).1)
        · exact h
    exact Prod.ext e1 e2
  · intro i hi
    obtain ⟨hi1, hi2, -⟩ := (mem_filter.1 hi).2
    unfold spPi
    split_ifs
    · exact hpb i.1 hi1 hi2
    · exact hpb0
  · intro ω T hT
    obtain ⟨v, hv, hTv⟩ := mem_SpAll.1 hT
    obtain ⟨hw0, -, a, ha, b, hb, -, rfl, hω⟩ := mem_SpT.1 hTv
    refine ⟨(v, s(a, b)), mem_filter.2 ⟨mem_univ _, hv, hw0, fun y hy => ?_⟩, ?_, hω⟩
    · rcases Sym2.mem_iff.1 hy with rfl | rfl
      · exact (hVs v hv).2 ha
      · exact (hVs v hv).2 hb
    · ext y
      rw [hmemf]
      simp only [Sym2.mem_iff, mem_insert, mem_singleton]

end KSSS.Sec9
