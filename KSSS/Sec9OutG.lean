/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutF

/-!
# §9.4: the output on the extended space

The five layers (coupling coins, `(θ, R)`, process coins, greedy coins, sparsification coins) form one finite
space with the kernel `kap5` over `Θ`.

* `kap5_sum`, `extW_nest5`: the kernel is a probability for every `θ`, and expectations are `nest5`;
* `joint_rOut`: the joint bound for the marked set `rOut 𝓘 (𝓓 ∪ 𝓜)` with the weights of Lemma 7.9 at any
  level `i ≥ k`, from `wd_out`;
* `lost_tail`: Lemma 7.9 + Corollary 2.7 for `rOut`;
* **`step_abs`**: strong well-distributedness of `(𝓘, 𝓓 ∪ 𝓜)` and the failure bound of
  `CovOut ∧ IG2 ∧ IG3 ∧ IG4` for the updated data.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

section Kernel

variable {E Θ ΩR Ωg Ωs : Type*} [Fintype E] [Fintype Θ] [Fintype ΩR] [Fintype Ωg] [Fintype Ωs]
  {Ωp : Θ × ΩR → Type*} [∀ x, Fintype (Ωp x)]

/-- The kernel of the five layers. -/
def kap5 (Pe : E → ℝ) (μR : ΩR → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (z : E × (Σ x : Θ × ΩR, Ωp x × Ωg × Ωs)) : ℝ :=
  Pe z.1 * μR z.2.1.2 * μp z.2.1 z.2.2.1 * μg z.2.2.2.1 * μs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2

/-- The projection to `Θ`. -/
def piT (z : E × (Σ x : Θ × ΩR, Ωp x × Ωg × Ωs)) : Θ := z.2.1.1

theorem extW_nest5 (ν : Θ → ℝ) (Pe : E → ℝ) (μR : ΩR → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) :
    ∑ z, extW ν piT (kap5 Pe μR μp μg μs) z * f z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 =
      nest5 Pe (fun x : Θ × ΩR => ν x.1 * μR x.2) μp μg μs f := by
  rw [nest5_flat]
  refine sum_congr rfl fun z _ => ?_
  congr 1
  unfold extW kap5 w5 piT
  ring

theorem kap5_nonneg {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μR : ΩR → ℝ} (hμR : ∀ x, 0 ≤ μR x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    {μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ} (hμs : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (z : E × (Σ x : Θ × ΩR, Ωp x × Ωg × Ωs)) : 0 ≤ kap5 Pe μR μp μg μs z := by
  unfold kap5
  have := hPe z.1; have := hμR z.2.1.2; have := hμp z.2.1 z.2.2.1; have := hμg z.2.2.2.1
  have := hμs z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2
  positivity

theorem kap5_sum [DecidableEq Θ] {Pe : E → ℝ} (hPe1 : ∑ e, Pe e = 1) {μR : ΩR → ℝ}
    (hμR1 : ∑ x, μR x = 1) {μp : ∀ x, Ωp x → ℝ} (hμp1 : ∀ x, ∑ ω, μp x ω = 1) {μg : Ωg → ℝ}
    (hμg1 : ∑ ω, μg ω = 1) {μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ}
    (hμs1 : ∀ e x ω ω', ∑ ω'', μs e x ω ω' ω'' = 1) (θ : Θ) :
    ∑ z ∈ univ.filter (fun z : E × (Σ x : Θ × ΩR, Ωp x × Ωg × Ωs) => piT z = θ),
      kap5 Pe μR μp μg μs z = 1 := by
  have h1 := extW_nest5 (fun θ' => if θ' = θ then (1 : ℝ) else 0) Pe μR μp μg μs
    (fun _ _ _ _ _ => 1)
  rw [nest5_dep4 Pe _ μp μg μs (fun e x ω ω' _ => hμs1 e x ω ω') (fun _ _ _ _ => 1),
    nest_dep1 Pe _ hμp1 hμg1 (fun _ _ => (1 : ℝ))] at h1
  have h2 : ∑ x : Θ × ΩR, (if x.1 = θ then (1 : ℝ) else 0) * μR x.2 * 1 = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [mul_one, ← mul_sum, hμR1]
    simp
    exact hμR1
  rw [h2] at h1
  simp only [mul_one, hPe1] at h1
  rw [sum_filter, ← h1]
  refine sum_congr rfl fun z _ => ?_
  by_cases h : piT z = θ
  · simp [extW, h]
  · simp [extW, h]

end Kernel

/-! ### Levels -/

theorem lam_mono_lev {U : ℕ → Finset V} {k i ℓ : ℕ} (hU : IsVortex U ℓ) (hki : k ≤ i) (hi : i ≤ ℓ)
    (hm : 0 < (U i).card) (T : Finset V) : lam U k T ≤ lam U i T := by
  have hUi : IsVortex U i := ⟨hU.1, fun j hj => hU.2 j (by omega)⟩
  have h0 : lev U k T ≤ lev U i T :=
    Finset.sup_mono (filter_subset_filter _ (range_subset_range.2 (by omega)))
  have h1 : (U (lev U i T)).card ≤ (U (lev U k T)).card := card_le_card (hUi.anti h0 (lev_le T))
  have h2 : 0 < (U (lev U i T)).card := lt_of_lt_of_le hm (card_U_le_lev hUi T)
  unfold lam
  exact one_div_le_one_div_of_le (by exact_mod_cast h2) (by exact_mod_cast h1)

theorem sub_rOut {I D' : Finset (Finset V)} {𝒰 : Finset (Finset V × Fin 3)} (h : 𝒰 ⊆ rOut EG I D') :
    (∀ e ∈ mk 0 𝒰, (e.card = 2 ∧ e ∈ EG) ∧ e ∉ edgesOf (I ∪ D')) ∧ mk 1 𝒰 ⊆ I ∧ mk 2 𝒰 ⊆ D' := by
  classical
  have key : ∀ (j : Fin 3) (x : Finset V), (x, j) ∈ 𝒰 →
      (j = 0 ∧ (x.card = 2 ∧ x ∈ EG) ∧ x ∉ edgesOf (I ∪ D')) ∨ (j = 1 ∧ x ∈ I) ∨ (j = 2 ∧ x ∈ D') :=
    fun j x hx => (mem_filter.1 (h hx)).2
  refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases key 0 e (mem_mk.1 he) with h0 | h1 | h2
    · exact h0.2
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
  · rcases key 1 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact h1.2
    · exact absurd h2.1 (by decide)
  · rcases key 2 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2

open Classical in
/-- **The joint bound for `rOut`** from a strong well-distributedness bound with levels up to `k`. -/
theorem joint_rOut {Z : Type*} [Fintype Z] {W : Z → ℝ} (hW : ∀ z, 0 ≤ W z)
    {I D' : Z → Finset (Finset V)} {U : ℕ → Finset V} {k i ℓ : ℕ} {p C β : ℝ} (hU : IsVortex U ℓ)
    (hki : k ≤ i) (hi : i ≤ ℓ) (hm : 0 < (U i).card) (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hβ : 0 ≤ β)
    (hwd : ∀ Is Ds Es : Finset (Finset V), (∀ e ∈ Es, e.card = 2 ∧ e ∈ EG) → Disjoint Es (edgesOf Ds) →
      ∑ z, W z * (if Is ⊆ I z ∧ Ds ⊆ D' z ∧ Disjoint Es (edgesOf (I z)) then 1 else 0) ≤
        C ^ (Is.card + Ds.card + Es.card) *
          (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lam U k T) + β))
    (𝒰 : Finset (Finset V × Fin 3)) :
    ∑ z, W z * (if 𝒰 ⊆ rOut EG (I z) (D' z) then 1 else 0) ≤
      C ^ 𝒰.card * (∏ x ∈ 𝒰, piL U i 1 p x + β) := by
  have hlam0 : ∀ j T, 0 ≤ lam U j T := fun j T => by unfold lam; positivity
  have hprod : ∏ x ∈ 𝒰, piL U i 1 p x = p ^ (mk 0 𝒰).card *
      ((Fintype.card V : ℝ) ^ (mk 1 𝒰).card)⁻¹ * ∏ T ∈ mk 2 𝒰, (p * lam U i T) := by
    rw [prod_mk 𝒰 (piL U i 1 p), prod_congr rfl fun x _ => piL_zero 1 p x,
      prod_congr rfl fun x _ => piL_one 1 p x, prod_congr rfl fun x _ => piL_two 1 p x, prod_const,
      prod_const, one_mul, one_div, inv_pow]
  have hR0 : 0 ≤ C ^ 𝒰.card * (∏ x ∈ 𝒰, piL U i 1 p x + β) := by
    rw [hprod]
    have : 0 ≤ ∏ T ∈ mk 2 𝒰, (p * lam U i T) := prod_nonneg fun T _ => mul_nonneg hp0 (hlam0 i T)
    positivity
  by_cases hc : (∀ e ∈ mk 0 𝒰, e.card = 2 ∧ e ∈ EG) ∧ Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰))
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun z _ => ?_)) hR0
    rw [if_neg, mul_zero]
    intro h
    obtain ⟨h0, -, h2⟩ := sub_rOut h
    exact hc ⟨fun e he => (h0 e he).1, disjoint_left.2 fun e he he' => (h0 e he).2
      (edgesOf_mono (h2.trans subset_union_right) he')⟩
  have h := hwd (mk 1 𝒰) (mk 2 𝒰) (mk 0 𝒰) hc.1 hc.2
  refine le_trans (sum_le_sum fun z _ => mul_le_mul_of_nonneg_left
    (ite_one_zero_mono fun hz => ?_) (hW z)) (h.trans ?_)
  · obtain ⟨h0, h1, h2⟩ := sub_rOut hz
    exact ⟨h1, h2, disjoint_left.2 fun e he he' => (h0 e he).2 (edgesOf_mono subset_union_left he')⟩
  · have hcard : (mk 1 𝒰).card + (mk 2 𝒰).card + (mk 0 𝒰).card = 𝒰.card := by
      rw [card_mk 𝒰]; omega
    rw [hcard, hprod]
    refine mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (pow_nonneg hC _)
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun T _ => mul_nonneg hp0 (hlam0 k T))
      fun T _ => mul_le_mul_of_nonneg_left (lam_mono_lev hU hki hi hm T) hp0) (by positivity)

open Classical in
/-- **Lemma 7.9 + Corollary 2.7 for `rOut`.** -/
theorem lost_tail {Z : Type*} [Fintype Z] {W : Z → ℝ} (hW : ∀ z, 0 ≤ W z)
    {I D' : Z → Finset (Finset V)} {U : ℕ → Finset V} {i i' j : ℕ} {𝔉 : Finset (Finset (Finset V))}
    (hU : IsVortex U (i + 1)) (hn : 1 ≤ (U i).card) (hi : i ≤ i') (hi' : i' ≤ i + 1)
    {p y z C b' ε γ : ℝ} {s : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hws : IsWellSpread U i j y z 𝔉) (hj : 4 ≤ j) {Q : Finset (Finset V)}
    (hQ : ∀ e ∈ Q, e.card = 2 ∧ e ⊆ U i) (hVQ : (vset Q).card ≤ 4)
    (hyz : z ≤ y * p ^ (4 + 1) * (U i').card)
    (hC : 1 ≤ 2 * C) (hb' : 0 ≤ b') (hε0 : 0 ≤ ε)
    (hεW : ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (4 + j) ≤ 1)
    (hbε : ∀ m ≤ (4 + j) * s, (2 * C) ^ m * b' ≤ ε ^ m) (hγ : 0 < γ)
    (hpr : ∀ 𝒰 : Finset (Finset V × Fin 3),
      ∑ x, W x * (if 𝒰 ⊆ rOut EG (I x) (D' x) then 1 else 0) ≤
        C ^ 𝒰.card * (∏ x ∈ 𝒰, piL U i 1 p x + b')) :
    ∑ x, W x * (if thrR U i i' C y p γ Q j < Xc (Rcfg U i' 𝔉 Q) (rOut EG (I x) (D' x)) then 1 else 0) ≤
      2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γ ^ s := by
  set P : Finset (Finset V × Fin 3) → ℝ := fun R =>
    ∑ x, W x * (if rOut EG (I x) (D' x) = R then 1 else 0) with hP
  have hP0 : ∀ R, 0 ≤ P R := fun R => sum_nonneg fun x _ => mul_nonneg (hW x) ind_nonneg'
  have h := tail_Rcfg (P := P) hU hn hi hi' hp0 hp1 hy hz hws hj hQ hVQ hyz hC hb' hε0 hεW hbε hγ hP0
    (fun 𝒰 _ => by
      refine le_trans (le_of_eq ?_) (hpr 𝒰)
      unfold prSub
      exact sum_law W (fun x => rOut EG (I x) (D' x)) (fun R => if 𝒰 ⊆ R then (1 : ℝ) else 0))
  refine le_trans (le_of_eq ?_) h
  rw [sum_filter, ← sum_law W (fun x => rOut EG (I x) (D' x))
    (fun R => if thrR U i i' C y p γ Q j < Xc (Rcfg U i' 𝔉 Q) R then (1 : ℝ) else 0)]
  exact sum_congr rfl fun R _ => by split_ifs <;> simp [hP]

/-- The sets `Q` of at most `6` pairs. -/
def Qset (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset (Finset V)) :=
  (range 7).biUnion (fun j => ((univ : Finset V).powersetCard 2).powersetCard j)

theorem card_Qset (hN : 1 ≤ Fintype.card V) : (Qset V).card ≤ 7 * Fintype.card V ^ 12 := by
  unfold Qset
  refine card_biUnion_le.trans ((sum_le_sum (g := fun _ => Fintype.card V ^ 12)
    fun j hj => ?_).trans (by simp))
  have hj6 : j ≤ 6 := by have := mem_range.1 hj; omega
  rw [card_powersetCard, card_powersetCard, card_univ]
  calc ((Fintype.card V).choose 2).choose j ≤ ((Fintype.card V).choose 2) ^ j := Nat.choose_le_pow _ _
    _ ≤ (Fintype.card V ^ 2) ^ j := Nat.pow_le_pow_left (Nat.choose_le_pow _ _) _
    _ = Fintype.card V ^ (2 * j) := (pow_mul _ _ _).symm
    _ ≤ Fintype.card V ^ 12 := Nat.pow_le_pow_right hN (by omega)

theorem mem_Qset {Q : Finset (Finset V)} (hQ2 : ∀ e ∈ Q, e.card = 2) (h : (vset Q).card ≤ 4) :
    Q ∈ Qset V := by
  refine mem_biUnion.2 ⟨Q.card, mem_range.2 (by have := card_edges_le_six hQ2 h; omega), ?_⟩
  exact mem_powersetCard.2 ⟨fun e he => mem_powersetCard.2 ⟨subset_univ _, hQ2 e he⟩, rfl⟩

end KSSS.Sec9
