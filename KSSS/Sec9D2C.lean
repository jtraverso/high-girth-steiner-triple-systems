/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2B

/-!
# §9.3, `D₂`: the sparsification layer

The marked set of Lemma 7.8 has a fourth mark: triangles `v'uu'` with `uu' ∈ S_{v'}`. These are
decided by the sparsification coins, a fifth layer of randomness whose law (independent coins with
probabilities `≤ π̄`) may depend on the outcome of the first four layers.

* `nest5`: the five-layer expectation; `nest5_le` (integrating out the last layer);
* `coin_sub_le`: if every element `T` of a random set `Sp(ω)` comes from a successful coin `i` with
  `f i = T`, `π i ≤ π̄`, and `f` is injective on the possible coins, then `Pr[S ⊆ Sp] ≤ π̄^{|S|}`;
* `lift4` (a marked set with marks `0,1,2` plus a set of triangles with mark `3`), `dn3`, `mk3`,
  the product and cardinality splits;
* **`consist_lift`**: a joint bound `K^{|𝒰|}(∏ π₃ + β)` for the first four layers and the coin
  bound give `Pr[𝒰 ⊆ lift4] ≤ K^{|𝒰|}(∏ π₄ + β)` when `π₄` restricts to `π₃` and
  `π̄ ≤ π₄(T, 3)`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

section Nest5

variable {E X Ωg Ωs : Type*} [Fintype E] [Fintype X] [Fintype Ωg] [Fintype Ωs] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

/-- The five-layer expectation (the last law may depend on the outcome of the first four layers). -/
def nest5 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) : ℝ :=
  ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * ∑ ω', μg ω' * ∑ ω'', μs e x ω ω' ω'' * f e x ω ω' ω''

/-- Integrating out the last layer. -/
theorem nest5_le {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (f : E → ∀ x, Ωp x → Ωg → Ωs → ℝ)
    (g : E → ∀ x, Ωp x → Ωg → ℝ) {c : ℝ}
    (h : ∀ e x ω ω', μ x ≠ 0 → ∑ ω'', μs e x ω ω' ω'' * f e x ω ω' ω'' ≤ c * g e x ω ω') :
    nest5 Pe μ μp μg μs f ≤ c * nest Pe μ μp μg g := by
  have heq : c * nest Pe μ μp μg g =
      ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * ∑ ω', μg ω' * (c * g e x ω ω') := by
    unfold nest
    simp only [Finset.mul_sum]
    exact sum_congr rfl fun e _ => sum_congr rfl fun x _ => sum_congr rfl fun ω _ =>
      sum_congr rfl fun ω' _ => by ring
  rw [heq]
  unfold nest5
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hPe e)
  by_cases hx : μ x = 0
  · rw [hx, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h e x ω ω' hx) (hμg ω')) (hμp x ω)) (hμ x)

end Nest5

/-- **Coin bound**: a random set whose elements come from successful coins of probability `≤ π̄`,
through a map injective on the possible coins. -/
theorem coin_sub_le {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α] {π : ι → ℝ}
    (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (Cs : Finset ι) (f : ι → α)
    (hinj : Set.InjOn f (Cs : Set ι)) {pb : ℝ} (hpb0 : 0 ≤ pb) (hpb : ∀ i ∈ Cs, π i ≤ pb)
    (Sp : (ι → Bool) → Finset α)
    (hSp : ∀ ω, ∀ T ∈ Sp ω, ∃ i ∈ Cs, f i = T ∧ ω i = true) (S : Finset α) :
    ∑ ω, pw (bernLaw π) ω * (if S ⊆ Sp ω then 1 else 0) ≤ pb ^ S.card := by
  classical
  have hP := isPMF_bernLaw hπ
  by_cases hall : ∀ T ∈ S, ∃ i ∈ Cs, f i = T
  swap
  · push_neg at hall
    obtain ⟨T, hT, hno⟩ := hall
    have h0 : ∀ ω, ¬ S ⊆ Sp ω := fun ω hS => by
      obtain ⟨i, hi, hfi, -⟩ := hSp ω T (hS hT)
      exact hno i hi hfi
    rw [sum_eq_zero fun ω _ => by rw [if_neg (h0 ω), mul_zero]]
    exact pow_nonneg hpb0 _
  set S' := Cs.filter (fun i => f i ∈ S) with hS'
  have himg : S'.image f = S := by
    ext T
    constructor
    · intro hT
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hT
      exact (mem_filter.1 hi).2
    · intro hT
      obtain ⟨i, hi, hfi⟩ := hall T hT
      exact mem_image.2 ⟨i, mem_filter.2 ⟨hi, hfi ▸ hT⟩, hfi⟩
  have hcard : S'.card = S.card := by
    rw [← himg, card_image_of_injOn (hinj.mono (by
      intro i hi; exact (mem_filter.1 (mem_coe.1 hi)).1))]
  have hc := pProb_cylinder hP S' (fun _ => true)
  unfold pProb pE at hc
  calc ∑ ω, pw (bernLaw π) ω * (if S ⊆ Sp ω then 1 else 0)
      ≤ ∑ ω, pw (bernLaw π) ω * (if ∀ i ∈ S', ω i = true then 1 else 0) := by
        refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (ite_one_zero_mono ?_)
          (pw_nonneg hP ω)
        intro h i hi
        obtain ⟨hiC, hiS⟩ := mem_filter.1 hi
        obtain ⟨j, hj, hfj, hωj⟩ := hSp ω (f i) (h hiS)
        rw [← hinj (mem_coe.2 hj) (mem_coe.2 hiC) hfj]
        exact hωj
    _ = ∏ i ∈ S', bernLaw π i true :=
        (sum_congr rfl fun ω _ => congrArg _ (ite_one_zero_congr Iff.rfl)).trans hc
    _ ≤ ∏ _i ∈ S', pb := by
        refine prod_le_prod₀ (fun i _ => (hπ i).1) fun i hi => ?_
        simp only [bernLaw, if_true]
        exact hpb i (mem_filter.1 hi).1
    _ = pb ^ S.card := by rw [prod_const, hcard]

/-! ### Four marks from three marks and a set of triangles -/

/-- Marks `0, 1, 2` from `Rx`, mark `3` from `Sp`. -/
def lift4 (Rx : Finset (Finset V × Fin 3)) (Sp : Finset (Finset V)) :
    Finset (Finset V × Fin 4) :=
  Rx.image (fun z => (z.1, Fin.castSucc z.2)) ∪ Sp.image (fun T => (T, 3))

/-- The elements of `𝒰` with marks `0, 1, 2`, as a three-marked set. -/
def dn3 (𝒰 : Finset (Finset V × Fin 4)) : Finset (Finset V × Fin 3) :=
  univ.filter (fun z => (z.1, Fin.castSucc z.2) ∈ 𝒰)

/-- The triangles of `𝒰` with mark `3`. -/
def mk3 (𝒰 : Finset (Finset V × Fin 4)) : Finset (Finset V) :=
  (𝒰.filter (fun z => z.2 = 3)).image Prod.fst

theorem castSucc_ne_three (i : Fin 3) : Fin.castSucc i ≠ (3 : Fin 4) := by
  fin_cases i <;> decide

theorem fin4_cases (i : Fin 4) : i = 3 ∨ ∃ j : Fin 3, i = Fin.castSucc j := by
  fin_cases i
  · exact Or.inr ⟨0, rfl⟩
  · exact Or.inr ⟨1, rfl⟩
  · exact Or.inr ⟨2, rfl⟩
  · exact Or.inl rfl

theorem sub_lift4 {Rx : Finset (Finset V × Fin 3)} {Sp : Finset (Finset V)}
    {𝒰 : Finset (Finset V × Fin 4)} (h : 𝒰 ⊆ lift4 Rx Sp) : dn3 𝒰 ⊆ Rx ∧ mk3 𝒰 ⊆ Sp := by
  constructor
  · intro z hz
    have h1 := h (mem_filter.1 hz).2
    unfold lift4 at h1
    rcases mem_union.1 h1 with h2 | h2
    · obtain ⟨w, hw, hwz⟩ := mem_image.1 h2
      have e1 : w.1 = z.1 := (Prod.ext_iff.1 hwz).1
      have e2 : w.2 = z.2 := Fin.castSucc_injective _ (Prod.ext_iff.1 hwz).2
      rw [show z = w from Prod.ext e1.symm e2.symm]; exact hw
    · obtain ⟨T, -, hT⟩ := mem_image.1 h2
      exact absurd (congrArg Prod.snd hT).symm (castSucc_ne_three z.2)
  · intro T hT
    obtain ⟨z, hz, rfl⟩ := mem_image.1 hT
    obtain ⟨hz𝒰, hz3⟩ := mem_filter.1 hz
    have h1 := h hz𝒰
    unfold lift4 at h1
    rcases mem_union.1 h1 with h2 | h2
    · obtain ⟨w, -, hwz⟩ := mem_image.1 h2
      exact absurd ((Prod.ext_iff.1 hwz).2.trans hz3) (castSucc_ne_three w.2)
    · obtain ⟨T', hT', hT'z⟩ := mem_image.1 h2
      rw [← hT'z]; exact hT'

theorem filter_ne3_eq (𝒰 : Finset (Finset V × Fin 4)) :
    𝒰.filter (fun z => ¬ z.2 = 3) = (dn3 𝒰).image (fun z => (z.1, Fin.castSucc z.2)) := by
  ext z
  simp only [mem_filter, mem_image, dn3, mem_univ, true_and]
  constructor
  · rintro ⟨hz, hz3⟩
    rcases fin4_cases z.2 with h | ⟨j, hj⟩
    · exact absurd h hz3
    · exact ⟨(z.1, j), by rw [← hj]; exact hz, Prod.ext rfl hj.symm⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨hw, castSucc_ne_three w.2⟩

theorem inj_castSucc : Function.Injective (fun z : Finset V × Fin 3 => (z.1, Fin.castSucc z.2)) :=
  fun z w h => Prod.ext (Prod.ext_iff.1 h).1 (Fin.castSucc_injective _ (Prod.ext_iff.1 h).2)

theorem card_dn3_mk3 (𝒰 : Finset (Finset V × Fin 4)) :
    𝒰.card = (dn3 𝒰).card + (mk3 𝒰).card := by
  have h1 := card_filter_add_card_filter_not (s := 𝒰) (fun z => z.2 = 3)
  rw [filter_ne3_eq, card_image_of_injective _ inj_castSucc] at h1
  have h2 : (mk3 𝒰).card = (𝒰.filter (fun z => z.2 = 3)).card := by
    unfold mk3
    refine card_image_of_injOn fun z hz w hw h => ?_
    exact Prod.ext h ((mem_filter.1 hz).2.trans (mem_filter.1 hw).2.symm)
  omega

theorem prod_dn3_mk3 (𝒰 : Finset (Finset V × Fin 4)) (f : Finset V × Fin 4 → ℝ) :
    ∏ z ∈ 𝒰, f z = (∏ z ∈ dn3 𝒰, f (z.1, Fin.castSucc z.2)) * ∏ T ∈ mk3 𝒰, f (T, 3) := by
  rw [← prod_filter_not_mul_prod_filter 𝒰 (fun z => z.2 = 3), filter_ne3_eq,
    prod_image fun z _ w _ h => inj_castSucc h]
  congr 1
  unfold mk3
  rw [prod_image fun z hz w hw h =>
    Prod.ext h ((mem_filter.1 hz).2.trans (mem_filter.1 hw).2.symm)]
  refine prod_congr rfl fun z hz => ?_
  rw [show z = (z.1, 3) from Prod.ext rfl (mem_filter.1 hz).2]

/-- **The joint bound with the sparsification layer.** -/
theorem consist_lift {E X Ωg Ωs : Type*} [Fintype E] [Fintype X] [Fintype Ωg] [Fintype Ωs]
    {Ωp : X → Type*} [∀ x, Fintype (Ωp x)] {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ}
    (hμg : ∀ ω, 0 ≤ μg ω) (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ)
    (hμs : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (Rx : E → ∀ x, Ωp x → Ωg → Finset (Finset V × Fin 3))
    (Sp : E → ∀ x, Ωp x → Ωg → Ωs → Finset (Finset V))
    {π3 : Finset V × Fin 3 → ℝ} {π4 : Finset V × Fin 4 → ℝ} {K β pb : ℝ}
    (hK : 1 ≤ K) (hβ : 0 ≤ β) (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) (hπ3 : ∀ z, 0 ≤ π3 z)
    (h43 : ∀ z, π3 z ≤ π4 (z.1, Fin.castSucc z.2)) (hpb4 : ∀ T, pb ≤ π4 (T, 3))
    (h3 : ∀ 𝒱 : Finset (Finset V × Fin 3),
      nest Pe μ μp μg (fun e x ω ω' => if 𝒱 ⊆ Rx e x ω ω' then 1 else 0) ≤
        K ^ 𝒱.card * (∏ z ∈ 𝒱, π3 z + β))
    (hsp : ∀ e x ω ω', μ x ≠ 0 → ∀ S : Finset (Finset V),
      ∑ ω'', μs e x ω ω' ω'' * (if S ⊆ Sp e x ω ω' ω'' then 1 else 0) ≤ pb ^ S.card)
    (𝒰 : Finset (Finset V × Fin 4)) :
    nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
        if 𝒰 ⊆ lift4 (Rx e x ω ω') (Sp e x ω ω' ω'') then 1 else 0) ≤
      K ^ 𝒰.card * (∏ z ∈ 𝒰, π4 z + β) := by
  set 𝒱 := dn3 𝒰
  set B := mk3 𝒰
  have h1 := nest5_le hPe hμ hμp hμg μs
    (fun e x ω ω' ω'' => if 𝒰 ⊆ lift4 (Rx e x ω ω') (Sp e x ω ω' ω'') then (1 : ℝ) else 0)
    (fun e x ω ω' => if 𝒱 ⊆ Rx e x ω ω' then (1 : ℝ) else 0) (c := pb ^ B.card)
    (fun e x ω ω' hx => by
      by_cases hV : 𝒱 ⊆ Rx e x ω ω'
      · rw [if_pos hV, mul_one]
        exact le_trans (sum_le_sum fun ω'' _ => mul_le_mul_of_nonneg_left
          (ite_one_zero_mono (q := B ⊆ Sp e x ω ω' ω'') fun h => (sub_lift4 h).2) (hμs e x ω ω' ω'')) (hsp e x ω ω' hx B)
      · rw [if_neg hV, mul_zero]
        refine le_of_eq (sum_eq_zero fun ω'' _ => ?_)
        rw [if_neg (fun h => hV (sub_lift4 h).1), mul_zero])
  have hP3 : 0 ≤ ∏ z ∈ 𝒱, π3 z := prod_nonneg fun z _ => hπ3 z
  have hsplit : pb ^ B.card * ∏ z ∈ 𝒱, π3 z ≤ ∏ z ∈ 𝒰, π4 z := by
    rw [prod_dn3_mk3 𝒰 π4, mul_comm]
    refine mul_le_mul (prod_le_prod₀ (fun z _ => hπ3 z) fun z _ => h43 z) ?_
      (by rw [← prod_const]; exact prod_nonneg fun _ _ => hpb0)
      ((hP3).trans (prod_le_prod₀ (fun z _ => hπ3 z) fun z _ => h43 z))
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => hpb0) fun T _ => hpb4 T
  have hcard : 𝒰.card = 𝒱.card + B.card := card_dn3_mk3 𝒰
  have hKV : K ^ 𝒱.card ≤ K ^ 𝒰.card := pow_le_pow_right₀ hK (by omega)
  have hpbB : pb ^ B.card ≤ 1 := pow_le_one₀ hpb0 hpb1
  have hpbB0 : 0 ≤ pb ^ B.card := pow_nonneg hpb0 _
  refine h1.trans ((mul_le_mul_of_nonneg_left (h3 𝒱) hpbB0).trans ?_)
  have hK0 : 0 ≤ K ^ 𝒱.card := pow_nonneg (by linarith) _
  calc pb ^ B.card * (K ^ 𝒱.card * (∏ z ∈ 𝒱, π3 z + β))
      = K ^ 𝒱.card * (pb ^ B.card * ∏ z ∈ 𝒱, π3 z + pb ^ B.card * β) := by ring
    _ ≤ K ^ 𝒱.card * (∏ z ∈ 𝒰, π4 z + β) := by
        refine mul_le_mul_of_nonneg_left (add_le_add hsplit ?_) hK0
        nlinarith [mul_nonneg hβ (sub_nonneg.2 hpbB)]
    _ ≤ K ^ 𝒰.card * (∏ z ∈ 𝒰, π4 z + β) :=
        mul_le_mul_of_nonneg_right hKV (by linarith [(mul_nonneg hpbB0 hP3).trans hsplit])

end KSSS.Sec9
