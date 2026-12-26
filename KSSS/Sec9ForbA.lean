/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ConsC

/-!
# §9.2, the impact of forbidden configurations: Lemma 7.7 + Corollary 2.7

* `nest_law`, `prSub_nest`, `sum_filter_nest`: the law of a random set under the nested
  expectation `nest` (so that the joint bound (9.1) becomes `prSub P 𝒰 ≤ …`);
* `lcfg_card_le`, `lcfg_supp`: the configurations of `𝔏_{e,j}` have at most `j` elements, all of
  them `2`- or `3`-sets (with a mark);
* **`tail_Lcfg`**: if `Pr[𝒰 ⊆ ℛ] ≤ C'^{|𝒰|}(∏_{z ∈ 𝒰} π_z + b')` (the bound (9.1)), then
  `Pr[X(𝔏_{e,j})(ℛ) > 2γ (2C')^j (k + 2) 4^j (j + 1)^k y r² p³ |U_{k+1}|] ≤ 2 (js)^{js}/γ^s`
  (Lemma 7.7 gives `κ`, Corollary 2.7 the tail; the paper's "`n^{−2θ} p³ n^{1−ρ+o(1)}` forbidden
  candidates with probability `1 − n^{−ω(1)}`" with `r = n^{−θ}`, `γ = n^{o(1)}`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Sec7 KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

section NestLaw

variable {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)] {W : Type*} [Fintype W] [DecidableEq W]

/-- The law of a random set `f` under `nest`. -/
noncomputable def nestLaw (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f : E → ∀ x, Ωp x → Ωg → Finset W) (R : Finset W) : ℝ :=
  nest Pe μ μp μg (fun e x ω ω' => if f e x ω ω' = R then 1 else 0)

theorem nestLaw_nonneg {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    (f : E → ∀ x, Ωp x → Ωg → Finset W) (R : Finset W) : 0 ≤ nestLaw Pe μ μp μg f R := by
  unfold nestLaw nest
  refine sum_nonneg fun e _ => mul_nonneg (hPe e) (sum_nonneg fun x _ => mul_nonneg (hμ x)
    (sum_nonneg fun ω _ => mul_nonneg (hμp x ω) (sum_nonneg fun ω' _ =>
      mul_nonneg (hμg ω') ind_nonneg')))

/-- `Σ_R P(R) g(R) = E[g(f)]` for the law `P` of `f`. -/
theorem sum_nestLaw (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f : E → ∀ x, Ωp x → Ωg → Finset W) (g : Finset W → ℝ) :
    ∑ R, nestLaw Pe μ μp μg f R * g R = nest Pe μ μp μg (fun e x ω ω' => g (f e x ω ω')) := by
  have h1 : ∀ R, nestLaw Pe μ μp μg f R * g R =
      nest Pe μ μp μg (fun e x ω ω' => (if f e x ω ω' = R then 1 else 0) * g R) := by
    intro R
    unfold nestLaw nest
    rw [sum_mul]
    refine sum_congr rfl fun e _ => ?_
    rw [mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun x _ => ?_
    rw [mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun ω _ => ?_
    rw [mul_assoc, sum_mul]; congr 1
    refine sum_congr rfl fun ω' _ => ?_
    ring
  rw [sum_congr rfl fun R _ => h1 R, ← nest_sum]
  unfold nest
  refine sum_congr rfl fun e _ => congrArg _ (sum_congr rfl fun x _ => congrArg _
    (sum_congr rfl fun ω _ => congrArg _ (sum_congr rfl fun ω' _ => congrArg _ ?_)))
  show ∑ i, (if f e x ω ω' = i then (1 : ℝ) else 0) * g i = g (f e x ω ω')
  rw [sum_eq_single (f e x ω ω')]
  · simp
  · intro R _ hR; rw [if_neg (Ne.symm hR), zero_mul]
  · intro h; exact absurd (mem_univ _) h

theorem prSub_nest (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f : E → ∀ x, Ωp x → Ωg → Finset W) (U : Finset W) :
    prSub (nestLaw Pe μ μp μg f) U =
      nest Pe μ μp μg (fun e x ω ω' => if U ⊆ f e x ω ω' then 1 else 0) := by
  unfold prSub
  exact sum_nestLaw Pe μ μp μg f (fun R => if U ⊆ R then 1 else 0)

theorem sum_filter_nest (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f : E → ∀ x, Ωp x → Ωg → Finset W) (c : Finset W → Prop) [DecidablePred c] :
    ∑ R ∈ univ.filter c, nestLaw Pe μ μp μg f R =
      nest Pe μ μp μg (fun e x ω ω' => if c (f e x ω ω') then 1 else 0) := by
  rw [sum_filter]
  rw [← sum_nestLaw Pe μ μp μg f (fun R => if c R then 1 else 0)]
  exact sum_congr rfl fun R _ => by split_ifs <;> simp

end NestLaw

variable {U : ℕ → Finset V} {k j : ℕ} {𝔉 : Finset (Finset (Finset V))}

theorem piL_nonneg {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (z : Finset V × Fin 3) :
    0 ≤ piL U k r p z := by
  unfold piL
  split_ifs
  · positivity
  · positivity
  · unfold lam; positivity

/-- The configurations of `𝔏_{e,j}` have at most `j` elements. -/
theorem lcfg_card_le (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {e : Finset V}
    (he : e.card = 2) (S : Finset (Finset V × Fin 3)) (hS : Lcfg U k 𝔉 e S ≠ 0) :
    S.card ≤ j := by
  unfold Lcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨hd2, hd3, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  obtain ⟨h𝔉1, -⟩ := h𝔉 _ (mem_product.1 (mem_product.1 hd1).1).1
  have hfan := mem_product.1 (mem_product.1 hd1).1
  obtain ⟨hT3, heT, -⟩ := fan_spec he hfan.2
  have h1 : ((tEdges d.1.2).erase e).card = 2 := tEdges_erase_card he hT3 heT
  have h2 : ((d.1.1 \ {d.1.2}) \ d.2).card + d.2.card = (d.1.1 \ {d.1.2}).card :=
    card_sdiff_add_card_eq_card hd3
  have h3 : (d.1.1 \ {d.1.2}).card ≤ d.1.1.card := card_le_card sdiff_subset
  unfold lset
  have u1 := card_union_le (((tEdges d.1.2).erase e).image (fun x : Finset V => (x, (0 : Fin 3))) ∪
    ((d.1.1 \ {d.1.2}) \ d.2).image (fun x : Finset V => (x, (1 : Fin 3))))
    (d.2.image (fun x : Finset V => (x, (2 : Fin 3))))
  have u2 := card_union_le (((tEdges d.1.2).erase e).image (fun x : Finset V => (x, (0 : Fin 3))))
    (((d.1.1 \ {d.1.2}) \ d.2).image (fun x : Finset V => (x, (1 : Fin 3))))
  have i1 := card_image_le (s := (tEdges d.1.2).erase e) (f := fun x : Finset V => (x, (0 : Fin 3)))
  have i2 := card_image_le (s := (d.1.1 \ {d.1.2}) \ d.2) (f := fun x : Finset V => (x, (1 : Fin 3)))
  have i3 := card_image_le (s := d.2) (f := fun x : Finset V => (x, (2 : Fin 3)))
  omega

/-- The marked sets of size `2` or `3`. -/
def wsL (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V × Fin 3) :=
  ((univ : Finset V).powersetCard 2 ∪ (univ : Finset V).powersetCard 3) ×ˢ univ

theorem card_wsL_le : (wsL V).card ≤ 3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) := by
  unfold wsL
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  refine Nat.mul_le_mul_left 3 ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _
  · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _

theorem lcfg_supp (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {e : Finset V}
    (he : e.card = 2) (S : Finset (Finset V × Fin 3)) (hS : Lcfg U k 𝔉 e S ≠ 0) :
    S ⊆ wsL V := by
  unfold Lcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨hd2, hd3, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  obtain ⟨-, hTri⟩ := h𝔉 _ (mem_product.1 (mem_product.1 hd1).1).1
  intro z hz
  unfold wsL
  refine mem_product.2 ⟨?_, mem_univ _⟩
  unfold lset at hz
  rcases mem_union.1 hz with hz | hz
  · rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_union_left _ (mem_powersetCard.2 ⟨subset_univ _,
        (mem_tEdges.1 (mem_of_mem_erase hx)).2⟩)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_union_right _ (mem_powersetCard.2 ⟨subset_univ _,
        hTri x (mem_sdiff.1 (mem_sdiff.1 hx).1).1⟩)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    have : x ∈ d.1.1 := (mem_sdiff.1 (hd3 hx)).1
    exact mem_union_right _ (mem_powersetCard.2 ⟨subset_univ _, hTri x this⟩)

/-- **Lemma 7.7 + Corollary 2.7**: the tail of `X(𝔏_{e,j})` from the joint bound (9.1). -/
theorem tail_Lcfg (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {r p y z C' b' ε γ : ℝ}
    {s : ℕ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hws : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k \ U (k + 1)) (hyz : z ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card)
    (hC : 1 ≤ 2 * C') (hb' : 0 ≤ b') (hε0 : 0 ≤ ε)
    (hεW : ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ j ≤ 1)
    (hbε : ∀ m ≤ j * s, (2 * C') ^ m * b' ≤ ε ^ m) (hγ : 0 < γ)
    {P : Finset (Finset V × Fin 3) → ℝ} (hP : ∀ R, 0 ≤ P R)
    (hpr : ∀ 𝒰 : Finset (Finset V × Fin 3), 𝒰.card ≤ j * s →
      prSub P 𝒰 ≤ C' ^ 𝒰.card * (∏ z ∈ 𝒰, piL U k r p z + b')) :
    ∑ R ∈ univ.filter (fun R => 2 * γ * ((2 * C') ^ j * (((k : ℝ) + 2) * 4 ^ j *
        ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card)) < Xc (Lcfg U k 𝔉 e) R), P R ≤
      2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γ ^ s := by
  set x := Lcfg U k 𝔉 e
  set Λ := ((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card
  have hC0 : 0 ≤ C' := by linarith
  have hRHS : 0 ≤ 2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γ ^ s := by positivity
  have h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮 := fun 𝒮 h𝒮 =>
    ⟨(hws.1 𝒮 h𝒮).1, (hws.1 𝒮 h𝒮).2.1⟩
  have hx : ∀ S, j < S.card → x S = 0 := fun S hS => by
    by_contra h; exact absurd (lcfg_card_le h𝔉 he S h) (by omega)
  have hΛ0 : 0 ≤ Λ := by positivity
  by_cases hne : ∃ S, x S ≠ 0
  swap
  · push_neg at hne
    refine le_trans (le_of_eq (sum_eq_zero fun R hR => ?_)) hRHS
    have hX : Xc x R = 0 := by
      unfold Xc; exact sum_eq_zero fun S _ => by rw [hne S]; simp
    exfalso
    rw [mem_filter, hX] at hR
    have : 0 ≤ 2 * γ * ((2 * C') ^ j * Λ) := by positivity
    linarith [hR.2]
  have hpr' : ∀ 𝒰 : Finset (Finset V × Fin 3), 𝒰.card ≤ j * s →
      prSub P 𝒰 ≤ 2 * ∏ z ∈ 𝒰, (2 * C' * piL U k r p z + ε) := by
    intro 𝒰 h𝒰
    refine (hpr 𝒰 h𝒰).trans ?_
    refine le_trans ?_ (wd_shift hC0 (fun z => piL_nonneg hr0 hp0 z) hε0 𝒰 (hbε 𝒰.card h𝒰))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 (by linarith) _) ?_
    exact add_nonneg (prod_nonneg fun z _ => piL_nonneg hr0 hp0 z) hb'
  have hd : 1 ≤ j := by omega
  have hWs : (wsL V).card + 1 ≤ 3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 := by
    have := card_wsL_le (V := V); omega
  have hεW' : ε * (((wsL V).card + 1 : ℕ) : ℝ) ^ j ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hWs) _) hε0) hεW
  have ht := tail_shift_le_supp (π := fun z => 2 * C' * piL U k r p z) hP
    (by norm_num : (0 : ℝ) < 2) (fun S hS => lcfg_supp h𝔉 he S hS) hd hx
    (fun z => mul_nonneg (by linarith) (piL_nonneg hr0 hp0 z)) hne hε0 hεW' hpr' hγ
  have hκ : kappa x (fun z => 2 * C' * piL U k r p z) ≤ (2 * C') ^ j * Λ := by
    refine (KSSS.P810.kappa_scale_le hx hC (fun z => piL_nonneg hr0 hp0 z)).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    exact lemma_7_7 hU hn hr0 hr1 hp0 hp1 hy hz hws hj he heU hyz
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => hP R) ht
  intro R hR
  rw [mem_filter] at hR ⊢
  refine ⟨hR.1, le_trans ?_ hR.2.le⟩
  exact mul_le_mul_of_nonneg_left hκ (by positivity)

end KSSS.Sec9
