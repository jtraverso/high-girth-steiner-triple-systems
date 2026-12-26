/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ConsA
public import KSSS.Lemma77

/-!
# §9.2, the consistency bound (9.1): the random set of Lemma 7.7 and bookkeeping

* `rSet`: the random set `ℛ ⊆ (sets of vertices) × {0, 1, 2}` to which Lemma 7.7 is applied:
  mark `0` on the edges of `R` uncovered by `𝓘`, mark `1` on `𝓘`, mark `2` on `𝓓 ∪ 𝓜* ∪ 𝓜†`
  (the paper's `π_e`, `π_{T,1}`, `π_{T,2}`);
* `mk j 𝒰`: the elements of `𝒰` with mark `j`; `sub_rSet`, `card_mk`, `prod_mk`;
* `nest`: the nested expectation over coupling coins, `(θ, R)`, process and greedy coins;
  `nest_sum`, `nest_mono`;
* `card_edgesOf_disj`: pairwise edge-disjoint triangles have `3|𝒯|` edges.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The random set of Lemma 7.7 in §9.2. -/
noncomputable def rSet (I D R Ms Md : Finset (Finset V)) : Finset (Finset V × Fin 3) :=
  univ.filter (fun z => (z.2 = 0 ∧ z.1 ∈ R ∧ z.1 ∉ edgesOf I) ∨ (z.2 = 1 ∧ z.1 ∈ I) ∨
    (z.2 = 2 ∧ z.1 ∈ D ∪ Ms ∪ Md))

/-- The elements of `𝒰` with mark `j`. -/
def mk (j : Fin 3) (𝒰 : Finset (Finset V × Fin 3)) : Finset (Finset V) :=
  (𝒰.filter (fun z => z.2 = j)).image Prod.fst

theorem mem_mk {j : Fin 3} {𝒰 : Finset (Finset V × Fin 3)} {x : Finset V} :
    x ∈ mk j 𝒰 ↔ (x, j) ∈ 𝒰 := by
  unfold mk
  simp only [mem_image, mem_filter]
  constructor
  · rintro ⟨z, ⟨hz, hzj⟩, rfl⟩
    have : z = (z.1, j) := Prod.ext rfl hzj
    rwa [← this]
  · intro h; exact ⟨(x, j), ⟨h, rfl⟩, rfl⟩

theorem fin3_cases (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
  fin_cases z <;> simp

theorem sub_rSet {I D R Ms Md : Finset (Finset V)} {𝒰 : Finset (Finset V × Fin 3)}
    (h : 𝒰 ⊆ rSet I D R Ms Md) :
    mk 0 𝒰 ⊆ R ∧ Disjoint (mk 0 𝒰) (edgesOf I) ∧ mk 1 𝒰 ⊆ I ∧ mk 2 𝒰 ⊆ D ∪ Ms ∪ Md := by
  classical
  have key : ∀ (j : Fin 3) (x : Finset V), (x, j) ∈ 𝒰 →
      (j = 0 ∧ x ∈ R ∧ x ∉ edgesOf I) ∨ (j = 1 ∧ x ∈ I) ∨ (j = 2 ∧ x ∈ D ∪ Ms ∪ Md) := by
    intro j x hx
    have := h hx
    unfold rSet at this
    simpa using this
  refine ⟨fun x hx => ?_, disjoint_left.2 fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases key 0 x (mem_mk.1 hx) with h | h | h
    · exact h.2.1
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases key 0 x (mem_mk.1 hx) with h | h | h
    · exact h.2.2
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
  · rcases key 1 x (mem_mk.1 hx) with h | h | h
    · exact absurd h.1 (by decide)
    · exact h.2
    · exact absurd h.1 (by decide)
  · rcases key 2 x (mem_mk.1 hx) with h | h | h
    · exact absurd h.1 (by decide)
    · exact absurd h.1 (by decide)
    · exact h.2

theorem card_filter_mk (j : Fin 3) (𝒰 : Finset (Finset V × Fin 3)) :
    (mk j 𝒰).card = (𝒰.filter (fun z => z.2 = j)).card := by
  unfold mk
  refine card_image_of_injOn fun z hz z' hz' h => ?_
  have h1 := (mem_filter.1 hz).2
  have h2 := (mem_filter.1 hz').2
  exact Prod.ext h (h1.trans h2.symm)

theorem prod_mk (𝒰 : Finset (Finset V × Fin 3)) (f : Finset V × Fin 3 → ℝ) :
    ∏ z ∈ 𝒰, f z = (∏ x ∈ mk 0 𝒰, f (x, 0)) * (∏ x ∈ mk 1 𝒰, f (x, 1)) *
      ∏ x ∈ mk 2 𝒰, f (x, 2) := by
  have hj : ∀ j : Fin 3, ∏ x ∈ mk j 𝒰, f (x, j) = ∏ z ∈ 𝒰.filter (fun z => z.2 = j), f z := by
    intro j
    unfold mk
    rw [prod_image fun z hz z' hz' h => Prod.ext h
      ((mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm)]
    refine prod_congr rfl fun z hz => ?_
    have : z = (z.1, j) := Prod.ext rfl (mem_filter.1 hz).2
    rw [← this]
  rw [hj 0, hj 1, hj 2, ← prod_fiberwise 𝒰 Prod.snd f, Fin.prod_univ_three]

theorem card_mk (𝒰 : Finset (Finset V × Fin 3)) :
    𝒰.card = (mk 0 𝒰).card + (mk 1 𝒰).card + (mk 2 𝒰).card := by
  rw [card_filter_mk, card_filter_mk, card_filter_mk,
    card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_univ _),
    Fin.sum_univ_three]

/-- Pairwise edge-disjoint triangles have `3|𝒯|` edges. -/
theorem card_edgesOf_disj {𝒯 : Finset (Finset V)} (h3 : ∀ T ∈ 𝒯, T.card = 3)
    (hd : ∀ T ∈ 𝒯, ∀ T' ∈ 𝒯, T ≠ T' → Disjoint (tEdges T) (tEdges T')) :
    (edgesOf 𝒯).card = 3 * 𝒯.card := by
  unfold edgesOf
  rw [card_biUnion (fun T hT T' hT' hne => hd T hT T' hT' hne),
    sum_congr rfl fun T hT => card_tEdges_three (h3 T hT), sum_const, smul_eq_mul, mul_comm]

/-! ### The nested expectation -/

section Nest

variable {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

/-- The nested expectation over coupling coins `e`, outcomes `x = (θ, R)`, process coins and
greedy coins. -/
def nest (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f : E → ∀ x, Ωp x → Ωg → ℝ) : ℝ :=
  ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * ∑ ω', μg ω' * f e x ω ω'

theorem nest_sum (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ) {ι : Type*}
    [DecidableEq ι] (s : Finset ι) (F : ι → E → ∀ x, Ωp x → Ωg → ℝ) :
    nest Pe μ μp μg (fun e x ω ω' => ∑ i ∈ s, F i e x ω ω') =
      ∑ i ∈ s, nest Pe μ μp μg (F i) := by
  induction s using Finset.induction_on with
  | empty => simp [nest]
  | insert a s ha ih =>
    rw [sum_insert ha, ← ih]
    unfold nest
    simp only [sum_insert ha, mul_add, sum_add_distrib]

theorem nest_mono {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    {f g : E → ∀ x, Ωp x → Ωg → ℝ} (h : ∀ e x ω ω', μ x ≠ 0 → f e x ω ω' ≤ g e x ω ω') :
    nest Pe μ μp μg f ≤ nest Pe μ μp μg g := by
  unfold nest
  refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hPe e)
  by_cases hx : μ x = 0
  · rw [hx, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left (h e x ω ω' hx) (hμg ω')) (hμp x ω)) (hμ x)

end Nest

end KSSS.Sec9
