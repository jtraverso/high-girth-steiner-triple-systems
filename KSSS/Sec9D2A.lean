/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9LinkD
public import KSSS.Lemma78

/-!
# §9.3, the deletion set `D₂`: Lemma 7.8 + Corollary 2.7

For a random marked set `ℛ ⊆ Finset V × Fin 4` (marks: `0` edges, `1` triangles of `𝓘`, `2` triangles
of `𝓓 ∪ 𝓜* ∪ 𝓜†`, `3` triangles `v'uu'` with `uu' ∈ S_{v'}`) with law `P`:

* `piM_nonneg`, `mcfg_card_le` (configurations of `𝔐_{e,j}` have at most `6j` elements),
  `wsM` (marked sets of size `2` or `3`), `mcfg_supp`;
* **`tail_Mcfg`**: if `Pr[𝒰 ⊆ ℛ] ≤ C'^{|𝒰|}(∏_{𝒰} π + b')` for `|𝒰| ≤ 6js` (`π = piM`), then
  `Pr[X(𝔐_{e,j}) > 2γ (2C')^{6j} (k+2) 8^j (j+1)^k y] ≤ 2 (6js)^{6js}/γ^s`
  (Lemma 7.8 + `tail_shift_le_supp`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Weight KSSS.Sec7 KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k j : ℕ}
  {𝔉 : Finset (Finset (Finset V))}

theorem piM_nonneg {r p a : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (ha : 0 ≤ a)
    (z : Finset V × Fin 4) : 0 ≤ piM U k r p a z := by
  unfold piM
  split_ifs
  · exact hp
  · exact mul_nonneg hr hp
  · positivity
  · unfold lam; positivity
  · positivity

/-- The configurations of `𝔐_{e,j}` have at most `6j` elements. -/
theorem mcfg_card_le (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {e : Finset V}
    (he : e.card = 2) (S : Finset (Finset V × Fin 4)) (hS : Mcfg U k 𝔉 e S ≠ 0) :
    S.card ≤ 6 * j := by
  unfold Mcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨hdT, -, hdA, hdB, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  have hS𝔉 := (mem_product.1 (mem_product.1 hd1).1).1
  obtain ⟨h𝔉1, hTri⟩ := h𝔉 _ hS𝔉
  have hfan := (mem_product.1 (mem_product.1 hd1).1).2
  obtain ⟨hT3, heT, -⟩ := fan_spec he hfan
  set m0 := (d.1.1 \ {d.1.2}).card with hm0
  have hsd : m0 + 3 ≤ j := by
    have := card_sdiff_add_card_eq_card (singleton_subset_iff.2 hdT)
    rw [card_singleton] at this
    omega
  have hA : d.2.1.card ≤ m0 := card_le_card hdA
  have hB : d.2.2.card ≤ m0 := card_le_card hdB
  have hBe : (d.2.2.biUnion tEdges).card ≤ 3 * m0 := by
    refine (card_biUnion_le).trans ?_
    have : ∀ T ∈ d.2.2, (tEdges T).card = 3 := fun T hT =>
      KSSS.Process.card_tEdges_three (hTri T (mem_sdiff.1 (hdB hT)).1)
    rw [sum_congr rfl this, sum_const, smul_eq_mul]
    omega
  have h1 : (tpart e d.1.2).card ≤ 3 := by
    unfold tpart
    refine (card_union_le _ _).trans ?_
    rw [card_singleton]
    have := card_image_le (s := (tEdges d.1.2).erase e) (f := fun x : Finset V => (x, (0 : Fin 4)))
    rw [tEdges_erase_card he hT3 heT] at this
    omega
  have h2 : (rpart d.1.2 d.1.1 d.2.1 d.2.2).card ≤ 3 * m0 + m0 + m0 + m0 := by
    unfold rpart
    refine (card_union_le _ _).trans ?_
    refine add_le_add ((card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans
      (add_le_add (card_image_le.trans hBe) (card_image_le.trans ?_))) (card_image_le.trans hA)))
      (card_image_le.trans hB)
    exact card_le_card sdiff_subset
  unfold mcfg4
  have := card_union_le (tpart e d.1.2) (rpart d.1.2 d.1.1 d.2.1 d.2.2)
  omega

/-- The marked sets of size `2` or `3` (four marks). -/
def wsM (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V × Fin 4) :=
  ((univ : Finset V).powersetCard 2 ∪ (univ : Finset V).powersetCard 3) ×ˢ univ

theorem card_wsM_le : (wsM V).card ≤ 4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) := by
  unfold wsM
  rw [card_product, card_univ, Fintype.card_fin, mul_comm]
  refine Nat.mul_le_mul_left 4 ((card_union_le _ _).trans (add_le_add ?_ ?_))
  · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _
  · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _

theorem mem_wsM_edge {x : Finset V} (hx : x.card = 2) (i : Fin 4) : (x, i) ∈ wsM V :=
  mem_product.2 ⟨mem_union_left _ (mem_powersetCard.2 ⟨subset_univ _, hx⟩), mem_univ _⟩

theorem mem_wsM_tri {x : Finset V} (hx : x.card = 3) (i : Fin 4) : (x, i) ∈ wsM V :=
  mem_product.2 ⟨mem_union_right _ (mem_powersetCard.2 ⟨subset_univ _, hx⟩), mem_univ _⟩

theorem mcfg_supp (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {e : Finset V}
    (he : e.card = 2) (S : Finset (Finset V × Fin 4)) (hS : Mcfg U k 𝔉 e S ≠ 0) :
    S ⊆ wsM V := by
  unfold Mcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨hdT, -, hdA, hdB, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  obtain ⟨-, hTri⟩ := h𝔉 _ (mem_product.1 (mem_product.1 hd1).1).1
  have hT3 : d.1.2.card = 3 := hTri _ hdT
  have hS3 : ∀ x ∈ d.1.1 \ {d.1.2}, x.card = 3 := fun x hx => hTri x (mem_sdiff.1 hx).1
  intro z hz
  unfold mcfg4 tpart rpart at hz
  simp only [mem_union, mem_image, mem_singleton] at hz
  rcases hz with ((⟨x, hx, rfl⟩ | rfl) | (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
    ⟨x, hx, rfl⟩))
  · exact mem_wsM_edge (mem_tEdges.1 (mem_of_mem_erase hx)).2 0
  · exact mem_wsM_tri hT3 3
  · obtain ⟨T, hT, hxT⟩ := mem_biUnion.1 hx
    exact mem_wsM_edge (mem_tEdges.1 hxT).2 0
  · exact mem_wsM_tri (hS3 x (mem_sdiff.1 hx).1) 1
  · exact mem_wsM_tri (hS3 x (hdA hx)) 2
  · exact mem_wsM_tri (hS3 x (hdB hx)) 3

/-- **Lemma 7.8 + Corollary 2.7**: the tail of `X(𝔐_{e,j})` from a joint bound with the weights
`piM`. -/
theorem tail_Mcfg (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) (hm : 0 < (U (k + 1)).card)
    {r p ag y z C' b' ε γ : ℝ} {g s : ℕ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1)
    (ha : 1 ≤ ag) (hy : 1 ≤ y) (hz : 0 ≤ z) (hws : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j)
    (hjg : j ≤ g) {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k)
    (he1 : (e ∩ U (k + 1)).card = 1)
    (hzw : z * (ag * (U k).card / (r * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1)
    (hC : 1 ≤ 2 * C') (hb' : 0 ≤ b') (hε0 : 0 ≤ ε)
    (hεW : ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * j) ≤ 1)
    (hbε : ∀ m ≤ 6 * j * s, (2 * C') ^ m * b' ≤ ε ^ m) (hγ : 0 < γ)
    {P : Finset (Finset V × Fin 4) → ℝ} (hP : ∀ R, 0 ≤ P R)
    (hpr : ∀ 𝒰 : Finset (Finset V × Fin 4), 𝒰.card ≤ 6 * j * s →
      prSub P 𝒰 ≤ C' ^ 𝒰.card * (∏ w ∈ 𝒰, piM U k r p ag w + b')) :
    ∑ R ∈ univ.filter (fun R => 2 * γ * ((2 * C') ^ (6 * j) *
        (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y)) < Xc (Mcfg U k 𝔉 e) R), P R ≤
      2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γ ^ s := by
  set x := Mcfg U k 𝔉 e
  set Λ := ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y
  have hC0 : 0 ≤ C' := by linarith
  have hπ0 : ∀ w, 0 ≤ piM U k r p ag w := piM_nonneg hr.le hp.le (by linarith)
  have hRHS : 0 ≤ 2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γ ^ s := by positivity
  have h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮 := fun 𝒮 h𝒮 =>
    ⟨(hws.1 𝒮 h𝒮).1, (hws.1 𝒮 h𝒮).2.1⟩
  have hx : ∀ S, 6 * j < S.card → x S = 0 := fun S hS => by
    by_contra h; exact absurd (mcfg_card_le h𝔉 he S h) (by omega)
  have hΛ0 : 0 ≤ Λ := by positivity
  by_cases hne : ∃ S, x S ≠ 0
  swap
  · push_neg at hne
    refine le_trans (le_of_eq (sum_eq_zero fun R hR => ?_)) hRHS
    have hX : Xc x R = 0 := by
      unfold Xc; exact sum_eq_zero fun S _ => by rw [hne S]; simp
    exfalso
    rw [mem_filter, hX] at hR
    have : 0 ≤ 2 * γ * ((2 * C') ^ (6 * j) * Λ) := by positivity
    linarith [hR.2]
  have hpr' : ∀ 𝒰 : Finset (Finset V × Fin 4), 𝒰.card ≤ 6 * j * s →
      prSub P 𝒰 ≤ 2 * ∏ w ∈ 𝒰, (2 * C' * piM U k r p ag w + ε) := by
    intro 𝒰 h𝒰
    refine (hpr 𝒰 h𝒰).trans ?_
    refine le_trans ?_ (wd_shift hC0 hπ0 hε0 𝒰 (hbε 𝒰.card h𝒰))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 (by linarith) _) ?_
    exact add_nonneg (prod_nonneg fun w _ => hπ0 w) hb'
  have hd : 1 ≤ 6 * j := by omega
  have hWs : (wsM V).card + 1 ≤ 4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 := by
    have := card_wsM_le (V := V); omega
  have hεW' : ε * (((wsM V).card + 1 : ℕ) : ℝ) ^ (6 * j) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hWs) _) hε0) hεW
  have ht := tail_shift_le_supp (π := fun w => 2 * C' * piM U k r p ag w) hP
    (by norm_num : (0 : ℝ) < 2) (fun S hS => mcfg_supp h𝔉 he S hS) hd hx
    (fun w => mul_nonneg (by linarith) (hπ0 w)) hne hε0 hεW' hpr' hγ
  have hκ : kappa x (fun w => 2 * C' * piM U k r p ag w) ≤ (2 * C') ^ (6 * j) * Λ := by
    refine (KSSS.P810.kappa_scale_le hx hC hπ0).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    exact lemma_7_8 hU hn hm hr hr1 hp hp1 ha hy hz hws hj hjg he heU he1 hzw hra hpa
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => hP R) ht
  intro R hR
  rw [mem_filter] at hR ⊢
  refine ⟨hR.1, le_trans ?_ hR.2.le⟩
  exact mul_le_mul_of_nonneg_left hκ (by positivity)

end KSSS.Sec9
