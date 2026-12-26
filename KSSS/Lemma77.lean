/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Fan2
public import KSSS.Lemma74

/-!
# Lemma 7.7: covering leftover internal edges

Ground set: two marked copies `(T, 1)`, `(T, 2)` of every triangle and the edges between
`U_k^* = U_k ∖ U_{k+1}` and `U_{k+1}` (mark `0`), encoded in `Finset V × Fin 3`. Weights
(`piL`): `π_{T,1} = 1/N`, `π_{T,2} = p/|U_{lev T}|`, `π_e = r p`. For an edge `e` of `K_N[U_k^*]`
the multiset `𝔏_{e,j}` collects, for `𝓢 ∈ 𝔉_j`, `T ∈ 𝓢 ∩ 𝒩_e(U_{k+1})` and a marking of
`𝓢 ∖ {T}` with at least one mark `2` (encoded by the nonempty set `𝓐` of triangles marked `2`),
the set `(E(T) ∖ {e}) ∪ {(T', Φ(T'))}`.

**Lemma 7.7** (`lemma_7_7`): if `z/|U_{k+1}| ≤ y r² p³` then
`κ(𝔏_{e,j}) ≤ (k+2) 4^j (j+1)^k y r² p³ |U_{k+1}|`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- The weight system of Lemma 7.7 on `Finset V × Fin 3`: mark `0` (edges) `r p`, mark `1`
`1/N`, mark `2` `p/|U_{lev T}|`. -/
noncomputable def piL (U : ℕ → Finset V) (k : ℕ) (r p : ℝ) (x : Finset V × Fin 3) : ℝ :=
  if x.2 = 0 then r * p else if x.2 = 1 then 1 / (Fintype.card V : ℝ) else p * lam U k x.1

/-- The configuration of Lemma 7.7 attached to `(𝓢, T, 𝓐)`. -/
def lset (e T : Finset V) (S A : Finset (Finset V)) : Finset (Finset V × Fin 3) :=
  ((tEdges T).erase e).image (fun x => (x, 0)) ∪ ((S \ {T}) \ A).image (fun x => (x, 1)) ∪
    A.image (fun x => (x, 2))

/-- A configuration of edges `X` (mark `0`) and the triangles of `𝓢 ∖ {T}`, marked `2` on `𝓐` and
`1` elsewhere. -/
def mset (X : Finset (Finset V)) (T : Finset V) (S A : Finset (Finset V)) :
    Finset (Finset V × Fin 3) :=
  X.image (fun x => (x, 0)) ∪ ((S \ {T}) \ A).image (fun x => (x, 1)) ∪ A.image (fun x => (x, 2))

/-- The multiset `𝔏_{e,j}` of Lemma 7.7: data `((𝓢, T), 𝓐)` with `𝓢 ∈ 𝔉_j`,
`T ∈ 𝓢 ∩ 𝒩_e(U_{k+1})`, `∅ ≠ 𝓐 ⊆ 𝓢 ∖ {T}` (the triangles marked `2`). -/
def Lcfg (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e : Finset V)
    (𝓚 : Finset (Finset V × Fin 3)) : ℕ :=
  (((𝔉 ×ˢ fan e (U (k + 1))) ×ˢ (univ : Finset (Finset (Finset V)))).filter (fun d =>
    (d.1.2 ∈ d.1.1 ∧ d.2 ⊆ d.1.1 \ {d.1.2} ∧ d.2.Nonempty) ∧
      lset e d.1.2 d.1.1 d.2 = 𝓚)).card

/-- The weight of a multiset `{φ(d) : d ∈ D, C d}` on a general ground set. -/
theorem psi_count_fun' {W ι : Type*} [Fintype W] [DecidableEq W] (D : Finset ι) (C : ι → Prop)
    [DecidablePred C] (φ : ι → Finset W) (π : W → ℝ) (H : Finset W) :
    psi (fun K => (D.filter (fun d => C d ∧ φ d = K)).card) π H =
      ∑ d ∈ D.filter (fun d => C d ∧ H ⊆ φ d), ∏ T ∈ φ d \ H, π T := by
  unfold psi
  calc ∑ F ∈ univ.filter (fun F => H ⊆ F), ((D.filter (fun d => C d ∧ φ d = F)).card : ℝ) *
        ∏ T ∈ F \ H, π T
      = ∑ F ∈ univ.filter (fun F => H ⊆ F), ∑ d ∈ D,
          if C d ∧ φ d = F then ∏ T ∈ F \ H, π T else 0 := by
        refine sum_congr rfl fun F _ => ?_
        rw [card_filter, Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
    _ = ∑ d ∈ D, ∑ F ∈ univ.filter (fun F => H ⊆ F),
          if C d ∧ φ d = F then ∏ T ∈ F \ H, π T else 0 := sum_comm
    _ = _ := by
        rw [sum_filter]
        refine sum_congr rfl fun d _ => ?_
        split_ifs with hd
        · rw [sum_eq_single_of_mem (φ d) (mem_filter.2 ⟨mem_univ _, hd.2⟩)]
          · rw [if_pos ⟨hd.1, rfl⟩]
          · intro F _ hF
            rw [if_neg fun h' => hF h'.2.symm]
        · refine sum_eq_zero fun F hF => ?_
          rw [if_neg]
          rintro ⟨h1, rfl⟩
          exact hd ⟨h1, (mem_filter.1 hF).2⟩

theorem lam_le_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (T : Finset V) : lam U k T ≤ 1 := by
  have h2 : ((U k).card : ℝ) ≤ (U (lev U k T)).card := by exact_mod_cast card_U_le_lev hU T
  have h1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  unfold lam; rw [div_le_one (by linarith)]; linarith

theorem inv_N_le_lam (T : Finset V) (hpos : 0 < (U (lev U k T)).card) :
    1 / (Fintype.card V : ℝ) ≤ lam U k T := by
  unfold lam
  exact one_div_le_one_div_of_le (by exact_mod_cast hpos) (by exact_mod_cast card_le_univ _)

/-- Fibers over `𝓐`: at most `2^j` sets `𝓐 ⊆ σ(a)`. -/
theorem sum_fiber_powerset {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (D : Finset (α × Finset γ)) (σ : α → Finset γ) (hσ : ∀ d ∈ D, (σ d.1).card ≤ j)
    (hsub : ∀ d ∈ D, d.2 ⊆ σ d.1) (G : α → ℝ) (hG : ∀ a, 0 ≤ G a) :
    ∑ d ∈ D, G d.1 ≤ 2 ^ j * ∑ a ∈ D.image Prod.fst, G a := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem Prod.fst hd), mul_sum]
  refine sum_le_sum fun a ha => ?_
  obtain ⟨d0, hd0, hd0a⟩ := mem_image.1 ha
  have hσa : (σ a).card ≤ j := hd0a ▸ hσ d0 hd0
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG a)
  have hinj : Set.InjOn Prod.snd (D.filter (fun d => d.1 = a) : Set (α × Finset γ)) := by
    intro d hd d' hd' h
    exact Prod.ext ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm) h
  have h1 := card_le_card_of_injOn Prod.snd (s := D.filter (fun d => d.1 = a))
    (t := (σ a).powerset) (fun d hd => mem_powerset.2 (by
      rw [← (mem_filter.1 hd).2]; exact hsub d (mem_filter.1 hd).1)) hinj
  rw [card_powerset] at h1
  calc ((D.filter (fun d => d.1 = a)).card : ℝ) ≤ 2 ^ (σ a).card := by exact_mod_cast h1
    _ ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hσa

theorem tEdges_erase_card {e T : Finset V} (he : e.card = 2) (hT : T.card = 3) (heT : e ⊆ T) :
    ((tEdges T).erase e).card = 2 := by
  rw [card_erase_of_mem (mem_tEdges.2 ⟨heT, he⟩), tEdges, card_powersetCard, hT]; rfl

theorem piL_zero (r p : ℝ) (x : Finset V) : piL U k r p (x, 0) = r * p := by simp [piL]
theorem piL_one (r p : ℝ) (x : Finset V) : piL U k r p (x, 1) = 1 / (Fintype.card V : ℝ) := by
  simp [piL]
theorem piL_two (r p : ℝ) (x : Finset V) : piL U k r p (x, 2) = p * lam U k x := by
  simp [piL]

theorem lam_pos (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (T : Finset V) :
    0 < (U (lev U k T)).card := by
  have := card_U_le_lev hU T; omega

/-- The exact weight bound for `ℋ = ∅`. -/
theorem prod_lset_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e T : Finset V} (he : e.card = 2) (hT : T.card = 3)
    (heT : e ⊆ T) {S A : Finset (Finset V)} (hA : A ⊆ S \ {T}) (hAne : A.Nonempty) :
    ∏ x ∈ lset e T S A, piL U k r p x ≤ (r * p) ^ 2 * p * ∏ x ∈ S \ {T}, lam U k x := by
  have hd01 : Disjoint (((tEdges T).erase e).image (fun x => (x, (0 : Fin 3))))
      (((S \ {T}) \ A).image (fun x => (x, (1 : Fin 3)))) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    obtain ⟨_, -, h'⟩ := mem_image.1 hx'
    exact absurd (congrArg Prod.snd h') (by simp)
  have hd2 : Disjoint (((tEdges T).erase e).image (fun x => (x, (0 : Fin 3))) ∪
      ((S \ {T}) \ A).image (fun x => (x, (1 : Fin 3)))) (A.image (fun x => (x, (2 : Fin 3)))) :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨_, -, rfl⟩ := mem_image.1 hx'
      rcases mem_union.1 hx with h1 | h1
      · obtain ⟨_, -, h'⟩ := mem_image.1 h1
        exact absurd (congrArg Prod.snd h') (by simp)
      · obtain ⟨_, -, h'⟩ := mem_image.1 h1
        exact absurd (congrArg Prod.snd h') (by simp)
  unfold lset
  rw [prod_union hd2, prod_union hd01, prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h)]
  simp only [piL_zero, piL_one, piL_two]
  rw [prod_const, prod_const, tEdges_erase_card he hT heT, prod_mul_distrib, prod_const]
  have hX : (1 / (Fintype.card V : ℝ)) ^ ((S \ {T}) \ A).card ≤ ∏ x ∈ (S \ {T}) \ A, lam U k x := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun x _ => inv_N_le_lam x (lam_pos hU hn x)
  have hP : p ^ A.card ≤ p := pow_le_of_le_one hp0 hp1 (card_pos.2 hAne).ne'
  have hAl : 0 ≤ ∏ x ∈ A, lam U k x := prod_nonneg fun x _ => lam_nonneg x
  have hBl : 0 ≤ ∏ x ∈ (S \ {T}) \ A, lam U k x := prod_nonneg fun x _ => lam_nonneg x
  calc (r * p) ^ 2 * (1 / (Fintype.card V : ℝ)) ^ ((S \ {T}) \ A).card *
        (p ^ A.card * ∏ x ∈ A, lam U k x)
      ≤ (r * p) ^ 2 * (∏ x ∈ (S \ {T}) \ A, lam U k x) * (p * ∏ x ∈ A, lam U k x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX (sq_nonneg _))
          (mul_le_mul_of_nonneg_right hP hAl) (mul_nonneg (pow_nonneg hp0 _) hAl)
          (mul_nonneg (sq_nonneg _) hBl)
    _ = (r * p) ^ 2 * p * ((∏ x ∈ (S \ {T}) \ A, lam U k x) * ∏ x ∈ A, lam U k x) := by ring
    _ = (r * p) ^ 2 * p * ∏ x ∈ S \ {T}, lam U k x := by rw [prod_sdiff hA]

/-- The crude bound for `ℋ ≠ ∅`: drop the edge weights and the marks. -/
theorem prod_lset_crude (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {e T : Finset V} {S A : Finset (Finset V)}
    (H : Finset (Finset V × Fin 3)) :
    ∏ x ∈ lset e T S A \ H, piL U k r p x ≤
      ∏ x ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k x := by
  set L := lset e T S A \ H with hL
  set M := L.filter (fun x => x.2 ≠ 0) with hM
  have hmem : ∀ x ∈ lset e T S A, x.2 ≠ 0 → (x.2 = 1 ∧ x.1 ∉ A) ∨ (x.2 = 2 ∧ x.1 ∈ A) := by
    intro x hx hx0
    unfold lset at hx
    rcases mem_union.1 hx with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · obtain ⟨_, -, rfl⟩ := mem_image.1 h2; exact absurd rfl hx0
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h2; exact Or.inl ⟨rfl, (mem_sdiff.1 hy).2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1; exact Or.inr ⟨rfl, hy⟩
  rw [← prod_filter_mul_prod_filter_not L (fun x => x.2 = 0)]
  have h0 : ∏ x ∈ L.filter (fun x => x.2 = 0), piL U k r p x ≤ 1 :=
    prod_le_one₀ (fun x hx => by
        unfold piL; rw [if_pos (mem_filter.1 hx).2]; exact mul_nonneg hr0 hp0)
      (fun x hx => by
        unfold piL; rw [if_pos (mem_filter.1 hx).2]
        calc r * p ≤ 1 * 1 := mul_le_mul hr1 hp1 hp0 zero_le_one
          _ = 1 := one_mul 1)
  have hpiL : ∀ x ∈ M, 0 ≤ piL U k r p x ∧ piL U k r p x ≤ lam U k x.1 := by
    intro x hx
    have hx0 := (mem_filter.1 hx).2
    unfold piL
    rw [if_neg hx0]
    split_ifs
    · exact ⟨by positivity, inv_N_le_lam x.1 (lam_pos hU hn x.1)⟩
    · exact ⟨mul_nonneg hp0 (lam_nonneg _),
        by have := lam_nonneg (U := U) (k := k) x.1; nlinarith⟩
  have hM' : L.filter (fun x => ¬ x.2 = 0) = M := rfl
  rw [hM']
  have h1 : ∏ x ∈ M, piL U k r p x ≤ ∏ x ∈ M, lam U k x.1 :=
    prod_le_prod₀ (fun x hx => (hpiL x hx).1) fun x hx => (hpiL x hx).2
  have hinj : Set.InjOn Prod.fst (M : Set (Finset V × Fin 3)) := by
    intro x hx x' hx' h
    have hxl := (mem_sdiff.1 (mem_filter.1 hx).1).1
    have hxl' := (mem_sdiff.1 (mem_filter.1 hx').1).1
    refine Prod.ext h ?_
    rcases hmem x hxl (mem_filter.1 hx).2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hmem x' hxl' (mem_filter.1 hx').2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a1, b1]
    · exact absurd (h ▸ b2) a2
    · exact absurd (h ▸ a2) b2
    · rw [a1, b1]
  rw [← prod_image (f := fun T' => lam U k T') hinj] at h1
  have hsup : (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst ⊆ M.image Prod.fst := by
    intro T' hT'
    obtain ⟨hT'1, hT'2⟩ := mem_sdiff.1 hT'
    by_cases hTA : T' ∈ A
    · refine mem_image.2 ⟨(T', 2), mem_filter.2 ⟨mem_sdiff.2 ⟨?_, fun hH => hT'2
        (mem_image.2 ⟨(T', 2), mem_filter.2 ⟨hH, by simp⟩, rfl⟩)⟩, by simp⟩, rfl⟩
      unfold lset; exact mem_union_right _ (mem_image.2 ⟨T', hTA, rfl⟩)
    · refine mem_image.2 ⟨(T', 1), mem_filter.2 ⟨mem_sdiff.2 ⟨?_, fun hH => hT'2
        (mem_image.2 ⟨(T', 1), mem_filter.2 ⟨hH, by simp⟩, rfl⟩)⟩, by simp⟩, rfl⟩
      unfold lset
      exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨T', mem_sdiff.2 ⟨hT'1, hTA⟩, rfl⟩))
  have h2 : ∏ T' ∈ M.image Prod.fst, lam U k T' ≤
      ∏ T' ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k T' := by
    rw [← prod_sdiff hsup]
    have h3 : ∏ T' ∈ M.image Prod.fst \ ((S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst),
        lam U k T' ≤ 1 := prod_le_one₀ (fun x _ => lam_nonneg x) fun x _ => lam_le_one hU hn x
    calc _ ≤ 1 * ∏ T' ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k T' :=
          mul_le_mul_of_nonneg_right h3 (prod_nonneg fun x _ => lam_nonneg x)
      _ = _ := one_mul _
  have hM0 : 0 ≤ ∏ x ∈ M, piL U k r p x := prod_nonneg fun x hx => (hpiL x hx).1
  calc (∏ x ∈ L.filter (fun x => x.2 = 0), piL U k r p x) * ∏ x ∈ M, piL U k r p x
      ≤ 1 * ∏ x ∈ M, piL U k r p x := mul_le_mul_of_nonneg_right h0 hM0
    _ ≤ _ := by rw [one_mul]; exact h1.trans h2

theorem fan_mono {e : Finset V} {A B : Finset V} (hAB : A ⊆ B) {T : Finset V} (hT : T ∈ fan e A) :
    T ∈ fan e B := by
  obtain ⟨v, hv, hve, rfl⟩ := mem_fan.1 hT
  exact mem_fan.2 ⟨v, hAB hv, hve, rfl⟩

/-- The bound of Lemma 7.7 for one planted set `ℋ`. -/
theorem lcfg_bound (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k \ U (k + 1)) (hyz : z ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card)
    (H : Finset (Finset V × Fin 3))
    (D : Finset ((Finset (Finset V) × Finset V) × Finset (Finset V)))
    (hD : ∀ d ∈ D, (d.1.1 ∈ 𝔉 ∧ d.1.2 ∈ fan e (U (k + 1))) ∧
      (d.1.2 ∈ d.1.1 ∧ d.2 ⊆ d.1.1 \ {d.1.2} ∧ d.2.Nonempty) ∧ H ⊆ lset e d.1.2 d.1.1 d.2) :
    ∑ d ∈ D, ∏ x ∈ lset e d.1.2 d.1.1 d.2 \ H, piL U k r p x ≤
      ((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card := by
  have hUk : IsVortex U k := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hk1 : U (k + 1) ⊆ U k := hU.2 k (by omega)
  have heU' : e ⊆ U k := heU.trans sdiff_subset
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hm0 : (0 : ℝ) ≤ (U (k + 1)).card := Nat.cast_nonneg _
  have hB0 : 0 ≤ ((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 *
      (U (k + 1)).card := by positivity
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have hfanT : ∀ d ∈ D, d.1.2.card = 3 ∧ e ⊆ d.1.2 ∧ d.1.2 ∈ fan e (U k) := fun d hd =>
    ⟨(fan_spec he (hD d hd).1.2).1, (fan_spec he (hD d hd).1.2).2.1, fan_mono hk1 (hD d hd).1.2⟩
  have hσ : ∀ d ∈ D, (d.1.1 \ {d.1.2}).card ≤ j := fun d hd =>
    (card_le_card sdiff_subset).trans (by have := (h.1 _ (hD d hd).1.1).1; omega)
  have hlam0 : ∀ S : Finset (Finset V), 0 ≤ ∏ x ∈ S, lam U k x :=
    fun S => prod_nonneg fun x _ => lam_nonneg x
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; exact hB0
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · -- exact weights
    have h1 : ∑ d ∈ D, ∏ x ∈ lset e d.1.2 d.1.1 d.2 \ ∅, piL U k r p x ≤
        ∑ d ∈ D, (r * p) ^ 2 * p * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := by
      refine sum_le_sum fun d hd => ?_
      rw [sdiff_empty]
      obtain ⟨-, ⟨-, hA, hAne⟩, -⟩ := hD d hd
      exact prod_lset_le hUk hn hr0 hp0 hp1 he (hfanT d hd).1 (hfanT d hd).2.1 hA hAne
    have h2 := sum_fiber_powerset D (fun a => a.1 \ {a.2}) hσ (fun d hd => (hD d hd).2.1.2.1)
      (fun a => (r * p) ^ 2 * p * ∏ x ∈ a.1 \ {a.2}, lam U k x)
      (fun a => mul_nonneg (by positivity) (hlam0 _))
    -- fibers over `T ∈ 𝒩_e(U_{k+1})`
    have h3 : ∑ a ∈ D.image Prod.fst, ∏ x ∈ a.1 \ {a.2}, lam U k x ≤
        (U (k + 1)).card * (2 ^ j * ((j : ℝ) + 1) ^ k * y) := by
      rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := fan e (U (k + 1))) (fun a ha => by
        obtain ⟨d, hd, rfl⟩ := mem_image.1 ha; exact (hD d hd).1.2)]
      calc ∑ T ∈ fan e (U (k + 1)), ∑ a ∈ (D.image Prod.fst).filter (fun a => a.2 = T),
            ∏ x ∈ a.1 \ {a.2}, lam U k x
          ≤ ∑ _T ∈ fan e (U (k + 1)), 2 ^ j * ((j : ℝ) + 1) ^ k * y := by
            refine sum_le_sum fun T _ => ?_
            have hmain := sum_data_A1_y hUk hn zero_le_one hy h
              ((D.image Prod.fst).filter (fun a => a.2 = T)) (fun a => a.1) (fun a => a.1 \ {a.2})
              T (j - 3) (fun a ha a' ha' h1 _ => Prod.ext h1
                ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)) (fun a ha => by
                beta_reduce
                obtain ⟨ha1, haT⟩ := mem_filter.1 ha
                obtain ⟨d, hd, rfl⟩ := mem_image.1 ha1
                obtain ⟨⟨hE, -⟩, ⟨hT, -, -⟩, -⟩ := hD d hd
                rw [haT] at hT ⊢
                refine ⟨hE, singleton_subset_iff.2 hT, subset_rfl, ?_, ?_⟩
                · rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton]
                  have := (h.1 _ hE).1; omega
                · intro x hx; simp at hx)
            rw [one_pow, mul_one, show 3 + (j - 3) = j by omega] at hmain
            simp only [piLev_one] at hmain
            exact le_of_mul_le_mul_right hmain (pow_pos hn0 j)
        _ = ((fan e (U (k + 1))).card : ℝ) * (2 ^ j * ((j : ℝ) + 1) ^ k * y) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (U (k + 1)).card * (2 ^ j * ((j : ℝ) + 1) ^ k * y) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_fan_le e (U (k + 1))) (by positivity)
    calc ∑ d ∈ D, ∏ x ∈ lset e d.1.2 d.1.1 d.2 \ ∅, piL U k r p x
        ≤ 2 ^ j * ∑ a ∈ D.image Prod.fst, (r * p) ^ 2 * p * ∏ x ∈ a.1 \ {a.2}, lam U k x :=
          h1.trans h2
      _ = 2 ^ j * ((r * p) ^ 2 * p) * ∑ a ∈ D.image Prod.fst, ∏ x ∈ a.1 \ {a.2}, lam U k x := by
          rw [← mul_sum]; ring
      _ ≤ 2 ^ j * ((r * p) ^ 2 * p) * ((U (k + 1)).card * (2 ^ j * ((j : ℝ) + 1) ^ k * y)) :=
          mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = 1 * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card := by
          rw [h4]; ring
      _ ≤ _ := by
          have : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
          have h5 : 0 ≤ 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card := by
            positivity
          calc 1 * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card
              = 1 * (4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card) := by ring
            _ ≤ ((k : ℝ) + 2) * (4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 *
                (U (k + 1)).card) := mul_le_mul_of_nonneg_right this h5
            _ = _ := by ring
  -- crude bound
  set H3 := (H.filter (fun x => x.2 ≠ 0)).image Prod.fst with hH3
  have h1 : ∑ d ∈ D, ∏ x ∈ lset e d.1.2 d.1.1 d.2 \ H, piL U k r p x ≤
      ∑ d ∈ D, ∏ x ∈ (d.1.1 \ {d.1.2}) \ H3, lam U k x :=
    sum_le_sum fun d _ => prod_lset_crude hUk hn hr0 hr1 hp0 hp1 H
  have h2 := sum_fiber_powerset D (fun a => a.1 \ {a.2}) hσ (fun d hd => (hD d hd).2.1.2.1)
    (fun a => ∏ x ∈ (a.1 \ {a.2}) \ H3, lam U k x) (fun a => hlam0 _)
  -- the planted marked triangles lie in `𝓢 ∖ {T}`
  have hH3S : ∀ d ∈ D, H3 ⊆ d.1.1 \ {d.1.2} := by
    intro d hd T' hT'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hT'
    obtain ⟨hxH, hx0⟩ := mem_filter.1 hx
    have hxl := (hD d hd).2.2 hxH
    unfold lset at hxl
    rcases mem_union.1 hxl with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · obtain ⟨_, -, rfl⟩ := mem_image.1 h2; exact absurd rfl hx0
      · obtain ⟨y', hy', rfl⟩ := mem_image.1 h2; exact (mem_sdiff.1 hy').1
    · obtain ⟨y', hy', rfl⟩ := mem_image.1 h1; exact (hD d hd).2.1.2.1 hy'
  have hbound : ∑ a ∈ D.image Prod.fst, ∏ x ∈ (a.1 \ {a.2}) \ H3, lam U k x ≤
      ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
    rcases H3.eq_empty_or_nonempty with hH30 | hH3ne
    · -- only edges planted: `e' ∈ E(T) ∖ {e}`
      obtain ⟨x, hx⟩ := hHne
      have hx0 : x.2 = 0 := by
        by_contra hx0
        have : x.1 ∈ H3 := mem_image.2 ⟨x, mem_filter.2 ⟨hx, hx0⟩, rfl⟩
        rw [hH30] at this; exact notMem_empty _ this
      have hxe : ∀ d ∈ D, x.1 ∈ (tEdges d.1.2).erase e := by
        intro d hd
        have hxl := (hD d hd).2.2 hx
        unfold lset at hxl
        rcases mem_union.1 hxl with h1 | h1
        · rcases mem_union.1 h1 with h2 | h2
          · obtain ⟨y', hy', rfl⟩ := mem_image.1 h2; exact hy'
          · obtain ⟨y', -, rfl⟩ := mem_image.1 h2; exact absurd hx0 (by simp)
        · obtain ⟨y', -, rfl⟩ := mem_image.1 h1; exact absurd hx0 (by simp)
      obtain ⟨hxe0, hxT0⟩ := mem_erase.1 (hxe d0 hd0)
      have hc := c3_bound hUk hn le_rfl hz h hj he (mem_tEdges.1 hxT0).2 (Ne.symm hxe0) heU'
        (D.image Prod.fst) (fun a ha => by
          obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
          exact ⟨(hD d hd).1.1, (hfanT d hd).2.2, (hD d hd).2.1.1, d.1.2, (hD d hd).2.1.1,
            (mem_tEdges.1 (mem_erase.1 (hxe d hd)).2).1⟩)
      simp only [piLev_one, one_pow, mul_one] at hc
      rw [hH30]
      simp only [sdiff_empty]
      exact hc
    · -- a planted triangle: the fan lemma (1) with `𝓠 = ℋ³`
      have hc := c1_bound hUk hn le_rfl hz h le_rfl hH3ne he heU' (D.image Prod.fst)
        (fun a ha => by
          obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
          exact ⟨(hD d hd).1.1, (hfanT d hd).2.2, (hD d hd).2.1.1,
            (hH3S d hd).trans sdiff_subset,
            fun hT => (mem_sdiff.1 (hH3S d hd hT)).2 (mem_singleton_self _)⟩)
      simp only [piLev_one, one_pow, mul_one] at hc
      have heq : ∀ a : Finset (Finset V) × Finset V,
          (a.1 \ {a.2}) \ H3 = a.1 \ insert a.2 H3 := fun a => by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
      rw [sum_congr rfl fun a _ => by rw [heq a]]
      refine hc.trans ?_
      have : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
      calc 2 ^ j * ((j : ℝ) + 1) ^ k * z = 1 * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := (one_mul _).symm
        _ ≤ _ := mul_le_mul_of_nonneg_right this (by positivity)
  calc ∑ d ∈ D, ∏ x ∈ lset e d.1.2 d.1.1 d.2 \ H, piL U k r p x
      ≤ 2 ^ j * ∑ a ∈ D.image Prod.fst, ∏ x ∈ (a.1 \ {a.2}) \ H3, lam U k x := h1.trans h2
    _ ≤ 2 ^ j * (((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ 2 ^ j * (((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k *
          (y * r ^ 2 * p ^ 3 * (U (k + 1)).card))) := by gcongr
    _ = _ := by rw [h4]; ring

/-- **Lemma 7.7** (Kwan–Sah–Sawhney–Simkin): let `U₀ ⊇ ⋯ ⊇ U_k ⊇ U_{k+1}` be a vortex, `𝔉_j`
`(y, z)`-well-spread with respect to `U₀ ⊇ ⋯ ⊇ U_k` (`4 ≤ j`), `0 ≤ r, p ≤ 1`, and `e` an edge of
`K_N[U_k ∖ U_{k+1}]`. With the weights `π_{T,1} = 1/N`, `π_{T,2} = p/|U_{lev T}|`, `π_e = r p`:
if `z/|U_{k+1}| ≤ y r² p³` then `κ(𝔏_{e,j}) = O(y r² p³ |U_{k+1}|)`; explicitly
`κ ≤ (k+2) 4^j (j+1)^k y r² p³ |U_{k+1}|`. -/
theorem lemma_7_7 (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k \ U (k + 1)) (hyz : z ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card) :
    kappa (Lcfg U k 𝔉 e) (piL U k r p) ≤
      ((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card := by
  refine kappa_le fun H => ?_
  unfold Lcfg
  rw [psi_count_fun']
  refine lcfg_bound hU hn hr0 hr1 hp0 hp1 hy hz h hj he heU hyz H _ fun d hd => ?_
  obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
  exact ⟨mem_product.1 (mem_product.1 hd1).1, hd2, hd3⟩

end KSSS.Sec7
