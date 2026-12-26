/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma79
public import KSSS.Sec9ForbB

/-!
# §9.4, iteration-typicality (2a): triangles lost to forbidden configurations

* `rcfg_card_le`, `rcfg_supp`: the configurations of `ℜ_{Q,i*,j}` (Lemma 7.9) have at most
  `|V(Q)| + j` elements and are supported on marked `2`- and `3`-sets;
* **`tail_Rcfg`**: Lemma 7.9 + Corollary 2.7 for any law on marked sets with a joint bound;
* `rOut I 𝓓'`: the marked random set (mark `0`: uncovered by `𝓘 ∪ 𝓓'`, marks `1, 2`: `𝓘, 𝓓'`);
* `lostU`: the `u ∈ U_{i*}` with `uvw ∈ 𝒜` for every `vw ∈ Q`, all `uv` (`v ∈ V(Q)`) uncovered, for which some
  `uvw` (`vw ∈ Q`) completes a configuration with `𝓘 ∪ 𝓓'`;
* **`card_lostU_le`**: `|lostU| ≤ Σ_j X(ℜ_{Q,i*,j})(rOut)` (deterministic, from IG4 of the input).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Weight KSSS.Sec7 KSSS.Crude KSSS.Process

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k j : ℕ}
  {𝔉 : Finset (Finset (Finset V))}

theorem mset_card_le {X : Finset (Finset V)} {T : Finset V} {S A : Finset (Finset V)}
    (hT : T ∈ S) (hA : A ⊆ S \ {T}) : (mset X T S A).card + 1 ≤ X.card + S.card := by
  unfold mset
  have u1 := card_union_le (X.image (fun x : Finset V => (x, (0 : Fin 3))) ∪
    ((S \ {T}) \ A).image (fun x : Finset V => (x, (1 : Fin 3))))
    (A.image (fun x : Finset V => (x, (2 : Fin 3))))
  have u2 := card_union_le (X.image (fun x : Finset V => (x, (0 : Fin 3))))
    (((S \ {T}) \ A).image (fun x : Finset V => (x, (1 : Fin 3))))
  have i1 := card_image_le (s := X) (f := fun x : Finset V => (x, (0 : Fin 3)))
  have i2 := card_image_le (s := (S \ {T}) \ A) (f := fun x : Finset V => (x, (1 : Fin 3)))
  have i3 := card_image_le (s := A) (f := fun x : Finset V => (x, (2 : Fin 3)))
  have h1 : ((S \ {T}) \ A).card + A.card = (S \ {T}).card := card_sdiff_add_card_eq_card hA
  have h2 : (S \ {T}).card + ({T} : Finset (Finset V)).card = S.card :=
    card_sdiff_add_card_eq_card (singleton_subset_iff.2 hT)
  rw [card_singleton] at h2
  omega

theorem rcfg_card_le (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {i' : ℕ} {Q : Finset (Finset V)}
    (S : Finset (Finset V × Fin 3)) (hS : Rcfg U i' 𝔉 Q S ≠ 0) : S.card ≤ (vset Q).card + j := by
  unfold Rcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨-, hTS, hA, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  obtain ⟨h1, -⟩ := h𝔉 _ (mem_product.1 (mem_product.1 hd1).1).2
  have h2 := mset_card_le (X := qEdges Q d.1.1.1 d.1.1.2) hTS hA
  have h3 : (qEdges Q d.1.1.1 d.1.1.2).card ≤ (vset Q).card :=
    card_image_le.trans (card_le_card sdiff_subset)
  omega

theorem fan_sdiff {e S T : Finset V} (hT : T ∈ fan e S) : ∃ u ∈ S, u ∉ e ∧ T = insert u e ∧
    T \ e = {u} := by
  obtain ⟨u, hu, hue, rfl⟩ := mem_fan.1 hT
  refine ⟨u, hu, hue, rfl, ?_⟩
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h | h, hx⟩
    · exact h
    · exact absurd h hx
  · rintro rfl; exact ⟨Or.inl rfl, hue⟩

theorem rcfg_supp (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮) {i' : ℕ} {Q : Finset (Finset V)}
    (S : Finset (Finset V × Fin 3)) (hS : Rcfg U i' 𝔉 Q S ≠ 0) : S ⊆ wsL V := by
  unfold Rcfg at hS
  obtain ⟨d, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd1, ⟨hfan, -, hA, -⟩, hd4⟩ := mem_filter.1 hd
  rw [← hd4]
  obtain ⟨-, hTri⟩ := h𝔉 _ (mem_product.1 (mem_product.1 hd1).1).2
  intro z hz
  unfold wsL
  refine mem_product.2 ⟨?_, mem_univ _⟩
  unfold mset at hz
  rcases mem_union.1 hz with hz | hz
  · rcases mem_union.1 hz with hz | hz
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
      obtain ⟨u, -, -, -, hu⟩ := fan_sdiff hfan
      rw [hu] at hv ⊢
      refine mem_union_left _ (mem_powersetCard.2 ⟨subset_univ _, ?_⟩)
      exact card_pair fun h => (mem_sdiff.1 hv).2 (mem_singleton.2 h)
    · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      exact mem_union_right _ (mem_powersetCard.2 ⟨subset_univ _,
        hTri x (mem_sdiff.1 (mem_sdiff.1 hx).1).1⟩)
  · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
    exact mem_union_right _ (mem_powersetCard.2 ⟨subset_univ _, hTri x (mem_sdiff.1 (hA hx)).1⟩)

/-- The threshold of `tail_Rcfg`. -/
noncomputable def thrR (U : ℕ → Finset V) (k i' : ℕ) (C' y p γ : ℝ) (Q : Finset (Finset V)) (j : ℕ) :
    ℝ :=
  2 * γ * ((2 * C') ^ (4 + j) * (Q.card * ((vset Q).card + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y *
    p ^ ((vset Q).card + 1) * (U i').card))

/-- **Lemma 7.9 + Corollary 2.7**: the tail of `X(ℜ_{Q,i*,j})` from a joint bound with the weights
`piL U k 1 p` (`|V(Q)| ≤ 4`). -/
theorem tail_Rcfg (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {i' : ℕ} (hi : k ≤ i')
    (hi' : i' ≤ k + 1) {p y z C' b' ε γ : ℝ}
    {s : ℕ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hws : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {Q : Finset (Finset V)}
    (hQ : ∀ e ∈ Q, e.card = 2 ∧ e ⊆ U k) (hVQ : (vset Q).card ≤ 4)
    (hyz : z ≤ y * p ^ (4 + 1) * (U i').card)
    (hC : 1 ≤ 2 * C') (hb' : 0 ≤ b') (hε0 : 0 ≤ ε)
    (hεW : ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (4 + j) ≤ 1)
    (hbε : ∀ m ≤ (4 + j) * s, (2 * C') ^ m * b' ≤ ε ^ m) (hγ : 0 < γ)
    {P : Finset (Finset V × Fin 3) → ℝ} (hP : ∀ R, 0 ≤ P R)
    (hpr : ∀ 𝒰 : Finset (Finset V × Fin 3), 𝒰.card ≤ (4 + j) * s →
      prSub P 𝒰 ≤ C' ^ 𝒰.card * (∏ z ∈ 𝒰, piL U k 1 p z + b')) :
    ∑ R ∈ univ.filter (fun R => thrR U k i' C' y p γ Q j < Xc (Rcfg U i' 𝔉 Q) R), P R ≤
      2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γ ^ s := by
  set x := Rcfg U i' 𝔉 Q
  set Λ : ℝ := Q.card * ((vset Q).card + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y *
    p ^ ((vset Q).card + 1) * (U i').card
  have hthr : thrR U k i' C' y p γ Q j = 2 * γ * ((2 * C') ^ (4 + j) * Λ) := rfl
  rw [hthr]
  have hC0 : 0 ≤ C' := by linarith
  have hr0 : (0 : ℝ) ≤ 1 := zero_le_one
  have hRHS : 0 ≤ 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γ ^ s := by positivity
  have h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j ∧ IsTriSys 𝒮 := fun 𝒮 h𝒮 =>
    ⟨(hws.1 𝒮 h𝒮).1, (hws.1 𝒮 h𝒮).2.1⟩
  have hx : ∀ S, 4 + j < S.card → x S = 0 := fun S hS => by
    by_contra h; exact absurd (rcfg_card_le h𝔉 S h) (by omega)
  have hΛ0 : 0 ≤ Λ := by positivity
  by_cases hne : ∃ S, x S ≠ 0
  swap
  · push_neg at hne
    refine le_trans (le_of_eq (sum_eq_zero fun R hR => ?_)) hRHS
    have hX : Xc x R = 0 := by
      unfold Xc; exact sum_eq_zero fun S _ => by rw [hne S]; simp
    exfalso
    rw [mem_filter, hX] at hR
    have : 0 ≤ 2 * γ * ((2 * C') ^ (4 + j) * Λ) := by positivity
    linarith [hR.2]
  have hpr' : ∀ 𝒰 : Finset (Finset V × Fin 3), 𝒰.card ≤ (4 + j) * s →
      prSub P 𝒰 ≤ 2 * ∏ z ∈ 𝒰, (2 * C' * piL U k 1 p z + ε) := by
    intro 𝒰 h𝒰
    refine (hpr 𝒰 h𝒰).trans ?_
    refine le_trans ?_ (wd_shift hC0 (fun z => piL_nonneg hr0 hp0 z) hε0 𝒰 (hbε 𝒰.card h𝒰))
    refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC0 (by linarith) _) ?_
    exact add_nonneg (prod_nonneg fun z _ => piL_nonneg hr0 hp0 z) hb'
  have hd : 1 ≤ 4 + j := by omega
  have hWs : (wsL V).card + 1 ≤ 3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 := by
    have := card_wsL_le (V := V); omega
  have hεW' : ε * (((wsL V).card + 1 : ℕ) : ℝ) ^ (4 + j) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast hWs) _) hε0) hεW
  have ht := tail_shift_le_supp (π := fun z => 2 * C' * piL U k 1 p z) hP
    (by norm_num : (0 : ℝ) < 2) (fun S hS => rcfg_supp h𝔉 S hS) hd hx
    (fun z => mul_nonneg (by linarith) (piL_nonneg hr0 hp0 z)) hne hε0 hεW' hpr' hγ
  have hκ : kappa x (fun z => 2 * C' * piL U k 1 p z) ≤ (2 * C') ^ (4 + j) * Λ := by
    refine (KSSS.P810.kappa_scale_le hx hC (fun z => piL_nonneg hr0 hp0 z)).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    exact lemma_7_9 hU hn hi hi' hp0 hp1 hy hz hws hj hQ hVQ hyz
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => hP R) ht
  intro R hR
  rw [mem_filter] at hR ⊢
  refine ⟨hR.1, le_trans ?_ hR.2.le⟩
  exact mul_le_mul_of_nonneg_left hκ (by positivity)

/-! ### The deterministic link -/

/-- `X(ℜ_{Q,i*,j})(R)` counts the data whose marked configuration lies in `R`. -/
theorem Xc_Rcfg (U : ℕ → Finset V) (i' : ℕ) (𝔉 : Finset (Finset (Finset V))) (Q : Finset (Finset V))
    (R : Finset (Finset V × Fin 3)) :
    Xc (Rcfg U i' 𝔉 Q) R = ((((((Q ×ˢ (univ : Finset (Finset V))) ×ˢ 𝔉) ×ˢ
      (univ : Finset (Finset (Finset V)))).filter
    (fun d => (d.1.1.2 ∈ fan d.1.1.1 (U i') ∧ d.1.1.2 ∈ d.1.2 ∧ d.2 ⊆ d.1.2 \ {d.1.1.2} ∧
      d.2.Nonempty) ∧ mset (qEdges Q d.1.1.1 d.1.1.2) d.1.1.2 d.1.2 d.2 ⊆ R)).card : ℕ) : ℝ) := by
  set Dm := (((Q ×ˢ (univ : Finset (Finset V))) ×ˢ 𝔉) ×ˢ (univ : Finset (Finset (Finset V))))
  set P : ((Finset V × Finset V) × Finset (Finset V)) × Finset (Finset V) → Prop := fun d =>
    d.1.1.2 ∈ fan d.1.1.1 (U i') ∧ d.1.1.2 ∈ d.1.2 ∧ d.2 ⊆ d.1.2 \ {d.1.1.2} ∧ d.2.Nonempty with hP
  set f : ((Finset V × Finset V) × Finset (Finset V)) × Finset (Finset V) →
    Finset (Finset V × Fin 3) := fun d => mset (qEdges Q d.1.1.1 d.1.1.2) d.1.1.2 d.1.2 d.2 with hf
  unfold Xc Rcfg
  have h1 : ∀ 𝓚 : Finset (Finset V × Fin 3),
      (((Dm.filter (fun d => P d ∧ f d = 𝓚)).card : ℕ) : ℝ) * (if 𝓚 ⊆ R then 1 else 0) =
      (((Dm.filter (fun d => P d ∧ f d ⊆ R)).filter (fun d => f d = 𝓚)).card : ℝ) := by
    intro 𝓚
    by_cases h : 𝓚 ⊆ R
    · rw [if_pos h, mul_one, filter_filter]
      congr 2
      refine filter_congr fun d _ => ?_
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ h⟩, h2⟩
      · rintro ⟨⟨h1, -⟩, h2⟩; exact ⟨h1, h2⟩
    · rw [if_neg h, mul_zero, filter_filter]
      symm
      norm_cast
      rw [card_eq_zero, filter_eq_empty_iff]
      rintro d - ⟨⟨-, h2⟩, h3⟩
      exact h (h3 ▸ h2)
  rw [sum_congr rfl fun 𝓚 _ => h1 𝓚]
  rw [card_eq_sum_card_fiberwise (f := f) (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  rfl

open Classical in
/-- The marked random set of the output (Lemma 7.9): mark `0` for the edges uncovered by `𝓘 ∪ 𝓓'`,
marks `1, 2` for the triangles of `𝓘, 𝓓'`. -/
noncomputable def rOut (EG I D' : Finset (Finset V)) : Finset (Finset V × Fin 3) :=
  univ.filter (fun z => (z.2 = 0 ∧ (z.1.card = 2 ∧ z.1 ∈ EG) ∧ z.1 ∉ edgesOf (I ∪ D')) ∨ (z.2 = 1 ∧ z.1 ∈ I) ∨
    (z.2 = 2 ∧ z.1 ∈ D'))

/-- The vertex `u` is lost at `Q` because of a forbidden configuration. -/
def LostAt (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (A I D' Q : Finset (Finset V)) (u : V) :
    Prop :=
  (∀ e ∈ Q, insert u e ∈ A) ∧
    (∀ v ∈ vset Q, v ≠ u → ({v, u} : Finset V) ∉ edgesOf (I ∪ D')) ∧
    ∃ e ∈ Q, ∃ j ∈ Icc 4 g, ∃ S ∈ F j, insert u e ∈ S ∧ S ⊆ insert (insert u e) (I ∪ D')

open Classical in
/-- The vertices lost at `Q` because of forbidden configurations. -/
noncomputable def lostU (U : ℕ → Finset V) (i' g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (A I D' Q : Finset (Finset V)) : Finset V :=
  (U i').filter (LostAt g F A I D' Q)

theorem mem_lostU {i' g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {A I D' Q : Finset (Finset V)}
    {u : V} : u ∈ lostU U i' g F A I D' Q ↔ u ∈ U i' ∧ (∀ e ∈ Q, insert u e ∈ A) ∧
    (∀ v ∈ vset Q, v ≠ u → ({v, u} : Finset V) ∉ edgesOf (I ∪ D')) ∧
    ∃ e ∈ Q, ∃ j ∈ Icc 4 g, ∃ S ∈ F j, insert u e ∈ S ∧ S ⊆ insert (insert u e) (I ∪ D') := by
  classical
  unfold lostU
  rw [mem_filter, LostAt]

open Classical in
/-- **The deterministic link for (2a).** -/
theorem card_lostU_le {EG : Finset (Finset V)} {i' g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {A I D D' Q : Finset (Finset V)}
    (hA3 : ∀ T ∈ A, T.card = 3) (hAE : ∀ T ∈ A, tEdges T ⊆ EG) (hQ2 : ∀ e ∈ Q, e.card = 2)
    (hIG4 : ∀ T ∈ A, AvoidsF g F (insert T (I ∪ D))) :
    ((lostU U i' g F A I D' Q).card : ℝ) ≤ ∑ j ∈ Icc 4 g, Xc (Rcfg U i' (F j) Q) (rOut EG I D') := by
  set DF : ℕ → Finset (((Finset V × Finset V) × Finset (Finset V)) × Finset (Finset V)) := fun j =>
    (((Q ×ˢ (univ : Finset (Finset V))) ×ˢ F j) ×ˢ (univ : Finset (Finset (Finset V)))).filter
    (fun d => (d.1.1.2 ∈ fan d.1.1.1 (U i') ∧ d.1.1.2 ∈ d.1.2 ∧ d.2 ⊆ d.1.2 \ {d.1.1.2} ∧
      d.2.Nonempty) ∧ mset (qEdges Q d.1.1.1 d.1.1.2) d.1.1.2 d.1.2 d.2 ⊆ rOut EG I D') with hDF
  have hX : ∀ j, Xc (Rcfg U i' (F j) Q) (rOut EG I D') = ((DF j).card : ℝ) := fun j => Xc_Rcfg _ _ _ _ _
  rw [sum_congr rfl fun j _ => hX j]
  rw [← card_image_of_injective _ (singleton_injective : Function.Injective
    (fun u : V => ({u} : Finset V)))]
  have hsub : (lostU U i' g F A I D' Q).image (fun u : V => ({u} : Finset V)) ⊆
      (Icc 4 g).biUnion (fun j => (DF j).image (fun d => d.1.1.2 \ d.1.1.1)) := by
    intro W hW
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hW
    obtain ⟨huU, huA, huE, e, he, j, hj, S, hS, hTS, hSsub⟩ :=
      mem_lostU.1 hu
    set T : Finset V := insert u e with hT
    have hTA := huA e he
    have hue : u ∉ e := fun h => by
      have h3 := hA3 T hTA
      rw [hT, insert_eq_of_mem h, hQ2 e he] at h3
      omega
    have hTe : T \ e = {u} := by
      ext x; simp only [hT, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨h | h, hx⟩
        · exact h
        · exact absurd h hx
      · rintro rfl; exact ⟨Or.inl rfl, hue⟩
    refine mem_biUnion.2 ⟨j, hj, mem_image.2 ⟨(((e, T), S), (S \ {T}).filter (fun T' => T' ∈ D')),
      ?_, hTe⟩⟩
    refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨mem_product.2 ⟨he, mem_univ _⟩, hS⟩,
      mem_univ _⟩, ⟨mem_fan.2 ⟨u, huU, hue, rfl⟩, hTS, filter_subset _ _, ?_⟩, ?_⟩
    · -- some triangle is in `𝓓'` (IG4 of the input)
      by_contra hemp
      rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at hemp
      refine hIG4 T hTA j hj S hS fun x hx => ?_
      by_cases hxT : x = T
      · rw [hxT]; exact mem_insert_self _ _
      · have h1 := (mem_insert.1 (hSsub hx)).resolve_left hxT
        have h2 := hemp (mem_sdiff.2 ⟨hx, fun h => hxT (mem_singleton.1 h)⟩)
        exact mem_insert_of_mem (mem_union_left _ ((mem_union.1 h1).resolve_right h2))
    · intro z hz
      unfold mset at hz
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rcases mem_union.1 hz with hz | hz
      · rcases mem_union.1 hz with hz | hz
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          obtain ⟨v, hv, rfl⟩ := mem_image.1 hx
          simp only at hv ⊢
          rw [hTe] at hv ⊢
          obtain ⟨hv1, hv2⟩ := mem_sdiff.1 hv
          have hvu : v ≠ u := fun h => hv2 (mem_singleton.2 h)
          obtain ⟨e', he', hve'⟩ := mem_biUnion.1 hv1
          have hin : ({v, u} : Finset V) ∈ EG := hAE _ (huA e' he') (mem_tEdges.2
            ⟨insert_subset (mem_insert_of_mem hve') (singleton_subset_iff.2 (mem_insert_self _ _)),
              card_pair hvu⟩)
          exact Or.inl ⟨trivial, ⟨card_pair hvu, hin⟩, huE v hv1 hvu⟩
        · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          have hxT : x ≠ T := fun h => (mem_sdiff.1 hx1).2 (mem_singleton.2 h)
          have h1 := (mem_insert.1 (hSsub (mem_sdiff.1 hx1).1)).resolve_left hxT
          exact Or.inr (Or.inl ⟨rfl, (mem_union.1 h1).resolve_right
            fun h => hx2 (mem_filter.2 ⟨hx1, h⟩)⟩)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
        exact Or.inr (Or.inr ⟨rfl, (mem_filter.1 hx).2⟩)
  have h1 := (card_le_card hsub).trans (card_biUnion_le.trans
    (sum_le_sum fun j _ => card_image_le (s := DF j) (f := fun d => d.1.1.2 \ d.1.1.1)))
  exact_mod_cast h1

end KSSS.Sec9
