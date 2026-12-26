/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Grouping
public import KSSS.Lemma33
public import RefinedAbsorption.Absorber17.Theorem

/-!
# The cycle-cover and Lemma 3.5 (Kwan–Sah–Sawhney–Simkin)

For a vertex type `Y`, the cycle-cover `△Y` roots a copy of an absorber `A(F)` on every graph
`F ∈ ℋ` on `Y` (Definition 3.4). The absorbers come from the existence of absorbers of
Delcourt–Postle (`RefinedAbsorption.Absorber17.absorberExistence`, Theorem 1.7 of
refined-absorption-lean, PALOMAR-2026-10-29-000005) for `K_3^2` (this is BGKLMO Lemma 3.2): `F` is
encoded on `Fin k`, `k = |V(F)| ≤ 24`, and the absorber lives on `Fin N` with
`N ≤ NM := max_{k ≤ 24, F'} N(k, F')`, so `△Y` lives on `ZT Y = Y ⊕ (ℋ(Y) × Fin NM)`; the copy
rooted on `F` uses the new vertices `(F, i)`.

* `cycle_cover` — every edge of `△Y` has a new vertex, and for every family `𝓖` of pairwise
  edge-disjoint members of `ℋ`, `⋃ 𝓖 ∪ △Y` has a triangle decomposition;
* `lemma_3_5` — **Lemma 3.5**: for a triangle-divisible `L` on `X` (and `|X|² ≤ K`, `3 ∣ K`),
  `L ∪ ∧X ∪ △(V(∧X))` has a triangle decomposition (with `H_Z = ∧X ∪ △(V(∧X))` independent of
  `L`, every edge of `H_Z` containing a vertex outside `X`).
-/

@[expose] public section

namespace KSSS

open Finset

variable {Y : Type*} [DecidableEq Y]

/-! ### Encoding a graph on `Fin k` -/

/-- An enumeration of a finset. -/
noncomputable def encEmb (W : Finset Y) : Fin W.card ↪ Y :=
  ⟨fun i => (W.equivFin.symm i : Y), by
    intro i j h; exact W.equivFin.symm.injective (Subtype.ext h)⟩

theorem map_encEmb (W : Finset Y) : (univ : Finset (Fin W.card)).map (encEmb W) = W := by
  ext y
  simp only [mem_map, mem_univ, true_and, encEmb, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨i, rfl⟩; exact (W.equivFin.symm i).2
  · intro hy; exact ⟨W.equivFin ⟨y, hy⟩, by simp⟩

theorem encEmb_mem (W : Finset Y) (i : Fin W.card) : encEmb W i ∈ W := (W.equivFin.symm i).2

/-- The pull-back of a graph to `Fin k`. -/
noncomputable def pullG {k : ℕ} (e : Fin k ↪ Y) (F : Finset (Finset Y)) : Finset (Finset (Fin k)) :=
  (univ : Finset (Finset (Fin k))).filter (fun f => f.map e ∈ F)

theorem map_pullG {k : ℕ} (e : Fin k ↪ Y) {F : Finset (Finset Y)}
    (hF : ∀ f ∈ F, f ⊆ (univ : Finset (Fin k)).map e) :
    (pullG e F).map (mapEmbedding e).toEmbedding = F := by
  ext f
  simp only [pullG, mem_map, mem_filter, mem_univ, true_and, RelEmbedding.coe_toEmbedding,
    mapEmbedding_apply]
  constructor
  · rintro ⟨f₀, hf₀, rfl⟩; exact hf₀
  · intro hf
    obtain ⟨u, -, rfl⟩ := subset_map_iff.1 (hF f hf)
    exact ⟨u, hf, rfl⟩

theorem deg_map {k : ℕ} (e : Fin k ↪ Y) (F' : Finset (Finset (Fin k))) (S : Finset (Fin k)) :
    RefinedAbsorption.deg (F'.map (mapEmbedding e).toEmbedding) (S.map e) =
      RefinedAbsorption.deg F' S := by
  unfold RefinedAbsorption.deg
  rw [filter_map, card_map]
  congr 1
  apply filter_congr
  intro f _
  simp [mapEmbedding_apply]

/-- The vertex set `V(F)` of a graph. -/
abbrev gverts (F : Finset (Finset Y)) : Finset Y := F.biUnion id

theorem card_gverts_le {F : Finset (Finset Y)} (hF : IsGraph F) : (gverts F).card ≤ 2 * F.card := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl (fun e he => (show (id e).card = 2 from hF e he)), sum_const, smul_eq_mul,
    mul_comm]

/-! ### Absorbers for the members of `ℋ` -/

open RefinedAbsorption in
/-- The number of vertices of the chosen absorber of a `K_3`-divisible graph on `Fin k`. -/
noncomputable def absN (k : ℕ) (F' : Finset (Finset (Fin k))) : ℕ :=
  @dite _ (IsRGraph 2 F' ∧ IsDivisible 3 2 F') (Classical.propDecidable _)
    (fun h => Classical.choose (Absorber17.absorberExistence 3 2 (by norm_num) (by norm_num) k F'
      h.1 h.2))
    (fun _ => 0)

theorem exists_absN_bound :
    ∃ M : ℕ, ∀ k : ℕ, k ≤ 24 → ∀ F' : Finset (Finset (Fin k)), absN k F' ≤ M :=
  ⟨(range 25).sup (fun k => (univ : Finset (Finset (Finset (Fin k)))).sup (absN k)),
    fun k hk F' => (le_sup (f := absN k) (mem_univ F')).trans
      (le_sup (f := fun k => (univ : Finset (Finset (Finset (Fin k)))).sup (absN k))
        (mem_range.2 (by omega)))⟩

/-- A uniform bound for the absorbers of graphs on at most `24` vertices. It is a chosen bound, not the
supremum itself, so that no kernel can unfold it to a supremum over all these graphs. -/
noncomputable def NM : ℕ := Classical.choose exists_absN_bound

theorem absN_le_NM {k : ℕ} (hk : k ≤ 24) (F' : Finset (Finset (Fin k))) : absN k F' ≤ NM :=
  Classical.choose_spec exists_absN_bound k hk F'

open RefinedAbsorption in
theorem absN_spec {k : ℕ} {F' : Finset (Finset (Fin k))} (h1 : IsRGraph 2 F')
    (h2 : IsDivisible 3 2 F') :
    ∃ h : k ≤ absN k F', ∃ A : Finset (Finset (Fin (absN k F'))),
      IsAbsorber 3 2 (F'.map (mapEmbedding (Fin.castLEEmb h)).toEmbedding) A := by
  have hd : absN k F' = Classical.choose (Absorber17.absorberExistence 3 2 (by norm_num)
      (by norm_num) k F' h1 h2) := by
    unfold absN; rw [dif_pos ⟨h1, h2⟩]
  have := Classical.choose_spec (Absorber17.absorberExistence 3 2 (by norm_num) (by norm_num) k F'
    h1 h2)
  rw [← hd] at this
  exact this

theorem exists_absorber_bounded {k : ℕ} (hk : k ≤ 24) {F' : Finset (Finset (Fin k))}
    (h1 : RefinedAbsorption.IsRGraph 2 F') (h2 : RefinedAbsorption.IsDivisible 3 2 F') :
    ∃ N, ∃ h : k ≤ N, N ≤ NM ∧ ∃ A : Finset (Finset (Fin N)),
      RefinedAbsorption.IsAbsorber 3 2 (F'.map (mapEmbedding (Fin.castLEEmb h)).toEmbedding) A := by
  obtain ⟨h, A, hA⟩ := absN_spec h1 h2
  exact ⟨_, h, absN_le_NM hk F', A, hA⟩

/-- The members of `ℋ` on `Y`. -/
def HT (Y : Type*) [DecidableEq Y] := {F : Finset (Finset Y) // IsH F}

instance : DecidableEq (HT Y) := inferInstanceAs (DecidableEq {F : Finset (Finset Y) // IsH F})

noncomputable instance [Fintype Y] : Fintype (HT Y) := by
  classical exact Subtype.fintype _

/-- Vertices of `Y ∪ △Y`. -/
abbrev ZT (Y : Type*) [DecidableEq Y] := Y ⊕ (HT Y × Fin NM)

/-- A graph on `Y`, viewed on `ZT Y`. -/
def liftZ (G : Finset (Finset Y)) : Finset (Finset (ZT Y)) :=
  G.map (mapEmbedding (Function.Embedding.inl : Y ↪ ZT Y)).toEmbedding

theorem mem_liftZ {G : Finset (Finset Y)} {a : Finset (ZT Y)} :
    a ∈ liftZ G ↔ ∃ f ∈ G, f.map Function.Embedding.inl = a := by
  simp [liftZ, mapEmbedding_apply]

theorem inr_not_mem_liftZ {G : Finset (Finset Y)} {a : Finset (ZT Y)} (ha : a ∈ liftZ G)
    (z : HT Y × Fin NM) : (Sum.inr z : ZT Y) ∉ a := by
  obtain ⟨f, -, rfl⟩ := mem_liftZ.1 ha
  simp

theorem isTriDecomp_of_decomposition {V : Type*} [DecidableEq V] {G 𝒬 : Finset (Finset V)}
    (h : RefinedAbsorption.IsDecomposition 3 2 G 𝒬) : IsGraph G ∧ IsTriDecomp G 𝒬 :=
  ⟨h.rgraph, h.card_eq, fun e he => h.mult_eq e he⟩

/-- **The rooted copy of `A(F)`.** -/
theorem exists_copy (t : HT Y) :
    ∃ C : Finset (Finset (ZT Y)), IsGraph C ∧
      (∀ a ∈ C, ∀ z ∈ a, (∃ y, z = Sum.inl y) ∨ ∃ j, z = Sum.inr (t, j)) ∧
      (∀ a ∈ C, ∃ j, (Sum.inr (t, j) : ZT Y) ∈ a) ∧ (∃ 𝓓, IsTriDecomp C 𝓓) ∧
      (∃ 𝓓, IsTriDecomp (C ∪ liftZ t.1) 𝓓) := by
  obtain ⟨F, hF⟩ := t
  set W := gverts F
  set e := encEmb W
  have hsub : ∀ f ∈ F, f ⊆ (univ : Finset (Fin W.card)).map e := by
    intro f hf
    rw [map_encEmb]
    exact subset_biUnion_of_mem id hf
  have hmap := map_pullG e hsub
  set F' := pullG e F
  have hk : W.card ≤ 24 := (card_gverts_le hF.isGraph).trans (by have := hF.card_le; omega)
  have hR : RefinedAbsorption.IsRGraph 2 F' := by
    intro f hf
    have : f.map e ∈ F := (mem_filter.1 hf).2
    simpa using hF.isGraph _ this
  have hD : RefinedAbsorption.IsDivisible 3 2 F' := by
    intro S hS
    have hdeg := deg_map e F' S
    rw [hmap] at hdeg
    rw [← hdeg]
    interval_cases hc : S.card
    · rw [card_eq_zero.1 hc]
      simp only [map_empty, RefinedAbsorption.deg, empty_subset, filter_true_of_mem,
        implies_true]
      exact hF.three_dvd_card
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hc
      have := hF.even_gdeg (e i)
      simp only [map_singleton, RefinedAbsorption.deg, singleton_subset_iff]
      exact even_iff_two_dvd.1 this
  obtain ⟨N, hN, hNM, A, hA⟩ := exists_absorber_bounded hk hR hD
  -- the embedding of the copy
  let φf : Fin N → ZT Y := fun i =>
    if h : i.val < W.card then Sum.inl (e ⟨i.val, h⟩)
    else Sum.inr (⟨F, hF⟩, ⟨i.val, lt_of_lt_of_le i.2 hNM⟩)
  have φinj : Function.Injective φf := by
    intro i j hij
    simp only [φf] at hij
    by_cases hi : i.val < W.card <;> by_cases hj : j.val < W.card
    · rw [dif_pos hi, dif_pos hj] at hij
      have h1 := e.injective (Sum.inl_injective hij)
      have h2 : (⟨i.val, hi⟩ : Fin W.card).val = (⟨j.val, hj⟩ : Fin W.card).val :=
        congrArg Fin.val h1
      exact Fin.ext h2
    · rw [dif_pos hi, dif_neg hj] at hij; exact absurd hij Sum.inl_ne_inr
    · rw [dif_neg hi, dif_pos hj] at hij; exact absurd hij Sum.inr_ne_inl
    · rw [dif_neg hi, dif_neg hj] at hij
      exact Fin.ext (congrArg (fun p => p.2.val) (Sum.inr_injective hij))
  let φ : Fin N ↪ ZT Y := ⟨φf, φinj⟩
  have hφc : ∀ i : Fin W.card, φ (Fin.castLEEmb hN i) = Sum.inl (e i) := by
    intro i
    have hi : (Fin.castLEEmb hN i).val < W.card := i.2
    simp only [φ, φf, Function.Embedding.coeFn_mk, dif_pos hi]
    rfl
  -- every vertex of `Fin k` is covered by `F'`
  have hcov : ∀ i : Fin W.card, ∃ f ∈ F', i ∈ f := by
    intro i
    have : e i ∈ W := encEmb_mem W i
    obtain ⟨f, hf, hif⟩ := mem_biUnion.1 this
    rw [← hmap] at hf
    obtain ⟨f₀, hf₀, rfl⟩ := mem_map.1 hf
    refine ⟨f₀, hf₀, ?_⟩
    simpa [mapEmbedding_apply] using hif
  have hnew : ∀ a ∈ A, ∃ i ∈ a, W.card ≤ i.val := by
    intro a ha
    have := hA.independent a ha
    rw [not_subset] at this
    obtain ⟨i, hia, hiv⟩ := this
    refine ⟨i, hia, ?_⟩
    by_contra hlt
    push_neg at hlt
    apply hiv
    obtain ⟨f, hf, hif⟩ := hcov ⟨i.val, hlt⟩
    simp only [RefinedAbsorption.vertexSet]
    refine mem_sup.2 ⟨f.map (Fin.castLEEmb hN), mem_map.2 ⟨f, hf, by simp [mapEmbedding_apply]⟩, ?_⟩
    exact mem_map.2 ⟨⟨i.val, hlt⟩, hif, Fin.ext rfl⟩
  obtain ⟨𝒬, h𝒬⟩ := hA.decomp
  obtain ⟨𝒬', h𝒬'⟩ := hA.decomp_union
  obtain ⟨hAg, hAd⟩ := isTriDecomp_of_decomposition h𝒬
  obtain ⟨hAg', hAd'⟩ := isTriDecomp_of_decomposition h𝒬'
  have hFmap : (F'.map (mapEmbedding (Fin.castLEEmb hN)).toEmbedding).map
      (mapEmbedding φ).toEmbedding = liftZ F := by
    rw [← hmap, liftZ, map_map, map_map]
    congr 1
    ext f z
    simp only [Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply,
      map_map]
    congr! 2
    ext i
    exact hφc i
  refine ⟨A.map (mapEmbedding φ).toEmbedding, ?_, ?_, ?_, ⟨_, hAd.map φ hAg⟩, ?_⟩
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_map.1 ha
    simp [mapEmbedding_apply, hAg a₀ ha₀]
  · intro a ha z hz
    obtain ⟨a₀, -, rfl⟩ := mem_map.1 ha
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hz
    obtain ⟨i, -, rfl⟩ := hz
    simp only [φ, φf, Function.Embedding.coeFn_mk]
    split_ifs
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · intro a ha
    obtain ⟨a₀, ha₀, rfl⟩ := mem_map.1 ha
    obtain ⟨i, hi, hki⟩ := hnew a₀ ha₀
    refine ⟨⟨i.val, lt_of_lt_of_le i.2 hNM⟩, ?_⟩
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map]
    refine ⟨i, hi, ?_⟩
    simp [φ, φf, show ¬ i.val < W.card by omega]
  · have hg : IsGraph (A ∪ F'.map (mapEmbedding (Fin.castLEEmb hN)).toEmbedding) := hAg'
    have := hAd'.map φ hg
    rw [map_union, hFmap] at this
    exact ⟨_, this⟩

variable [Fintype Y]

/-- **The cycle-cover** `△Y`. -/
theorem cycle_cover : ∃ CC : Finset (Finset (ZT Y)), IsGraph CC ∧
    (∀ a ∈ CC, ∃ t j, (Sum.inr (t, j) : ZT Y) ∈ a) ∧
    ∀ 𝓖 : Finset (Finset (Finset Y)), (∀ F ∈ 𝓖, IsH F) →
      (∀ F ∈ 𝓖, ∀ F' ∈ 𝓖, F ≠ F' → Disjoint F F') →
      ∃ 𝓓, IsTriDecomp (liftZ (𝓖.biUnion id) ∪ CC) 𝓓 := by
  classical
  choose C hCg hCv hCn hCd hCd' using (exists_copy (Y := Y))
  refine ⟨univ.biUnion C, ?_, ?_, ?_⟩
  · intro a ha
    obtain ⟨t, -, ht⟩ := mem_biUnion.1 ha
    exact hCg t a ht
  · intro a ha
    obtain ⟨t, -, ht⟩ := mem_biUnion.1 ha
    obtain ⟨j, hj⟩ := hCn t a ht
    exact ⟨t, j, hj⟩
  intro 𝓖 h𝓖 hdis
  let P : HT Y → Finset (Finset (ZT Y)) := fun t => if t.1 ∈ 𝓖 then C t ∪ liftZ t.1 else C t
  let D : HT Y → Finset (Finset (ZT Y)) := fun t =>
    if t.1 ∈ 𝓖 then Classical.choose (hCd' t) else Classical.choose (hCd t)
  have hdec : ∀ t ∈ (univ : Finset (HT Y)), IsTriDecomp (P t) (D t) := by
    intro t _
    by_cases h : t.1 ∈ 𝓖
    · simp only [P, D, if_pos h]; exact Classical.choose_spec (hCd' t)
    · simp only [P, D, if_neg h]; exact Classical.choose_spec (hCd t)
  have hCC : ∀ t t' : HT Y, t ≠ t' → Disjoint (C t) (C t') := by
    intro t t' htt
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨j, hj⟩ := hCn t a ha
    rcases hCv t' a ha' _ hj with ⟨y, hy⟩ | ⟨j', hj'⟩
    · simp at hy
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at hj'
      exact htt hj'.1
  have hCL : ∀ t : HT Y, ∀ G : Finset (Finset Y), Disjoint (C t) (liftZ G) := by
    intro t G
    rw [disjoint_left]
    intro a ha ha'
    obtain ⟨j, hj⟩ := hCn t a ha
    exact inr_not_mem_liftZ ha' _ hj
  have hdisj : ∀ t ∈ (univ : Finset (HT Y)), ∀ t' ∈ (univ : Finset (HT Y)), t ≠ t' →
      Disjoint (P t) (P t') := by
    intro t _ t' _ htt
    have hLL : t.1 ∈ 𝓖 → t'.1 ∈ 𝓖 → Disjoint (liftZ t.1) (liftZ t'.1) := by
      intro h h'
      simp only [liftZ]
      exact (disjoint_map _).2 (hdis _ h _ h' (fun he => htt (Subtype.ext he)))
    by_cases h : t.1 ∈ 𝓖 <;> by_cases h' : t'.1 ∈ 𝓖 <;> simp only [P, h, h', if_true, if_false]
    · exact disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨hCC t t' htt, hCL t _⟩,
        disjoint_union_right.2 ⟨(hCL t' _).symm, hLL h h'⟩⟩
    · exact disjoint_union_left.2 ⟨hCC t t' htt, (hCL t' _).symm⟩
    · exact disjoint_union_right.2 ⟨hCC t t' htt, hCL t _⟩
    · exact hCC t t' htt
  have key := isTriDecomp_biUnion univ P D hdisj hdec
  have hU : univ.biUnion P = liftZ (𝓖.biUnion id) ∪ univ.biUnion C := by
    ext a
    simp only [mem_union, mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      by_cases h : t.1 ∈ 𝓖
      · simp only [P, if_pos h, mem_union] at ht
        rcases ht with ht | ht
        · exact Or.inr ⟨t, ht⟩
        · left
          obtain ⟨f, hf, rfl⟩ := mem_liftZ.1 ht
          exact mem_liftZ.2 ⟨f, mem_biUnion.2 ⟨t.1, h, hf⟩, rfl⟩
      · simp only [P, if_neg h] at ht
        exact Or.inr ⟨t, ht⟩
    · rintro (ha | ⟨t, ht⟩)
      · obtain ⟨f, hf, rfl⟩ := mem_liftZ.1 ha
        obtain ⟨F, hF, hfF⟩ := mem_biUnion.1 hf
        refine ⟨⟨F, h𝓖 F hF⟩, ?_⟩
        simp only [P, if_pos hF]
        exact mem_union_right _ (mem_liftZ.2 ⟨f, hfF, rfl⟩)
      · refine ⟨t, ?_⟩
        by_cases h : t.1 ∈ 𝓖
        · simp only [P, if_pos h]; exact mem_union_left _ ht
        · simp only [P, if_neg h]; exact ht
  rw [hU] at key
  exact ⟨_, key⟩

end KSSS
