/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.SphereModel
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Logic.Embedding.Basic

/-!
# The `g`-sphere-cover (Kwan–Sah–Sawhney–Simkin, Definition 3.6 and Lemma 3.8)

For a finite vertex type `Z` with a labelling `lab T = (a, b₁, b₂)` of every triple `T`, the
`g`-sphere-cover `○_g Z` lives on `SV Z = Z ⊕ (Finset Z × Option ℕ)`: the new vertex `(T, none)`
is `c` and `(T, some i)` is `b_{i+1}` (`2 ≤ i < 2g`) of the sphere on `T`.

Main results (`g ≥ 2`):
* `sphereFamily_no_erdos` — the set `𝓒` of all in- and out-triangles of all spheres contains no
  Erdős `j`-configuration with `5 ≤ j ≤ g` (the claim inside the proof of Lemma 3.8);
* `sphere_cover_decomp` — **Lemma 3.8**: if `L` (a graph on `Z`) is triangle-decomposable, then
  `L ∪ ○_g Z` has a triangle decomposition using only triangles of `𝓒`, of girth greater than `g`.
-/

@[expose] public section

namespace KSSS

open Finset Sphere

/-- Vertices of `L ∪ ○_g Z`. -/
abbrev SV (Z : Type*) := Z ⊕ (Finset Z × Option ℕ)

variable {Z : Type*} [DecidableEq Z]

/-- A labelling `lab T = (a, b₁, b₂)` is valid if it lists the three vertices of every triple. -/
def ValidLab (lab : Finset Z → Z × Z × Z) : Prop :=
  ∀ T : Finset Z, T.card = 3 → (lab T).1 ≠ (lab T).2.1 ∧ (lab T).1 ≠ (lab T).2.2 ∧
    (lab T).2.1 ≠ (lab T).2.2 ∧ T = {(lab T).1, (lab T).2.1, (lab T).2.2}

/-- The vertex of the sphere on `T` at a given position. -/
def pmap (lab : Finset Z → Z × Z × Z) (T : Finset Z) : Pos → SV Z
  | .A => .inl (lab T).1
  | .C => .inr (T, none)
  | .B 0 => .inl (lab T).2.1
  | .B 1 => .inl (lab T).2.2
  | .B (i + 2) => .inr (T, some (i + 2))

/-- Image of a family of position sets. -/
def liftF (f : Pos → SV Z) (𝓕 : Finset (Finset Pos)) : Finset (Finset (SV Z)) :=
  𝓕.image (fun t => t.image f)

/-- In-decomposition of the sphere on `T`. -/
def sIn (g : ℕ) (lab : Finset Z → Z × Z × Z) (T : Finset Z) := liftF (pmap lab T) (mIn g)
/-- Out-decomposition of the sphere on `T`. -/
def sOut (g : ℕ) (lab : Finset Z → Z × Z × Z) (T : Finset Z) := liftF (pmap lab T) (mOut g)
/-- `𝓑(T)`: all triangles of the in- and out-decompositions of the sphere on `T`. -/
def sB (g : ℕ) (lab : Finset Z → Z × Z × Z) (T : Finset Z) := sIn g lab T ∪ sOut g lab T
/-- The edges of the `g`-sphere on `T` (Definition 3.6). -/
def sQ (g : ℕ) (lab : Finset Z → Z × Z × Z) (T : Finset Z) := liftF (pmap lab T) (mQ g)

/-- A graph on `Z`, viewed on `SV Z`. -/
def liftL (L : Finset (Finset Z)) : Finset (Finset (SV Z)) :=
  L.map (mapEmbedding (Function.Embedding.inl : Z ↪ SV Z)).toEmbedding

variable [Fintype Z]

/-- The `g`-sphere-cover `○_g Z`. -/
def sphereCover (g : ℕ) (lab : Finset Z → Z × Z × Z) : Finset (Finset (SV Z)) :=
  (univ.powersetCard 3).biUnion (sQ g lab)

/-- `𝓒 = ⋃_T 𝓑(T)`. -/
def sphereFamily (g : ℕ) (lab : Finset Z → Z × Z × Z) : Finset (Finset (SV Z)) :=
  (univ.powersetCard 3).biUnion (sB g lab)

omit [Fintype Z] in
theorem pmap_injective {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab) {T : Finset Z}
    (hT : T.card = 3) : Function.Injective (pmap lab T) := by
  obtain ⟨h1, h2, h3, -⟩ := hlab T hT
  intro p q h
  rcases p with _ | _ | _ | _ | i <;> rcases q with _ | _ | _ | _ | j <;>
    simp_all [pmap, eq_comm]

/-- The sphere embedding of positions. -/
def pemb {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab) {T : Finset Z} (hT : T.card = 3) :
    Pos ↪ SV Z := ⟨pmap lab T, pmap_injective hlab hT⟩

omit [Fintype Z] in
theorem liftF_eq_map {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab) {T : Finset Z}
    (hT : T.card = 3) (𝓕 : Finset (Finset Pos)) :
    liftF (pmap lab T) 𝓕 = 𝓕.map (mapEmbedding (pemb hlab hT)).toEmbedding := by
  rw [liftF, map_eq_image]
  congr 1
  funext t
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, map_eq_image]
  rfl

omit [Fintype Z] in
/-- Vertices of a lifted set are old or belong to the sphere on `T`. -/
theorem vertex_of_lift {T : Finset Z} {lab : Finset Z → Z × Z × Z} {𝓕 : Finset (Finset Pos)}
    {t : Finset (SV Z)} (ht : t ∈ liftF (pmap lab T) 𝓕) {v : SV Z} (hv : v ∈ t) :
    (∃ z, v = .inl z) ∨ ∃ o, v = .inr (T, o) := by
  obtain ⟨m, -, rfl⟩ := mem_image.1 ht
  obtain ⟨p, -, rfl⟩ := mem_image.1 hv
  rcases p with _ | _ | _ | _ | i <;> simp [pmap]

omit [Fintype Z] in
theorem pmap_new {T : Finset Z} {lab : Finset Z → Z × Z × Z} {p : Pos} (hp : IsNew p) :
    ∃ o, pmap lab T p = .inr (T, o) := by
  rcases p with _ | _ | _ | _ | i
  · exact hp.elim
  · exact ⟨none, rfl⟩
  · exact absurd hp (by simp [IsNew])
  · exact absurd hp (by simp [IsNew])
  · exact ⟨some (i + 2), rfl⟩

omit [Fintype Z] in
/-- Every edge of the sphere on `T` contains a new vertex of that sphere. -/
theorem sQ_new (hg : 2 ≤ g) {T : Finset Z} {lab : Finset Z → Z × Z × Z} {e : Finset (SV Z)}
    (he : e ∈ sQ g lab T) : ∃ o, Sum.inr (T, o) ∈ e := by
  obtain ⟨m, hm, rfl⟩ := mem_image.1 he
  obtain ⟨p, hp, hnew⟩ := mQ_new hg hm
  obtain ⟨o, ho⟩ := pmap_new (lab := lab) (T := T) hnew
  exact ⟨o, mem_image.2 ⟨p, hp, ho⟩⟩

omit [Fintype Z] in
theorem mT_map {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab) {T : Finset Z}
    (hT : T.card = 3) : mT.map (pemb hlab hT) = T.map Function.Embedding.inl := by
  obtain ⟨-, -, -, hTe⟩ := hlab T hT
  conv_rhs => rw [hTe]
  ext v
  simp [mT, pemb, pmap]

omit [Fintype Z] in
theorem tEdges_map {α β : Type*} [DecidableEq α] [DecidableEq β] (f : α ↪ β) (t : Finset α) :
    tEdges (t.map f) = (tEdges t).map (mapEmbedding f).toEmbedding := by
  rw [tEdges, tEdges, powersetCard_map]

omit [Fintype Z] in
/-- Edges of `liftL` consist of old vertices. -/
theorem liftL_inl {L : Finset (Finset Z)} {e : Finset (SV Z)} (he : e ∈ liftL L) {v : SV Z}
    (hv : v ∈ e) : ∃ z, v = .inl z := by
  obtain ⟨e', -, rfl⟩ := mem_map.1 he
  simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hv
  obtain ⟨z, -, rfl⟩ := hv
  exact ⟨z, rfl⟩

omit [Fintype Z] in
theorem IsErdos.inter_le_one {j : ℕ} {𝓔 : Finset (Finset (SV Z))} (h : IsErdos j 𝓔)
    {X Y : Finset (SV Z)} (hX : X ∈ 𝓔) (hY : Y ∈ 𝓔) (hXY : X ≠ Y) : (X ∩ Y).card ≤ 1 := by
  obtain ⟨h5, htri, -, -, hmin⟩ := h
  have hsub : ({X, Y} : Finset (Finset (SV Z))) ⊆ 𝓔 := by
    intro W hW; simp only [mem_insert, mem_singleton] at hW; rcases hW with rfl | rfl <;> assumption
  have := hmin _ hsub (by rw [card_pair hXY]) (by rw [card_pair hXY]; omega)
  rw [card_pair hXY] at this
  have hv : vset {X, Y} = X ∪ Y := by ext v; simp [mem_vset]
  rw [hv] at this
  have := card_union_add_card_inter X Y
  rw [htri X hX, htri Y hY] at this
  omega

/-- The family `𝓒` of all sphere triangles contains no Erdős `j`-configuration, `5 ≤ j ≤ g`. -/
theorem sphereFamily_no_erdos (hg : 2 ≤ g) {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab)
    {j : ℕ} (hj : j ≤ g) {𝓔 : Finset (Finset (SV Z))} (hsub : 𝓔 ⊆ sphereFamily g lab) :
    ¬ IsErdos j 𝓔 := by
  intro hE
  have hE' := hE
  obtain ⟨h5, htri, hc, -, -⟩ := hE'
  obtain ⟨t, ht⟩ := card_pos.1 (by omega : 0 < 𝓔.card)
  obtain ⟨T, hT3, htT⟩ := mem_biUnion.1 (hsub ht)
  have hT : T.card = 3 := (mem_powersetCard.1 hT3).2
  set E := (mapEmbedding (pemb hlab hT)).toEmbedding with hEdef
  -- the model preimage of `𝓔 ∩ 𝓑(T)`
  set 𝓔' := (mIn g ∪ mOut g).filter (fun m => E m ∈ 𝓔) with h𝓔'
  have hsB : sB g lab T = (mIn g ∪ mOut g).map E := by
    rw [sB, sIn, sOut, liftF_eq_map hlab hT, liftF_eq_map hlab hT, map_union]
  have hmapE : 𝓔'.map E ⊆ 𝓔 := by
    intro X hX
    obtain ⟨m, hm, rfl⟩ := mem_map.1 hX
    exact (mem_filter.1 hm).2
  have hne : 𝓔'.Nonempty := by
    rw [hsB] at htT
    obtain ⟨m, hm, rfl⟩ := mem_map.1 htT
    exact ⟨m, mem_filter.2 ⟨hm, ht⟩⟩
  have hcard : 𝓔'.card ≤ g := by
    have := card_le_card hmapE
    rw [card_map] at this
    omega
  have hlin : IsLinear 𝓔' := by
    intro m hm m' hm' hmm
    have := hE.inter_le_one (mem_filter.1 hm).2 (mem_filter.1 hm').2
      (fun h => hmm (E.injective h))
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at this
    rwa [← map_inter, card_map] at this
  obtain ⟨p, hnew, m0, hm0, hpm0, huniq⟩ :=
    private_vertex hg (filter_subset _ _) hne hcard hlin
  obtain ⟨o, ho⟩ := pmap_new (lab := lab) (T := T) hnew
  have hvm0 : Sum.inr (T, o) ∈ E m0 := by
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map]
    exact ⟨p, hpm0, ho⟩
  refine hE.not_unique (mem_filter.1 hm0).2 hvm0 ?_
  intro t' ht' hvt'
  obtain ⟨T', hT'3, ht'T'⟩ := mem_biUnion.1 (hsub ht')
  -- `t'` lies in the sphere on `T`
  have hTT' : T' = T := by
    have hlift : t' ∈ liftF (pmap lab T') (mIn g ∪ mOut g) := by
      rw [liftF, image_union]; exact ht'T'
    rcases vertex_of_lift hlift hvt' with ⟨z, hz⟩ | ⟨o', ho'⟩
    · exact absurd hz (by simp)
    · simp only [Sum.inr.injEq, Prod.mk.injEq] at ho'
      exact ho'.1.symm
  subst hTT'
  rw [hsB] at ht'T'
  obtain ⟨m', hm', rfl⟩ := mem_map.1 ht'T'
  have hpm' : p ∈ m' := by
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hvt'
    obtain ⟨q, hq, hqe⟩ := hvt'
    have : q = p := pmap_injective hlab hT (hqe.trans ho.symm)
    rwa [this] at hq
  rw [huniq m' (mem_filter.2 ⟨hm', ht'⟩) hpm']

/-- **Lemma 3.8.** If the graph `L` on `Z` has a triangle decomposition, then `L ∪ ○_g Z` has a
triangle decomposition using only triangles of `𝓒 = sphereFamily g lab`, and it has girth greater
than `g`. -/
theorem sphere_cover_decomp (hg : 2 ≤ g) {lab : Finset Z → Z × Z × Z} (hlab : ValidLab lab)
    {L 𝓓 : Finset (Finset Z)} (hL : IsGraph L) (hD : IsTriDecomp L 𝓓) :
    ∃ 𝓢, IsTriDecomp (liftL L ∪ sphereCover g lab) 𝓢 ∧ 𝓢 ⊆ sphereFamily g lab ∧
      GirthGT 𝓢 g := by
  classical
  set s := (univ : Finset Z).powersetCard 3 with hs
  let G : Finset Z → Finset (Finset (SV Z)) := fun T =>
    if T ∈ 𝓓 then sQ g lab T ∪ liftL (tEdges T) else sQ g lab T
  let D : Finset Z → Finset (Finset (SV Z)) := fun T => if T ∈ 𝓓 then sIn g lab T else sOut g lab T
  have hDs : 𝓓 ⊆ s := fun T hT => mem_powersetCard.2 ⟨subset_univ _, hD.1 T hT⟩
  have hlinD := hD.isLinear
  -- each piece is decomposed
  have hdec : ∀ T ∈ s, IsTriDecomp (G T) (D T) := by
    intro T hT
    have hT3 : T.card = 3 := (mem_powersetCard.1 hT).2
    have hQ : sQ g lab T = (mQ g).map (mapEmbedding (pemb hlab hT3)).toEmbedding :=
      liftF_eq_map hlab hT3 _
    by_cases hTD : T ∈ 𝓓
    · simp only [G, D, if_pos hTD]
      have := (mIn_decomp hg).map (pemb hlab hT3) (by
        intro e he
        rcases mem_union.1 he with he | he
        · exact mQ_isGraph hg e he
        · exact (mem_tEdges.1 he).2)
      rw [map_union, ← tEdges_map, mT_map hlab hT3, tEdges_map, ← liftF_eq_map hlab hT3,
        ← liftF_eq_map hlab hT3] at this
      exact this
    · simp only [G, D, if_neg hTD]
      have := (mOut_decomp hg).map (pemb hlab hT3) (mQ_isGraph hg)
      rw [← liftF_eq_map hlab hT3, ← liftF_eq_map hlab hT3] at this
      exact this
  -- pieces are pairwise edge-disjoint
  have hdisj : ∀ T ∈ s, ∀ T' ∈ s, T ≠ T' → Disjoint (G T) (G T') := by
    intro T hT T' hT' hne
    -- sphere edges of `T` versus anything in piece `T'`
    have hQ : ∀ U V : Finset Z, U ≠ V → ∀ e ∈ sQ g lab U, e ∉ G V := by
      intro U V hUV e he heV
      obtain ⟨o, ho⟩ := sQ_new hg he
      have hcase : e ∈ sQ g lab V ∨ e ∈ liftL (tEdges V) := by
        simp only [G] at heV
        split_ifs at heV
        · exact mem_union.1 heV
        · exact Or.inl heV
      rcases hcase with h | h
      · rcases vertex_of_lift h ho with ⟨z, hz⟩ | ⟨o', ho'⟩
        · exact absurd hz (by simp)
        · simp only [Sum.inr.injEq, Prod.mk.injEq] at ho'
          exact hUV ho'.1
      · obtain ⟨z, hz⟩ := liftL_inl h ho
        exact absurd hz (by simp)
    rw [disjoint_left]
    intro e heT heT'
    have hcase : e ∈ sQ g lab T ∨ (T ∈ 𝓓 ∧ e ∈ liftL (tEdges T)) := by
      simp only [G] at heT
      split_ifs at heT with h
      · rcases mem_union.1 heT with h' | h'
        · exact Or.inl h'
        · exact Or.inr ⟨h, h'⟩
      · exact Or.inl heT
    rcases hcase with h | ⟨hTD, h⟩
    · exact hQ T T' hne e h heT'
    · have hcase' : e ∈ sQ g lab T' ∨ (T' ∈ 𝓓 ∧ e ∈ liftL (tEdges T')) := by
        simp only [G] at heT'
        split_ifs at heT' with h''
        · rcases mem_union.1 heT' with h' | h'
          · exact Or.inl h'
          · exact Or.inr ⟨h'', h'⟩
        · exact Or.inl heT'
      rcases hcase' with h' | ⟨hT'D, h'⟩
      · refine hQ T' T (Ne.symm hne) e h' ?_
        simp only [G, if_pos hTD]; exact mem_union_right _ h
      · -- two triangles of `𝓓` share no edge
        obtain ⟨e1, he1, rfl⟩ := mem_map.1 h
        obtain ⟨e2, he2, he12⟩ := mem_map.1 h'
        have : e2 = e1 := (mapEmbedding _).injective he12
        subst this
        rw [mem_tEdges] at he1 he2
        have := hlinD T hTD T' hT'D hne
        have := card_le_card (subset_inter he1.1 he2.1)
        omega
  have hglue := isTriDecomp_biUnion s G D hdisj hdec
  -- the union of the pieces
  have hunion : s.biUnion G = liftL L ∪ sphereCover g lab := by
    have hLe : L = edgesOf 𝓓 := (hD.edgesOf_eq hL).symm
    ext e
    simp only [mem_biUnion, mem_union, sphereCover, G]
    constructor
    · rintro ⟨T, hT, he⟩
      split_ifs at he with hTD
      · rcases mem_union.1 he with h | h
        · exact Or.inr ⟨T, hT, h⟩
        · left
          obtain ⟨e', he', rfl⟩ := mem_map.1 h
          refine mem_map.2 ⟨e', ?_, rfl⟩
          rw [hLe, edgesOf]
          exact mem_biUnion.2 ⟨T, hTD, he'⟩
      · exact Or.inr ⟨T, hT, he⟩
    · rintro (h | ⟨T, hT, h⟩)
      · obtain ⟨e', he', rfl⟩ := mem_map.1 h
        rw [hLe, edgesOf] at he'
        obtain ⟨T, hTD, he'⟩ := mem_biUnion.1 he'
        refine ⟨T, hDs hTD, ?_⟩
        rw [if_pos hTD]
        exact mem_union_right _ (mem_map.2 ⟨e', he', rfl⟩)
      · refine ⟨T, hT, ?_⟩
        split_ifs
        · exact mem_union_left _ h
        · exact h
  rw [hunion] at hglue
  refine ⟨s.biUnion D, hglue, ?_, ?_⟩
  · intro t ht
    obtain ⟨T, hT, htT⟩ := mem_biUnion.1 ht
    refine mem_biUnion.2 ⟨T, hT, ?_⟩
    simp only [D] at htT
    split_ifs at htT
    · exact mem_union_left _ htT
    · exact mem_union_right _ htT
  · have hsubF : s.biUnion D ⊆ sphereFamily g lab := by
      intro t ht
      obtain ⟨T, hT, htT⟩ := mem_biUnion.1 ht
      refine mem_biUnion.2 ⟨T, hT, ?_⟩
      simp only [D] at htT
      split_ifs at htT
      · exact mem_union_left _ htT
      · exact mem_union_right _ htT
    rw [girthGT_iff_no_erdos hglue.1 hglue.isLinear]
    intro j h5 hj 𝓔 h𝓔
    exact sphereFamily_no_erdos hg hlab hj (h𝓔.trans hsubF)

end KSSS
