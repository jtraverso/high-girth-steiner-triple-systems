/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.SizeBound
public import KSSS.SphereAb2
public import KSSS.Ab2
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Theorem 3.1 (Ab1 and Ab2) on `Fin N`, with the polynomial size bound

The abstract construction of `KSSS/Absorber.lean` (on `X = Fin m`, `K = 3m²`) is moved to
`Fin N`, `N = |V(H)|`, along a map injective on the vertex set (`KSSS/Transport.lean`), and the
number of vertices is bounded: `|Y| = m + 6m⁴ ≤ 7m⁴`, `|ℋ(Y)| ≤ 13 (|Y|² + 1)¹²`, so
`|Z| = |Y| + |ℋ(Y)| · NM ≤ c₀ m⁹⁶` and `N ≤ |Z| + |Z|³ (2g + 1) ≤ (2g + 2) c₀³ m²⁸⁸`.

Property Ab2 follows from `ab2_abstract` applied to the images of the spheres `𝓑°(T)` with the
private vertex sets `W(T)` (their new vertices), using `sB_private` (Lemma 3.7(1)).
-/

@[expose] public section

set_option synthInstance.maxSize 1024

namespace KSSS

open Finset Sphere

attribute [local irreducible] NM absN

/-- **Theorem 3.1** (Kwan–Sah–Sawhney–Simkin), properties Ab1 and Ab2. -/
theorem absorber_full : ∃ C : ℕ, ∀ g : ℕ, ∃ M : ℕ, ∀ m : ℕ, 1 ≤ m →
    ∃ N : ℕ, N ≤ M * m ^ C ∧ ∃ ι : Fin m ↪ Fin N, ∃ H : Finset (Finset (Fin N)),
    ∃ 𝓢 : Finset (Finset (Fin m)) → Finset (Finset (Fin N)),
      IsGraph H ∧ (∀ e ∈ H, ¬ e ⊆ univ.map ι) ∧
      (∀ L : Finset (Finset (Fin m)), IsGraph L → (∀ v, Even (gdeg L v)) → 3 ∣ L.card →
        IsTriDecomp (L.map (mapEmbedding ι).toEmbedding ∪ H) (𝓢 L) ∧ GirthGT (𝓢 L) g) ∧
      ∀ (W : Type) [DecidableEq W] (κ : Fin N ↪ W) (𝓡 : Finset (Finset W)),
        IsTriSys 𝓡 → 𝓡.card ≤ g →
        ∃ 𝓛 : Finset (Finset W), 𝓛.card ≤ M ∧
          (∀ T ∈ 𝓛, ∃ L : Finset (Finset (Fin m)), IsGraph L ∧ (∀ v, Even (gdeg L v)) ∧
            3 ∣ L.card ∧ T ∈ (𝓢 L).map (mapEmbedding κ).toEmbedding) ∧
          ∀ j, j ≤ g → ∀ 𝓔 : Finset (Finset W), IsErdos j 𝓔 → 𝓡 ⊆ 𝓔 →
            (∀ T ∈ 𝓔, (∃ L : Finset (Finset (Fin m)), IsGraph L ∧ (∀ v, Even (gdeg L v)) ∧
              3 ∣ L.card ∧ T ∈ (𝓢 L).map (mapEmbedding κ).toEmbedding) → T ∈ 𝓛) ∨
            ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ (¬ ∃ L : Finset (Finset (Fin m)), IsGraph L ∧
              (∀ v, Even (gdeg L v)) ∧ 3 ∣ L.card ∧ T ∈ (𝓢 L).map (mapEmbedding κ).toEmbedding) ∧
              ∃ u : Fin N, u ∉ univ.map ι ∧ κ u ∈ T := by
  classical
  obtain ⟨c, hc⟩ := size_bound
  refine ⟨288, fun g => ⟨(2 * max g 2 + 2) * c + 12 * max g 2 ^ 2,
    fun m hm => ?_⟩⟩
  set g' := max g 2 with hg'def
  have hg' : 2 ≤ g' := le_max_right _ _
  have hgg' : g ≤ g' := le_max_left _ _
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hm2 : m ^ 2 = m * m := by ring
  obtain ⟨lab, hlab, HS, hHSg, hHSv, hHSn, hHSd⟩ := ab1_general (X := Fin m) (K := 3 * m ^ 2) hg'
    (dvd_mul_right 3 _) (by simp only [Fintype.card_fin]; omega)
  set S := sphVerts (ZT (PY (Fin m) (3 * m ^ 2))) g' with hSdef
  set τ := tauE (Fin m) (3 * m ^ 2)
  have hτS : ∀ x : Fin m, τ x ∈ S := fun x =>
    mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  have hSne : 0 < S.card := card_pos.2 ⟨_, hτS ⟨0, hm⟩⟩
  let f : SV (ZT (PY (Fin m) (3 * m ^ 2))) → Fin S.card := fun v =>
    if h : v ∈ S then S.equivFin ⟨v, h⟩ else ⟨0, hSne⟩
  have hf : Set.InjOn f S := by
    intro v hv w hw hvw
    simp only [f, dif_pos (mem_coe.1 hv), dif_pos (mem_coe.1 hw)] at hvw
    exact congrArg Subtype.val (S.equivFin.injective hvw)
  let ι : Fin m ↪ Fin S.card := ⟨fun x => f (τ x), by
    intro x y h; exact τ.injective (hf (hτS x) (hτS y) h)⟩
  have hLS : ∀ L : Finset (Finset (Fin m)),
      ∀ e ∈ L.map (mapEmbedding τ).toEmbedding ∪ HS, e ⊆ S := by
    intro L e he
    rcases mem_union.1 he with he | he
    · obtain ⟨e₀, -, rfl⟩ := mem_map.1 he
      intro v hv
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hv
      obtain ⟨x, -, rfl⟩ := hv
      exact hτS x
    · exact hHSv e he
  have hGg : ∀ L : Finset (Finset (Fin m)), IsGraph L →
      IsGraph (L.map (mapEmbedding τ).toEmbedding ∪ HS) := by
    intro L hL e he
    rcases mem_union.1 he with he | he
    · obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
      simp [mapEmbedding_apply, hL e₀ he₀]
    · exact hHSg e he
  -- the decompositions on `SV (ZT (PY (Fin m) (3 * m ^ 2)))`, as a function of `L`
  have hsv : ∀ L : Finset (Finset (Fin m)), ∃ 𝓢 : Finset (Finset (SV (ZT (PY (Fin m) (3 * m ^ 2))))),
      𝓢 ⊆ sphereFamily g' lab ∧ (IsGraph L → (∀ v, Even (gdeg L v)) → 3 ∣ L.card →
        IsTriDecomp (L.map (mapEmbedding τ).toEmbedding ∪ HS) 𝓢 ∧ GirthGT 𝓢 g') := by
    intro L
    by_cases hL : IsGraph L ∧ (∀ v, Even (gdeg L v)) ∧ 3 ∣ L.card
    · obtain ⟨𝓢, h1, h2, h3⟩ := hHSd L hL.1 hL.2.1 hL.2.2
      exact ⟨𝓢, h2, fun _ _ _ => ⟨h1, h3⟩⟩
    · exact ⟨∅, empty_subset _, fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ hL⟩
  choose 𝓢sv h𝓢sv using hsv
  refine ⟨S.card, (hc m hm g').trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)), ι, imgF f HS,
    fun L => imgF f (𝓢sv L), isGraph_imgF hf hHSg hHSv, ?_, ?_, ?_⟩
  · -- independence of `X`
    intro e he hsub
    obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
    obtain ⟨z, hz, hzx⟩ := hHSn e₀ he₀
    have : f z ∈ univ.map ι := hsub (mem_image_of_mem _ hz)
    obtain ⟨x, -, hx⟩ := mem_map.1 this
    exact hzx x (hf (hHSv e₀ he₀ hz) (hτS x) hx.symm)
  · -- Ab1
    intro L hL hev h3
    obtain ⟨h𝓢, h𝓢g⟩ := (h𝓢sv L).2 hL hev h3
    refine ⟨?_, ?_⟩
    · have := h𝓢.image_injOn hf (hGg L hL) (hLS L)
      rwa [imgF_union, imgF_map f _ ι (fun x => rfl)] at this
    · intro j hj1 hj2
      exact h𝓢g.image_injOn hf (h𝓢.sub (hLS L)) j hj1 (hj2.trans hgg')
  · -- Ab2
    intro W _ κ 𝓡 hR hRg
    let h : SV (ZT (PY (Fin m) (3 * m ^ 2))) → W := fun v => κ (f v)
    have hh : Set.InjOn h S := fun v hv w hw hvw => hf hv hw (κ.injective hvw)
    have hmapκ : ∀ T : Finset (SV (ZT (PY (Fin m) (3 * m ^ 2)))), (T.image f).map κ = T.image h := by
      intro T; rw [map_eq_image, image_image]; rfl
    -- the sphere structure on `W`
    set 𝓘 := (univ : Finset (ZT (PY (Fin m) (3 * m ^ 2)))).powersetCard 3
    let Bt : Finset (ZT (PY (Fin m) (3 * m ^ 2))) → Finset (Finset W) := fun T => imgF h (sB g' lab T)
    let Wt : Finset (ZT (PY (Fin m) (3 * m ^ 2))) → Finset W := fun T =>
      (((sB g' lab T).biUnion id).filter (fun v => ∃ o, v = Sum.inr (T, o))).image h
    let Good : Finset W := ((univ : Finset (Fin S.card)).filter (fun u => u ∉ univ.map ι)).map κ
    have hsBS : ∀ T ∈ 𝓘, ∀ t ∈ sB g' lab T, t ⊆ S := fun T hT =>
      sB_sub_sphVerts (by omega) (mem_powersetCard.1 hT).2
    have hWt : ∀ T ∈ 𝓘, ∀ v ∈ Wt T, ∃ o, Sum.inr (T, o) ∈ S ∧ v = h (Sum.inr (T, o)) := by
      intro T hT v hv
      obtain ⟨w, hw, rfl⟩ := mem_image.1 hv
      obtain ⟨hw1, o, rfl⟩ := mem_filter.1 hw
      obtain ⟨t, ht, hwt⟩ := mem_biUnion.1 hw1
      exact ⟨o, hsBS T hT t ht hwt, rfl⟩
    -- the set `𝓑`
    set 𝓑 : Finset (Finset W) := ((univ : Finset (Finset (Finset (Fin m)))).filter
      (fun L => IsGraph L ∧ (∀ v, Even (gdeg L v)) ∧ 3 ∣ L.card)).biUnion
        (fun L => (imgF f (𝓢sv L)).map (mapEmbedding κ).toEmbedding) with h𝓑def
    have hmem𝓑 : ∀ T, T ∈ 𝓑 ↔ ∃ L : Finset (Finset (Fin m)), IsGraph L ∧
        (∀ v, Even (gdeg L v)) ∧ 3 ∣ L.card ∧
        T ∈ (imgF f (𝓢sv L)).map (mapEmbedding κ).toEmbedding := by
      intro T
      simp only [h𝓑def, mem_biUnion, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨L, ⟨h1, h2, h3⟩, h4⟩; exact ⟨L, h1, h2, h3, h4⟩
      · rintro ⟨L, h1, h2, h3, h4⟩; exact ⟨L, ⟨h1, h2, h3⟩, h4⟩
    have h𝓑 : 𝓑 ⊆ 𝓘.biUnion Bt := by
      intro T hT
      obtain ⟨L, -, -, -, hT⟩ := (hmem𝓑 T).1 hT
      obtain ⟨T₁, hT₁, rfl⟩ := mem_map.1 hT
      obtain ⟨T₂, hT₂, rfl⟩ := mem_image.1 hT₁
      obtain ⟨T₃, hT₃, hT₂₃⟩ := mem_biUnion.1 ((h𝓢sv L).1 hT₂)
      refine mem_biUnion.2 ⟨T₃, hT₃, mem_image.2 ⟨T₂, hT₂₃, ?_⟩⟩
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
      exact (hmapκ T₂).symm
    have hP1 : ∀ i ∈ 𝓘, ∀ i' ∈ 𝓘, i ≠ i' → ∀ t ∈ Bt i', ∀ v ∈ t, v ∉ Wt i := by
      intro i hi i' hi' hii t ht v hv hvW
      obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 ht
      obtain ⟨u, hu, rfl⟩ := mem_image.1 hv
      obtain ⟨o, hoS, ho⟩ := hWt i hi _ hvW
      have := hh (hsBS i' hi' t₀ ht₀ hu) hoS ho
      subst this
      rcases sB_vertex ht₀ hu with ⟨z, hz⟩ | ⟨o', ho'⟩
      · simp at hz
      · simp only [Sum.inr.injEq, Prod.mk.injEq] at ho'
        exact hii ho'.1
    have hP2 : ∀ i ∈ 𝓘, ∀ i' ∈ 𝓘, i ≠ i' → Disjoint (Wt i) (Wt i') := by
      intro i hi i' hi' hii
      rw [disjoint_left]
      intro v hv hv'
      obtain ⟨o, hoS, rfl⟩ := hWt i hi v hv
      obtain ⟨o', hoS', ho'⟩ := hWt i' hi' _ hv'
      have := hh hoS hoS' ho'
      simp only [Sum.inr.injEq, Prod.mk.injEq] at this
      exact hii this.1
    have hP3 : ∀ i ∈ 𝓘, ∀ 𝓚 ⊆ Bt i, 𝓚.Nonempty → 𝓚.card ≤ g' → IsLinear 𝓚 →
        ∃ v ∈ Wt i, ∃ t ∈ 𝓚, v ∈ t ∧ ∀ t' ∈ 𝓚, v ∈ t' → t' = t := by
      intro i hi 𝓚 hK hne hcard hlin
      set 𝓚₀ := (sB g' lab i).filter (fun t₀ => t₀.image h ∈ 𝓚)
      have hinj : Set.InjOn (fun t₀ : Finset (SV (ZT (PY (Fin m) (3 * m ^ 2)))) => t₀.image h) ↑𝓚₀ := by
        intro A hA B hB hAB
        exact image_inj_of_injOn hh (hsBS i hi A (mem_filter.1 hA).1)
          (hsBS i hi B (mem_filter.1 hB).1) hAB
      have himg : 𝓚₀.image (fun t₀ => t₀.image h) = 𝓚 := by
        ext t
        constructor
        · intro ht
          obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 ht
          exact (mem_filter.1 ht₀).2
        · intro ht
          obtain ⟨t₀, ht₀, rfl⟩ := mem_image.1 (hK ht)
          exact mem_image.2 ⟨t₀, mem_filter.2 ⟨ht₀, ht⟩, rfl⟩
      have hcard₀ : 𝓚₀.card = 𝓚.card := by rw [← himg, card_image_of_injOn hinj]
      have hne₀ : 𝓚₀.Nonempty := by
        obtain ⟨t, ht⟩ := hne
        rw [← himg] at ht
        obtain ⟨t₀, ht₀, -⟩ := mem_image.1 ht
        exact ⟨t₀, ht₀⟩
      have hlin₀ : IsLinear 𝓚₀ := by
        intro A hA B hB hAB
        have hAS := hsBS i hi A (mem_filter.1 hA).1
        have hBS := hsBS i hi B (mem_filter.1 hB).1
        have hne' : A.image h ≠ B.image h := fun e => hAB (image_inj_of_injOn hh hAS hBS e)
        have := hlin _ (mem_filter.1 hA).2 _ (mem_filter.1 hB).2 hne'
        have hinjAB : Set.InjOn h (↑A ∪ ↑B) :=
          hh.mono (by rw [← coe_union]; exact coe_subset.2 (union_subset hAS hBS))
        rw [← image_inter_of_injOn _ _ hinjAB, card_image_injOn hh (inter_subset_left.trans hAS)]
          at this
        exact this
      obtain ⟨o, t₀, ht₀, hot₀, huniq⟩ := sB_private hg' hlab (mem_powersetCard.1 hi).2
        (filter_subset _ _) hne₀ (hcard₀.le.trans hcard) hlin₀
      have ht₀B := (mem_filter.1 ht₀).1
      have hoS : (Sum.inr (i, o) : SV (ZT (PY (Fin m) (3 * m ^ 2)))) ∈ S := hsBS i hi t₀ ht₀B hot₀
      refine ⟨h (Sum.inr (i, o)), ?_, t₀.image h, (mem_filter.1 ht₀).2, mem_image_of_mem _ hot₀,
        fun t' ht' hvt' => ?_⟩
      · exact mem_image.2 ⟨_, mem_filter.2 ⟨mem_biUnion.2 ⟨t₀, ht₀B, hot₀⟩, o, rfl⟩, rfl⟩
      · rw [← himg] at ht'
        obtain ⟨t₁, ht₁, rfl⟩ := mem_image.1 ht'
        obtain ⟨u, hu, hu'⟩ := mem_image.1 hvt'
        have := hh (hsBS i hi t₁ (mem_filter.1 ht₁).1 hu) hoS hu'
        subst this
        rw [huniq t₁ ht₁ hu]
    have hP4 : ∀ i ∈ 𝓘, Wt i ⊆ Good := by
      intro i hi v hv
      obtain ⟨o, hoS, rfl⟩ := hWt i hi v hv
      refine mem_map.2 ⟨f (Sum.inr (i, o)), mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      intro hm'
      obtain ⟨x, -, hx⟩ := mem_map.1 hm'
      have := hf (hτS x) hoS hx
      simp [τ, tauE] at this
    have hP5 : ∀ i ∈ 𝓘, (Bt i).card ≤ 4 * g' := fun i _ =>
      card_image_le.trans (card_sB_le i)
    obtain ⟨𝓛, h𝓛𝓑, h𝓛c, h𝓛⟩ := ab2_abstract 𝓘 Bt Wt Good hP1 hP2 hP3 hP4 hP5 h𝓑 hR
      (hRg.trans hgg')
    refine ⟨𝓛, h𝓛c.trans (by omega), fun T hT => (hmem𝓑 T).1 (h𝓛𝓑 hT), ?_⟩
    intro j hj 𝓔 hE hR𝓔
    rcases h𝓛 j (hj.trans hgg') 𝓔 hE hR𝓔 with hsub | ⟨T, hT, hTR, hTB, v, hvT, hvG⟩
    · left
      intro T hT hTB
      exact hsub (mem_inter.2 ⟨hT, (hmem𝓑 T).2 hTB⟩)
    · right
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hvG
      exact ⟨T, hT, hTR, fun hB => hTB ((hmem𝓑 T).2 hB), u, (mem_filter.1 hu).2, hvT⟩

/-- Property Ab1 alone. -/
theorem absorber_ab1 : ∃ C : ℕ, ∀ g : ℕ, ∃ M : ℕ, ∀ m : ℕ, 1 ≤ m →
    ∃ N : ℕ, N ≤ M * m ^ C ∧ ∃ ι : Fin m ↪ Fin N, ∃ H : Finset (Finset (Fin N)),
      IsGraph H ∧ (∀ e ∈ H, ¬ e ⊆ univ.map ι) ∧
      ∀ L : Finset (Finset (Fin m)), IsGraph L → (∀ v, Even (gdeg L v)) → 3 ∣ L.card →
        ∃ 𝓢 : Finset (Finset (Fin N)),
          IsTriDecomp (L.map (mapEmbedding ι).toEmbedding ∪ H) 𝓢 ∧ GirthGT 𝓢 g := by
  obtain ⟨C, hC⟩ := absorber_full
  refine ⟨C, fun g => ?_⟩
  obtain ⟨M, hM⟩ := hC g
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨N, hN, ι, H, 𝓢, hH, hind, hab1, -⟩ := hM m hm
  exact ⟨N, hN, ι, H, hH, hind, fun L hL hev h3 => ⟨𝓢 L, hab1 L hL hev h3⟩⟩

end KSSS
