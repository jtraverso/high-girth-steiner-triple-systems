/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10Final
public import KSSS.Theorem31

/-!
# §10: planting the absorbing structure of Theorem 3.1

* `exists_embed`: an injection of `Fin N` into `V` sending a copy of `Fin m` onto a given `m`-set `X` and the
  other elements into a given disjoint set `Y`;
* **`exists_planted`**: the absorbing structure of Theorem 3.1 with flexible set `X` and the other vertices
  in `Y`.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset KSSS KSSS.P810

/-- An injection with prescribed image on a copy of `Fin m`. -/
theorem exists_embed {V : Type} [DecidableEq V] {N m : ℕ} (ι : Fin m ↪ Fin N) (X Y : Finset V)
    (hX : X.card = m) (hXY : Disjoint X Y) (hY : N ≤ Y.card) :
    ∃ κ : Fin N ↪ V, (univ.map (ι.trans κ) = X) ∧ ∀ u, u ∉ univ.map ι → κ u ∈ Y := by
  classical
  let a : Fin m ≃ X := (X.equivFinOfCardEq hX).symm
  obtain ⟨b⟩ : Nonempty (Fin N ↪ Y) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hY)
  let f : Fin N → V := fun u => if h : ∃ i, ι i = u then (a h.choose : V) else (b u : V)
  have f1 : ∀ i, f (ι i) = a i := by
    intro i
    have h : ∃ i', ι i' = ι i := ⟨i, rfl⟩
    have h2 : h.choose = i := ι.injective h.choose_spec
    simp only [f, dif_pos h, h2]
  have f2 : ∀ u, (¬ ∃ i, ι i = u) → f u = b u := fun u h => by simp only [f, dif_neg h]
  have hinj : Function.Injective f := by
    intro u v huv
    by_cases hu : ∃ i, ι i = u
    · obtain ⟨i, rfl⟩ := hu
      by_cases hv : ∃ i, ι i = v
      · obtain ⟨i', rfl⟩ := hv
        rw [f1, f1] at huv
        rw [a.injective (Subtype.ext huv)]
      · rw [f1, f2 v hv] at huv
        exact absurd (b v).2 (disjoint_left.1 hXY (huv ▸ (a i).2))
    · by_cases hv : ∃ i, ι i = v
      · obtain ⟨i', rfl⟩ := hv
        rw [f1, f2 u hu] at huv
        exact absurd (b u).2 (disjoint_left.1 hXY (huv.symm ▸ (a i').2))
      · rw [f2 u hu, f2 v hv] at huv
        exact b.injective (Subtype.ext huv)
  refine ⟨⟨f, hinj⟩, ?_, fun u hu => ?_⟩
  · ext x
    simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
      Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨i, rfl⟩
      rw [f1]; exact (a i).2
    · intro hx
      exact ⟨a.symm ⟨x, hx⟩, by rw [f1, Equiv.apply_symm_apply]⟩
  · have h : ¬ ∃ i, ι i = u := by simpa using hu
    show f u ∈ Y
    rw [f2 u h]; exact (b u).2

/-- **The planted absorbing structure** (Theorem 3.1 after an embedding into `V`). -/
theorem exists_planted : ∃ C : ℕ, ∀ g : ℕ, ∃ M : ℕ, ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, N ≤ M * m ^ C ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (X Y : Finset V), X.card = m → Disjoint X Y →
      N ≤ Y.card → ∃ (𝓑 EH : Finset (Finset V)) (X₀ : Finset V), X₀ ⊆ Y ∧ (X ∪ X₀).card ≤ N ∧
        Planted g M 𝓑 EH X X₀ := by
  classical
  obtain ⟨C, hC⟩ := absorber_full
  refine ⟨C, fun g => ?_⟩
  obtain ⟨M, hM⟩ := hC g
  refine ⟨M, fun m hm => ?_⟩
  obtain ⟨N, hN, ι, H, 𝓢, hH, hHX, hAb1, hAb2⟩ := hM m hm
  refine ⟨N, hN, ?_⟩
  intro V _ _ X Y hX hXY hY
  obtain ⟨κ, hκX, hκY⟩ := exists_embed ι X Y hX hXY hY
  let P : Finset V → Prop := fun T => ∃ L : Finset (Finset (Fin m)), IsGraph L ∧
    (∀ v, Even (gdeg L v)) ∧ 3 ∣ L.card ∧ T ∈ (𝓢 L).map (mapEmbedding κ).toEmbedding
  set X₀ : Finset V := (univ \ univ.map ι).map κ with hX₀
  have hrange : univ.map κ = X ∪ X₀ := by
    rw [← hκX, hX₀, ← map_map, ← map_union, union_sdiff_of_subset (subset_univ _)]
  have hX₀Y : X₀ ⊆ Y := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    exact hκY u (mem_sdiff.1 hu).2
  have hmapsub : ∀ T : Finset (Fin N), T.map κ ⊆ X ∪ X₀ := fun T => by
    rw [← hrange]; exact map_subset_map.2 (subset_univ T)
  refine ⟨univ.filter P, H.map (mapEmbedding κ).toEmbedding, X₀, hX₀Y, ?_, ?_⟩
  · rw [← hrange, card_map, card_univ, Fintype.card_fin]
  refine ⟨?_, ?_, ?_, ?_, ?_, disjoint_of_subset_right hX₀Y hXY, ?_, ?_⟩
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
    exact hH e₀ he₀
  · intro e he
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
    exact hmapsub e₀
  · intro e he heX
    obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at heX
    rw [← hκX, ← map_map] at heX
    exact hHX e₀ he₀ (map_subset_map.1 heX)
  · intro K hK
    obtain ⟨L, h1, h2, h3, h4⟩ := (mem_filter.1 hK).2
    obtain ⟨T, hT, rfl⟩ := mem_map.1 h4
    simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
    exact (hAb1 L h1 h2 h3).1.1 T hT
  · intro K hK
    obtain ⟨L, h1, h2, h3, h4⟩ := (mem_filter.1 hK).2
    obtain ⟨T, hT, rfl⟩ := mem_map.1 h4
    exact hmapsub T
  · -- Ab1
    intro L hL hLX hev h3
    set φ : Fin m ↪ V := ι.trans κ with hφ
    set L₀ : Finset (Finset (Fin m)) := univ.filter (fun e => e.map φ ∈ L) with hL₀
    have hmap : L₀.map (mapEmbedding φ).toEmbedding = L := by
      ext e
      simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, hL₀, mem_filter,
        mem_univ, true_and]
      constructor
      · rintro ⟨e₀, h1, rfl⟩; exact h1
      · intro he
        have h1 : e ⊆ univ.map φ := by rw [hκX]; exact hLX e he
        obtain ⟨e₀, -, rfl⟩ := subset_map_iff.1 h1
        exact ⟨e₀, he, rfl⟩
    have hg1 : IsGraph L₀ := fun e he => by
      have := hL _ (mem_filter.1 he).2
      rwa [card_map] at this
    have hg2 : ∀ v, Even (gdeg L₀ v) := by
      intro v
      have h1 : (L.filter (fun e => φ v ∈ e)).card = gdeg L₀ v := by
        unfold gdeg
        rw [← hmap, filter_map, card_map]
        congr 1
        refine filter_congr fun e _ => ?_
        simp
      rw [← h1]; exact hev _
    have hg3 : 3 ∣ L₀.card := by
      have h1 : L₀.card = L.card := by rw [← hmap, card_map]
      rw [h1]; exact h3
    obtain ⟨hd, hG⟩ := hAb1 L₀ hg1 hg2 hg3
    refine ⟨(𝓢 L₀).map (mapEmbedding κ).toEmbedding, fun T hT =>
      mem_filter.2 ⟨mem_univ _, L₀, hg1, hg2, hg3, hT⟩, ?_, ?_⟩
    · have hgr : IsGraph (L₀.map (mapEmbedding ι).toEmbedding ∪ H) := by
        intro e he
        rcases mem_union.1 he with h1 | h1
        · obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 h1
          simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, card_map]
          exact hg1 e₀ he₀
        · exact hH e h1
      have h1 := hd.map κ hgr
      have h2 : (L₀.map (mapEmbedding ι).toEmbedding ∪ H).map (mapEmbedding κ).toEmbedding =
          L ∪ H.map (mapEmbedding κ).toEmbedding := by
        rw [map_union, map_map, ← hmap]
        congr 1
        ext e
        simp only [mem_map, Function.Embedding.trans_apply, RelEmbedding.coe_toEmbedding,
          mapEmbedding_apply, hφ, map_map]
      rwa [h2] at h1
    · have h1 := GirthGT.image_injOn (f := κ) (S := univ) κ.injective.injOn
        (fun T _ => subset_univ T) hG
      have h2 : imgF κ (𝓢 L₀) = (𝓢 L₀).map (mapEmbedding κ).toEmbedding := by
        rw [map_eq_image]
        unfold imgF
        refine image_congr fun T _ => ?_
        simp [map_eq_image]
      rwa [h2] at h1
  · -- Ab2
    intro 𝓡 hR hRg
    obtain ⟨𝓛, h1, -, h2⟩ := hAb2 V κ 𝓡 hR hRg
    refine ⟨𝓛, h1, fun j hj 𝓔 hE hsub => ?_⟩
    rcases h2 j hj 𝓔 hE hsub with h3 | ⟨T, hT, hTR, hTP, u, hu, huT⟩
    · exact Or.inl fun T hT hTB => h3 T hT (mem_filter.1 hTB).2
    · exact Or.inr ⟨T, hT, hTR, fun hTB => hTP (mem_filter.1 hTB).2, κ u,
        mem_map_of_mem κ (mem_sdiff.2 ⟨mem_univ _, hu⟩), huT⟩

end KSSS.Sec10
