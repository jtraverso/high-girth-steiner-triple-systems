/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Decomp

/-!
# Transport of triangle decompositions and girth along maps injective on the vertex set

For `f : V → W` injective on a finite set `S` containing all vertices involved, the images of a
graph, of a triangle decomposition and of a triple system of girth `> g` are again a graph, a
triangle decomposition and a triple system of girth `> g`.
-/

@[expose] public section

namespace KSSS

open Finset

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

/-- The image of a family of vertex sets. -/
def imgF (f : V → W) (𝓕 : Finset (Finset V)) : Finset (Finset W) := 𝓕.image (fun e => e.image f)

theorem image_inj_of_injOn {f : V → W} {S : Finset V} (hf : Set.InjOn f S) {A B : Finset V}
    (hA : A ⊆ S) (hB : B ⊆ S) (h : A.image f = B.image f) : A = B := by
  ext x
  constructor
  · intro hx
    have : f x ∈ B.image f := h ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [← hf (hB hy) (hA hx) hyx]
  · intro hx
    have : f x ∈ A.image f := h.symm ▸ mem_image_of_mem f hx
    obtain ⟨y, hy, hyx⟩ := mem_image.1 this
    rwa [← hf (hA hy) (hB hx) hyx]

theorem card_image_injOn {f : V → W} {S : Finset V} (hf : Set.InjOn f S) {A : Finset V}
    (hA : A ⊆ S) : (A.image f).card = A.card :=
  card_image_of_injOn (hf.mono (by simpa using hA))

theorem isGraph_imgF {f : V → W} {S : Finset V} (hf : Set.InjOn f S) {G : Finset (Finset V)}
    (hG : IsGraph G) (hGS : ∀ e ∈ G, e ⊆ S) : IsGraph (imgF f G) := by
  intro e he
  obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
  rw [card_image_injOn hf (hGS e₀ he₀), hG e₀ he₀]

theorem imgF_union (f : V → W) (A B : Finset (Finset V)) :
    imgF f (A ∪ B) = imgF f A ∪ imgF f B := image_union _ _

theorem IsTriDecomp.sub {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) {S : Finset V}
    (hGS : ∀ e ∈ G, e ⊆ S) : ∀ T ∈ 𝓓, T ⊆ S := by
  intro T hT v hv
  have h3 := h.1 T hT
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ T, w ≠ v := by
    by_contra hcon
    push_neg at hcon
    have : T ⊆ {v} := fun x hx => mem_singleton.2 (hcon x hx)
    have := card_le_card this
    simp at this; omega
  have he : ({v, w} : Finset V).card = 2 := card_pair hwv.symm
  have hsub : ({v, w} : Finset V) ⊆ T := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption
  exact hGS _ (h.mem_of_subset hT he hsub) (by simp)

/-- **Transport of triangle decompositions.** -/
theorem IsTriDecomp.image_injOn {f : V → W} {S : Finset V} (hf : Set.InjOn f S)
    {G 𝓓 : Finset (Finset V)} (h : IsTriDecomp G 𝓓) (hG : IsGraph G) (hGS : ∀ e ∈ G, e ⊆ S) :
    IsTriDecomp (imgF f G) (imgF f 𝓓) := by
  have hDS := h.sub hGS
  have htri : IsTriSys (imgF f 𝓓) := by
    intro T hT
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 hT
    rw [card_image_injOn hf (hDS T₀ hT₀), h.1 T₀ hT₀]
  have hlin : IsLinear (imgF f 𝓓) := by
    intro T hT T' hT' hne
    obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 hT
    obtain ⟨T₁, hT₁, rfl⟩ := mem_image.1 hT'
    have hne' : T₀ ≠ T₁ := fun h' => hne (by rw [h'])
    have hinj : Set.InjOn f (↑T₀ ∪ ↑T₁) :=
      hf.mono (by rw [← coe_union]; exact coe_subset.2 (union_subset (hDS T₀ hT₀) (hDS T₁ hT₁)))
    rw [← image_inter_of_injOn _ _ hinj]
    exact card_image_le.trans (h.isLinear T₀ hT₀ T₁ hT₁ hne')
  have key := isTriDecomp_of_linear htri hlin
  have hE : edgesOf (imgF f 𝓓) = imgF f G := by
    ext e
    rw [mem_edgesOf]
    constructor
    · rintro ⟨hc, T, hT, heT⟩
      obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 hT
      obtain ⟨e₀, he₀, rfl⟩ := subset_image_iff.1 heT
      have hc' : e₀.card = 2 := by
        rw [← card_image_injOn hf (he₀.trans (hDS T₀ hT₀)), hc]
      exact mem_image.2 ⟨e₀, h.mem_of_subset hT₀ hc' he₀, rfl⟩
    · intro he
      obtain ⟨e₀, he₀, rfl⟩ := mem_image.1 he
      obtain ⟨T, hT, heT⟩ := h.exists_of_mem (hG e₀ he₀) he₀
      refine ⟨by rw [card_image_injOn hf (hGS e₀ he₀), hG e₀ he₀], T.image f,
        mem_image.2 ⟨T, hT, rfl⟩, image_subset_image heT⟩
  rw [hE] at key
  exact key

/-- **Transport of girth.** -/
theorem GirthGT.image_injOn {f : V → W} {S : Finset V} (hf : Set.InjOn f S) {𝓓 : Finset (Finset V)}
    (hDS : ∀ T ∈ 𝓓, T ⊆ S) {g : ℕ} (h : GirthGT 𝓓 g) : GirthGT (imgF f 𝓓) g := by
  intro j hj1 hj2 hc
  unfold HasConfig IsConfig at hc
  obtain ⟨𝓡', hsub, hcard, hv⟩ := hc
  apply h j hj1 hj2
  unfold HasConfig IsConfig
  set 𝓡 := 𝓓.filter (fun T => T.image f ∈ 𝓡')
  have hinjF : Set.InjOn (fun T : Finset V => T.image f) ↑𝓡 := by
    intro A hA B hB hAB
    exact image_inj_of_injOn hf (hDS A (mem_filter.1 hA).1) (hDS B (mem_filter.1 hB).1) hAB
  have himg : 𝓡.image (fun T => T.image f) = 𝓡' := by
    ext T
    constructor
    · rintro hT
      obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 hT
      exact (mem_filter.1 hT₀).2
    · intro hT
      obtain ⟨T₀, hT₀, rfl⟩ := mem_image.1 (hsub hT)
      exact mem_image.2 ⟨T₀, mem_filter.2 ⟨hT₀, hT⟩, rfl⟩
  have hRS : vset 𝓡 ⊆ S := by
    intro v hv
    obtain ⟨T, hT, hvT⟩ := mem_biUnion.1 hv
    exact hDS T (mem_filter.1 hT).1 hvT
  have hvs : vset 𝓡' = (vset 𝓡).image f := by
    rw [← himg, vset, vset, image_biUnion, biUnion_image]
    rfl
  refine ⟨𝓡, filter_subset _ _, ?_, ?_⟩
  · rw [← hcard, ← himg, card_image_of_injOn hinjF]
  · rw [← card_image_injOn hf hRS, ← hvs]
    exact hv

end KSSS
