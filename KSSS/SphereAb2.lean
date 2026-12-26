/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Absorber

/-!
# Sphere facts for property Ab2 of Theorem 3.1

For the triangles `𝓑°(T) = sB g lab T` of the `g`-sphere on a triple `T`:
* `sB_vertex` — every vertex is old (`inl z`) or one of the new vertices `inr (T, o)` of `T`;
* `sB_sub_sphVerts` — all vertices lie in `sphVerts Z g`;
* `card_sB_le` — `|𝓑°(T)| ≤ 4g`;
* `sB_private` — **Lemma 3.7(1)** on the actual sphere: every nonempty linear family of at most `g`
  triangles of `𝓑°(T)` has a new vertex of `T` lying in exactly one of its triangles.
-/

@[expose] public section

set_option synthInstance.maxSize 1024

namespace KSSS

open Finset Sphere

variable {Z : Type*} [DecidableEq Z] {g : ℕ} {lab : Finset Z → Z × Z × Z}

theorem sB_vertex {T : Finset Z} {t : Finset (SV Z)} (ht : t ∈ sB g lab T) {v : SV Z}
    (hv : v ∈ t) : (∃ z, v = .inl z) ∨ ∃ o, v = .inr (T, o) :=
  vertex_of_lift (by rw [liftF, image_union]; exact ht) hv

theorem card_sB_le (T : Finset Z) : (sB g lab T).card ≤ 4 * g := by
  refine (card_union_le _ _).trans ?_
  have h1 : (sIn g lab T).card ≤ 2 * g :=
    card_image_le.trans (card_image_le.trans (by simp))
  have h2 : (sOut g lab T).card ≤ 2 * g :=
    card_image_le.trans (card_image_le.trans (by rw [Nat.card_Ico]; omega))
  omega

theorem sB_sub_sphVerts [Fintype Z] (hg : 1 ≤ g) {T : Finset Z} (hT : T.card = 3) :
    ∀ t ∈ sB g lab T, t ⊆ sphVerts Z g := by
  intro t ht v hv
  have ht' : t ∈ (mIn g ∪ mOut g).image (fun m => m.image (pmap lab T)) := by
    rw [image_union]; exact ht
  obtain ⟨m, hm, rfl⟩ := mem_image.1 ht'
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
  apply pmap_mem_sphVerts hT
  intro i hi
  subst hi
  have hk : ∃ x k, k < 2 * g ∧ m = tri g x k ∧ (x = Pos.A ∨ x = Pos.C) := by
    rcases mem_union.1 hm with hm | hm
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hm
      exact ⟨_, k, mem_range.1 hk, rfl, inApex_cases k⟩
    · obtain ⟨k, hk, rfl⟩ := mem_image.1 hm
      exact ⟨_, k, (mem_Ico.1 hk).2, rfl, outApex_cases k⟩
  obtain ⟨x, k, hk, rfl, hx⟩ := hk
  rcases mem_tri.1 hp with h | h | h
  · rcases hx with rfl | rfl <;> simp at h
  · simp only [Pos.B.injEq] at h; omega
  · simp only [Pos.B.injEq] at h; subst h; exact nxt_lt hg hk

/-- **Lemma 3.7(1) on the sphere of `T`.** -/
theorem sB_private (hg : 2 ≤ g) (hlab : ValidLab lab) {T : Finset Z} (hT : T.card = 3)
    {𝓚 : Finset (Finset (SV Z))} (hK : 𝓚 ⊆ sB g lab T) (hne : 𝓚.Nonempty) (hcard : 𝓚.card ≤ g)
    (hlin : IsLinear 𝓚) :
    ∃ o, ∃ t ∈ 𝓚, (Sum.inr (T, o) : SV Z) ∈ t ∧
      ∀ t' ∈ 𝓚, (Sum.inr (T, o) : SV Z) ∈ t' → t' = t := by
  set E := (mapEmbedding (pemb hlab hT)).toEmbedding with hEdef
  set 𝓚' := (mIn g ∪ mOut g).filter (fun m => E m ∈ 𝓚) with h𝓚'
  have hsB : sB g lab T = (mIn g ∪ mOut g).map E := by
    rw [sB, sIn, sOut, liftF_eq_map hlab hT, liftF_eq_map hlab hT, map_union]
  have hmapE : 𝓚'.map E ⊆ 𝓚 := by
    intro X hX
    obtain ⟨m, hm, rfl⟩ := mem_map.1 hX
    exact (mem_filter.1 hm).2
  have hne' : 𝓚'.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    have := hK ht
    rw [hsB] at this
    obtain ⟨m, hm, rfl⟩ := mem_map.1 this
    exact ⟨m, mem_filter.2 ⟨hm, ht⟩⟩
  have hcard' : 𝓚'.card ≤ g := by
    have := card_le_card hmapE
    rw [card_map] at this
    omega
  have hlin' : IsLinear 𝓚' := by
    intro m hm m' hm' hmm
    have := hlin _ (mem_filter.1 hm).2 _ (mem_filter.1 hm').2 (fun h => hmm (E.injective h))
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at this
    rwa [← map_inter, card_map] at this
  obtain ⟨p, hnew, m0, hm0, hpm0, huniq⟩ :=
    private_vertex hg (filter_subset _ _) hne' hcard' hlin'
  obtain ⟨o, ho⟩ := pmap_new (lab := lab) (T := T) hnew
  have hvm0 : Sum.inr (T, o) ∈ E m0 := by
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map]
    exact ⟨p, hpm0, ho⟩
  refine ⟨o, E m0, (mem_filter.1 hm0).2, hvm0, fun t' ht' hvt' => ?_⟩
  have := hK ht'
  rw [hsB] at this
  obtain ⟨m', hm', rfl⟩ := mem_map.1 this
  have hpm' : p ∈ m' := by
    simp only [hEdef, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hvt'
    obtain ⟨q, hq, hqe⟩ := hvt'
    have : q = p := pmap_injective hlab hT (hqe.trans ho.symm)
    rwa [this] at hq
  rw [huniq m' (mem_filter.2 ⟨hm', ht'⟩) hpm']

end KSSS
