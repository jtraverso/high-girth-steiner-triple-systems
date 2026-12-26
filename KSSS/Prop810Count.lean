/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma62

/-!
# Prop. 8.10 (a): counting tools

* `IsErdos.image_map`: Erdős configurations are invariant under injective relabelling of the
  vertices;
* **`card_erdosContaining_single_eq`** (symmetry): the number of Erdős `j`-configurations of
  `K_N` through a triangle `T` does not depend on `T` (transport along a permutation of `V`);
* `card_erdosThrough_le`: at most `2^{C(j,3)} N^{j − |A|}` Erdős `j`-configurations have a
  vertex set containing a given set `A`;
* `absorb_touch`: if `𝓢 ∪ 𝓚` is an Erdős configuration with `|𝓢| ≥ 2`, `𝓚 ≠ ∅` disjoint from
  `𝓢`, then `𝓢` meets `V(𝓚)` in at least `3` vertices, and in at least `4` if `|𝓚| ≥ 2`;
* `not_isErdos_of_ssub`: a proper subconfiguration (with at least two triangles) of an Erdős
  configuration is not an Erdős configuration.
-/

@[expose] public section

namespace KSSS.P810

open Finset KSSS

section Map

variable {V W : Type*} [DecidableEq V] [DecidableEq W]

theorem vset_image_map (f : V ↪ W) (𝓢 : Finset (Finset V)) :
    vset (𝓢.image (Finset.map f)) = (vset 𝓢).map f := by
  ext w
  constructor
  · intro hw
    obtain ⟨T', hT', hwT'⟩ := mem_vset.1 hw
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hT'
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hwT'
    exact mem_map_of_mem f (mem_vset.2 ⟨T, hT, hv⟩)
  · intro hw
    obtain ⟨v, hv, rfl⟩ := mem_map.1 hw
    obtain ⟨T, hT, hvT⟩ := mem_vset.1 hv
    exact mem_vset.2 ⟨T.map f, mem_image_of_mem _ hT, mem_map_of_mem f hvT⟩

/-- Erdős configurations are invariant under injective relabelling. -/
theorem IsErdos.image_map {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) (f : V ↪ W) :
    IsErdos j (𝓔.image (Finset.map f)) := by
  obtain ⟨h5, htri, hc, hv, hmin⟩ := h
  have hinj : Function.Injective (Finset.map f : Finset V → Finset W) := map_injective f
  refine ⟨h5, ?_, ?_, ?_, ?_⟩
  · intro T' hT'
    obtain ⟨T, hT, rfl⟩ := mem_image.1 hT'
    rw [card_map]; exact htri T hT
  · rw [card_image_of_injective _ hinj]; exact hc
  · rw [vset_image_map, card_map]; exact hv
  · intro 𝓢' hsub h2 hj
    set 𝓢 := 𝓔.filter (fun T => T.map f ∈ 𝓢') with h𝓢
    have himg : 𝓢.image (Finset.map f) = 𝓢' := by
      ext T'
      constructor
      · intro hT'
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hT'
        exact (mem_filter.1 hT).2
      · intro hT'
        obtain ⟨T, hT, rfl⟩ := mem_image.1 (hsub hT')
        exact mem_image_of_mem _ (mem_filter.2 ⟨hT, hT'⟩)
    have hcard : 𝓢.card = 𝓢'.card := by rw [← himg, card_image_of_injective _ hinj]
    have := hmin 𝓢 (filter_subset _ _) (by omega) (by omega)
    rw [← himg, vset_image_map, card_map, card_image_of_injective _ hinj]; omega

end Map

variable {V : Type*} [DecidableEq V]

/-- Two finsets of the same size are related by a permutation. -/
theorem exists_perm_map_eq [Fintype V] {T T' : Finset V} (h : T.card = T'.card) :
    ∃ σ : Equiv.Perm V, T.map σ.toEmbedding = T' := by
  obtain ⟨e⟩ : Nonempty ({x // x ∈ T} ≃ {x // x ∈ T'}) :=
    ⟨Fintype.equivOfCardEq (by simp [h])⟩
  refine ⟨e.extendSubtype, eq_of_subset_of_card_le ?_ (by rw [card_map, h])⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
  show e.extendSubtype x ∈ T'
  rw [Equiv.extendSubtype_apply_of_mem e x hx]
  exact (e ⟨x, hx⟩).2

theorem card_erdosContaining_single_le [Fintype V] (j : ℕ) {T T' : Finset V}
    (h : T.card = T'.card) :
    (erdosContaining j {T}).card ≤ (erdosContaining j {T'}).card := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq h
  have key : ∀ (𝓔 : Finset (Finset V)) (X : Finset V),
      X ∈ 𝓔 ↔ X.map σ.toEmbedding ∈ 𝓔.image (Finset.map σ.toEmbedding) := fun 𝓔 X =>
    ⟨fun hX => mem_image_of_mem _ hX, fun hX => by
      obtain ⟨X₀, h₀, he⟩ := mem_image.1 hX
      rwa [← map_injective _ he]⟩
  refine card_le_card_of_injOn (fun 𝓔 => 𝓔.image (Finset.map σ.toEmbedding))
    (fun 𝓔 h𝓔 => ?_) (fun a _ b _ hab => ?_)
  · obtain ⟨hE, hT⟩ := mem_erdosContaining.1 h𝓔
    refine mem_erdosContaining.2 ⟨IsErdos.image_map hE _, ?_⟩
    rw [singleton_subset_iff] at hT ⊢
    rw [← hσ]; exact (key 𝓔 T).1 hT
  · have hab' : a.image (Finset.map σ.toEmbedding) = b.image (Finset.map σ.toEmbedding) := hab
    ext X
    rw [key a X, key b X, hab']

/-- **Symmetry.** The number of Erdős `j`-configurations of `K_N` containing a triangle does not
depend on the triangle. -/
theorem card_erdosContaining_single_eq [Fintype V] (j : ℕ) {T T' : Finset V}
    (h : T.card = T'.card) :
    (erdosContaining j {T}).card = (erdosContaining j {T'}).card :=
  le_antisymm (card_erdosContaining_single_le j h) (card_erdosContaining_single_le j h.symm)

open Classical in
/-- The Erdős `j`-configurations of `K_N` whose vertex set contains `A`. -/
noncomputable def erdosThrough [Fintype V] (j : ℕ) (A : Finset V) : Finset (Finset (Finset V)) :=
  univ.filter (fun 𝓔 => IsErdos j 𝓔 ∧ A ⊆ vset 𝓔)

theorem mem_erdosThrough [Fintype V] {j : ℕ} {A : Finset V} {𝓔 : Finset (Finset V)} :
    𝓔 ∈ erdosThrough j A ↔ IsErdos j 𝓔 ∧ A ⊆ vset 𝓔 := by
  unfold erdosThrough; simp

/-- At most `2^{C(j,3)} N^{j − |A|}` Erdős `j`-configurations span a given vertex set `A`. -/
theorem card_erdosThrough_le [Fintype V] (j : ℕ) (A : Finset V) :
    (erdosThrough j A).card ≤ 2 ^ (j.choose 3) * Fintype.card V ^ (j - A.card) := by
  set s := erdosThrough j A
  have hmem : ∀ 𝓔 ∈ s, IsErdos j 𝓔 ∧ A ⊆ vset 𝓔 := fun 𝓔 h => mem_erdosThrough.1 h
  have himg : s.image vset ⊆ (univ : Finset (Finset V)).filter (fun W => W.card = j ∧ A ⊆ W) := by
    intro W hW
    obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
    exact mem_filter.2 ⟨mem_univ _, (hmem 𝓔 h𝓔).1.2.2.2.1, (hmem 𝓔 h𝓔).2⟩
  have hfib : ∀ W ∈ s.image vset, (s.filter (fun 𝓔 => vset 𝓔 = W)).card ≤ 2 ^ (j.choose 3) := by
    intro W hW
    obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
    exact card_fiber_le s (fun 𝓔 h => (hmem 𝓔 h).1) _ (hmem 𝓔 h𝓔).1.2.2.2.1
  refine (card_le_mul_card_image s _ hfib).trans (Nat.mul_le_mul_left _ ?_)
  exact (card_le_card himg).trans (card_supersets_le _ j)

theorem vset_union (𝓢 𝓚 : Finset (Finset V)) : vset (𝓢 ∪ 𝓚) = vset 𝓢 ∪ vset 𝓚 := by
  ext v
  simp only [mem_vset, mem_union]
  constructor
  · rintro ⟨T, hT | hT, hv⟩
    exacts [Or.inl ⟨T, hT, hv⟩, Or.inr ⟨T, hT, hv⟩]
  · rintro (⟨T, hT, hv⟩ | ⟨T, hT, hv⟩)
    exacts [⟨T, Or.inl hT, hv⟩, ⟨T, Or.inr hT, hv⟩]

/-- **Absorber witnesses touch the configuration.** If `𝓢 ∪ 𝓚` is an Erdős configuration,
`|𝓢| ≥ 2` and `𝓚 ≠ ∅` is disjoint from `𝓢`, then `|V(𝓚) ∩ V(𝓢)| ≥ 3`, and `≥ 4` if `|𝓚| ≥ 2`. -/
theorem absorb_touch {m : ℕ} {𝓢 𝓚 : Finset (Finset V)} (hd : Disjoint 𝓚 𝓢)
    (hE : IsErdos m (𝓢 ∪ 𝓚)) (hS : 2 ≤ 𝓢.card) (hK : 𝓚.Nonempty) :
    3 ≤ (vset 𝓚 ∩ vset 𝓢).card ∧ (2 ≤ 𝓚.card → 4 ≤ (vset 𝓚 ∩ vset 𝓢).card) := by
  have hc : (𝓢 ∪ 𝓚).card = 𝓢.card + 𝓚.card := card_union_of_disjoint hd.symm
  have hK1 : 1 ≤ 𝓚.card := card_pos.2 hK
  have hvK1 := hE.card_vset_ge (subset_union_right (s₁ := 𝓢)) hK1
  obtain ⟨h5, htri, hcE, hv, hmin⟩ := hE
  have hvS := hmin 𝓢 subset_union_left hS (by omega)
  rw [vset_union] at hv
  have hcu := card_union_add_card_inter (vset 𝓚) (vset 𝓢)
  rw [union_comm] at hcu
  refine ⟨by omega, fun h2 => ?_⟩
  have hvK2 := hmin 𝓚 subset_union_right h2 (by omega)
  omega

/-- A proper subset (with at least two triangles) of an Erdős configuration is not an Erdős
configuration. -/
theorem not_isErdos_of_ssub {j j' : ℕ} {𝓔 𝓢 : Finset (Finset V)} (hE : IsErdos j 𝓔)
    (hsub : 𝓢 ⊆ 𝓔) (hlt : 𝓢.card < 𝓔.card) : ¬ IsErdos j' 𝓢 := by
  intro hS
  have h1 := hS.1
  have h2 := hS.2.2.1
  have h3 := hS.2.2.2.1
  have h4 := hE.2.2.1
  have := hE.2.2.2.2 𝓢 hsub (by omega) (by omega)
  omega

end KSSS.P810
