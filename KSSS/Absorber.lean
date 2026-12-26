/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CycleCover
public import KSSS.Sphere
public import KSSS.Transport

/-!
# Efficient high-girth absorbers: Theorem 3.1, property Ab1 (Kwan–Sah–Sawhney–Simkin)

`H = ∧X ∪ △Y ∪ ○_g Z` with `Y = V(∧X)`, `Z = V(△Y)`:

* `lemma_3_5` — **Lemma 3.5**: `L ∪ ∧X ∪ △Y` is triangle-decomposable for triangle-divisible `L`
  (from Lemma 3.3, the grouping into members of `ℋ` and the cycle-cover);
* Lemma 3.8 (`sphere_cover_decomp`) turns this decomposition into one of girth `> g`;
* `theorem_3_1_ab1` — **Theorem 3.1 (Ab1)**: there is `C` such that for every `g` there is `M` with:
  for every `m ≥ 1` there is a graph `H` on `N ≤ M m^C` vertices with an independent set `X` of
  size `m` such that `L ∪ H` has a triangle decomposition of girth `> g` for every
  triangle-divisible graph `L` on `X`. (Here `C = 288`.)
-/

@[expose] public section

set_option synthInstance.maxSize 1024

namespace KSSS

open Finset Sphere

/-! ### Lemma 3.5 -/

section Z

variable {X : Type*} [DecidableEq X] [Fintype X] {K : ℕ}

theorem pathCover_isGraph : IsGraph (pathCover X K) := by
  intro e he
  obtain ⟨t, ht, he⟩ := mem_biUnion.1 he
  have hne : t.1.1 ≠ t.1.2 := (mem_offDiag.1 (mem_product.1 ht).1).2.2
  rw [← cycEdges_sqCyc] at he
  exact isGraph_cycEdges (sqCyc_nodup hne _) (by simp [sqCyc]) e he

omit [Fintype X] in
theorem isGraph_liftY {L : Finset (Finset X)} (hL : IsGraph L) :
    IsGraph (liftY L : Finset (Finset (PY X K))) := by
  intro a ha; obtain ⟨f, hf, rfl⟩ := mem_liftY.1 ha; simp [hL f hf]

theorem isGraph_liftZ {Y : Type*} [DecidableEq Y] {G : Finset (Finset Y)} (hG : IsGraph G) :
    IsGraph (liftZ G) := by
  intro a ha; obtain ⟨f, hf, rfl⟩ := mem_liftZ.1 ha; simp [hG f hf]

theorem liftZ_union {Y : Type*} [DecidableEq Y] (A B : Finset (Finset Y)) :
    liftZ (A ∪ B) = liftZ A ∪ liftZ B := by
  unfold liftZ; exact map_union _ _

/-- **Lemma 3.5.** For `|X|² ≤ K` and `3 ∣ K` there is a graph `H_Z = ∧X ∪ △(V(∧X))` (every edge of
which has a vertex outside `X`) such that `L ∪ H_Z` has a triangle decomposition for every
triangle-divisible graph `L` on `X`. -/
theorem lemma_3_5 (hK3 : 3 ∣ K) (hKm : Fintype.card X * Fintype.card X ≤ K) :
    ∃ HZ : Finset (Finset (ZT (PY X K))), IsGraph HZ ∧
      (∀ a ∈ HZ, ∃ z ∈ a, ∀ x : X, z ≠ Sum.inl (Sum.inl x)) ∧
      ∀ L : Finset (Finset X), IsGraph L → (∀ v, Even (gdeg L v)) → 3 ∣ L.card →
        ∃ 𝓓, IsTriDecomp (liftZ (liftY L) ∪ HZ) 𝓓 := by
  obtain ⟨CC, hCCg, hCCn, hCCd⟩ := cycle_cover (Y := PY X K)
  refine ⟨liftZ (pathCover X K) ∪ CC, ?_, ?_, ?_⟩
  · intro a ha
    rcases mem_union.1 ha with ha | ha
    · exact isGraph_liftZ pathCover_isGraph a ha
    · exact hCCg a ha
  · intro a ha
    rcases mem_union.1 ha with ha | ha
    · obtain ⟨f, hf, rfl⟩ := mem_liftZ.1 ha
      obtain ⟨t, -, ht⟩ := mem_biUnion.1 hf
      obtain ⟨k, -, hk⟩ := mem_sq.1 ht
      refine ⟨Sum.inl (pv t.1.1 t.1.2 k), mem_map_of_mem _ (pv_mem_of_mem_sp hk), ?_⟩
      intro x h; simp [pv] at h
    · obtain ⟨t, j, hj⟩ := hCCn a ha
      exact ⟨_, hj, fun x h => by simp at h⟩
  · intro L hL hev h3
    have h2L := card_L_le hL
    have hLK : L.card ≤ K := by omega
    obtain ⟨cs, hcs, hlen, hcount⟩ := lemma_3_3 hL hev hLK
    have hdiv : 3 ∣ (liftY L ∪ pathCover X K).card := by
      rw [card_liftY_union_pathCover]
      exact dvd_add h3 ((hK3.mul_left _).mul_left _)
    obtain ⟨𝓖, h𝓖H, h𝓖d, h𝓖U⟩ := group_cycles cs.length _ cs rfl hcs hlen hcount hdiv
    obtain ⟨𝓓, h𝓓⟩ := hCCd 𝓖 h𝓖H h𝓖d
    rw [h𝓖U, liftZ_union, union_assoc] at h𝓓
    exact ⟨𝓓, h𝓓⟩

end Z

/-! ### Labellings and the vertex set of the sphere-cover -/

theorem exists_validLab {Z : Type*} [DecidableEq Z] [Nonempty Z] :
    ∃ lab : Finset Z → Z × Z × Z, ValidLab lab := by
  classical
  have : ∀ T : Finset Z, ∃ p : Z × Z × Z, T.card = 3 →
      (p.1 ≠ p.2.1 ∧ p.1 ≠ p.2.2 ∧ p.2.1 ≠ p.2.2 ∧ T = {p.1, p.2.1, p.2.2}) := by
    intro T
    by_cases hT : T.card = 3
    · obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hT
      exact ⟨(a, b, c), fun _ => ⟨hab, hac, hbc, rfl⟩⟩
    · exact ⟨(Classical.arbitrary Z, Classical.arbitrary Z, Classical.arbitrary Z),
        fun h => absurd h hT⟩
  choose lab hlab using this
  exact ⟨lab, fun T hT => hlab T hT⟩

section Sphere

variable {Z : Type*} [DecidableEq Z] [Fintype Z]

/-- The vertex set of `Z ∪ ○_g Z`. -/
def sphVerts (Z : Type*) [DecidableEq Z] [Fintype Z] (g : ℕ) : Finset (SV Z) :=
  (univ : Finset Z).image Sum.inl ∪
    ((univ : Finset Z).powersetCard 3 ×ˢ insert none ((range (2 * g)).image some)).image Sum.inr

theorem card_sphVerts_le (g : ℕ) :
    (sphVerts Z g).card ≤ Fintype.card Z + Fintype.card Z ^ 3 * (2 * g + 1) := by
  refine (card_union_le _ _).trans (add_le_add ((card_image_le).trans (by simp)) ?_)
  refine card_image_le.trans ?_
  rw [card_product, card_powersetCard, card_univ]
  refine Nat.mul_le_mul (Nat.choose_le_pow _ _) ((card_insert_le _ _).trans ?_)
  have h1 : ((range (2 * g)).image some).card ≤ 2 * g := card_image_le.trans (by simp)
  omega

omit [Fintype Z] in
theorem pmap_mem_sphVerts [Fintype Z] {g : ℕ} {lab : Finset Z → Z × Z × Z} {T : Finset Z}
    (hT : T.card = 3) {p : Pos} (hp : ∀ i, p = Pos.B i → i < 2 * g) :
    pmap lab T p ∈ sphVerts Z g := by
  have hT' : T ∈ (univ : Finset Z).powersetCard 3 := mem_powersetCard.2 ⟨subset_univ _, hT⟩
  match p, hp with
  | .A, _ => exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  | .C, _ => exact mem_union_right _ (mem_image_of_mem _ (mem_product.2 ⟨hT', mem_insert_self _ _⟩))
  | .B 0, _ => exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  | .B 1, _ => exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
  | .B (i + 2), hp =>
    exact mem_union_right _ (mem_image_of_mem _ (mem_product.2 ⟨hT',
      mem_insert_of_mem (mem_image_of_mem _ (mem_range.2 (hp _ rfl)))⟩))

theorem sphereCover_sub {g : ℕ} (hg : 1 ≤ g) (lab : Finset Z → Z × Z × Z) :
    ∀ e ∈ sphereCover g lab, e ⊆ sphVerts Z g := by
  intro e he v hv
  obtain ⟨T, hT, he⟩ := mem_biUnion.1 he
  have hT3 := (mem_powersetCard.1 hT).2
  obtain ⟨t, ht, rfl⟩ := mem_image.1 he
  obtain ⟨p, hp, rfl⟩ := mem_image.1 hv
  apply pmap_mem_sphVerts hT3
  intro i hi
  subst hi
  rcases mem_mQ.1 ht with ⟨j, -, hj, rfl⟩ | ⟨j, hj, rfl⟩ | ⟨k, -, hk, rfl⟩
  · simp only [mem_insert, mem_singleton, reduceCtorEq, false_or, Pos.B.injEq] at hp
    omega
  · simp only [mem_insert, mem_singleton, reduceCtorEq, false_or, Pos.B.injEq] at hp
    omega
  · simp only [mem_insert, mem_singleton, Pos.B.injEq] at hp
    rcases hp with rfl | rfl
    · exact hk
    · exact nxt_lt hg hk

theorem sphereCover_isGraph {g : ℕ} (hg : 2 ≤ g) {lab : Finset Z → Z × Z × Z}
    (hlab : ValidLab lab) : IsGraph (sphereCover g lab) := by
  intro e he
  obtain ⟨T, hT, he⟩ := mem_biUnion.1 he
  have hT3 := (mem_powersetCard.1 hT).2
  rw [sQ, liftF_eq_map hlab hT3] at he
  obtain ⟨t, ht, rfl⟩ := mem_map.1 he
  simp [mapEmbedding_apply, mQ_isGraph hg t ht]

end Sphere

/-! ### Theorem 3.1 (Ab1) on an abstract vertex type -/

section General

variable {X : Type*} [DecidableEq X] [Fintype X] [Nonempty X] {K : ℕ}

/-- The embedding of `X` into the vertices of `H`. -/
def tauE (X : Type*) [DecidableEq X] (K : ℕ) : X ↪ SV (ZT (PY X K)) :=
  ((Function.Embedding.inl : X ↪ PY X K).trans Function.Embedding.inl).trans Function.Embedding.inl

theorem lift_lift_lift (L : Finset (Finset X)) :
    liftL (liftZ (liftY L : Finset (Finset (PY X K)))) = L.map (mapEmbedding (tauE X K)).toEmbedding := by
  unfold liftL liftZ liftY
  rw [map_map, map_map]
  congr 1
  ext s z
  simp [mapEmbedding_apply, tauE, map_map]

theorem ab1_general {g : ℕ} (hg : 2 ≤ g) (hK3 : 3 ∣ K)
    (hKm : Fintype.card X * Fintype.card X ≤ K) :
    ∃ lab : Finset (ZT (PY X K)) → ZT (PY X K) × ZT (PY X K) × ZT (PY X K), ValidLab lab ∧
    ∃ HS : Finset (Finset (SV (ZT (PY X K)))), IsGraph HS ∧
      (∀ e ∈ HS, e ⊆ sphVerts (ZT (PY X K)) g) ∧
      (∀ e ∈ HS, ∃ z ∈ e, ∀ x : X, z ≠ tauE X K x) ∧
      ∀ L : Finset (Finset X), IsGraph L → (∀ v, Even (gdeg L v)) → 3 ∣ L.card →
        ∃ 𝓢, IsTriDecomp (L.map (mapEmbedding (tauE X K)).toEmbedding ∪ HS) 𝓢 ∧
          𝓢 ⊆ sphereFamily g lab ∧ GirthGT 𝓢 g := by
  obtain ⟨HZ, hHZg, hHZn, hHZd⟩ := lemma_3_5 (X := X) hK3 hKm
  obtain ⟨lab, hlab⟩ := exists_validLab (Z := ZT (PY X K))
  refine ⟨lab, hlab, liftL HZ ∪ sphereCover g lab, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
      simp [mapEmbedding_apply, hHZg e₀ he₀]
    · exact sphereCover_isGraph hg hlab e he
  · intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨e₀, -, rfl⟩ := mem_map.1 he
      intro v hv
      simp only [RelEmbedding.coe_toEmbedding, mapEmbedding_apply, mem_map] at hv
      obtain ⟨z, -, rfl⟩ := hv
      exact mem_union_left _ (mem_image_of_mem _ (mem_univ _))
    · exact sphereCover_sub (by omega) lab e he
  · intro e he
    rcases mem_union.1 he with he | he
    · obtain ⟨e₀, he₀, rfl⟩ := mem_map.1 he
      obtain ⟨z, hz, hzx⟩ := hHZn e₀ he₀
      refine ⟨Sum.inl z, mem_map_of_mem _ hz, fun x h => hzx x ?_⟩
      simp only [tauE, Function.Embedding.trans_apply, Function.Embedding.inl_apply,
        Sum.inl.injEq] at h
      exact h
    · obtain ⟨T, -, hT⟩ := mem_biUnion.1 he
      obtain ⟨o, ho⟩ := sQ_new hg hT
      exact ⟨_, ho, fun x h => by simp [tauE] at h⟩
  · intro L hL hev h3
    obtain ⟨𝓓, h𝓓⟩ := hHZd L hL hev h3
    have hG : IsGraph (liftZ (liftY L : Finset (Finset (PY X K))) ∪ HZ) := by
      intro e he
      rcases mem_union.1 he with he | he
      · exact isGraph_liftZ (isGraph_liftY hL) e he
      · exact hHZg e he
    obtain ⟨𝓢, h𝓢, h𝓢s, h𝓢g⟩ := sphere_cover_decomp hg hlab hG h𝓓
    refine ⟨𝓢, ?_, h𝓢s, h𝓢g⟩
    rw [liftL, map_union, ← liftL, ← liftL, lift_lift_lift, union_assoc] at h𝓢
    exact h𝓢

end General

end KSSS
