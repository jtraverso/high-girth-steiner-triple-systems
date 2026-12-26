/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Absorber
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.GCongr

/-!
# Size bound for the absorber of Theorem 3.1

The number of vertices of the abstract construction of `KSSS/Absorber.lean` (on `X = Fin m`,
`K = 3m²`) is bounded: `|Y| = m + 6m⁴ ≤ 7m⁴`, `|ℋ(Y)| ≤ 13 (|Y|² + 1)¹²`, so
`|Z| = |Y| + |ℋ(Y)| · NM ≤ c₀ m⁹⁶` and `N ≤ |Z| + |Z|³ (2g + 1) ≤ (2g + 2) c₀³ m²⁸⁸`.

Implementation note: the arithmetic is proved over plain natural numbers (`size_arith`) and only
instantiated with `NM` at the end, and `size_bound` hides the constant behind an existential.
`NM` is a chosen upper bound over all graphs on `Fin k`, `k ≤ 24`. It must not be defined as the supremum
itself: a kernel that unfolds it tries to evaluate that supremum and exhausts its memory or stack.
-/

@[expose] public section

set_option synthInstance.maxSize 1024

namespace KSSS

open Finset Sphere

attribute [local irreducible] NM absN

theorem card_HT_le {Y : Type*} [DecidableEq Y] [Fintype Y] :
    Fintype.card (HT Y) ≤ 13 * (Fintype.card Y ^ 2 + 1) ^ 12 := by
  classical
  set P := (univ : Finset Y).powersetCard 2
  have hP : P.card ≤ Fintype.card Y ^ 2 := by
    rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _
  have h1 : Fintype.card (HT Y) ≤ ((range 13).biUnion (fun i => P.powersetCard i)).card := by
    rw [← card_univ]
    refine card_le_card_of_injOn (fun t => t.1) ?_ ?_
    · intro t _
      have hF := t.2
      refine mem_biUnion.2 ⟨t.1.card, mem_range.2 (by have := hF.card_le; omega),
        mem_powersetCard.2 ⟨?_, rfl⟩⟩
      intro e he
      exact mem_powersetCard.2 ⟨subset_univ _, hF.isGraph e he⟩
    · intro a _ b _ h; exact Subtype.ext h
  refine h1.trans (card_biUnion_le.trans ?_)
  calc ∑ i ∈ range 13, (P.powersetCard i).card
      ≤ ∑ _i ∈ range 13, (Fintype.card Y ^ 2 + 1) ^ 12 := by
        refine sum_le_sum fun i hi => ?_
        rw [card_powersetCard]
        have hi' : i ≤ 12 := by simp at hi; omega
        calc P.card.choose i ≤ P.card ^ i := Nat.choose_le_pow _ _
          _ ≤ (Fintype.card Y ^ 2 + 1) ^ i := Nat.pow_le_pow_left (by omega) _
          _ ≤ (Fintype.card Y ^ 2 + 1) ^ 12 := Nat.pow_le_pow_right (by omega) hi'
    _ = 13 * (Fintype.card Y ^ 2 + 1) ^ 12 := by simp

theorem imgF_map {V W X : Type*} [DecidableEq V] [DecidableEq W] [DecidableEq X] (f : V → W)
    (τ : X ↪ V) (ι : X ↪ W) (h : ∀ x, ι x = f (τ x)) (L : Finset (Finset X)) :
    imgF f (L.map (mapEmbedding τ).toEmbedding) = L.map (mapEmbedding ι).toEmbedding := by
  unfold imgF
  rw [map_eq_image, image_image, map_eq_image]
  congr 1
  funext e₀
  simp only [Function.comp_apply, RelEmbedding.coe_toEmbedding, mapEmbedding_apply]
  rw [map_eq_image, image_image, map_eq_image]
  congr 1
  funext x
  exact (h x).symm

theorem pow_bound_aux {m n : ℕ} (hm : 1 ≤ m) (hn : n ≤ 7 * m ^ 4) :
    (n ^ 2 + 1) ^ 12 ≤ 50 ^ 12 * m ^ 96 := by
  have h8 : 1 ≤ m ^ 8 := Nat.one_le_pow _ _ hm
  have h1 : n ^ 2 ≤ 49 * m ^ 8 := by
    calc n ^ 2 ≤ (7 * m ^ 4) ^ 2 := Nat.pow_le_pow_left hn 2
      _ = 49 * m ^ 8 := by ring
  calc (n ^ 2 + 1) ^ 12 ≤ (50 * m ^ 8) ^ 12 := Nat.pow_le_pow_left (by omega) 12
    _ = 50 ^ 12 * m ^ 96 := by ring

/-- The arithmetic of the size bound, over plain natural numbers. -/
theorem size_arith {m n h z s g nm : ℕ} (hm : 1 ≤ m) (hn : n = m + m * m * (2 * (3 * m ^ 2)))
    (hh : h ≤ 13 * (n ^ 2 + 1) ^ 12) (hz : z = n + h * nm) (hs : s ≤ z + z ^ 3 * (2 * g + 1)) :
    s ≤ (2 * g + 2) * (7 + 13 * 50 ^ 12 * nm) ^ 3 * m ^ 288 := by
  have hm4 : m ≤ m ^ 4 := by
    calc m = m ^ 1 := (pow_one m).symm
      _ ≤ m ^ 4 := Nat.pow_le_pow_right hm (by norm_num)
  have hm96 : m ^ 4 ≤ m ^ 96 := Nat.pow_le_pow_right hm (by norm_num)
  have h6 : m * m * (2 * (3 * m ^ 2)) = 6 * m ^ 4 := by ring
  have hn7 : n ≤ 7 * m ^ 4 := by omega
  have hpow := pow_bound_aux hm hn7
  have h1 : h * nm ≤ 13 * 50 ^ 12 * nm * m ^ 96 := by
    calc h * nm ≤ 13 * (n ^ 2 + 1) ^ 12 * nm := Nat.mul_le_mul_right _ hh
      _ ≤ 13 * (50 ^ 12 * m ^ 96) * nm := by gcongr
      _ = 13 * 50 ^ 12 * nm * m ^ 96 := by ring
  have h2 : (7 + 13 * 50 ^ 12 * nm) * m ^ 96 = 7 * m ^ 96 + 13 * 50 ^ 12 * nm * m ^ 96 := by
    ring
  have hz' : z ≤ (7 + 13 * 50 ^ 12 * nm) * m ^ 96 := by omega
  have hz1 : 1 ≤ z := by omega
  have hz3 : z ≤ z ^ 3 := by
    calc z = z ^ 1 := (pow_one z).symm
      _ ≤ z ^ 3 := Nat.pow_le_pow_right hz1 (by norm_num)
  calc s ≤ z + z ^ 3 * (2 * g + 1) := hs
    _ ≤ z ^ 3 + z ^ 3 * (2 * g + 1) := Nat.add_le_add_right hz3 _
    _ = z ^ 3 * (2 * g + 2) := by ring
    _ ≤ ((7 + 13 * 50 ^ 12 * nm) * m ^ 96) ^ 3 * (2 * g + 2) := by gcongr
    _ = (2 * g + 2) * (7 + 13 * 50 ^ 12 * nm) ^ 3 * m ^ 288 := by ring

theorem card_ZT_eq (Y : Type*) [DecidableEq Y] [Fintype Y] :
    Fintype.card (ZT Y) = Fintype.card Y + Fintype.card (HT Y) * NM := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

theorem card_PY_eq (m K : ℕ) : Fintype.card (PY (Fin m) K) = m + m * m * (2 * K) := by
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- The number of vertices of `H`: at most `(2g + 2) c m²⁸⁸` for a universal constant `c`. -/
theorem size_bound : ∃ c : ℕ, ∀ m : ℕ, 1 ≤ m → ∀ g : ℕ,
    (sphVerts (ZT (PY (Fin m) (3 * m ^ 2))) g).card ≤ (2 * g + 2) * c * m ^ 288 :=
  ⟨(7 + 13 * 50 ^ 12 * NM) ^ 3, fun m hm g =>
    size_arith hm (card_PY_eq m (3 * m ^ 2)) card_HT_le
      (card_ZT_eq (PY (Fin m) (3 * m ^ 2))) (card_sphVerts_le g)⟩

end KSSS
