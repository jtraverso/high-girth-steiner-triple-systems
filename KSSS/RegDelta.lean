/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.IntervalCases

/-!
# The `K₅` delta functions of Lemma 4.1

For an edge `e` of a `5`-set `J`, the function `ψ_{e,J}` on triangles is `-1/6` on triangles of `J`
meeting `e` in one vertex, `1/3` on the other triangles of `J`, and `0` outside `J`. The identity
`Σ_{T ∋ e'} ψ_{e,J}(T) = 1_{e' = e}` (`sum_psiEJ`) is the key point of the proof of Lemma 4.1.
-/

@[expose] public section

namespace KSSS.Reg

open Finset

variable {V : Type*} [DecidableEq V]

/-- `ψ_{e,J}(T)`. -/
noncomputable def psiEJ (e J T : Finset V) : ℝ :=
  if T ⊆ J then (if (T ∩ e).card = 1 then -1 / 6 else 1 / 3) else 0

/-- The value of `ψ_{e,J}` on a triangle of `J` meeting `e` in `c` vertices. -/
noncomputable def vEJ (c : ℕ) : ℝ := if c = 1 then -1 / 6 else 1 / 3

theorem abs_psiEJ_le (e J T : Finset V) : |psiEJ e J T| ≤ if T ⊆ J then 1 / 3 else 0 := by
  unfold psiEJ
  split_ifs <;> norm_num [abs_of_nonneg]

/-- The triangles of `J` containing the pair `e' ⊆ J`. -/
theorem tri_through_pair {e' J : Finset V} (he' : e'.card = 2) (he'J : e' ⊆ J)
    (𝒯 : Finset (Finset V)) (h𝒯 : ∀ T ⊆ J, T.card = 3 → T ∈ 𝒯) (h𝒯3 : ∀ T ∈ 𝒯, T.card = 3) :
    (𝒯.filter (fun T => e' ⊆ T)).filter (fun T => T ⊆ J) =
      (J \ e').image (fun x => insert x e') := by
  ext T
  simp only [mem_filter, mem_image, mem_sdiff]
  constructor
  · rintro ⟨⟨hT, he'T⟩, hTJ⟩
    have h3 := h𝒯3 T hT
    have hc : (T \ e').card = 1 := by rw [card_sdiff_of_subset he'T, h3, he']
    obtain ⟨x, hx⟩ := card_eq_one.1 hc
    have hxT : x ∈ T \ e' := by rw [hx]; exact mem_singleton_self x
    refine ⟨x, ⟨hTJ (mem_sdiff.1 hxT).1, (mem_sdiff.1 hxT).2⟩, ?_⟩
    ext y
    constructor
    · intro hy
      rcases mem_insert.1 hy with rfl | hy
      · exact (mem_sdiff.1 hxT).1
      · exact he'T hy
    · intro hy
      by_cases hye : y ∈ e'
      · exact mem_insert_of_mem hye
      · have : y ∈ T \ e' := mem_sdiff.2 ⟨hy, hye⟩
        rw [hx, mem_singleton] at this
        rw [this]; exact mem_insert_self _ _
  · rintro ⟨x, ⟨hxJ, hxe⟩, rfl⟩
    have hsub : insert x e' ⊆ J := insert_subset hxJ he'J
    refine ⟨⟨h𝒯 _ hsub ?_, subset_insert _ _⟩, hsub⟩
    rw [card_insert_of_notMem hxe, he']

theorem card_insert_inter {x : V} {e e' : Finset V} (hx : x ∉ e') :
    (insert x e' ∩ e).card = (e' ∩ e).card + if x ∈ e then 1 else 0 := by
  split_ifs with hxe
  · rw [insert_inter_of_mem hxe, card_insert_of_notMem (fun h => hx (mem_inter.1 h).1)]
  · rw [insert_inter_of_notMem hxe, add_zero]

/-- **The delta identity**: for an edge `e ⊆ J` of a `5`-set `J` all of whose triangles lie in
`𝒯`, and any pair `e'`, `Σ_{T ∈ 𝒯, e' ⊆ T} ψ_{e,J}(T) = 1_{e' = e}`. -/
theorem sum_psiEJ {e e' J : Finset V} (he : e.card = 2) (he' : e'.card = 2) (hJ : J.card = 5)
    (heJ : e ⊆ J) (𝒯 : Finset (Finset V)) (h𝒯 : ∀ T ⊆ J, T.card = 3 → T ∈ 𝒯)
    (h𝒯3 : ∀ T ∈ 𝒯, T.card = 3) :
    ∑ T ∈ 𝒯.filter (fun T => e' ⊆ T), psiEJ e J T = if e' = e then 1 else 0 := by
  rw [← sum_filter_of_ne (p := fun T => T ⊆ J) (fun T _ h => by
    by_contra hT; exact h (by simp [psiEJ, hT]))]
  by_cases he'J : e' ⊆ J
  · rw [tri_through_pair he' he'J 𝒯 h𝒯 h𝒯3]
    rw [sum_image (fun x hx y hy hxy => by
      have hx' := (mem_sdiff.1 (mem_coe.1 hx)).2
      have hy' := (mem_sdiff.1 (mem_coe.1 hy)).2
      have : x ∈ insert y e' := hxy ▸ mem_insert_self x e'
      rcases mem_insert.1 this with h | h
      · exact h
      · exact absurd h hx')]
    set k := (e' ∩ e).card with hk
    have hval : ∀ x ∈ J \ e', psiEJ e J (insert x e') =
        vEJ (k + if x ∈ e then 1 else 0) := by
      intro x hx
      have hx' := mem_sdiff.1 hx
      simp only [psiEJ, insert_subset hx'.1 he'J, if_true, vEJ]
      rw [card_insert_inter hx'.2]
    rw [sum_congr rfl hval, ← sum_filter_add_sum_filter_not _ (fun x => x ∈ e)]
    have h1 : ∑ x ∈ (J \ e').filter (fun x => x ∈ e), vEJ (k + if x ∈ e then 1 else 0) =
        ((J \ e').filter (fun x => x ∈ e)).card * vEJ (k + 1) := by
      rw [sum_congr rfl (fun x hx => by rw [if_pos (mem_filter.1 hx).2]), sum_const,
        nsmul_eq_mul]
    have h2 : ∑ x ∈ (J \ e').filter (fun x => x ∉ e), vEJ (k + if x ∈ e then 1 else 0) =
        ((J \ e').filter (fun x => x ∉ e)).card * vEJ k := by
      rw [sum_congr rfl (fun x hx => by rw [if_neg (mem_filter.1 hx).2, add_zero]), sum_const,
        nsmul_eq_mul]
    have hfe : (J \ e').filter (fun x => x ∈ e) = e \ e' := by
      ext x; simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨-, h⟩, h'⟩; exact ⟨h', h⟩
      · rintro ⟨h', h⟩; exact ⟨⟨heJ h', h⟩, h'⟩
    have hJe' : (J \ e').card = 3 := by rw [card_sdiff_of_subset he'J, hJ, he']
    have hee' : (e \ e').card + k = 2 := by
      rw [hk, inter_comm, ← he]; exact card_sdiff_add_card_inter e e'
    have hsplit := card_filter_add_card_filter_not (s := J \ e') (p := fun x => x ∈ e)
    rw [hfe] at hsplit
    rw [h1, h2, hfe]
    have hk2 : k ≤ 2 := by omega
    have hkeq : k = 2 ↔ e' = e := by
      constructor
      · intro h2'
        have hsub : e' ⊆ e := by
          have : e' ∩ e = e' := eq_of_subset_of_card_le inter_subset_left (by omega)
          rw [← this]; exact inter_subset_right
        exact eq_of_subset_of_card_le hsub (by omega)
      · rintro rfl; rw [hk, inter_self, he']
    have hc1 : ((e \ e').card : ℝ) = 2 - k := by
      have : (e \ e').card = 2 - k := by omega
      rw [this, Nat.cast_sub hk2]; norm_num
    have hc2 : (((J \ e').filter (fun x => x ∉ e)).card : ℝ) = 1 + k := by
      have : ((J \ e').filter (fun x => x ∉ e)).card = 1 + k := by omega
      rw [this]; push_cast; ring
    rw [hc1, hc2]
    interval_cases k
    · rw [if_neg (fun h => by have := hkeq.2 h; omega)]
      norm_num [vEJ]
    · rw [if_neg (fun h => by have := hkeq.2 h; omega)]
      norm_num [vEJ]
    · rw [if_pos (hkeq.1 rfl)]
      norm_num [vEJ]
  · have hempty : (𝒯.filter (fun T => e' ⊆ T)).filter (fun T => T ⊆ J) = ∅ := by
      ext T
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      intro h1 h2
      exact he'J (h1.2.trans h2)
    rw [hempty, sum_empty, if_neg]
    rintro rfl
    exact he'J heJ

end KSSS.Reg
