/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2F

/-!
# §9.3, deterministic core: the sets `W_v` have even size

`Wv U k G 𝓜 v`: the `u ∈ U_{k+1}` with `vu ∈ G` not covered by `𝓜` (`𝓜 = 𝓜* ∪ 𝓜†`).

**`Wv_even`**: if `deg_G(v)` is even (IG0), the triangles of `𝓜` are edge-disjoint triangles of `G`,
and every edge of `G` at `v` not covered by `𝓜` goes to `U_{k+1}` (the internal edges are all
covered after §9.2), then `|W_v|` is even: the covered edges at `v` come in pairs (a triangle at `v`
covers exactly two edges at `v`), and the uncovered ones are the edges `vu`, `u ∈ W_v`. This is the
parity condition needed for a perfect matching of `L_v[W_v]` (Lemma 5.4 needs `|V(G)|` even).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Process KSSS.Crude KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `W_v`: the `u ∈ U_{k+1}` such that `vu ∈ G` is not covered by `𝓜`. -/
def Wv (U : ℕ → Finset V) (k : ℕ) (G M : Finset (Finset V)) (v : V) : Finset V :=
  (nbrIn G v (U (k + 1))).filter (fun u => ({v, u} : Finset V) ∉ edgesOf M)

theorem mem_Wv {U : ℕ → Finset V} {k : ℕ} {G M : Finset (Finset V)} {v u : V} :
    u ∈ Wv U k G M v ↔ u ∈ U (k + 1) ∧ ({v, u} : Finset V) ∈ G ∧
      ({v, u} : Finset V) ∉ edgesOf M := by
  unfold Wv nbrIn
  simp only [mem_filter, and_assoc]

/-- A triangle containing `v` has exactly two edges at `v`. -/
theorem card_tEdges_at {T : Finset V} {v : V} (hT : T.card = 3) (hv : v ∈ T) :
    ((tEdges T).filter (fun e => v ∈ e)).card = 2 := by
  have himg : (tEdges T).filter (fun e => v ∈ e) = (T.erase v).image (fun x => {v, x}) := by
    ext e
    simp only [mem_filter, mem_tEdges, mem_image, mem_erase]
    constructor
    · rintro ⟨⟨heT, he2⟩, hve⟩
      obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he2
      simp only [mem_insert, mem_singleton] at hve
      rcases hve with rfl | rfl
      · exact ⟨y, ⟨fun h => hxy h.symm, heT (by simp)⟩, rfl⟩
      · exact ⟨x, ⟨hxy, heT (by simp)⟩, pair_comm _ _⟩
    · rintro ⟨x, ⟨hxv, hxT⟩, rfl⟩
      refine ⟨⟨?_, card_pair (Ne.symm hxv)⟩, by simp⟩
      intro y hy; simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact hv
      · exact hxT
  rw [himg, card_image_of_injOn, card_erase_of_mem hv, hT]
  intro x hx y hy hxy
  have hxv := (mem_erase.1 (mem_coe.1 hx)).1
  have : x ∈ ({v, y} : Finset V) := by
    have h' : ({v, x} : Finset V) = {v, y} := hxy
    rw [← h']; simp
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact absurd h hxv
  · exact h

/-- **`|W_v|` is even.** -/
theorem Wv_even {U : ℕ → Finset V} {k : ℕ} {G M : Finset (Finset V)} {v : V}
    (hG2 : ∀ e ∈ G, e.card = 2) (hEven : Even (G.filter (fun e => v ∈ e)).card)
    (hM : ∀ T ∈ M, T.card = 3 ∧ tEdges T ⊆ G)
    (hdisj : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hunc : ∀ e ∈ G, v ∈ e → e ∉ edgesOf M → ∃ u ∈ U (k + 1), e = {v, u}) :
    Even (Wv U k G M v).card := by
  set Ev := G.filter (fun e => v ∈ e)
  set Cov := Ev.filter (fun e => e ∈ edgesOf M)
  set Unc := Ev.filter (fun e => e ∉ edgesOf M)
  have hsplit : Cov.card + Unc.card = Ev.card := card_filter_add_card_filter_not _
  -- the covered edges at `v`
  have hCov : Cov = (M.filter (fun T => v ∈ T)).biUnion
      (fun T => (tEdges T).filter (fun e => v ∈ e)) := by
    ext e
    simp only [Cov, Ev, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨heG, hve⟩, heM⟩
      obtain ⟨-, T, hT, heT⟩ := mem_edgesOf.1 heM
      exact ⟨T, ⟨hT, heT hve⟩, mem_tEdges.2 ⟨heT, hG2 e heG⟩, hve⟩
    · rintro ⟨T, ⟨hT, -⟩, heT, hve⟩
      exact ⟨⟨(hM T hT).2 heT, hve⟩, mem_biUnion.2 ⟨T, hT, heT⟩⟩
  have hCovc : Cov.card = 2 * (M.filter (fun T => v ∈ T)).card := by
    rw [hCov, card_biUnion]
    · rw [sum_congr rfl fun T hT => card_tEdges_at (hM T (mem_filter.1 hT).1).1
        (mem_filter.1 hT).2, sum_const, smul_eq_mul, mul_comm]
    · intro T hT T' hT' hne
      exact disjoint_of_subset_left (filter_subset _ _) (disjoint_of_subset_right
        (filter_subset _ _) (hdisj T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1 hne))
  -- the uncovered edges at `v` are the edges `vu`, `u ∈ W_v`
  have hUnc : Unc = (Wv U k G M v).image (fun u => {v, u}) := by
    ext e
    simp only [Unc, Ev, mem_filter, mem_image, mem_Wv]
    constructor
    · rintro ⟨⟨heG, hve⟩, heM⟩
      obtain ⟨u, hu, rfl⟩ := hunc e heG hve heM
      exact ⟨u, ⟨hu, heG, heM⟩, rfl⟩
    · rintro ⟨u, ⟨-, heG, heM⟩, rfl⟩
      exact ⟨⟨heG, by simp⟩, heM⟩
  have hUncc : Unc.card = (Wv U k G M v).card := by
    rw [hUnc, card_image_of_injOn]
    intro u hu u' hu' h
    have hu2 := hG2 _ (mem_Wv.1 (mem_coe.1 hu)).2.1
    have hvu : v ≠ u := fun h' => by rw [h', insert_eq_of_mem (mem_singleton_self u), card_singleton] at hu2; exact absurd hu2 (by norm_num)
    have : u ∈ ({v, u'} : Finset V) := by
      have h' : ({v, u} : Finset V) = {v, u'} := h
      rw [← h']; simp
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact absurd h1.symm hvu
    · exact h1
  rw [← hUncc]
  have h2 : Even Cov.card := ⟨(M.filter (fun T => v ∈ T)).card, by rw [hCovc]; ring⟩
  rw [← hsplit] at hEven
  exact (Nat.even_add.1 hEven).1 h2

end KSSS.Sec9
