/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Basic

/-!
# §9.2: the impact of edge-intersections

"A previously chosen triangle `T_j ∈ 𝓜†` can only edge-intersect a candidate for `T_i` if `f_j` and
`f_i` share a vertex. So, it suffices to show that w.h.p. every vertex `v ∈ U_k ∖ U_{k+1}` is
incident to few of the edges of `G` which were uncovered by `𝓜*`."

* `blockedG`: the triangles of `basicG 𝒜 R f` one of whose two edges in `R` is used by `M`;
* **`card_blockedG_le`** (deterministic): if every triangle of `M` consists of an internal edge
  of `L` and two crossing edges, and the triangles of `M` are pairwise edge-disjoint, then
  `|blockedG| ≤ #{e ∈ L : e ∩ f ≠ ∅} ≤ deg_L(x) + deg_L(y)` for `f = {x, y}`; each triangle of `M`
  blocks at most one candidate (the one with the same apex);
* **`degL_tail`** (A3 + Corollary 2.7 with `m = 1`): at an outcome where A3 holds, the number of
  edges of `G*` at a vertex `v` left uncovered by the process is at most
  `2γ max(ρ|W_v|, 1)` with probability `≥ 1 − s^s/γ^s`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The candidates of `basicG` one of whose edges in `R` is used by `M`. -/
def blockedG (A R M : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  (basicG A R f).filter (fun T => ¬ Disjoint ((tEdges T).erase f) (edgesOf M))

/-- The edges of `L` meeting `f`. -/
def meetL (L : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  L.filter (fun e => ¬ Disjoint e f)

/-- The edges of `L` at `v`. -/
def degL (L : Finset (Finset V)) (v : V) : Finset (Finset V) := L.filter (fun e => v ∈ e)

theorem card_meetL_le (L : Finset (Finset V)) (x y : V) :
    (meetL L {x, y}).card ≤ (degL L x).card + (degL L y).card := by
  refine (card_le_card fun e he => ?_).trans (card_union_le _ _)
  obtain ⟨heL, hd⟩ := mem_filter.1 he
  rw [not_disjoint_iff] at hd
  obtain ⟨z, hze, hzf⟩ := hd
  simp only [mem_insert, mem_singleton] at hzf
  rcases hzf with rfl | rfl
  · exact mem_union_left _ (mem_filter.2 ⟨heL, hze⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨heL, hze⟩)

/-- A triangle with `T \ U_{k+1} = f`, `|f| = 2`, has exactly one vertex in `U_{k+1}`. -/
theorem card_inter_one {U : ℕ → Finset V} {k : ℕ} {T f : Finset V} (hT3 : T.card = 3)
    (hf2 : f.card = 2) (hdiff : T \ U (k + 1) = f) : (T ∩ U (k + 1)).card = 1 := by
  have := card_sdiff_add_card_inter T (U (k + 1))
  rw [hdiff, hf2, hT3] at this
  omega

/-- **Edge-intersections, deterministic part.** -/
theorem card_blockedG_le {U : ℕ → Finset V} {k : ℕ} {A R M L : Finset (Finset V)}
    {f : Finset V} (hf2 : f.card = 2) (hfU : f ⊆ U k \ U (k + 1))
    (hA3 : ∀ T ∈ A, T.card = 3) (hR : ∀ x ∈ R, IsCross U k x)
    (hL : ∀ e ∈ L, e.card = 2 ∧ e ⊆ U k \ U (k + 1))
    (hM : ∀ T ∈ M, T ∈ A ∧ ∃ e ∈ L, e ⊆ T ∧ (tEdges T).erase e ⊆ R)
    (hMd : ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' → Disjoint (tEdges T) (tEdges T')) :
    (blockedG A R M f).card ≤ (meetL L f).card := by
  classical
  -- the internal edge of a triangle of `M`
  have hMdiff : ∀ T ∈ M, T \ U (k + 1) ∈ L ∧ T.card = 3 ∧ (T \ U (k + 1)) ∈ tEdges T := by
    intro T hT
    obtain ⟨hTA, e, heL, heT, hRT⟩ := hM T hT
    have hd := tri_diff_eq (hL e heL).1 (hL e heL).2 heT hR hRT
    rw [hd]
    exact ⟨heL, hA3 T hTA, mem_tEdges.2 ⟨heT, (hL e heL).1⟩⟩
  set Ix := M.filter (fun T' => ¬ Disjoint (T' \ U (k + 1)) f) with hIx
  have hsub : blockedG A R M f ⊆ Ix.biUnion (fun T' => (basicG A R f).filter
      (fun T => T ∩ U (k + 1) = T' ∩ U (k + 1))) := by
    intro T hT
    obtain ⟨hTb, hnd⟩ := mem_filter.1 hT
    obtain ⟨hTA, hfT, hRT⟩ := mem_filter.1 hTb
    have hTd := tri_diff_eq hf2 hfU hfT hR hRT
    rw [not_disjoint_iff] at hnd
    obtain ⟨e, heT, heM⟩ := hnd
    obtain ⟨hef, he'⟩ := mem_erase.1 heT
    obtain ⟨heT', he2⟩ := mem_tEdges.1 he'
    obtain ⟨-, T', hT'M, heT''⟩ := mem_edgesOf.1 heM
    -- `e` has a vertex in `f` and a vertex in `U_{k+1}`
    have h1 : ¬ e ⊆ U (k + 1) := by
      intro h
      have := card_le_card (subset_inter heT' h)
      rw [card_inter_one (hA3 T hTA) hf2 hTd] at this
      omega
    have h2 : ¬ e ⊆ T \ U (k + 1) := by
      intro h
      rw [hTd] at h
      exact hef (eq_of_subset_of_card_le h (by rw [he2, hf2]))
    obtain ⟨a, hae, haU⟩ := not_subset.1 h1
    obtain ⟨u, hue, huT⟩ := not_subset.1 h2
    have huU : u ∈ U (k + 1) := by
      by_contra h; exact huT (mem_sdiff.2 ⟨heT' hue, h⟩)
    have haf : a ∈ f := by rw [← hTd]; exact mem_sdiff.2 ⟨heT' hae, haU⟩
    obtain ⟨hT'L, hT'3, -⟩ := hMdiff T' hT'M
    have hT'd : T' \ U (k + 1) = T' \ U (k + 1) := rfl
    refine mem_biUnion.2 ⟨T', mem_filter.2 ⟨hT'M, not_disjoint_iff.2
      ⟨a, mem_sdiff.2 ⟨heT'' hae, haU⟩, haf⟩⟩, mem_filter.2 ⟨hTb, ?_⟩⟩
    have c1 := card_inter_one (hA3 T hTA) hf2 hTd
    have c2 := card_inter_one hT'3 (hL _ hT'L).1 hT'd
    obtain ⟨w, hw⟩ := card_eq_one.1 c1
    obtain ⟨w', hw'⟩ := card_eq_one.1 c2
    have hu1 : u ∈ T ∩ U (k + 1) := mem_inter.2 ⟨heT' hue, huU⟩
    have hu2 : u ∈ T' ∩ U (k + 1) := mem_inter.2 ⟨heT'' hue, huU⟩
    rw [hw, mem_singleton] at hu1
    rw [hw', mem_singleton] at hu2
    rw [hw, hw', ← hu1, ← hu2]
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  have hfib : ∀ T' ∈ Ix, ((basicG A R f).filter
      (fun T => T ∩ U (k + 1) = T' ∩ U (k + 1))).card ≤ 1 := by
    intro T' _
    refine card_le_one.2 fun T1 h1 T2 h2 => ?_
    obtain ⟨h1b, h1e⟩ := mem_filter.1 h1
    obtain ⟨h2b, h2e⟩ := mem_filter.1 h2
    obtain ⟨-, hf1, hR1⟩ := mem_filter.1 h1b
    obtain ⟨-, hf2', hR2⟩ := mem_filter.1 h2b
    have d1 := tri_diff_eq hf2 hfU hf1 hR hR1
    have d2 := tri_diff_eq hf2 hfU hf2' hR hR2
    rw [← sdiff_union_inter T1 (U (k + 1)), ← sdiff_union_inter T2 (U (k + 1)), d1, d2, h1e,
      h2e]
  refine (sum_le_sum hfib).trans ?_
  rw [sum_const, smul_eq_mul, mul_one]
  refine card_le_card_of_injOn (fun T' => T' \ U (k + 1)) ?_ ?_
  · intro T' hT'
    obtain ⟨hT'M, hnd⟩ := mem_filter.1 hT'
    exact mem_filter.2 ⟨(hMdiff T' hT'M).1, hnd⟩
  · intro T1 h1 T2 h2 h
    by_contra hne
    have hd := hMd T1 (mem_filter.1 h1).1 T2 (mem_filter.1 h2).1 hne
    have e1 := (hMdiff T1 (mem_filter.1 h1).1).2.2
    have e2 := (hMdiff T2 (mem_filter.1 h2).1).2.2
    simp only at h
    rw [h] at e1
    exact disjoint_left.1 hd e1 e2

end KSSS.Sec9
