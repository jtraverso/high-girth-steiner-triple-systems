/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreC

/-!
# §9.3, deterministic core: `W_v` versus `N_R(v)`

For `v ∈ U_k ∖ U_{k+1}`, with `N = N_R(v)` (`resIn`), `W = W_v` (uncovered by `𝓜* ∪ 𝓜†`):

* `W ∖ N` consists of the `u ∈ U_{k+1}` with `vu` an edge of `G*` not covered by `𝓜*`
  (`uncX`: the crossing edges at `v` left by the process);
* `N ∖ W` consists of the `u` with `vu ∈ R` covered by some `T ∈ 𝓜†`; such a `T` is `f ∪ {u}` with
  `f ∋ v` a leftover internal edge, so `|N ∖ W| ≤ |𝓜† at v| ≤ deg_L(v)`.

**`Wv_sdiff_le`**: `|W ∖ N| + |N ∖ W| ≤ |uncX v| + deg_{leftE}(v)` (the paper:
"`|N_R(v) △ W_v| ≤ n^{o(1)−β}p|U_{k+1}|`", from these two counts).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The `u ∈ U_{k+1}` such that `vu` is an edge of `G*` not covered by `𝓜*`. -/
noncomputable def uncX (U : ℕ → Finset V) (k : ℕ) (Gs Ms : Finset (Finset V)) (v : V) :
    Finset V :=
  (U (k + 1)).filter (fun u => ({v, u} : Finset V) ∈ Gs ∧ ({v, u} : Finset V) ∉ edgesOf Ms)

/-- **`|W_v △ N_R(v)|` is bounded by the leftover counts at `v`.** -/
theorem Wv_sdiff_le {U : ℕ → Finset V} {k : ℕ} {G Ms Md : Finset (Finset V)}
    {ω : Finset V → Bool} {v : V} (hv : v ∈ U k \ U (k + 1))
    (hMsR : Disjoint (edgesOf Ms) (resR U k G ω))
    (hMd : ∀ T ∈ Md, T.card = 3 ∧ T ⊆ U k ∧ T \ U (k + 1) ∈ tEdges T ∧
      T \ U (k + 1) ∈ G ∧ T \ U (k + 1) ∉ edgesOf Ms)
    (hMdd : ∀ T ∈ Md, ∀ T' ∈ Md, T ≠ T' → Disjoint (tEdges T) (tEdges T')) :
    (((Wv U k G (Ms ∪ Md) v \ resIn U k G ω v (U (k + 1))).card : ℝ) +
      (resIn U k G ω v (U (k + 1)) \ Wv U k G (Ms ∪ Md) v).card) ≤
      (uncX U k (Gstar U k G (resR U k G ω)) Ms v).card + (degL (leftE U k G Ms) v).card := by
  classical
  set R := resR U k G ω
  set W := Wv U k G (Ms ∪ Md) v
  set N := resIn U k G ω v (U (k + 1))
  have hvU := (mem_sdiff.1 hv).2
  -- `W ∖ N ⊆ uncX`
  have h1 : (W \ N).card ≤ (uncX U k (Gstar U k G R) Ms v).card := by
    refine card_le_card fun u hu => ?_
    obtain ⟨huW, huN⟩ := mem_sdiff.1 hu
    obtain ⟨huU, huG, huM⟩ := mem_Wv.1 huW
    have hR : ({v, u} : Finset V) ∉ R := fun h => huN (mem_filter.2 ⟨huU, h⟩)
    refine mem_filter.2 ⟨huU, mem_Gstar.2 ⟨huG, hR, fun h => hvU (h (by simp))⟩,
      fun h => huM (edgesOf_mono subset_union_left h)⟩
  -- `N ∖ W ⊆ ⋃_{T ∈ 𝓜†, v ∈ T} T ∩ U_{k+1}`
  have hcap : ∀ T ∈ Md, (T ∩ U (k + 1)).card = 1 := by
    intro T hT
    obtain ⟨h3, -, h2, -, -⟩ := hMd T hT
    have := card_sdiff_add_card_inter T (U (k + 1))
    rw [(mem_tEdges.1 h2).2, h3] at this
    omega
  have h2 : (N \ W).card ≤ (Md.filter (fun T => v ∈ T)).card := by
    have hsub : N \ W ⊆ (Md.filter (fun T => v ∈ T)).biUnion (fun T => T ∩ U (k + 1)) := by
      intro u hu
      obtain ⟨huN, huW⟩ := mem_sdiff.1 hu
      obtain ⟨huU, huR⟩ := mem_filter.1 huN
      have huG : ({v, u} : Finset V) ∈ G := (mem_filter.1 huR).1
      have hcov : ({v, u} : Finset V) ∈ edgesOf (Ms ∪ Md) := by
        by_contra hc; exact huW (mem_Wv.2 ⟨huU, huG, hc⟩)
      obtain ⟨-, T, hT, hvuT⟩ := mem_edgesOf.1 hcov
      rcases mem_union.1 hT with hT | hT
      · exact absurd huR (disjoint_left.1 hMsR (mem_edgesOf.2
          ⟨(mem_edgesOf.1 hcov).1, T, hT, hvuT⟩))
      · exact mem_biUnion.2 ⟨T, mem_filter.2 ⟨hT, hvuT (by simp)⟩,
          mem_inter.2 ⟨hvuT (by simp), huU⟩⟩
    refine (card_le_card hsub).trans (card_biUnion_le.trans (le_of_eq ?_))
    rw [sum_congr rfl fun T hT => hcap T (mem_filter.1 hT).1, sum_const, smul_eq_mul, mul_one]
  -- `|𝓜† at v| ≤ deg_L(v)`
  have h3 : (Md.filter (fun T => v ∈ T)).card ≤ (degL (leftE U k G Ms) v).card := by
    refine card_le_card_of_injOn (fun T => T \ U (k + 1)) (fun T hT => ?_) ?_
    · obtain ⟨hTMd, hvT⟩ := mem_filter.1 hT
      obtain ⟨-, hTU, -, hfG, hfM⟩ := hMd T hTMd
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨hfG, fun z hz => ?_⟩, hfM⟩,
        mem_sdiff.2 ⟨hvT, hvU⟩⟩
      exact mem_sdiff.2 ⟨hTU (mem_sdiff.1 hz).1, (mem_sdiff.1 hz).2⟩
    · intro T hT T' hT' heq
      by_contra hne
      have hT1 := mem_filter.1 (mem_coe.1 hT)
      have hT1' := mem_filter.1 (mem_coe.1 hT')
      have e1 := (hMd T hT1.1).2.2.1
      have e2 := (hMd T' hT1'.1).2.2.1
      have heq' : T \ U (k + 1) = T' \ U (k + 1) := heq
      rw [heq'] at e1
      exact disjoint_left.1 (hMdd T hT1.1 T' hT1'.1 hne) e1 e2
  have : (W \ N).card + (N \ W).card ≤
      (uncX U k (Gstar U k G R) Ms v).card + (degL (leftE U k G Ms) v).card := by omega
  exact_mod_cast this

end KSSS.Sec9
