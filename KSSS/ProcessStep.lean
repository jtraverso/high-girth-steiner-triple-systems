/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessModel

/-!
# §8, Step 1 for the edge statistics: exact one-step changes of `|𝒳_e(t)|`

For a state `S = (𝒞, 𝒜)` (Definition 8.3):

* `Xe S e = 𝒳_e`: the available triangles containing the edge `e`;
* `threats 𝔍 S T = 𝒯_T`: the available `T* ≠ T` such that choosing `T*` makes `T` unavailable
  (`T, T*` share an edge, or `{T, T*} ∪ 𝒞` contains some `𝓔 ∈ 𝔍`).

`mem_stepT_iff`: for available `T, T*`, `T` stays available after `T*` is chosen iff `T* ≠ T` and
`T*` does not threaten `T`. Double counting then gives the exact one-step identities behind
equation (8.6) of the paper (the expected change of `|𝒳_e|` given `𝒞⁺(t)` and `e` not covered):

* `sum_card_Xe_stepT`: `Σ_{T* ∈ B} |𝒳_e(after T*)| = Σ_{T ∈ 𝒳_e} #{T* ∈ B : T* ≠ T, T* ∉ 𝒯_T}`;
* `sum_Xe_frozen`: `Σ_{T* ∈ 𝒜 ∖ 𝒳_e} (|𝒳_e(after T*)| − |𝒳_e|) = −Σ_{T ∈ 𝒳_e} |𝒯_T ∖ 𝒳_e|`
  (the steps that do not cover `e`; with the uniform law of `T*` this is `|𝒜|` times the drift
  of the frozen statistic);
* `Xe_stepT_of_mem`: a step covering `e` empties `𝒳_e`.

(The paper writes `|𝒯_T(t)| − |𝒳_e(t)|` for `|𝒯_T ∖ 𝒳_e| = |𝒯_T| − |𝒳_e| + 1`; the difference is
absorbed in its error term.)
-/

@[expose] public section

namespace KSSS.Process

open Finset

variable {V : Type*} [DecidableEq V]

/-- `𝒳_e`: the available triangles containing `e`. -/
def Xe (S : PState V) (e : Finset V) : Finset (Finset V) := S.A.filter (fun T => e ⊆ T)

/-- `𝒯_T`: the available triangles threatening `T`. -/
def threats (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) :
    Finset (Finset V) :=
  S.A.filter (fun T' => T' ≠ T ∧ (2 ≤ (T ∩ T').card ∨ ∃ 𝓔 ∈ 𝔍, 𝓔 ⊆ insert T (insert T' S.C)))

theorem threats_subset (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) :
    threats 𝔍 S T ⊆ S.A.erase T := by
  intro T' hT'
  obtain ⟨hA, hne, _⟩ := mem_filter.1 hT'
  exact mem_erase.2 ⟨hne, hA⟩

/-- **Survival.** For available `T, T*`, `T` is available after `T*` is chosen iff `T* ≠ T` and
`T*` does not threaten `T`. -/
theorem mem_stepT_iff (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T Ts : Finset V}
    (hT : T ∈ S.A) (hTs : Ts ∈ S.A) (hT2 : 2 ≤ T.card) :
    T ∈ (stepT 𝔍 S Ts).A ↔ Ts ≠ T ∧ Ts ∉ threats 𝔍 S T := by
  rw [show T ∈ (stepT 𝔍 S Ts).A ↔ T ∈ S.A ∧ Survives 𝔍 S.C Ts T from mem_filter]
  unfold threats Survives
  rw [mem_filter]
  constructor
  · rintro ⟨-, h1, h2⟩
    have hne : Ts ≠ T := by
      rintro rfl
      rw [inter_self] at h1
      omega
    refine ⟨hne, fun ⟨_, _, h⟩ => ?_⟩
    rcases h with h | ⟨𝓔, h𝓔, hsub⟩
    · rw [inter_comm] at h1; omega
    · exact h2 𝓔 h𝓔 hsub
  · rintro ⟨hne, hnt⟩
    refine ⟨hT, ?_, fun 𝓔 h𝓔 hsub => hnt ⟨hTs, hne, Or.inr ⟨𝓔, h𝓔, hsub⟩⟩⟩
    by_contra h
    push_neg at h
    rw [inter_comm] at h
    exact hnt ⟨hTs, hne, Or.inl h⟩

theorem Xe_stepT (𝔍 : Finset (Finset (Finset V))) (S : PState V) (Ts e : Finset V) :
    Xe (stepT 𝔍 S Ts) e = (Xe S e).filter (fun T => T ∈ (stepT 𝔍 S Ts).A) := by
  ext T
  simp only [Xe, mem_filter]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨stepT_A_subset 𝔍 S Ts h1, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

/-- Double counting of survivals. -/
theorem sum_card_Xe_stepT (𝔍 : Finset (Finset (Finset V))) (S : PState V) (e : Finset V)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {B : Finset (Finset V)} (hB : B ⊆ S.A) :
    ∑ Ts ∈ B, (Xe (stepT 𝔍 S Ts) e).card =
      ∑ T ∈ Xe S e, (B.filter (fun Ts => Ts ≠ T ∧ Ts ∉ threats 𝔍 S T)).card := by
  simp_rw [Xe_stepT, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => sum_congr rfl fun Ts hTs => ?_
  have hTA : T ∈ S.A := (mem_filter.1 hT).1
  exact if_congr (mem_stepT_iff 𝔍 S hTA (hB hTs) (hS T hTA)) rfl rfl

/-- A step covering `e` empties `𝒳_e`. -/
theorem Xe_stepT_of_mem (𝔍 : Finset (Finset (Finset V))) (S : PState V) {e Ts : Finset V}
    (he : e.card = 2) (hTs : e ⊆ Ts) : Xe (stepT 𝔍 S Ts) e = ∅ := by
  refine eq_empty_of_forall_notMem fun T hT => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hT
  have h3 := (mem_filter.1 h1).2.1
  have := card_le_card (subset_inter hTs h2)
  omega

/-- **Exact drift of the frozen edge statistic**: over the choices `T* ∈ 𝒜 ∖ 𝒳_e` (those not
covering `e`), `Σ (|𝒳_e(after T*)| − |𝒳_e|) = −Σ_{T ∈ 𝒳_e} |𝒯_T ∖ 𝒳_e|`. -/
theorem sum_Xe_frozen (𝔍 : Finset (Finset (Finset V))) (S : PState V) (e : Finset V)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) :
    ∑ Ts ∈ S.A \ Xe S e, (((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card) =
      -∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ) := by
  have hsub : S.A \ Xe S e ⊆ S.A := sdiff_subset
  have h1 := sum_card_Xe_stepT 𝔍 S e hS hsub
  have h2 : ∀ T ∈ Xe S e, ((S.A \ Xe S e).filter (fun Ts => Ts ≠ T ∧ Ts ∉ threats 𝔍 S T)).card +
      (threats 𝔍 S T \ Xe S e).card = (S.A \ Xe S e).card := by
    intro T hT
    have heq : (S.A \ Xe S e).filter (fun Ts => Ts ≠ T ∧ Ts ∉ threats 𝔍 S T) =
        (S.A \ Xe S e).filter (fun Ts => ¬ Ts ∈ threats 𝔍 S T) := by
      refine filter_congr fun Ts hTs => ?_
      have : Ts ≠ T := fun h => (mem_sdiff.1 hTs).2 (h ▸ hT)
      simp [this]
    have heq2 : (S.A \ Xe S e).filter (fun Ts => Ts ∈ threats 𝔍 S T) = threats 𝔍 S T \ Xe S e := by
      ext Ts
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨_, h2⟩, h3⟩; exact ⟨h3, h2⟩
      · rintro ⟨h3, h2⟩; exact ⟨⟨(threats_subset 𝔍 S T h3 |> mem_erase.1).2, h2⟩, h3⟩
    rw [heq, ← heq2, add_comm]
    exact card_filter_add_card_filter_not _
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have h3 : (∑ Ts ∈ S.A \ Xe S e, ((Xe (stepT 𝔍 S Ts) e).card : ℝ)) =
      ∑ T ∈ Xe S e, (((S.A \ Xe S e).card : ℝ) - (threats 𝔍 S T \ Xe S e).card) := by
    rw [← Nat.cast_sum, h1, Nat.cast_sum]
    refine sum_congr rfl fun T hT => ?_
    have := h2 T hT
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, this]
  rw [h3, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

end KSSS.Process
