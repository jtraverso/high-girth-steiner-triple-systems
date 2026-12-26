/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessStep

/-!
# §8, Step 1 for the configuration statistics `𝔛_{T,j,c}`: exact gain/loss double counting

For a state `S = (𝒞, 𝒜)`, a family `F` (the paper's `𝔍_j`), a triangle `T` and `c ∈ ℕ`:

* `XT F S T c = 𝔛_{T,j,c}`: the `𝓔 ∈ F` with `T ∈ 𝓔`, exactly `c` triangles of `𝓔` chosen, and all
  triangles of `𝓔` chosen or available (Definition 8.5);
* `freeA S 𝓔 = 𝓔 ∩ 𝒜` (the available triangles of `𝓔`, including `T`).

Main results (exact, for any `𝒜`-disjoint-from-`𝒞` state):

* `mem_XT_stepT`: after choosing `T* ∈ 𝒜`, `𝓔 ∈ 𝔛_{T,c}` iff either `𝓔 ∈ 𝔛_{T,c}` before, `T* ∉ 𝓔` and
  every available triangle of `𝓔` survives (*no loss*), or `𝓔 ∈ 𝔛_{T,c−1}` before, `T* ∈ 𝓔` and
  every other available triangle of `𝓔` survives (*gain*);
* `sum_XT_frozen`: with `B = 𝒜 ∖ ({T} ∪ 𝒯_T)` (the choices keeping `T` available, i.e. the frozen
  statistic),
  `Σ_{T* ∈ B} (|𝔛_{T,c}(after T*)| − |𝔛_{T,c}|) = Σ_{𝓔 ∈ 𝔛_{T,c−1}} (|𝓔 ∩ 𝒜| − 1 − bad 𝓔) − Σ_{𝓔 ∈ 𝔛_{T,c}} loss 𝓔`
  (gain term only for `c ≥ 1`), where `loss 𝓔 = |B ∩ ⋃_{T' ∈ 𝓔∩𝒜} ({T'} ∪ 𝒯_{T'})|` and
  `bad 𝓔` counts the `T* ∈ 𝓔 ∩ 𝒜 ∖ {T}` threatening another available triangle of `𝓔` (this is the
  paper's `N^gain`, `N^loss` with the redundancy statistic made exact);
* `loss_le`, `le_loss`: `|loss 𝓔 − Σ_{T' ∈ 𝓔∩𝒜∖{T}} |𝒯_{T'}|| ≤ pairErr 𝓔 + 3|𝓔 ∩ 𝒜|²` with
  `pairErr 𝓔 = Σ_{T' ≠ T'' ∈ 𝓔∩𝒜} |𝒯_{T'} ∩ 𝒯_{T''}|` (the paper's `O(1 + Σ X_{T',T''})`);
* `card_freeA`: `|𝓔 ∩ 𝒜| = |𝓔| − c` for `𝓔 ∈ 𝔛_{T,c}`.
-/

@[expose] public section

namespace KSSS.Process

open Finset

variable {V : Type*} [DecidableEq V]

/-- `𝔛_{T,c}` for the family `F`: the configurations of `F` containing `T`, with exactly `c` chosen
triangles, all of whose triangles are chosen or available. -/
def XT (F : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) (c : ℕ) :
    Finset (Finset (Finset V)) :=
  F.filter (fun E => T ∈ E ∧ (E.filter (· ∈ S.C)).card = c ∧ ∀ T' ∈ E, T' ∈ S.C ∨ T' ∈ S.A)

/-- The available triangles of a configuration. -/
def freeA (S : PState V) (E : Finset (Finset V)) : Finset (Finset V) := E.filter (· ∈ S.A)

theorem mem_freeA {S : PState V} {E : Finset (Finset V)} {T : Finset V} :
    T ∈ freeA S E ↔ T ∈ E ∧ T ∈ S.A := mem_filter

/-- Chosen and available triangles are distinct. -/
def CADisj (S : PState V) : Prop := ∀ T ∈ S.A, T ∉ S.C

theorem cADisj_of_inv {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) : CADisj S := fun T hT => not_mem_C_of_inv hI hT (hS T hT)

theorem card_filter_insert (E C : Finset (Finset V)) {Ts : Finset V} (hTs : Ts ∉ C) :
    (E.filter (· ∈ insert Ts C)).card = (E.filter (· ∈ C)).card + if Ts ∈ E then 1 else 0 := by
  split_ifs with h
  · have : E.filter (· ∈ insert Ts C) = insert Ts (E.filter (· ∈ C)) := by
      ext x
      simp only [mem_filter, mem_insert]
      constructor
      · rintro ⟨hx, rfl | hx'⟩
        · left; rfl
        · right; exact ⟨hx, hx'⟩
      · rintro (rfl | ⟨hx, hx'⟩)
        · exact ⟨h, Or.inl rfl⟩
        · exact ⟨hx, Or.inr hx'⟩
    rw [this, card_insert_of_notMem (fun hm => hTs (mem_filter.1 hm).2)]
  · have : E.filter (· ∈ insert Ts C) = E.filter (· ∈ C) := by
      refine filter_congr fun x hx => ?_
      rw [mem_insert]
      constructor
      · rintro (rfl | h')
        · exact absurd hx h
        · exact h'
      · exact Or.inr
    rw [this, add_zero]

theorem stepT_not_mem (𝔍 : Finset (Finset (Finset V))) (S : PState V) {Ts : Finset V}
    (h2 : 2 ≤ Ts.card) : Ts ∉ (stepT 𝔍 S Ts).A := fun h => by
  have := (mem_filter.1 h).2.1
  rw [inter_self] at this
  omega

/-- **One step of `𝔛_{T,c}`.** -/
theorem mem_XT_stepT (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T Ts : Finset V} (hTs : Ts ∈ S.A) (c : ℕ) (E : Finset (Finset V)) :
    E ∈ XT F (stepT 𝔍 S Ts) T c ↔
      (E ∈ XT F S T c ∧ Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A) ∨
      (E ∈ XT F S T (c - 1) ∧ 1 ≤ c ∧ Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A) := by
  have hcount := card_filter_insert E S.C (hCA Ts hTs)
  have hsub := stepT_A_subset 𝔍 S Ts
  show (E ∈ F.filter _) ↔ _
  unfold XT freeA
  simp only [mem_filter]
  change (E ∈ F ∧ T ∈ E ∧ (E.filter (· ∈ insert Ts S.C)).card = c ∧
      ∀ T' ∈ E, T' ∈ insert Ts S.C ∨ T' ∈ (stepT 𝔍 S Ts).A) ↔ _
  by_cases hE : Ts ∈ E
  · rw [if_pos hE] at hcount
    constructor
    · rintro ⟨hF, hT, hc, hall⟩
      right
      refine ⟨⟨hF, hT, by omega, fun T' hT' => ?_⟩, by omega, hE, fun T' hT' hne => ?_⟩
      · rcases hall T' hT' with h | h
        · rcases mem_insert.1 h with rfl | h
          · exact Or.inr hTs
          · exact Or.inl h
        · exact Or.inr (hsub h)
      · rcases hall T' hT'.1 with h | h
        · rcases mem_insert.1 h with h | h
          · exact absurd h hne
          · exact absurd h (hCA T' hT'.2)
        · exact h
    · rintro (⟨_, h, _⟩ | ⟨⟨hF, hT, hc, hall⟩, hc1, _, hsurv⟩)
      · exact absurd hE h
      refine ⟨hF, hT, by omega, fun T' hT' => ?_⟩
      rcases hall T' hT' with h | h
      · exact Or.inl (mem_insert_of_mem h)
      · by_cases hne : T' = Ts
        · exact Or.inl (hne ▸ mem_insert_self _ _)
        · exact Or.inr (hsurv T' ⟨hT', h⟩ hne)
  · rw [if_neg hE, add_zero] at hcount
    constructor
    · rintro ⟨hF, hT, hc, hall⟩
      left
      refine ⟨⟨hF, hT, by omega, fun T' hT' => ?_⟩, hE, fun T' hT' => ?_⟩
      · rcases hall T' hT' with h | h
        · rcases mem_insert.1 h with rfl | h
          · exact absurd hT' hE
          · exact Or.inl h
        · exact Or.inr (hsub h)
      · rcases hall T' hT'.1 with h | h
        · rcases mem_insert.1 h with rfl | h
          · exact absurd hT'.1 hE
          · exact absurd h (hCA T' hT'.2)
        · exact h
    · rintro (⟨⟨hF, hT, hc, hall⟩, _, hsurv⟩ | ⟨_, _, h, _⟩)
      · refine ⟨hF, hT, by omega, fun T' hT' => ?_⟩
        rcases hall T' hT' with h | h
        · exact Or.inl (mem_insert_of_mem h)
        · exact Or.inr (hsurv T' ⟨hT', h⟩)
      · exact absurd h hE

theorem card_XT_stepT (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T Ts : Finset V} (hTs : Ts ∈ S.A) (c : ℕ) :
    (XT F (stepT 𝔍 S Ts) T c).card =
      ((XT F S T c).filter (fun E => Ts ∉ E ∧
        ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)).card +
      ((XT F S T (c - 1)).filter (fun E => 1 ≤ c ∧ Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card := by
  rw [← card_union_of_disjoint]
  · congr 1
    ext E
    rw [mem_union, mem_filter, mem_filter, mem_XT_stepT 𝔍 F hCA hTs c E]
  · rw [Finset.disjoint_left]
    intro E h1 h2
    exact (mem_filter.1 h1).2.1 (mem_filter.1 h2).2.2.1

theorem sum_card_filter_swap {α β : Type*} (s : Finset α) (t : Finset β) (P : α → β → Prop)
    [∀ a b, Decidable (P a b)] :
    ∑ a ∈ s, (t.filter (P a)).card = ∑ b ∈ t, (s.filter (fun a => P a b)).card := by
  simp_rw [card_filter]
  exact sum_comm

/-- The set of losing choices for a configuration: `B ∩ ⋃_{T' ∈ 𝓔 ∩ 𝒜} ({T'} ∪ 𝒯_{T'})`. -/
def lossSet (𝔍 : Finset (Finset (Finset V))) (S : PState V) (B : Finset (Finset V))
    (E : Finset (Finset V)) : Finset (Finset V) :=
  B.filter (fun Ts => ∃ T' ∈ freeA S E, Ts = T' ∨ Ts ∈ threats 𝔍 S T')

/-- Choices `T* ∈ 𝓔 ∩ 𝒜 ∖ {T}` threatening another available triangle of `𝓔` (failed gains). -/
def badSet (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V)
    (E : Finset (Finset V)) : Finset (Finset V) :=
  ((freeA S E).erase T).filter (fun Ts => ∃ T' ∈ freeA S E, T' ≠ Ts ∧ Ts ∈ threats 𝔍 S T')

/-- The choices keeping `T` available: `𝒜 ∖ ({T} ∪ 𝒯_T)`. -/
def keepT (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) : Finset (Finset V) :=
  S.A \ insert T (threats 𝔍 S T)

theorem loss_complement (𝔍 : Finset (Finset (Finset V))) {S : PState V}
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {B : Finset (Finset V)} (hB : B ⊆ S.A)
    (E : Finset (Finset V)) :
    (B.filter (fun Ts => Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)).card +
      (lossSet 𝔍 S B E).card = B.card := by
  have heq : B.filter (fun Ts => Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A) =
      B.filter (fun Ts => ¬ ∃ T' ∈ freeA S E, Ts = T' ∨ Ts ∈ threats 𝔍 S T') := by
    refine filter_congr fun Ts hTs => ?_
    have hTsA := hB hTs
    constructor
    · rintro ⟨hE, hall⟩ ⟨T', hT', h⟩
      have hT'A := (mem_filter.1 hT').2
      have := (mem_stepT_iff 𝔍 S hT'A hTsA (hS T' hT'A)).1 (hall T' hT')
      rcases h with rfl | h
      · exact hE (mem_filter.1 hT').1
      · exact this.2 h
    · intro h
      refine ⟨fun hE => h ⟨Ts, mem_filter.2 ⟨hE, hTsA⟩, Or.inl rfl⟩, fun T' hT' => ?_⟩
      have hT'A := (mem_filter.1 hT').2
      refine (mem_stepT_iff 𝔍 S hT'A hTsA (hS T' hT'A)).2 ⟨fun he => h ⟨T', hT', Or.inl he⟩,
        fun ht => h ⟨T', hT', Or.inr ht⟩⟩
  rw [heq, lossSet, add_comm]
  exact card_filter_add_card_filter_not _

theorem gain_complement (𝔍 : Finset (Finset (Finset V))) {S : PState V}
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {T : Finset V} (E : Finset (Finset V)) (hTE : T ∈ E)
    (hTA : T ∈ S.A) :
    ((keepT 𝔍 S T).filter (fun Ts => Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card +
      (badSet 𝔍 S T E).card = (freeA S E).card - 1 := by
  have hTf : T ∈ freeA S E := mem_filter.2 ⟨hTE, hTA⟩
  have heq : (keepT 𝔍 S T).filter (fun Ts => Ts ∈ E ∧
      ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A) =
      ((freeA S E).erase T).filter
        (fun Ts => ¬ ∃ T' ∈ freeA S E, T' ≠ Ts ∧ Ts ∈ threats 𝔍 S T') := by
    ext Ts
    rw [mem_filter, mem_filter, keepT, mem_sdiff, mem_insert, mem_erase, mem_freeA, not_or]
    constructor
    · rintro ⟨⟨hTsA, hne, hnt⟩, hE, hall⟩
      refine ⟨⟨hne, hE, hTsA⟩, fun ⟨T', hT'f, hne', ht⟩ => ?_⟩
      have hT'A := (mem_freeA.1 hT'f).2
      have := (mem_stepT_iff 𝔍 S hT'A hTsA (hS T' hT'A)).1 (hall T' hT'f hne')
      exact this.2 ht
    · rintro ⟨⟨hne, hE, hTsA⟩, h⟩
      refine ⟨⟨hTsA, hne, fun ht => h ⟨T, hTf, fun he => hne he.symm, ht⟩⟩, hE,
        fun T' hT' hne' => ?_⟩
      have hT'A := (mem_freeA.1 hT').2
      exact (mem_stepT_iff 𝔍 S hT'A hTsA (hS T' hT'A)).2
        ⟨fun he => hne' he.symm, fun ht => h ⟨T', hT', hne', ht⟩⟩
  rw [heq, badSet, add_comm, card_filter_add_card_filter_not, card_erase_of_mem hTf]

/-- **Exact drift of the frozen configuration statistic** (Step 1 for `𝔛_{T,j,c}`): over the
choices `T* ∈ 𝒜 ∖ ({T} ∪ 𝒯_T)` (those keeping `T` available),
`Σ (|𝔛_{T,c}(after T*)| − |𝔛_{T,c}|) = gain − loss`, with
`gain = Σ_{𝓔 ∈ 𝔛_{T,c−1}} (|𝓔 ∩ 𝒜| − 1 − bad 𝓔)` for `c ≥ 1` (and `0` for `c = 0`) and
`loss = Σ_{𝓔 ∈ 𝔛_{T,c}} |lossSet 𝓔|`. -/
theorem sum_XT_frozen (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {T : Finset V} (hTA : T ∈ S.A) (c : ℕ) :
    ∑ Ts ∈ keepT 𝔍 S T, (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card) =
      (if 1 ≤ c then ∑ E ∈ XT F S T (c - 1),
          (((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card) else 0) -
        ∑ E ∈ XT F S T c, ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) := by
  have hB : keepT 𝔍 S T ⊆ S.A := sdiff_subset
  have h1 : ∀ Ts ∈ keepT 𝔍 S T, (XT F (stepT 𝔍 S Ts) T c).card =
      ((XT F S T c).filter (fun E => Ts ∉ E ∧
        ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)).card +
      ((XT F S T (c - 1)).filter (fun E => 1 ≤ c ∧ Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card :=
    fun Ts hTs => card_XT_stepT 𝔍 F hCA (hB hTs) c
  have hsum : ∑ Ts ∈ keepT 𝔍 S T, (XT F (stepT 𝔍 S Ts) T c).card =
      ∑ E ∈ XT F S T c, ((keepT 𝔍 S T).filter (fun Ts => Ts ∉ E ∧
        ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)).card +
      ∑ E ∈ XT F S T (c - 1), ((keepT 𝔍 S T).filter (fun Ts => 1 ≤ c ∧ Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card := by
    rw [sum_congr rfl h1, sum_add_distrib]
    congr 1 <;> exact sum_card_filter_swap _ _ _
  have hloss : ∀ E ∈ XT F S T c, (((keepT 𝔍 S T).filter (fun Ts => Ts ∉ E ∧
      ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)).card : ℝ) =
      (keepT 𝔍 S T).card - (lossSet 𝔍 S (keepT 𝔍 S T) E).card := by
    intro E _
    have := loss_complement 𝔍 hS hB E
    rw [eq_sub_iff_add_eq, ← Nat.cast_add, this]
  have hgain : ∀ E ∈ XT F S T (c - 1), (((keepT 𝔍 S T).filter (fun Ts => 1 ≤ c ∧ Ts ∈ E ∧
      ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card : ℝ) =
      if 1 ≤ c then ((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card else 0 := by
    intro E hE
    have hTE : T ∈ E := (mem_filter.1 hE).2.1
    split_ifs with hc
    · have hfilt : (keepT 𝔍 S T).filter (fun Ts => 1 ≤ c ∧ Ts ∈ E ∧
          ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A) =
          (keepT 𝔍 S T).filter (fun Ts => Ts ∈ E ∧
          ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A) :=
        filter_congr fun Ts _ => by simp [hc]
      rw [hfilt]
      have h := gain_complement 𝔍 hS E hTE hTA
      have hpos : 1 ≤ (freeA S E).card := card_pos.2 ⟨T, mem_filter.2 ⟨hTE, hTA⟩⟩
      have h' : ((keepT 𝔍 S T).filter (fun Ts => Ts ∈ E ∧
          ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card + (badSet 𝔍 S T E).card + 1 =
          (freeA S E).card := by omega
      have h'' := congrArg (fun n : ℕ => (n : ℝ)) h'
      simp only [Nat.cast_add, Nat.cast_one] at h''
      linarith
    · have : (keepT 𝔍 S T).filter (fun Ts => 1 ≤ c ∧ Ts ∈ E ∧
          ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A) = ∅ :=
        filter_eq_empty_iff.2 fun Ts _ h => hc h.1
      rw [this, card_empty, Nat.cast_zero]
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
  have hs : (∑ Ts ∈ keepT 𝔍 S T, ((XT F (stepT 𝔍 S Ts) T c).card : ℝ)) =
      ∑ E ∈ XT F S T c, (((keepT 𝔍 S T).card : ℝ) - (lossSet 𝔍 S (keepT 𝔍 S T) E).card) +
      ∑ E ∈ XT F S T (c - 1),
        (if 1 ≤ c then ((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card else 0) := by
    rw [← Nat.cast_sum, hsum, Nat.cast_add, Nat.cast_sum, Nat.cast_sum]
    rw [sum_congr rfl hloss, sum_congr rfl hgain]
  rw [hs, sum_sub_distrib, sum_const, nsmul_eq_mul]
  split_ifs with hc
  · ring
  · rw [sum_const_zero]; ring

/-! ### Bounds on the loss -/

/-- Bonferroni (ordered pairs): `Σ |U_i| ≤ |⋃ U_i| + Σ_{i ≠ k} |U_i ∩ U_k|`. -/
theorem sum_card_le_card_biUnion_add {ι α : Type*} [DecidableEq ι] [DecidableEq α]
    (s : Finset ι) (U : ι → Finset α) :
    ∑ i ∈ s, (U i).card ≤ (s.biUnion U).card + ∑ i ∈ s, ∑ k ∈ s.erase i, (U i ∩ U k).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, biUnion_insert, sum_insert ha]
    have h1 := card_union_add_card_inter (U a) (s.biUnion U)
    have h2 : (U a ∩ s.biUnion U).card ≤ ∑ k ∈ s, (U a ∩ U k).card := by
      rw [inter_biUnion]; exact card_biUnion_le
    have h3 : ∑ k ∈ (insert a s).erase a, (U a ∩ U k).card = ∑ k ∈ s, (U a ∩ U k).card := by
      rw [erase_insert ha]
    have h4 : ∑ i ∈ s, ∑ k ∈ s.erase i, (U i ∩ U k).card ≤
        ∑ i ∈ s, ∑ k ∈ (insert a s).erase i, (U i ∩ U k).card := by
      refine sum_le_sum fun i _ => sum_le_sum_of_subset fun k hk => ?_
      rw [mem_erase] at hk ⊢
      exact ⟨hk.1, mem_insert_of_mem hk.2⟩
    omega

/-- Pairwise overlaps of threat sets inside a configuration (the paper's `Σ X_{T',T''}`). -/
def pairErr (𝔍 : Finset (Finset (Finset V))) (S : PState V) (E : Finset (Finset V)) : ℕ :=
  ∑ T' ∈ freeA S E, ∑ T'' ∈ (freeA S E).erase T', (threats 𝔍 S T' ∩ threats 𝔍 S T'').card

/-- Upper bound on the loss: `loss 𝓔 ≤ Σ_{T' ∈ 𝓔∩𝒜∖{T}} (|𝒯_{T'}| + 1)`. -/
theorem loss_le (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V)
    (E : Finset (Finset V)) :
    (lossSet 𝔍 S (keepT 𝔍 S T) E).card ≤
      ∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card + 1) := by
  have hsub : lossSet 𝔍 S (keepT 𝔍 S T) E ⊆
      ((freeA S E).erase T).biUnion (fun T' => insert T' (threats 𝔍 S T')) := by
    intro Ts hTs
    obtain ⟨hk, T', hT', h⟩ := mem_filter.1 hTs
    have hk' := mem_sdiff.1 hk
    refine mem_biUnion.2 ⟨T', mem_erase.2 ⟨fun he => ?_, hT'⟩, ?_⟩
    · subst he
      rcases h with rfl | h
      · exact hk'.2 (mem_insert_self _ _)
      · exact hk'.2 (mem_insert_of_mem h)
    · rcases h with rfl | h
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem h
  refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun T' _ => ?_))
  exact (card_insert_le _ _).trans (le_of_eq rfl)

/-- Lower bound on the loss:
`Σ_{T' ∈ 𝓔∩𝒜∖{T}} |𝒯_{T'}| ≤ loss 𝓔 + pairErr 𝓔 + 3|𝓔 ∩ 𝒜|²`. -/
theorem le_loss (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T : Finset V}
    (E : Finset (Finset V)) (hTf : T ∈ freeA S E) :
    ∑ T' ∈ (freeA S E).erase T, (threats 𝔍 S T').card ≤
      (lossSet 𝔍 S (keepT 𝔍 S T) E).card + pairErr 𝔍 S E + 3 * (freeA S E).card ^ 2 := by
  set W := (freeA S E).erase T with hW
  set B := keepT 𝔍 S T
  set U : Finset V → Finset (Finset V) := fun T' => B ∩ insert T' (threats 𝔍 S T') with hU
  -- each threat set is covered by `B ∩ U`, `𝒯_{T'} ∩ 𝒯_T` and `T`
  have hcov : ∀ T' ∈ W, (threats 𝔍 S T').card ≤
      (U T').card + (threats 𝔍 S T' ∩ threats 𝔍 S T).card + 1 := by
    intro T' _
    have hs : threats 𝔍 S T' ⊆ (U T' ∪ (threats 𝔍 S T' ∩ threats 𝔍 S T)) ∪ {T} := by
      intro Ts hTs
      by_cases hB : Ts ∈ B
      · exact mem_union_left _ (mem_union_left _ (mem_inter.2 ⟨hB, mem_insert_of_mem hTs⟩))
      · have hA : Ts ∈ S.A := (mem_filter.1 hTs).1
        have : Ts ∈ insert T (threats 𝔍 S T) := by
          by_contra hn
          exact hB (mem_sdiff.2 ⟨hA, hn⟩)
        rcases mem_insert.1 this with rfl | h
        · exact mem_union_right _ (mem_singleton_self _)
        · exact mem_union_left _ (mem_union_right _ (mem_inter.2 ⟨hTs, h⟩))
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    rw [card_singleton]
    exact Nat.add_le_add_right (card_union_le _ _) 1
  have hpair : ∀ T' ∈ W, ∀ T'' ∈ W.erase T', (U T' ∩ U T'').card ≤
      (threats 𝔍 S T' ∩ threats 𝔍 S T'').card + 2 := by
    intro T' _ T'' _
    have hs : U T' ∩ U T'' ⊆ (threats 𝔍 S T' ∩ threats 𝔍 S T'') ∪ {T', T''} := by
      intro Ts hTs
      simp only [hU, mem_inter, mem_insert] at hTs
      obtain ⟨⟨_, h1⟩, ⟨_, h2⟩⟩ := hTs
      rcases h1 with rfl | h1
      · exact mem_union_right _ (mem_insert_self _ _)
      rcases h2 with rfl | h2
      · exact mem_union_right _ (mem_insert_of_mem (mem_singleton_self _))
      · exact mem_union_left _ (mem_inter.2 ⟨h1, h2⟩)
    refine (card_le_card hs).trans ((card_union_le _ _).trans ?_)
    exact Nat.add_le_add_left (card_le_two) _
  have hbon := sum_card_le_card_biUnion_add W U
  have hunion : (W.biUnion U).card ≤ (lossSet 𝔍 S B E).card := by
    refine card_le_card fun Ts hTs => ?_
    obtain ⟨T', hT', hTs'⟩ := mem_biUnion.1 hTs
    obtain ⟨hB, h⟩ := mem_inter.1 hTs'
    refine mem_filter.2 ⟨hB, T', (mem_erase.1 hT').2, ?_⟩
    rcases mem_insert.1 h with h | h
    · exact Or.inl h
    · exact Or.inr h
  -- the pair sums
  have hW1 : ∑ T' ∈ W, ∑ T'' ∈ W.erase T', (U T' ∩ U T'').card ≤
      ∑ T' ∈ W, ∑ T'' ∈ W.erase T', ((threats 𝔍 S T' ∩ threats 𝔍 S T'').card + 2) :=
    sum_le_sum fun T' hT' => sum_le_sum fun T'' hT'' => hpair T' hT' T'' hT''
  have hsplit : ∑ T' ∈ W, ∑ T'' ∈ W.erase T', ((threats 𝔍 S T' ∩ threats 𝔍 S T'').card + 2) =
      ∑ T' ∈ W, ∑ T'' ∈ W.erase T', (threats 𝔍 S T' ∩ threats 𝔍 S T'').card +
        ∑ T' ∈ W, ∑ _T'' ∈ W.erase T', 2 := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun T' _ => sum_add_distrib
  have hpe : ∑ T' ∈ W, (∑ T'' ∈ W.erase T', (threats 𝔍 S T' ∩ threats 𝔍 S T'').card +
      (threats 𝔍 S T' ∩ threats 𝔍 S T).card) ≤ pairErr 𝔍 S E := by
    unfold pairErr
    refine (sum_le_sum fun T' hT' => ?_).trans
      (sum_le_sum_of_subset (f := fun T' => ∑ T'' ∈ (freeA S E).erase T',
        (threats 𝔍 S T' ∩ threats 𝔍 S T'').card) (erase_subset T (freeA S E)))
    have hTW : T ∉ W.erase T' := fun h => (mem_erase.1 (mem_erase.1 h).2).1 rfl
    rw [add_comm, ← sum_insert (f := fun T'' => (threats 𝔍 S T' ∩ threats 𝔍 S T'').card) hTW]
    refine sum_le_sum_of_subset fun T'' hT'' => ?_
    rcases mem_insert.1 hT'' with rfl | h
    · exact mem_erase.2 ⟨fun he => (mem_erase.1 hT').1 he.symm, hTf⟩
    · exact mem_erase.2 ⟨(mem_erase.1 h).1, (mem_erase.1 (mem_erase.1 h).2).2⟩
  have hcnt : ∑ T' ∈ W, ∑ _T'' ∈ W.erase T', 2 + ∑ _T' ∈ W, 1 ≤ 3 * (freeA S E).card ^ 2 := by
    have hWc : W.card ≤ (freeA S E).card := card_erase_le
    have e1 : ∑ T' ∈ W, ∑ _T'' ∈ W.erase T', 2 ≤ ∑ _T' ∈ W, 2 * W.card :=
      sum_le_sum fun T' _ => by rw [sum_const, smul_eq_mul]; nlinarith [card_erase_le (s := W) (a := T')]
    rw [sum_const, smul_eq_mul] at e1
    rw [sum_const, smul_eq_mul, mul_one]
    have h2 : W.card * W.card ≤ (freeA S E).card * (freeA S E).card := Nat.mul_le_mul hWc hWc
    have h3 : (freeA S E).card ≤ (freeA S E).card * (freeA S E).card := Nat.le_mul_self _
    have h4 : (freeA S E).card ^ 2 = (freeA S E).card * (freeA S E).card := sq _
    nlinarith
  have hc1 : ∑ T' ∈ W, (threats 𝔍 S T').card ≤
      ∑ T' ∈ W, ((U T').card + (threats 𝔍 S T' ∩ threats 𝔍 S T).card + 1) := sum_le_sum hcov
  rw [sum_add_distrib, sum_add_distrib] at hc1
  have hpe' := hpe
  rw [sum_add_distrib] at hpe'
  omega

/-- For `𝓔 ∈ 𝔛_{T,c}` (in a state with `𝒞 ∩ 𝒜 = ∅`): `|𝓔 ∩ 𝒜| + c = |𝓔|`. -/
theorem card_freeA (F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T : Finset V} {c : ℕ} {E : Finset (Finset V)} (hE : E ∈ XT F S T c) :
    (freeA S E).card + c = E.card := by
  obtain ⟨_, _, hc, hall⟩ := mem_filter.1 hE
  rw [← hc, freeA]
  have : E.filter (· ∈ S.A) = E.filter (fun x => ¬ x ∈ S.C) := by
    refine filter_congr fun x hx => ⟨fun h => hCA x h, fun h => ?_⟩
    rcases hall x hx with h' | h'
    · exact absurd h' h
    · exact h'
  rw [this, add_comm]
  exact card_filter_add_card_filter_not _

end KSSS.Process
