/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RandSpread

/-!
# Lemma 6.3, deterministic part: on the good event, `𝔉 ∪ 𝔉^rand` is well-spread

`GoodR` collects the four kinds of events used in the proof of Lemma 6.3 (W = U_k, n = |W|):
* (E1) for every nonempty set `𝓡` of at most `j − 2` triangles of `W`, fewer than
  `2 n^β n^{j − v^j(𝓡)}` random configurations contain `𝓡`;
* (E3, `j = 4`) for a triangle `T` and an edge `e` of `W`, fewer than `2 n^β` random
  configurations contain `T` and another triangle through `e`;
* (E2a) for triangles `T ⊆ W`, `T'`, fewer than `2 n^β` random `𝓔 ∋ T` have
  `𝓔 − T + T' ∈ 𝔉`;
* (E2c) for distinct `T, T' ⊆ W`, fewer than `⌈n^β⌉` random `𝓔 ∋ T` have `𝓔 − T + T'` random.

`good_ws`: if `𝔉` is `n^β`-well-spread and `GoodR` holds then `𝔉 ∪ 𝔉^rand` is `7 n^β`-well-spread.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- `𝓔 − T + T'`. -/
def swapT (T T' : Finset V) (𝓔 : Finset (Finset V)) : Finset (Finset V) := insert T' (𝓔 \ {T})

open Classical in
/-- The good event of Lemma 6.3. -/
def GoodR (U : ℕ → Finset V) (k j : ℕ) (β : ℝ) (𝔉 : Finset (Finset (Finset V)))
    (ω : Finset (Finset V) → Bool) : Prop :=
  (∀ 𝓡 ∈ ((U k).powersetCard 3).powerset.filter (fun 𝓡 => 𝓡.Nonempty ∧ 𝓡.card + 2 ≤ j),
      succ ((cand (U k) j).filter (fun 𝓢 => 𝓡 ⊆ 𝓢)) ω <
        2 * (((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - vj j 𝓡))) ∧
  (j = 4 → ∀ T ∈ (U k).powersetCard 3, ∀ e ∈ (U k).powersetCard 2,
      succ ((cand (U k) j).filter (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, T' ≠ T ∧ e ⊆ T')) ω <
        2 * ((U k).card : ℝ) ^ β) ∧
  (∀ T ∈ (U k).powersetCard 3, ∀ T' ∈ (univ : Finset V).powersetCard 3,
      succ ((cand (U k) j).filter (fun 𝓢 => T ∈ 𝓢 ∧ swapT T T' 𝓢 ∈ 𝔉)) ω <
        2 * ((U k).card : ℝ) ^ β) ∧
  (∀ T ∈ (U k).powersetCard 3, ∀ T' ∈ (U k).powersetCard 3, T ≠ T' →
      (((cand (U k) j).filter (fun 𝓢 => T ∈ 𝓢 ∧ swapT T T' 𝓢 ∈ cand (U k) j)).filter
        (fun a => ω a = true ∧ ω (swapT T T' a) = true)).card < ⌈((U k).card : ℝ) ^ β⌉₊)

omit [Fintype V] in
theorem swapT_sdiff {T T' : Finset V} {𝓔 : Finset (Finset V)} (h : T' ∉ 𝓔 \ {T}) :
    swapT T T' 𝓔 \ {T'} = 𝓔 \ {T} := by
  unfold swapT
  rw [sdiff_singleton_eq_erase, erase_insert h]

omit [Fintype V] in
theorem swapT_of {T T' : Finset V} {𝓔 𝓔' : Finset (Finset V)} (hT' : T' ∈ 𝓔')
    (h : 𝓔 \ {T} = 𝓔' \ {T'}) : swapT T T' 𝓔 = 𝓔' := by
  unfold swapT
  rw [h, sdiff_singleton_eq_erase, insert_erase hT']

omit [Fintype V] in
/-- If `𝓔 ∋ T` and `𝓔 − T + T'` has as many members, then `T' ∉ 𝓔 ∖ {T}`. -/
theorem notMem_of_card {T T' : Finset V} {𝓔 : Finset (Finset V)} (hT : T ∈ 𝓔)
    (hc : (swapT T T' 𝓔).card = 𝓔.card) : T' ∉ 𝓔 \ {T} := by
  intro h
  unfold swapT at hc
  rw [insert_eq_of_mem h, card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton] at hc
  have := card_pos.2 ⟨T, hT⟩
  omega

omit [Fintype V] in
theorem swapT_inj {T T' : Finset V} {𝓔₁ 𝓔₂ : Finset (Finset V)} (h1 : T ∈ 𝓔₁) (h2 : T ∈ 𝓔₂)
    (n1 : T' ∉ 𝓔₁ \ {T}) (n2 : T' ∉ 𝓔₂ \ {T}) (h : swapT T T' 𝓔₁ = swapT T T' 𝓔₂) : 𝓔₁ = 𝓔₂ := by
  have := congrArg (· \ {T'}) h
  simp only [swapT_sdiff n1, swapT_sdiff n2] at this
  rw [← insert_erase h1, ← insert_erase h2, ← sdiff_singleton_eq_erase,
    ← sdiff_singleton_eq_erase, this]

/-! ### The four bounds for the union -/

theorem ws1_union (hn : 1 ≤ (U k).card) {j : ℕ} {β : ℝ} {𝔉 : Finset (Finset (Finset V))}
    {ω : Finset (Finset V) → Bool} (hG : GoodR U k j β 𝔉 ω) (𝓡 : Finset (Finset V))
    (hR : 𝓡.Nonempty) (t : ℕ → ℕ) (P : Finset (Finset V) → Prop) [DecidablePred P]
    (hP : ∀ 𝓢, P 𝓢 → 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i) (X : ℝ)
    (hF : ((𝔉.filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ X) :
    (((𝔉 ∪ frand (U k) j ω).filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      X + 2 * (((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - vj j 𝓡)) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  classical
  have h1 : (((𝔉 ∪ frand (U k) j ω).filter P).card : ℝ) ≤
      (𝔉.filter P).card + ((frand (U k) j ω).filter P).card := by
    rw [filter_union]; exact_mod_cast card_union_le _ _
  have h2 : (((frand (U k) j ω).filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      2 * (((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - vj j 𝓡)) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
    rcases ((frand (U k) j ω).filter P).eq_empty_or_nonempty with h0 | ⟨𝓢₀, h𝓢₀⟩
    · rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
    obtain ⟨h1', hP0⟩ := mem_filter.1 h𝓢₀
    obtain ⟨hVD, -⟩ := mem_frand.1 h1'
    obtain ⟨hRS, hprof⟩ := hP 𝓢₀ hP0
    have ht0 : ∀ i < k, t i = 0 := fun i hi =>
      (hprof i hi).symm.trans (hVD.prof_zero sdiff_subset hi)
    rw [sum_eq_zero (fun i hi => ht0 i (mem_range.1 hi)),
      prod_eq_one (fun i hi => by rw [ht0 i (mem_range.1 hi), pow_zero]), pow_zero, mul_one,
      mul_one]
    have hRmem : 𝓡 ∈ ((U k).powersetCard 3).powerset.filter
        (fun 𝓡 => 𝓡.Nonempty ∧ 𝓡.card + 2 ≤ j) :=
      mem_filter.2 ⟨mem_powerset.2 (hRS.trans hVD.subset_tri), hR,
        by have := card_le_card hRS; have := hVD.1; omega⟩
    have hE := hG.1 𝓡 hRmem
    rw [succ_eq_card] at hE
    have hsub : (frand (U k) j ω).filter P ⊆
        ((cand (U k) j).filter (fun 𝓢 => 𝓡 ⊆ 𝓢)).filter (fun a => ω a = true) := fun 𝓢 h => by
      obtain ⟨h1, hp⟩ := mem_filter.1 h
      obtain ⟨hV, hω⟩ := mem_frand.1 h1
      exact mem_filter.2 ⟨mem_filter.2 ⟨mem_cand.2 hV, (hP 𝓢 hp).1⟩, hω⟩
    exact le_trans (by exact_mod_cast card_le_card hsub) hE.le
  have hS0 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := by positivity
  calc (((𝔉 ∪ frand (U k) j ω).filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ (((𝔉.filter P).card : ℝ) + ((frand (U k) j ω).filter P).card) *
          ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := mul_le_mul_of_nonneg_right h1 hS0
    _ = ((𝔉.filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) +
          (((frand (U k) j ω).filter P).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) :=
        add_mul _ _ _
    _ ≤ _ := add_le_add hF h2

theorem ws3_union {j : ℕ} {β : ℝ} {𝔉 : Finset (Finset (Finset V))}
    {ω : Finset (Finset V) → Bool} (hG : GoodR U k j β 𝔉 ω) (hj : j = 4) (T e : Finset V)
    (he2 : e.card = 2) (heT : ¬ e ⊆ T) (P : Finset (Finset V) → Prop) [DecidablePred P]
    (hP : ∀ 𝓢, P 𝓢 → T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, lev U k T' = k ∧ e ⊆ T') (X : ℝ)
    (hF : ((𝔉.filter P).card : ℝ) ≤ X) :
    (((𝔉 ∪ frand (U k) j ω).filter P).card : ℝ) ≤ X + 2 * ((U k).card : ℝ) ^ β := by
  classical
  have h1 : (((𝔉 ∪ frand (U k) j ω).filter P).card : ℝ) ≤
      (𝔉.filter P).card + ((frand (U k) j ω).filter P).card := by
    rw [filter_union]; exact_mod_cast card_union_le _ _
  have h2 : (((frand (U k) j ω).filter P).card : ℝ) ≤ 2 * ((U k).card : ℝ) ^ β := by
    rcases ((frand (U k) j ω).filter P).eq_empty_or_nonempty with h0 | ⟨𝓢₀, h𝓢₀⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨h1', hP0⟩ := mem_filter.1 h𝓢₀
    obtain ⟨hVD, -⟩ := mem_frand.1 h1'
    obtain ⟨hT, T', hT', -, heT'⟩ := hP 𝓢₀ hP0
    have hTm : T ∈ (U k).powersetCard 3 := hVD.subset_tri hT
    have hem : e ∈ (U k).powersetCard 2 :=
      mem_powersetCard.2 ⟨heT'.trans (hVD.2.1 T' hT').2, he2⟩
    have hE := hG.2.1 hj T hTm e hem
    rw [succ_eq_card] at hE
    have hsub : (frand (U k) j ω).filter P ⊆ ((cand (U k) j).filter
        (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, T' ≠ T ∧ e ⊆ T')).filter (fun a => ω a = true) :=
      fun 𝓢 h => by
        obtain ⟨h1, hp⟩ := mem_filter.1 h
        obtain ⟨hV, hω⟩ := mem_frand.1 h1
        obtain ⟨hT, T'', hT'', -, he''⟩ := hP 𝓢 hp
        exact mem_filter.2 ⟨mem_filter.2 ⟨mem_cand.2 hV, hT, T'', hT'',
          fun h => heT (h ▸ he''), he''⟩, hω⟩
    exact le_trans (by exact_mod_cast card_le_card hsub) hE.le
  linarith

set_option maxHeartbeats 800000 in
/-- The pairs involving a random configuration. -/
theorem rand_pairs (hn : 1 ≤ (U k).card) {j : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    {𝔉 : Finset (Finset (Finset V))} (h𝔉0 : ∀ 𝓢 ∈ 𝔉, IsTriSys 𝓢)
    {ω : Finset (Finset V) → Bool} (hG : GoodR U k j β 𝔉 ω) (T T' : Finset V) (t : ℕ → ℕ)
    (s : Finset (Finset (Finset V) × Finset (Finset V)))
    (hs : ∀ p ∈ s, (p.1 ∈ frand (U k) j ω ∨ p.2 ∈ frand (U k) j ω) ∧
      p.1 ∈ 𝔉 ∪ frand (U k) j ω ∧ p.2 ∈ 𝔉 ∪ frand (U k) j ω ∧ p.1 ≠ p.2 ∧ T ∈ p.1 ∧
      T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧ ∀ i < k, prof U k {T} p.1 i = t i) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      6 * ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  classical
  set R := frand (U k) j ω
  rcases s.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
  -- the profile is zero
  have ht0 : ∀ i < k, t i = 0 := by
    intro i hi
    obtain ⟨hR, -, -, -, -, -, heq, hprof⟩ := hs p₀ hp₀
    rw [← hprof i hi]
    rcases hR with h | h
    · exact (mem_frand.1 h).1.prof_zero sdiff_subset hi
    · exact (mem_frand.1 h).1.prof_zero (heq ▸ sdiff_subset) hi
  rw [sum_eq_zero (fun i hi => ht0 i (mem_range.1 hi)),
    prod_eq_one (fun i hi => by rw [ht0 i (mem_range.1 hi), pow_zero]), pow_zero, mul_one,
    mul_one]
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hb1 : (1 : ℝ) ≤ ((U k).card : ℝ) ^ β := Real.one_le_rpow hn1 hβ0
  have hpj : (1 : ℝ) ≤ ((U k).card : ℝ) ^ (j - 4) := one_le_pow₀ hn1
  suffices hs6 : (s.card : ℝ) ≤ 6 * ((U k).card : ℝ) ^ β by nlinarith
  have hrec : ∀ p ∈ s, swapT T T' p.1 = p.2 := fun p hp => by
    obtain ⟨-, -, -, -, -, hT', heq, -⟩ := hs p hp
    exact swapT_of hT' heq
  have hrec' : ∀ p ∈ s, swapT T' T p.2 = p.1 := fun p hp => by
    obtain ⟨-, -, -, -, hT, -, heq, -⟩ := hs p hp
    exact swapT_of hT heq.symm
  have hcover : s ⊆ s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R) ∪ s.filter (fun p => p.1 ∈ R ∧ p.2 ∉ R)
      ∪ s.filter (fun p => p.1 ∉ R ∧ p.2 ∈ R) := by
    intro p hp
    obtain ⟨hR, -⟩ := hs p hp
    by_cases h1 : p.1 ∈ R <;> by_cases h2 : p.2 ∈ R <;> simp_all
  have hc : (s.card : ℝ) ≤ (s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)).card +
      (s.filter (fun p => p.1 ∈ R ∧ p.2 ∉ R)).card +
      (s.filter (fun p => p.1 ∉ R ∧ p.2 ∈ R)).card := by
    have := (card_le_card hcover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast this
  -- random–𝔉 pairs
  have hRF : ((s.filter (fun p => p.1 ∈ R ∧ p.2 ∉ R)).card : ℝ) ≤ 2 * ((U k).card : ℝ) ^ β := by
    rcases (s.filter (fun p => p.1 ∈ R ∧ p.2 ∉ R)).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨hq, hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨-, -, hq2', -, hT, hT', -, -⟩ := hs q hq
    have hq2F : q.2 ∈ 𝔉 := (mem_union.1 hq2').resolve_right hq2
    have hTm := (mem_frand.1 hq1).1.subset_tri hT
    have hT'm : T' ∈ (univ : Finset V).powersetCard 3 :=
      mem_powersetCard.2 ⟨subset_univ _, h𝔉0 _ hq2F T' hT'⟩
    have hE := hG.2.2.1 T hTm T' hT'm
    rw [succ_eq_card] at hE
    refine le_trans ?_ hE.le
    have := card_le_card_of_injOn Prod.fst (s := s.filter (fun p => p.1 ∈ R ∧ p.2 ∉ R))
      (t := ((cand (U k) j).filter
      (fun 𝓢 => T ∈ 𝓢 ∧ swapT T T' 𝓢 ∈ 𝔉)).filter (fun a => ω a = true))
      (fun p hp => by
        obtain ⟨hp, h1, h2⟩ := mem_filter.1 hp
        obtain ⟨-, -, hp2, -, hT, -, -, -⟩ := hs p hp
        obtain ⟨hV, hω⟩ := mem_frand.1 h1
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_cand.2 hV, hT, ?_⟩, hω⟩
        rw [hrec p hp]; exact (mem_union.1 hp2).resolve_right h2)
      (fun p hp q hq h => by
        have hp' := (mem_filter.1 hp).1
        have hq' := (mem_filter.1 hq).1
        exact Prod.ext h (by rw [← hrec p hp', ← hrec q hq', h]))
    exact_mod_cast this
  -- 𝔉–random pairs
  have hFR : ((s.filter (fun p => p.1 ∉ R ∧ p.2 ∈ R)).card : ℝ) ≤ 2 * ((U k).card : ℝ) ^ β := by
    rcases (s.filter (fun p => p.1 ∉ R ∧ p.2 ∈ R)).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨hq, hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨-, hq1', -, -, hT, hT', -, -⟩ := hs q hq
    have hq1F : q.1 ∈ 𝔉 := (mem_union.1 hq1').resolve_right hq1
    have hT'm := (mem_frand.1 hq2).1.subset_tri hT'
    have hTm : T ∈ (univ : Finset V).powersetCard 3 :=
      mem_powersetCard.2 ⟨subset_univ _, h𝔉0 _ hq1F T hT⟩
    have hE := hG.2.2.1 T' hT'm T hTm
    rw [succ_eq_card] at hE
    refine le_trans ?_ hE.le
    have := card_le_card_of_injOn Prod.snd (s := s.filter (fun p => p.1 ∉ R ∧ p.2 ∈ R))
      (t := ((cand (U k) j).filter
      (fun 𝓢 => T' ∈ 𝓢 ∧ swapT T' T 𝓢 ∈ 𝔉)).filter (fun a => ω a = true))
      (fun p hp => by
        obtain ⟨hp, h1, h2⟩ := mem_filter.1 hp
        obtain ⟨-, hp1, -, -, -, hT', -, -⟩ := hs p hp
        obtain ⟨hV, hω⟩ := mem_frand.1 h2
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_cand.2 hV, hT', ?_⟩, hω⟩
        rw [hrec' p hp]; exact (mem_union.1 hp1).resolve_right h1)
      (fun p hp q hq h => by
        have hp' := (mem_filter.1 hp).1
        have hq' := (mem_filter.1 hq).1
        exact Prod.ext (by rw [← hrec' p hp', ← hrec' q hq', h]) h)
    exact_mod_cast this
  -- random–random pairs
  have hRR : ((s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)).card : ℝ) ≤ 2 * ((U k).card : ℝ) ^ β := by
    rcases (s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)).eq_empty_or_nonempty with h0 | ⟨q, hq⟩
    · rw [h0, card_empty, Nat.cast_zero]; positivity
    obtain ⟨hq, hq1, hq2⟩ := mem_filter.1 hq
    obtain ⟨-, -, -, hne, hT, hT', -, -⟩ := hs q hq
    have hTm := (mem_frand.1 hq1).1.subset_tri hT
    have hT'm := (mem_frand.1 hq2).1.subset_tri hT'
    have hTT : T ≠ T' := by
      intro h
      apply hne
      rw [← hrec q hq, h]
      unfold swapT
      rw [sdiff_singleton_eq_erase, insert_erase (h ▸ hT)]
    have hE := hG.2.2.2 T hTm T' hT'm hTT
    have hceil : (⌈((U k).card : ℝ) ^ β⌉₊ : ℝ) ≤ 2 * ((U k).card : ℝ) ^ β := by
      have := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ ((U k).card : ℝ) ^ β by positivity)
      linarith
    refine le_trans ?_ hceil
    have := card_le_card_of_injOn Prod.fst (s := s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R))
      (t := ((cand (U k) j).filter
      (fun 𝓢 => T ∈ 𝓢 ∧ swapT T T' 𝓢 ∈ cand (U k) j)).filter
        (fun a => ω a = true ∧ ω (swapT T T' a) = true))
      (fun p hp => by
        obtain ⟨hp, h1, h2⟩ := mem_filter.1 hp
        obtain ⟨-, -, -, -, hT, -, -, -⟩ := hs p hp
        obtain ⟨hV1, hω1⟩ := mem_frand.1 h1
        obtain ⟨hV2, hω2⟩ := mem_frand.1 h2
        refine mem_filter.2 ⟨mem_filter.2 ⟨mem_cand.2 hV1, hT, ?_⟩, hω1, ?_⟩
        · rw [hrec p hp]; exact mem_cand.2 hV2
        · rw [hrec p hp]; exact hω2)
      (fun p hp q hq h => by
        have hp' := (mem_filter.1 hp).1
        have hq' := (mem_filter.1 hq).1
        exact Prod.ext h (by rw [← hrec p hp', ← hrec q hq', h]))
    have h2 : ((s.filter (fun p => p.1 ∈ R ∧ p.2 ∈ R)).card : ℝ) < ⌈((U k).card : ℝ) ^ β⌉₊ := by
      exact_mod_cast lt_of_le_of_lt this hE
    exact h2.le
  linarith

theorem ws2_union (hn : 1 ≤ (U k).card) {j : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    {𝔉 : Finset (Finset (Finset V))} (h𝔉0 : ∀ 𝓢 ∈ 𝔉, IsTriSys 𝓢)
    {ω : Finset (Finset V) → Bool} (hG : GoodR U k j β 𝔉 ω) (T T' : Finset V) (t : ℕ → ℕ)
    (Q : Finset (Finset V) × Finset (Finset V) → Prop) [DecidablePred Q]
    (hQ : ∀ p, Q p → p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧
      ∀ i < k, prof U k {T} p.1 i = t i) (X : ℝ)
    (hF : (((𝔉 ×ˢ 𝔉).filter Q).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ X) :
    ((((𝔉 ∪ frand (U k) j ω) ×ˢ (𝔉 ∪ frand (U k) j ω)).filter Q).card : ℝ) *
        ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      X + 6 * ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  classical
  set S := ((𝔉 ∪ frand (U k) j ω) ×ˢ (𝔉 ∪ frand (U k) j ω)).filter Q
  have e1 := card_filter_add_card_filter_not (s := S) (p := fun p => p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉)
  have hFF : (S.filter (fun p => p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉)).card ≤ ((𝔉 ×ˢ 𝔉).filter Q).card :=
    card_le_card fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      exact mem_filter.2 ⟨mem_product.2 h2, (mem_filter.1 h1).2⟩
  have hrest := rand_pairs hn hβ0 h𝔉0 hG T T' t
    (S.filter (fun p => ¬ (p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉))) (fun p hp => by
      obtain ⟨h1, h2⟩ := mem_filter.1 hp
      obtain ⟨h3, hq⟩ := mem_filter.1 h1
      obtain ⟨hp1, hp2⟩ := mem_product.1 h3
      obtain ⟨hne, hT, hT', heq, hprof⟩ := hQ p hq
      refine ⟨?_, hp1, hp2, hne, hT, hT', heq, hprof⟩
      by_contra hc
      push Not at hc
      exact h2 ⟨(mem_union.1 hp1).resolve_right hc.1, (mem_union.1 hp2).resolve_right hc.2⟩)
  have hS0 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := by positivity
  have hsum : (S.card : ℝ) = (S.filter (fun p => p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉)).card +
      (S.filter (fun p => ¬ (p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉))).card := by exact_mod_cast e1.symm
  have hFF' : ((S.filter (fun p => p.1 ∈ 𝔉 ∧ p.2 ∈ 𝔉)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ X :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hFF) hS0) hF
  rw [hsum, add_mul]
  linarith

/-- **Lemma 6.3, deterministic part.** -/
theorem good_ws (hn : 1 ≤ (U k).card) {j : ℕ} {β : ℝ} (hβ0 : 0 ≤ β)
    (𝔉 : Finset (Finset (Finset V)))
    (h𝔉 : IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) 𝔉)
    (ω : Finset (Finset V) → Bool) (hG : GoodR U k j β 𝔉 ω) :
    IsWellSpread U k j (7 * ((U k).card : ℝ) ^ β) (7 * ((U k).card : ℝ) ^ β)
      (𝔉 ∪ frand (U k) j ω) := by
  classical
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hb1 : (1 : ℝ) ≤ ((U k).card : ℝ) ^ β := Real.one_le_rpow hn1 hβ0
  have hPi : ∀ t : ℕ → ℕ, (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    fun t => prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro 𝓢 h𝓢
    rcases mem_union.1 h𝓢 with h | h
    · exact h𝔉.1 𝓢 h
    · exact (mem_frand.1 h).1.ws0
  · intro 𝓡 hR t
    refine (ws1_union hn hG 𝓡 hR t _ (fun 𝓢 h => h) _ (h𝔉.2.1 𝓡 hR t)).trans ?_
    have h0 : 0 ≤ ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - vj j 𝓡) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (hPi t)
    linarith
  · intro T T' t
    have h0 : 0 ≤ ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (hPi t)
    refine (ws2_union hn hβ0 (fun 𝓢 h => (h𝔉.1 𝓢 h).2.1) hG T T' t _ (fun p h => h) _
      (h𝔉.2.2.1 T T' t)).trans ?_
    linarith
  · intro hj4 T e he2 heT
    refine (ws3_union hG hj4 T e he2 heT _ (fun 𝓢 h => h) _
      (h𝔉.2.2.2.1 hj4 T e he2 heT)).trans ?_
    linarith
  · intro T t
    have h := ws1_union hn hG {T} (singleton_nonempty T) t _
      (fun 𝓢 h => ⟨singleton_subset_iff.2 h.1, h.2⟩) _ (h𝔉.2.2.2.2 T t)
    rw [vj_singleton] at h
    refine h.trans ?_
    have h0 : 0 ≤ ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 3) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
      mul_nonneg (mul_nonneg (by linarith) (pow_nonneg (by linarith) _)) (hPi t)
    linarith

end KSSS
