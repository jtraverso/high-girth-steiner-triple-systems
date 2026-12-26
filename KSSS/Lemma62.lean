/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma62a

/-!
# Lemma 6.2: absorber configurations are well-spread

`lemma_6_2`: let `V = U₀ ⊇ ⋯ ⊇ U_k` be a vortex with `n = |U_k| ≥ 1`, `N = |V|`, let `𝓑` be the
absorber triangles and `X₀ = V(H) ∖ X`, satisfying Ab2 with a bound `M` (Theorem 3.1) and, if
`k > 0`, `X₀ ∩ U₁ = ∅`. If `(|𝓑| + 1)^{2g} ≤ N^β` with `0 ≤ β ≤ 1`, then for every `4 ≤ j` the
family `𝔉_j^𝓑` is `(C, C n^β)`-well-spread with `C = 3 · 2^{C(g,3)} (k+1)^g (2^M + 2)`.

The parts: WS0 (`absConfig_ws0`), WS1 (`ws1_abs`), WS2 (`ws2_abs`), WS3 (`ws3_abs`), WS4
(`ws4_abs`); each is stated for an arbitrary finset of configurations with the defining property.
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

omit [Fintype V] in
theorem vj_singleton (j : ℕ) (T : Finset V) : vj j ({T} : Finset (Finset V)) = 3 := by
  simp [vj]

omit [Fintype V] in
/-- **WS0.** -/
theorem absConfig_ws0 {g j : ℕ} {𝓑 𝓢 : Finset (Finset V)} (h : IsAbsConfig g j 𝓑 𝓢) :
    𝓢.card + 2 = j ∧ IsTriSys 𝓢 ∧ IsLinear 𝓢 := by
  obtain ⟨hc, 𝓚, -, -, -, hE⟩ := h
  exact ⟨hc, fun T hT => hE.2.1 T (mem_union_left _ hT), fun T hT T' hT' hne =>
    hE.isLinear T (mem_union_left _ hT) T' (mem_union_left _ hT') hne⟩

/-- **WS1.** -/
theorem ws1_abs (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β)
    (𝓡 : Finset (Finset V)) (hR : 𝓡.Nonempty) (t : ℕ → ℕ) (s : Finset (Finset (Finset V)))
    (hs : ∀ 𝓢 ∈ s, IsAbsConfig g j 𝓑 𝓢 ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
        (cst g k * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by
  have hsub : s ⊆ setP U k g j 𝓑 𝓡 (fun _ => True) t := by
    intro 𝓢 h𝓢
    obtain ⟨⟨-, 𝓚, hKB, hW⟩, hRS, hprof⟩ := hs 𝓢 h𝓢
    exact mem_setP.2 ⟨⟨𝓚, hKB, trivial, hW⟩, hRS, hprof⟩
  have h := setP_final hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB 𝓡 hR (fun _ => True) t (j - vj j 𝓡)
    (fun 𝓚 𝓢 _ hW hRS => exp_le_vj hW.1 hW.2.2 hRS hR)
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub)
    (pow_nonneg (Nat.cast_nonneg _) _)) h

/-- **WS4** (and the bound (6.4) for the derived configurations). -/
theorem ws4_abs (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β) (hj : 4 ≤ j)
    (T : Finset V) (t : ℕ → ℕ) (s : Finset (Finset (Finset V)))
    (hs : ∀ 𝓢 ∈ s, IsAbsConfig g j 𝓑 𝓢 ∧ T ∈ 𝓢 ∧ ∀ i < k, prof U k {T} 𝓢 i = t i) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 ^ M + 2) *
        (cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by
  classical
  have hR1 : ({T} : Finset (Finset V)).Nonempty := singleton_nonempty T
  have hsub : s ⊆ setK U k g j {T} ∅ t ∪ setP U k g j 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) t := by
    intro 𝓢 h𝓢
    obtain ⟨⟨-, 𝓚, hKB, hW⟩, hT, hprof⟩ := hs 𝓢 h𝓢
    rcases 𝓚.eq_empty_or_nonempty with rfl | hK
    · exact mem_union_left _ (mem_setK.2 ⟨hW, singleton_subset_iff.2 hT, hprof⟩)
    · exact mem_union_right _ (mem_setP.2 ⟨⟨𝓚, hKB, hK, hW⟩, singleton_subset_iff.2 hT, hprof⟩)
  have hA := term_le hU hn g j {T} ∅ hR1 t (j - 3) (fun 𝓢 hW hRS => by
    have := exp_le_vj hW.1 hW.2.2 hRS hR1
    rwa [vj_singleton] at this)
  have hB' := setP_final hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB {T} hR1 (fun 𝓚 => 𝓚.Nonempty) t
    (j - 4) (fun 𝓚 𝓢 hK hW hRS => exp_le_four hW.1 hW.2.2 (singleton_subset_iff.1 hRS) hK hj)
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ ((U k).card : ℝ) := by linarith
  have hpow : ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4) ≤ ((U k).card : ℝ) ^ (j - 3) := by
    have h1 : ((U k).card : ℝ) ^ β ≤ ((U k).card : ℝ) := by
      calc ((U k).card : ℝ) ^ β ≤ ((U k).card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hn1 hβ1
        _ = ((U k).card : ℝ) := Real.rpow_one _
    calc ((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4)
        ≤ ((U k).card : ℝ) * ((U k).card : ℝ) ^ (j - 4) :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hn0 _)
      _ = ((U k).card : ℝ) ^ (j - 3) := by
          rw [← pow_succ']; congr 1; omega
  have hcard : (s.card : ℝ) ≤ ((setK U k g j {T} ∅ t).card : ℝ) +
      ((setP U k g j 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) t).card : ℝ) := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  have hS0 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := pow_nonneg hn0 _
  have hP0 : (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  have hc := cst_pos g k
  have hM0 : (0 : ℝ) ≤ 2 ^ M + 1 := by positivity
  calc (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ (((setK U k g j {T} ∅ t).card : ℝ) +
          ((setP U k g j 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) t).card : ℝ)) *
          ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := mul_le_mul_of_nonneg_right hcard hS0
    _ = ((setK U k g j {T} ∅ t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) +
          ((setP U k g j 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) t).card : ℝ) *
          ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := add_mul _ _ _
    _ ≤ cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i +
          (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
          (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
        add_le_add hA hB'
    _ = cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i +
          ((2 ^ M + 1) * (cst g k * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)) *
          (((U k).card : ℝ) ^ β * ((U k).card : ℝ) ^ (j - 4)) := by ring
    _ ≤ cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i +
          ((2 ^ M + 1) * (cst g k * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)) *
          ((U k).card : ℝ) ^ (j - 3) :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left hpow (mul_nonneg hM0 (mul_nonneg hc.le hP0)))
    _ = _ := by ring

/-- **WS3** (`j = 4`): at most `(2^M + 1) n^β c` configurations of `𝔉_4^𝓑` contain `T` and a
triangle of level `k` through `e ⊄ T` (the edge `e` is not used beyond `e ⊄ T`). -/
theorem ws3_abs (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β)
    (T e : Finset V) (he : ¬ e ⊆ T) (s : Finset (Finset (Finset V)))
    (hs : ∀ 𝓢 ∈ s, IsAbsConfig g 4 𝓑 𝓢 ∧ T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, lev U k T' = k ∧ e ⊆ T') :
    (s.card : ℝ) ≤ (2 ^ M + 1) * ((U k).card : ℝ) ^ β * cst g k := by
  classical
  have hR1 : ({T} : Finset (Finset V)).Nonempty := singleton_nonempty T
  have hsub : s ⊆ setP U k g 4 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) (fun _ => 0) := by
    intro 𝓢 h𝓢
    obtain ⟨⟨hc, 𝓚, hKB, hW⟩, hT, T', hT', hlev, heT'⟩ := hs 𝓢 h𝓢
    have hK : 𝓚.Nonempty := by
      rcases 𝓚.eq_empty_or_nonempty with rfl | hK
      · exfalso
        have := hW.2.2.1
        simp at this
      · exact hK
    refine mem_setP.2 ⟨⟨𝓚, hKB, hK, hW⟩, singleton_subset_iff.2 hT, fun i hi => ?_⟩
    have hne : T' ≠ T := fun h => he (h ▸ heT')
    have hsd : 𝓢 \ {T} = {T'} := by
      have hc1 : (𝓢 \ {T}).card = 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton]; omega
      obtain ⟨a, ha⟩ := card_eq_one.1 hc1
      have hmem : T' ∈ 𝓢 \ {T} := mem_sdiff.2 ⟨hT', by simpa using hne⟩
      rw [ha] at hmem ⊢
      rw [mem_singleton.1 hmem]
    show ((𝓢 \ {T}).filter (fun T => lev U k T = i)).card = 0
    rw [hsd, card_eq_zero, filter_eq_empty_iff]
    intro X hX
    rw [mem_singleton.1 hX, hlev]
    omega
  have h := setP_final hU hn g 4 M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB {T} hR1 (fun 𝓚 => 𝓚.Nonempty)
    (fun _ => 0) (4 - 4)
    (fun 𝓚 𝓢 hK hW hRS => exp_le_four hW.1 hW.2.2 (singleton_subset_iff.1 hRS) hK le_rfl)
  simp only [sum_const_zero, pow_zero, Nat.sub_self, prod_const_one, mul_one] at h
  exact le_trans (by exact_mod_cast card_le_card hsub) h

/-- **WS2.** -/
theorem ws2_abs (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β) (hj : 4 ≤ j)
    (T T' : Finset V) (t : ℕ → ℕ) (s : Finset (Finset (Finset V) × Finset (Finset V)))
    (hs : ∀ p ∈ s, IsAbsConfig g j 𝓑 p.1 ∧ IsAbsConfig g j 𝓑 p.2 ∧ p.1 ≠ p.2 ∧ T ∈ p.1 ∧
      T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧ ∀ i < k, prof U k {T} p.1 i = t i) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 * ((2 ^ M + 1) * ((U k).card : ℝ) ^ β) + 1) *
        (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by
  classical
  have hrec : ∀ p ∈ s, p.2 = insert T' (p.1 \ {T}) := by
    intro p hp
    obtain ⟨-, -, -, -, hT', heq, -⟩ := hs p hp
    rw [heq, sdiff_singleton_eq_erase, insert_erase hT']
  have hrec' : ∀ p ∈ s, p.1 = insert T (p.2 \ {T'}) := by
    intro p hp
    obtain ⟨-, -, -, hT, -, heq, -⟩ := hs p hp
    rw [← heq, sdiff_singleton_eq_erase, insert_erase hT]
  set Q1 : Finset (Finset V) × Finset (Finset V) → Prop :=
    fun p => ∃ 𝓚 ⊆ 𝓑, 𝓚.Nonempty ∧ Wit g j p.1 𝓚
  set Q2 : Finset (Finset V) × Finset (Finset V) → Prop :=
    fun p => ∃ 𝓚 ⊆ 𝓑, 𝓚.Nonempty ∧ Wit g j p.2 𝓚
  set A1 := s.filter Q1
  set A2 := (s.filter (fun p => ¬ Q1 p)).filter Q2
  set A3 := (s.filter (fun p => ¬ Q1 p)).filter (fun p => ¬ Q2 p)
  have hsplit : (s.card : ℝ) ≤ A1.card + A2.card + A3.card := by
    have hcov : s ⊆ A1 ∪ A2 ∪ A3 := by
      intro p hp
      by_cases h1 : Q1 p
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨hp, h1⟩))
      · by_cases h2 : Q2 p
        · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hp, h1⟩, h2⟩))
        · exact mem_union_right _ (mem_filter.2 ⟨mem_filter.2 ⟨hp, h1⟩, h2⟩)
    have c1 := card_le_card hcov
    have c2 := card_union_le (A1 ∪ A2) A3
    have c3 := card_union_le A1 A2
    have : s.card ≤ A1.card + A2.card + A3.card := by omega
    exact_mod_cast this
  have hR1 : ({T} : Finset (Finset V)).Nonempty := singleton_nonempty T
  have hR2 : ({T'} : Finset (Finset V)).Nonempty := singleton_nonempty T'
  -- `A1`: `p.1` is derived
  have hA1 : A1.card ≤ (setP U k g j 𝓑 {T} (fun 𝓚 => 𝓚.Nonempty) t).card := by
    refine card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, hQ⟩ := mem_filter.1 hp
      obtain ⟨-, -, -, hT, -, -, hprof⟩ := hs p hp
      exact mem_setP.2 ⟨hQ, singleton_subset_iff.2 hT, hprof⟩
    · have hp' := (mem_filter.1 hp).1
      have hq' := (mem_filter.1 hq).1
      exact Prod.ext h (by rw [hrec p hp', hrec q hq', h])
  -- `A2`: `p.2` is derived
  have hA2 : A2.card ≤ (setP U k g j 𝓑 {T'} (fun 𝓚 => 𝓚.Nonempty) t).card := by
    refine card_le_card_of_injOn Prod.snd (fun p hp => ?_) (fun p hp q hq h => ?_)
    · obtain ⟨hp, hQ⟩ := mem_filter.1 hp
      obtain ⟨-, -, -, -, hT', heq, hprof⟩ := hs p (mem_filter.1 hp).1
      refine mem_setP.2 ⟨hQ, singleton_subset_iff.2 hT', fun i hi => ?_⟩
      have := hprof i hi
      unfold prof at this ⊢
      rwa [← heq]
    · have hp' := (mem_filter.1 (mem_filter.1 hp).1).1
      have hq' := (mem_filter.1 (mem_filter.1 hq).1).1
      exact Prod.ext (by rw [hrec' p hp', hrec' q hq', h]) h
  -- `A3`: both are Erdős `j`-configurations
  have hErd : ∀ p ∈ A3, IsErdos j p.1 ∧ IsErdos j p.2 ∧ j ≤ g := by
    intro p hp
    obtain ⟨hp1, hQ2⟩ := mem_filter.1 hp
    obtain ⟨hp, hQ1⟩ := mem_filter.1 hp1
    obtain ⟨⟨-, 𝓚, hKB, hW⟩, ⟨-, 𝓚', hKB', hW'⟩, -⟩ := hs p hp
    have h𝓚 : 𝓚 = ∅ := by
      rcases 𝓚.eq_empty_or_nonempty with h | h
      · exact h
      · exact absurd ⟨𝓚, hKB, h, hW⟩ hQ1
    have h𝓚' : 𝓚' = ∅ := by
      rcases 𝓚'.eq_empty_or_nonempty with h | h
      · exact h
      · exact absurd ⟨𝓚', hKB', h, hW'⟩ hQ2
    subst h𝓚 h𝓚'
    have h1 := hW.2.2
    have h2 := hW'.2.2
    have h3 := hW.2.1
    simp only [card_empty, add_zero, union_empty] at h1 h2 h3
    exact ⟨h1, h2, h3⟩
  have hA3sub : A3 ⊆ s := (filter_subset _ _).trans (filter_subset _ _)
  have hinj3 : Set.InjOn Prod.fst (A3 : Set (Finset (Finset V) × Finset (Finset V))) := by
    intro p hp q hq h
    exact Prod.ext h (by rw [hrec p (hA3sub hp), hrec q (hA3sub hq), h])
  set s3 := A3.image Prod.fst
  have hs3c : s3.card = A3.card := card_image_of_injOn hinj3
  have hTT : ∀ p ∈ A3, T ≠ T' ∧ 4 ≤ (T ∪ T').card ∧ T ∪ T' ⊆ vset p.1 := by
    intro p hp
    obtain ⟨hE1, hE2, -⟩ := hErd p hp
    obtain ⟨-, -, hne, hT, hT', heq, -⟩ := hs p (hA3sub hp)
    have hTne : T ≠ T' := by
      intro h
      subst h
      apply hne
      calc p.1 = insert T (p.1 \ {T}) := by rw [sdiff_singleton_eq_erase, insert_erase hT]
        _ = insert T (p.2 \ {T}) := by rw [heq]
        _ = p.2 := by rw [sdiff_singleton_eq_erase, insert_erase hT']
    have hc1 := hE1.2.1 T hT
    have hc2 := hE2.2.1 T' hT'
    refine ⟨hTne, ?_, ?_⟩
    · by_contra hlt
      push Not at hlt
      have h1 : T = T ∪ T' := eq_of_subset_of_card_le subset_union_left (by omega)
      have h2 : T' = T ∪ T' := eq_of_subset_of_card_le subset_union_right (by omega)
      exact hTne (h1.trans h2.symm)
    · refine union_subset (subset_vset hT) ?_
      have h1 : T' ⊆ vset p.2 := subset_vset hT'
      rw [← hE2.vset_erase T', ← sdiff_singleton_eq_erase, ← heq] at h1
      exact h1.trans (vset_mono sdiff_subset)
  have hs3 : ∀ 𝓔 ∈ s3, IsErdos j 𝓔 ∧ T ∪ T' ⊆ vset 𝓔 := by
    intro 𝓔 h𝓔
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h𝓔
    exact ⟨(hErd p hp).1, (hTT p hp).2.2⟩
  have hpre3 : ∀ 𝓔 ∈ s3, ∀ i < k, ((vset 𝓔 \ (T ∪ T')).filter
      (fun w => levV U k w ≤ i)).card ≤ ∑ l ∈ range (i + 1), t l := by
    intro 𝓔 h𝓔 i hi
    obtain ⟨p, hp, rfl⟩ := mem_image.1 h𝓔
    obtain ⟨hE1, -, -⟩ := hErd p hp
    obtain ⟨-, h4, hsub⟩ := hTT p hp
    obtain ⟨-, -, -, -, -, -, hprof⟩ := hs p (hA3sub hp)
    set Wi := (vset p.1 \ (T ∪ T')).filter (fun w => levV U k w ≤ i)
    have hWsub : Wi ⊆ vset p.1 := (filter_subset _ _).trans sdiff_subset
    have hWc : Wi.card + 2 ≤ j := by
      have h1 : Wi.card ≤ (vset p.1 \ (T ∪ T')).card := card_le_card (filter_subset _ _)
      rw [card_sdiff_of_subset hsub, hE1.2.2.2.1] at h1
      have := card_le_card hsub
      rw [hE1.2.2.2.1] at this
      omega
    have h1 := hE1.card_touch' hWsub hWc
    have hA : vset ({T} : Finset (Finset V)) ⊆ T ∪ T' :=
      vset_subset_iff.2 fun X hX => by rw [mem_singleton.1 hX]; exact subset_union_left
    have h2 : (p.1.filter (fun X => ∃ v ∈ Wi, v ∈ X)).card ≤
        ((p.1 \ {T}).filter (fun X => lev U k X ≤ i)).card :=
      card_le_card (touch_subset (U := U) (k := k) p.1 {T} (T ∪ T') hA i)
    have h3 : ((p.1 \ {T}).filter (fun X => lev U k X ≤ i)).card = ∑ l ∈ range (i + 1), t l := by
      rw [card_filter_le_eq_sum]
      exact sum_congr rfl fun l hl => hprof l (by have := mem_range.1 hl; omega)
    omega
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hn0 : (0 : ℝ) ≤ ((U k).card : ℝ) := by linarith
  have hS0 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := pow_nonneg hn0 _
  have hX := cstX_nonneg g k (j - 4) U t
  have hB3 : (A3.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
    rcases A3.eq_empty_or_nonempty with h0 | ⟨p, hp⟩
    · rw [h0, card_empty, Nat.cast_zero, zero_mul]; exact hX
    have h := card_level_gen hU hn j (T ∪ T') s3 hs3 t hpre3
    rw [hs3c] at h
    refine h.trans ?_
    have hc := cst_mono (k := k) (hErd p hp).2.2
    have hp4 : ((U k).card : ℝ) ^ (j - (T ∪ T').card) ≤ ((U k).card : ℝ) ^ (j - 4) :=
      pow_le_pow_right₀ hn1 (by have := (hTT p hp).2.1; omega)
    have hP0 : (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
      prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
    exact mul_le_mul_of_nonneg_right (mul_le_mul hc hp4 (pow_nonneg hn0 _) (cst_pos g k).le) hP0
  have hB1 := setP_final hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB {T} hR1 (fun 𝓚 => 𝓚.Nonempty) t
    (j - 4) (fun 𝓚 𝓢 hK hW hRS => exp_le_four hW.1 hW.2.2 (singleton_subset_iff.1 hRS) hK hj)
  have hB2 := setP_final hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB {T'} hR2 (fun 𝓚 => 𝓚.Nonempty) t
    (j - 4) (fun 𝓚 𝓢 hK hW hRS => exp_le_four hW.1 hW.2.2 (singleton_subset_iff.1 hRS) hK hj)
  have h1' : (A1.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
        (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA1) hS0) hB1
  have h2' : (A2.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
        (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hA2) hS0) hB2
  calc (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ ((A1.card : ℝ) + A2.card + A3.card) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) :=
        mul_le_mul_of_nonneg_right hsplit hS0
    _ = (A1.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) +
        (A2.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) +
        (A3.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := by ring
    _ ≤ _ := by
        have := add_le_add (add_le_add h1' h2') hB3
        refine this.trans (le_of_eq ?_)
        ring

open Classical in
/-- **Lemma 6.2** (Kwan–Sah–Sawhney–Simkin): the family `𝔉_j^𝓑` of configurations completed to
Erdős configurations by absorber triangles is `(C, C n^β)`-well-spread, with
`C = 3 · 2^{C(g,3)} (k+1)^g (2^M + 2)`. -/
theorem lemma_6_2 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V)
    (hAb2 : ∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
      ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
        ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
          (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β) (j : ℕ) (hj : 4 ≤ j) :
    IsWellSpread U k j (3 * 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g * (2 ^ M + 2))
      (3 * 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g * (2 ^ M + 2) * ((U k).card : ℝ) ^ β)
      (univ.filter (IsAbsConfig g j 𝓑)) := by
  have hAb : AbHyp g M 𝓑 X₀ := hAb2
  have hC : (3 * 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g * (2 ^ M + 2) : ℝ) =
      3 * (2 ^ M + 2) * cst g k := by unfold cst; ring
  rw [hC]
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hnb : (1 : ℝ) ≤ ((U k).card : ℝ) ^ β := Real.one_le_rpow hn1 hβ0
  have hc := cst_pos g k
  have hM0 : (0 : ℝ) ≤ 2 ^ M := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro 𝓢 h𝓢
    exact absConfig_ws0 (mem_filter.1 h𝓢).2
  · intro 𝓡 hR t
    refine (ws1_abs hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB 𝓡 hR t _ fun 𝓢 h𝓢 => ?_).trans ?_
    · obtain ⟨h1, hRS, hprof⟩ := mem_filter.1 h𝓢
      exact ⟨(mem_filter.1 h1).2, hRS, hprof⟩
    have hX := cstX_nonneg g k (j - vj j 𝓡) U t
    have hY : 0 ≤ ((U k).card : ℝ) ^ β *
        (cst g k * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
      mul_nonneg (by linarith) hX
    calc (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
          (cst g k * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)
        = (2 ^ M + 1) * (((U k).card : ℝ) ^ β *
          (cst g k * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)) := by
          ring
      _ ≤ (3 * (2 ^ M + 2)) * (((U k).card : ℝ) ^ β *
          (cst g k * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)) :=
          mul_le_mul_of_nonneg_right (by linarith) hY
      _ = _ := by ring
  · intro T T' t
    refine (ws2_abs hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB hj T T' t _ fun p hp => ?_).trans ?_
    · obtain ⟨h1, hne, hT, hT', heq, hprof⟩ := mem_filter.1 hp
      obtain ⟨hp1, hp2⟩ := mem_product.1 h1
      exact ⟨(mem_filter.1 hp1).2, (mem_filter.1 hp2).2, hne, hT, hT', heq, hprof⟩
    have hX := cstX_nonneg g k (j - 4) U t
    have hcoef : 2 * ((2 ^ M + 1) * ((U k).card : ℝ) ^ β) + 1 ≤
        3 * (2 ^ M + 2) * ((U k).card : ℝ) ^ β := by nlinarith
    calc (2 * ((2 ^ M + 1) * ((U k).card : ℝ) ^ β) + 1) *
          (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)
        ≤ (3 * (2 ^ M + 2) * ((U k).card : ℝ) ^ β) *
          (cst g k * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
          mul_le_mul_of_nonneg_right hcoef hX
      _ = _ := by ring
  · intro hj4 T e _ he
    subst hj4
    refine (ws3_abs hU hn g M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB T e he _ fun 𝓢 h𝓢 => ?_).trans ?_
    · obtain ⟨h1, hT, hex⟩ := mem_filter.1 h𝓢
      exact ⟨(mem_filter.1 h1).2, hT, hex⟩
    have hY : 0 ≤ ((U k).card : ℝ) ^ β * cst g k := mul_nonneg (by linarith) hc.le
    calc (2 ^ M + 1) * ((U k).card : ℝ) ^ β * cst g k
        = (2 ^ M + 1) * (((U k).card : ℝ) ^ β * cst g k) := by ring
      _ ≤ (3 * (2 ^ M + 2)) * (((U k).card : ℝ) ^ β * cst g k) :=
          mul_le_mul_of_nonneg_right (by linarith) hY
      _ = _ := by ring
  · intro T t
    refine (ws4_abs hU hn g j M 𝓑 X₀ hAb hX₀ β hβ0 hβ1 hB hj T t _ fun 𝓢 h𝓢 => ?_).trans ?_
    · obtain ⟨h1, hT, hprof⟩ := mem_filter.1 h𝓢
      exact ⟨(mem_filter.1 h1).2, hT, hprof⟩
    have hX := cstX_nonneg g k (j - 3) U t
    calc (2 ^ M + 2) *
          (cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)
        ≤ (3 * (2 ^ M + 2)) *
          (cst g k * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :=
          mul_le_mul_of_nonneg_right (by linarith) hX
      _ = _ := by ring

end KSSS
