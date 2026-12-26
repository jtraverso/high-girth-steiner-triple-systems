/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Fan

/-!
# Lemma 7.6 (3) and (4)

`ℭ^{(3)}_{e,e',j}`: for `𝓢 ∈ 𝔉_j` containing a triangle through `e'` and `T ∈ 𝓢 ∩ 𝒩_e(U_k)`, a copy
of `𝓢 ∖ {T}`; `ℭ^{(4)}` takes a copy of `𝓢`. Data with `e' ⊆ T` force `T = e ∪ e'` and are
counted by Lemma 7.1(1) with `𝓠 = {T}`; the others are summed over the triangle `T'' ∋ e'` of
`𝓢 ∖ {T}` (total weight `Σ_{T'' ⊇ e'} π_{T''} ≤ (k+1) w`), then over `T ∈ 𝒩_e(U_k)`, with
Lemma 7.1(1) for `𝓠 = {T, T''}` (`j ≥ 5`) or WS3 (`j = 4`).
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- The multiset `ℭ^{(3)}_{e,e',j}`: for every `𝓢 ∈ 𝔉_j` such that `e'` lies in a triangle of
`𝓢`, and every `T ∈ 𝓢 ∩ 𝒩_e(U_k)`, one copy of `𝓕 = 𝓢 ∖ {T}` (data `(𝓢, T)`). -/
def C3 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e e' : Finset V)
    (𝓕 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ fan e (U k)).filter (fun d => (d.2 ∈ d.1 ∧ ∃ T'' ∈ d.1, e' ⊆ T'') ∧
    d.1 \ {d.2} = 𝓕)).card

/-- The multiset `ℭ^{(4)}_{e,e',j}`: as `ℭ^{(3)}`, with a copy of `𝓢` instead of `𝓢 ∖ {T}`. -/
def C4 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e e' : Finset V)
    (𝓕 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ fan e (U k)).filter (fun d => (d.2 ∈ d.1 ∧ ∃ T'' ∈ d.1, e' ⊆ T'') ∧ d.1 = 𝓕)).card

/-- For fixed `T''`: `Σ_{(𝓢,T)} Π_{𝓢 ∖ {T, T''}} π ≤ 2^j (j+1)^k z w^{j−4}`. -/
theorem c3_inner (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k) (T'' : Finset V) (D : Finset (Finset (Finset V) × Finset V))
    (hD : ∀ d ∈ D, d.1 ∈ 𝔉 ∧ d.2 ∈ fan e (U k) ∧ d.2 ∈ d.1 ∧ T'' ∈ d.1 ∧ T'' ≠ d.2) :
    ∑ d ∈ D, ∏ T ∈ d.1 \ {d.2, T''}, piLev U k w T ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hC : (1 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (j - 4) := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ w ^ (j - 4) := one_le_pow₀ hw
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (j - 4) := by gcongr
  rcases Nat.eq_or_lt_of_le hj with hj4 | hj5
  · -- `j = 4`: `𝓢 = {T, T''}`, WS3 at `T''` and `e`
    subst hj4
    rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
    · rw [hD0, sum_empty]; positivity
    have hφ : ∀ d ∈ D, d.1 \ {d.2, T''} = ∅ := by
      intro d hd
      obtain ⟨hE, -, hT, hT'', hne⟩ := hD d hd
      rw [sdiff_eq_empty_iff_subset]
      have h1 := card_le_card (insert_subset hT (singleton_subset_iff.2 hT''))
      rw [card_pair (Ne.symm hne)] at h1
      exact (eq_of_subset_of_card_le (insert_subset hT (singleton_subset_iff.2 hT''))
        (by rw [card_pair (Ne.symm hne)]; have := (h.1 _ hE).1; omega)).symm.subset
    rw [sum_congr rfl fun d hd => by rw [hφ d hd, prod_empty], sum_const, nsmul_eq_mul, mul_one]
    have heT : ¬ e ⊆ T'' := by
      intro heT
      obtain ⟨hE, hTf, hT, hT'', hne⟩ := hD d0 hd0
      have hlin := (h.1 _ hE).2.2 d0.2 hT T'' hT'' (Ne.symm hne)
      have := card_le_card (subset_inter (fan_spec he hTf).2.1 heT)
      omega
    have hinj : Set.InjOn (fun d : Finset (Finset V) × Finset V => d.1) (D : Set _) := by
      intro d hd d' hd' hdd
      try simp only at hdd
      refine Prod.ext hdd ?_
      obtain ⟨-, -, -, -, hne⟩ := hD d hd
      obtain ⟨-, -, hT', -, hne'⟩ := hD d' hd'
      by_contra hne2
      have : d'.2 ∈ d.1 \ {d.2, T''} := mem_sdiff.2 ⟨hdd ▸ hT', fun h3 =>
        (mem_insert.1 h3).elim (fun h4 => hne2 h4.symm) fun h4 => hne' (mem_singleton.1 h4).symm⟩
      rw [hφ d hd] at this
      exact notMem_empty _ this
    have hcount : (D.card : ℝ) ≤ z := by
      refine le_trans ?_ (h.2.2.2.1 rfl T'' e he heT)
      have := card_le_card_of_injOn (fun d : Finset (Finset V) × Finset V => d.1)
        (t := 𝔉.filter (fun S => T'' ∈ S ∧ ∃ T' ∈ S, lev U k T' = k ∧ e ⊆ T'))
        (fun d hd => by
          obtain ⟨hE, hTf, hT, hT'', -⟩ := hD d hd
          exact mem_filter.2 ⟨hE, hT'', d.2, hT, lev_eq_k (fan_subset_U he heU hTf),
            (fan_spec he hTf).2.1⟩) hinj
      exact_mod_cast this
    calc (D.card : ℝ) ≤ z := hcount
      _ = 1 * z := (one_mul z).symm
      _ ≤ 2 ^ 4 * ((4 : ℝ) + 1) ^ k * w ^ (4 - 4) * z := by
          refine mul_le_mul_of_nonneg_right ?_ hz
          exact_mod_cast hC
      _ = _ := by push_cast; ring
  · -- `j ≥ 5`: fibers over `T ∈ 𝒩_e(U_k)`, Lemma 7.1(1) with `𝓠 = {T, T''}`
    refine sum_le_of_fiber hn D (fun d => d.2) (fan e (U k))
      (by exact_mod_cast card_fan_le e (U k)) (fun d hd => (hD d hd).2.1) _ (by positivity)
      fun T _ => ?_
    rcases (D.filter (fun d => d.2 = T)).eq_empty_or_nonempty with hF0 | ⟨d1, hd1⟩
    · rw [hF0, sum_empty, zero_mul]; positivity
    obtain ⟨hd1D, hd1T⟩ := mem_filter.1 hd1
    obtain ⟨-, -, -, -, hne1⟩ := hD d1 hd1D
    rw [hd1T] at hne1
    have hQc : ({T, T''} : Finset (Finset V)).card = 2 := card_pair (Ne.symm hne1)
    have hvj : vj j {T, T''} = 5 := by rw [vj_mid (by omega) (by omega), hQc]
    have hmain := sum_data_A1 hU hn hw0 hz h (D.filter (fun d => d.2 = T)) (fun d => d.1)
      (fun d => d.1 \ {d.2, T''}) (insert_nonempty T {T''}) (j - 4) ?_ ?_
    · rw [hvj, show 5 + (j - 4) = j + 1 by omega, pow_succ] at hmain
      have hpos : (0 : ℝ) < ((U k).card : ℝ) ^ j := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      calc (∑ d ∈ D.filter (fun d => d.2 = T), ∏ T' ∈ d.1 \ {d.2, T''}, piLev U k w T') *
            ((U k).card : ℝ) * ((U k).card : ℝ) ^ j
          = (∑ d ∈ D.filter (fun d => d.2 = T), ∏ T' ∈ d.1 \ {d.2, T''}, piLev U k w T') *
            (((U k).card : ℝ) ^ j * ((U k).card : ℝ)) := by ring
        _ ≤ _ := hmain
    · intro d hd d' hd' h1 _
      exact Prod.ext h1 ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm)
    · intro d hd
      beta_reduce
      obtain ⟨hdD, hdT⟩ := mem_filter.1 hd
      obtain ⟨hE, -, hT, hT'', hne⟩ := hD d hdD
      rw [hdT] at hT hne ⊢
      refine ⟨hE, insert_subset hT (singleton_subset_iff.2 hT''), subset_rfl, ?_, ?_⟩
      · rw [card_sdiff_of_subset (insert_subset hT (singleton_subset_iff.2 hT'')),
          card_pair (Ne.symm hne)]
        have := (h.1 _ hE).1
        omega
      · intro x hx; simp at hx

/-- `Σ_{(𝓢,T)} Π_{𝓢 ∖ {T}} π ≤ (k+2) 2^j (j+1)^k z w^{j−3}`. -/
theorem c3_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e e' : Finset V} (he : e.card = 2)
    (he' : e'.card = 2) (hee : e ≠ e') (heU : e ⊆ U k) (D : Finset (Finset (Finset V) × Finset V))
    (hD : ∀ d ∈ D, d.1 ∈ 𝔉 ∧ d.2 ∈ fan e (U k) ∧ d.2 ∈ d.1 ∧ ∃ T'' ∈ d.1, e' ⊆ T'') :
    ∑ d ∈ D, ∏ T ∈ d.1 \ {d.2}, piLev U k w T ≤
      ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3)) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hP : ∀ d : Finset (Finset V) × Finset V, 0 ≤ ∏ T ∈ d.1 \ {d.2}, piLev U k w T := fun d =>
    prod_nonneg fun T _ => piLev_nonneg hw0 T
  rw [← sum_filter_add_sum_filter_not D (fun d : Finset (Finset V) × Finset V => e' ⊆ d.2)]
  have hB0 : 0 ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3) := by positivity
  -- Part 1: `e' ⊆ T`, so `T = e ∪ e'`
  have hpart1 : ∑ d ∈ D.filter (fun d => e' ⊆ d.2), ∏ T ∈ d.1 \ {d.2}, piLev U k w T ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3) := by
    have hT0 : ∀ d ∈ D.filter (fun d => e' ⊆ d.2), d.2 = e ∪ e' := by
      intro d hd
      obtain ⟨hdD, he'd⟩ := mem_filter.1 hd
      obtain ⟨-, hTf, -, -⟩ := hD d hdD
      obtain ⟨hc3, hed, -⟩ := fan_spec he hTf
      have hint : (e ∩ e').card ≤ 1 := by
        by_contra hc
        have h2 : (e ∩ e').card = 2 := le_antisymm
          ((card_le_card inter_subset_left).trans he.le) (by omega)
        have h3 : e ∩ e' = e := eq_of_subset_of_card_le inter_subset_left (by omega)
        have h4 : e ∩ e' = e' := eq_of_subset_of_card_le inter_subset_right (by omega)
        exact hee (h3.symm.trans h4)
      have hu := card_union_add_card_inter e e'
      exact (eq_of_subset_of_card_le (union_subset hed he'd) (by omega)).symm
    have hmain := sum_data_A1 hU hn hw0 hz h (D.filter (fun d => e' ⊆ d.2)) (fun d => d.1)
      (fun d => d.1 \ {d.2}) (singleton_nonempty (e ∪ e')) (j - 3) ?_ ?_
    · have hv : vj j ({e ∪ e'} : Finset (Finset V)) = 3 := by unfold vj; simp
      rw [hv, show 3 + (j - 3) = j by omega] at hmain
      exact le_of_mul_le_mul_right hmain (by positivity)
    · intro d hd d' hd' h1 _
      exact Prod.ext h1 ((hT0 d hd).trans (hT0 d' hd').symm)
    · intro d hd
      beta_reduce
      obtain ⟨hE, -, hT, -⟩ := hD d (mem_filter.1 hd).1
      have h0 := hT0 d hd
      rw [h0] at hT ⊢
      refine ⟨hE, singleton_subset_iff.2 hT, subset_rfl, ?_, ?_⟩
      · rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton]
        have := (h.1 _ hE).1
        omega
      · intro x hx; simp at hx
  -- Part 2: `e'` lies in another triangle `T''` of `𝓢`
  set TT' := univ.filter (fun T'' : Finset V => T''.card = 3 ∧ e' ⊆ T'') with hTT'
  have hpart2 : ∑ d ∈ D.filter (fun d => ¬ e' ⊆ d.2), ∏ T ∈ d.1 \ {d.2}, piLev U k w T ≤
      ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3)) := by
    calc ∑ d ∈ D.filter (fun d => ¬ e' ⊆ d.2), ∏ T ∈ d.1 \ {d.2}, piLev U k w T
        ≤ ∑ d ∈ D.filter (fun d => ¬ e' ⊆ d.2), ∑ T'' ∈ TT'.filter (fun T'' => T'' ∈ d.1 ∧
            T'' ≠ d.2), piLev U k w T'' * ∏ T ∈ d.1 \ {d.2, T''}, piLev U k w T := by
          refine sum_le_sum fun d hd => ?_
          obtain ⟨hdD, he'd⟩ := mem_filter.1 hd
          obtain ⟨hE, -, hT, T'', hT'', he'T''⟩ := hD d hdD
          have hne : T'' ≠ d.2 := fun h' => he'd (h' ▸ he'T'')
          have hmem : T'' ∈ TT'.filter (fun T'' => T'' ∈ d.1 ∧ T'' ≠ d.2) :=
            mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (h.1 _ hE).2.1 T'' hT'', he'T''⟩, hT'', hne⟩
          refine le_trans (le_of_eq ?_) (single_le_sum (f := fun T'' => piLev U k w T'' *
            ∏ T ∈ d.1 \ {d.2, T''}, piLev U k w T) (fun T'' _ => mul_nonneg (piLev_nonneg hw0 _)
              (prod_nonneg fun T _ => piLev_nonneg hw0 T)) hmem)
          have hins : d.1 \ {d.2} = insert T'' (d.1 \ {d.2, T''}) := by
            ext x
            simp only [mem_sdiff, mem_insert, mem_singleton]
            constructor
            · rintro ⟨h1, h2⟩
              by_cases hx : x = T''
              · exact Or.inl hx
              · exact Or.inr ⟨h1, fun h3 => h3.elim h2 hx⟩
            · rintro (rfl | ⟨h1, h2⟩)
              · exact ⟨hT'', hne⟩
              · exact ⟨h1, fun h3 => h2 (Or.inl h3)⟩
          rw [hins, prod_insert (fun h' => (mem_sdiff.1 h').2 (mem_insert_of_mem
            (mem_singleton_self _)))]
      _ = ∑ T'' ∈ TT', piLev U k w T'' * ∑ d ∈ (D.filter (fun d => ¬ e' ⊆ d.2)).filter
            (fun d => T'' ∈ d.1 ∧ T'' ≠ d.2), ∏ T ∈ d.1 \ {d.2, T''}, piLev U k w T := by
          rw [sum_comm' (t' := TT') (s' := fun T'' => (D.filter (fun d => ¬ e' ⊆ d.2)).filter
            (fun d => T'' ∈ d.1 ∧ T'' ≠ d.2))]
          · refine sum_congr rfl fun T'' _ => by rw [mul_sum]
          · intro d T''
            simp only [mem_filter]
            tauto
      _ ≤ ∑ T'' ∈ TT', piLev U k w T'' * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4)) := by
          refine sum_le_sum fun T'' _ => mul_le_mul_of_nonneg_left ?_ (piLev_nonneg hw0 _)
          refine c3_inner hU hn hw hz h hj he heU T'' _ fun d hd => ?_
          obtain ⟨hd1, hT1, hne1⟩ := mem_filter.1 hd
          obtain ⟨hE, hTf, hT, -⟩ := hD d (mem_filter.1 hd1).1
          exact ⟨hE, hTf, hT, hT1, hne1⟩
      _ = (∑ T'' ∈ TT', piLev U k w T'') * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4)) := by
          rw [sum_mul]
      _ ≤ (((k : ℝ) + 1) * w) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4)) :=
          mul_le_mul_of_nonneg_right (sum_tri_edge_piLev_le hU hn hw0 e' he') (by positivity)
      _ = ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4 + 1)) := by ring
      _ = ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3)) := by
          rw [show j - 4 + 1 = j - 3 by omega]
  calc _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3) +
        ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3)) := add_le_add hpart1 hpart2
    _ = ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3)) := by ring

/-- **Lemma 7.6(3)** (Kwan–Sah–Sawhney–Simkin): for `𝔉_j` `(y, z)`-well-spread (`4 ≤ j ≤ g`),
`w ≥ 1` and distinct edges `e, e' ⊆ U_k`, `ψ(ℭ^{(3)}_{e,e',j}) = O(z w^{g−1})`; explicitly
`≤ (k+2) 2^j (j+1)^k z w^{g−1}`. -/
theorem lemma_7_6_three (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {g : ℕ} (hj : 4 ≤ j) (hjg : j ≤ g)
    {e e' : Finset V} (he : e.card = 2) (he' : e'.card = 2) (hee : e ≠ e') (heU : e ⊆ U k) :
    psi (C3 U k 𝔉 e e') (piLev U k w) ∅ ≤
      ((k : ℝ) + 2) * 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1) := by
  unfold C3
  rw [psi_count_fun]
  simp only [sdiff_empty]
  refine (c3_bound hU hn hw hz h hj he he' hee heU _ fun d hd => ?_).trans ?_
  · obtain ⟨hd1, ⟨h1, h2⟩, -⟩ := mem_filter.1 hd
    exact ⟨(mem_product.1 hd1).1, (mem_product.1 hd1).2, h1, h2⟩
  · have h3 : w ^ (j - 3) ≤ w ^ (g - 1) := pow_le_pow_right₀ hw (by omega)
    have : 0 ≤ ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by positivity
    calc ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3))
        = ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) * w ^ (j - 3) := by ring
      _ ≤ ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) * w ^ (g - 1) :=
          mul_le_mul_of_nonneg_left h3 this
      _ = _ := by ring

/-- `ψ(ℭ^{(4)}) · n = w ψ(ℭ^{(3)})`. -/
theorem psi_C4_eq (hn : 1 ≤ (U k).card) (w : ℝ) {e e' : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k) :
    psi (C4 U k 𝔉 e e') (piLev U k w) ∅ * (U k).card = w * psi (C3 U k 𝔉 e e') (piLev U k w) ∅ := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : ((U k).card : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (U k).card).ne'
  unfold C3 C4
  rw [psi_count_fun, psi_count_fun, sum_mul, mul_sum]
  simp only [empty_subset, and_true, sdiff_empty]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd1, hT, -⟩ := mem_filter.1 hd
  have hTU := fan_subset_U he heU (mem_product.1 hd1).2
  rw [← mul_prod_erase d.1 (piLev U k w) hT, sdiff_singleton_eq_erase]
  have hlev : piLev U k w d.2 = w / (U k).card := by unfold piLev; rw [lev_eq_k hTU]
  rw [hlev, mul_comm (w / _) _, mul_assoc, div_mul_cancel₀ _ hn0, mul_comm]

/-- **Lemma 7.6(4)**: `ψ(ℭ^{(4)}_{e,e',j}) = O(z w^g / n)`; explicitly
`ψ · n ≤ (k+2) 2^j (j+1)^k z w^g`. -/
theorem lemma_7_6_four (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {g : ℕ} (hj : 4 ≤ j) (hjg : j ≤ g)
    {e e' : Finset V} (he : e.card = 2) (he' : e'.card = 2) (hee : e ≠ e') (heU : e ⊆ U k) :
    psi (C4 U k 𝔉 e e') (piLev U k w) ∅ * (U k).card ≤
      ((k : ℝ) + 2) * 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g := by
  rw [psi_C4_eq hn w he heU]
  have h1 := lemma_7_6_three hU hn hw hz h hj hjg he he' hee heU
  have hg : 1 ≤ g := by omega
  calc w * psi (C3 U k 𝔉 e e') (piLev U k w) ∅
      ≤ w * (((k : ℝ) + 2) * 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = ((k : ℝ) + 2) * 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1 + 1) := by ring
    _ = ((k : ℝ) + 2) * 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g := by rw [Nat.sub_add_cancel hg]

end KSSS.Sec7
