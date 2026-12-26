/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec7Data

/-!
# Lemma 7.2 (1) and (2): maximum weights for the nibble

* **Lemma 7.2(1)** (`lemma_7_2_one`): `κ(𝔎^{(1)}_{T,T',j,c}) ≤ 2^j (j+1)^k z w^g n^{j − c − 5}`.
* **Lemma 7.2(2)** (`lemma_7_2_two`): `κ(𝔎^{(2)}_{e,T}) ≤ g 2^g (g+1)^k z w^g`.

Both follow the paper: for a planted set `ℋ`, the configurations `𝓚 ⊇ ℋ` are counted by the data
form of Lemma 7.1(1) with `𝓠 = ℋ ∪ {T, T'}` (`v^j(𝓠) = |ℋ| + 5`); in (2) the case `|ℋ| = j − 4`
uses WS3 (`j = 4`) or WS1 with the zero profile (`j > 4`), and otherwise the sum over the at most
`n` triangles `T' ⊇ e` inside `U_k`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-! ### Lemma 7.2(1) -/

/-- The multiset `𝔎^{(1)}_{T,T',j,c}` of Lemma 7.2(1): for every `𝓢 ∈ 𝔉_j` with `T, T' ∈ 𝓢` and
every `𝓞 ⊆ 𝓢 ∖ {T, T'}` of exactly `j − c − 4` triangles, all inside `U_k`, one copy of
`𝓢 ∖ (𝓞 ∪ {T, T'})` (data `(𝓢, 𝓞)`). -/
def K1 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (T T' : Finset V) (j c : ℕ)
    (𝓚 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ (univ : Finset (Finset (Finset V)))).filter (fun d =>
    (T ∈ d.1 ∧ T' ∈ d.1 ∧ d.2 ⊆ d.1 \ {T, T'} ∧ d.2.card = j - c - 4 ∧
      ∀ T'' ∈ d.2, T'' ⊆ U k) ∧ d.1 \ (d.2 ∪ {T, T'}) = 𝓚)).card

theorem K1_snd_eq {T T' : Finset V} {S O : Finset (Finset V)} (hO : O ⊆ S \ {T, T'}) :
    O = (S \ {T, T'}) \ (S \ (O ∪ {T, T'})) := by
  ext x
  simp only [mem_sdiff, mem_union]
  constructor
  · intro hx
    have := mem_sdiff.1 (hO hx)
    tauto
  · rintro ⟨⟨h1, h2⟩, h3⟩
    by_contra h4
    exact h3 ⟨h1, fun h5 => h5.elim h4 h2⟩

theorem K1_card {T T' : Finset V} (hTT : T ≠ T') {c : ℕ} {S O : Finset (Finset V)}
    (hS : S.card + 2 = j) (hT : T ∈ S) (hT' : T' ∈ S) (hO : O ⊆ S \ {T, T'})
    (hOc : O.card = j - c - 4) (hc : c + 5 ≤ j) :
    (S \ (O ∪ {T, T'})).card = c := by
  have hdis : Disjoint O {T, T'} := disjoint_of_subset_left hO sdiff_disjoint
  have hsub : O ∪ {T, T'} ⊆ S :=
    union_subset (hO.trans sdiff_subset) (insert_subset hT (singleton_subset_iff.2 hT'))
  rw [card_sdiff_of_subset hsub, card_union_of_disjoint hdis, card_pair hTT]
  omega

theorem k1_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) {g c : ℕ} (hjg : j ≤ g) (hc : c + 5 ≤ j) {T T' : Finset V}
    (hTT : T ≠ T') (H : Finset (Finset V))
    (D : Finset (Finset (Finset V) × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.1 ∈ 𝔉 ∧ (T ∈ d.1 ∧ T' ∈ d.1 ∧ d.2 ⊆ d.1 \ {T, T'} ∧ d.2.card = j - c - 4 ∧
      ∀ T'' ∈ d.2, T'' ⊆ U k) ∧ H ⊆ d.1 \ (d.2 ∪ {T, T'})) :
    (∑ d ∈ D, ∏ T'' ∈ ((d.1 \ (d.2 ∪ {T, T'})) \ H), piLev U k w T'') * ((U k).card : ℝ) ^ (c + 5) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g * ((U k).card : ℝ) ^ j := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty, zero_mul]; positivity
  obtain ⟨hE0, ⟨hT0, hT0', hO0, hOc0, -⟩, hH0⟩ := hD d0 hd0
  have hcard0 := K1_card hTT (h.1 _ hE0).1 hT0 hT0' hO0 hOc0 hc
  have hHc : H.card ≤ c := hcard0 ▸ card_le_card hH0
  have hHT : Disjoint H {T, T'} := disjoint_of_subset_left hH0
    (disjoint_of_subset_right subset_union_right sdiff_disjoint)
  set Q := H ∪ {T, T'} with hQ
  have hQc : Q.card = H.card + 2 := by rw [card_union_of_disjoint hHT, card_pair hTT]
  have hvj : vj j Q = H.card + 5 := by rw [vj_mid (by omega) (by omega), hQc]
  have hQne : Q.Nonempty := ⟨T, mem_union_right _ (mem_insert_self _ _)⟩
  have hmain := sum_data_A1 hU hn hw0 hz h D (fun d => d.1)
    (fun d => (d.1 \ (d.2 ∪ {T, T'})) \ H) hQne (c - H.card) ?_ ?_
  · rw [hvj, show H.card + 5 + (c - H.card) = c + 5 by omega] at hmain
    refine hmain.trans ?_
    have hwg : w ^ (c - H.card) ≤ w ^ g := pow_le_pow_right₀ hw (by omega)
    gcongr
  · intro d hd d' hd' h1 h2
    obtain ⟨-, ⟨-, -, hO, -, -⟩, hH⟩ := hD d hd
    obtain ⟨-, ⟨-, -, hO', -, -⟩, hH'⟩ := hD d' hd'
    try simp only at h1 h2
    have hφ : d.1 \ (d.2 ∪ {T, T'}) = d'.1 \ (d'.2 ∪ {T, T'}) := by
      rw [← sdiff_union_of_subset hH, ← sdiff_union_of_subset hH', h2]
    have e1 := K1_snd_eq hO
    have e2 := K1_snd_eq hO'
    refine Prod.ext h1 ?_
    rw [e1, e2, hφ, h1]
  · intro d hd
    beta_reduce
    obtain ⟨hE, ⟨hT, hT', hO, hOc, hOk⟩, hH⟩ := hD d hd
    refine ⟨hE, union_subset (hH.trans sdiff_subset) (insert_subset hT
      (singleton_subset_iff.2 hT')), ?_, ?_, ?_⟩
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
      exact mem_sdiff.2 ⟨hx3, fun hq => (mem_union.1 hq).elim hx2
        fun hq' => hx4 (mem_union_right _ hq')⟩
    · rw [card_sdiff_of_subset hH, K1_card hTT (h.1 _ hE).1 hT hT' hO hOc hc]
    · intro x hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
      refine hOk x ?_
      by_contra hxO
      refine hx2 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx3, fun hu => (mem_union.1 hu).elim hxO
        fun h' => hx4 (mem_union_right _ h')⟩, fun hH' => hx4 (mem_union_left _ hH')⟩)

/-- **Lemma 7.2(1)** (Kwan–Sah–Sawhney–Simkin): for `𝔉_j` `(y, z)`-well-spread, `w ≥ 1`,
`π_T = w/|U_{lev T}|`, distinct triangles `T, T'` and `0 ≤ c ≤ j − 5`,
`κ(𝔎^{(1)}_{T,T',j,c}) = O(z w^g n^{j − c − 5})`; explicitly
`κ · n^{c + 5} ≤ 2^j (j+1)^k z w^g n^j`. -/
theorem lemma_7_2_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {g c : ℕ} (hjg : j ≤ g) (hc : c + 5 ≤ j)
    {T T' : Finset V} (hTT : T ≠ T') :
    kappa (K1 U k 𝔉 T T' j c) (piLev U k w) * ((U k).card : ℝ) ^ (c + 5) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g * ((U k).card : ℝ) ^ j := by
  refine kappa_mul_le fun H => ?_
  unfold K1
  rw [psi_count_fun]
  refine k1_bound hU hn hw hz h hjg hc hTT H _ fun d hd => ?_
  obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
  exact ⟨(mem_product.1 hd1).1, hd2, hd3⟩

/-! ### Lemma 7.2(2) -/

/-- The multiset `𝔎^{(2)}_{e,T}` of Lemma 7.2(2) (families `𝔉_4, …, 𝔉_g`): for every triangle
`T' ≠ T` inside `U_k` containing the edge `e` and every `𝓢 ∈ 𝔉_j` (`4 ≤ j ≤ g`) with
`T, T' ∈ 𝓢`, one copy of `𝓢 ∖ {T, T'}` (data `(T', 𝓢)`). -/
def K2 (U : ℕ → Finset V) (k g : ℕ) (𝔉 : ℕ → Finset (Finset (Finset V))) (e T : Finset V)
    (𝓚 : Finset (Finset V)) : ℕ :=
  ∑ j ∈ Icc 4 g, (((univ : Finset (Finset V)) ×ˢ 𝔉 j).filter (fun d =>
    (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ⊆ U k ∧ e ⊆ d.1 ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧
      d.2 \ {T, d.1} = 𝓚)).card

theorem K2_card {T T' : Finset V} (hTT : T' ≠ T) {S : Finset (Finset V)} (hS : S.card + 2 = j)
    (hT : T ∈ S) (hT' : T' ∈ S) : (S \ {T, T'}).card + 4 = j := by
  rw [card_sdiff_of_subset (insert_subset hT (singleton_subset_iff.2 hT')), card_pair hTT.symm]
  have : 2 ≤ S.card := by
    have := card_le_card (insert_subset hT (singleton_subset_iff.2 hT'))
    rwa [card_pair hTT.symm] at this
  omega

/-- One `j`: the bound `≤ 2^j (j+1)^k z w^{j−4}` for `ψ(𝔎^{(2)}_{e,T,j}, ℋ)`. -/
theorem k2_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e T : Finset V} (he : e.card = 2)
    (heT : ¬ e ⊆ T) (H : Finset (Finset V)) (D : Finset (Finset V × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.2 ∈ 𝔉 ∧ (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ⊆ U k ∧ e ⊆ d.1 ∧ T ∈ d.2 ∧
      d.1 ∈ d.2) ∧ H ⊆ d.2 \ {T, d.1}) :
    ∑ d ∈ D, ∏ T'' ∈ ((d.2 \ {T, d.1}) \ H), piLev U k w T'' ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hC : (1 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (j - 4) := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ w ^ (j - 4) := one_le_pow₀ hw
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (j - 4) := by gcongr
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; positivity
  obtain ⟨hE0, ⟨-, hne0, -, -, hT0, hT0'⟩, hH0⟩ := hD d0 hd0
  have hc0 := K2_card hne0 (h.1 _ hE0).1 hT0 hT0'
  have hHc : H.card + 4 ≤ j := by have := card_le_card hH0; omega
  rcases Nat.lt_or_ge (H.card + 4) j with hlt | hge
  · -- Case 2: `|ℋ| < j − 4`; sum over `T' ⊇ e`
    set TT := univ.filter (fun T' : Finset V => T'.card = 3 ∧ e ⊆ T' ∧ T' ⊆ U k) with hTT
    have hTTc : (TT.card : ℝ) ≤ (U k).card := by exact_mod_cast card_tri_edge_le e (U k) he
    rw [← sum_fiberwise_of_maps_to (g := fun d => d.1) (t := TT) (fun d hd => by
      obtain ⟨-, ⟨h1, -, h3, h4, -, -⟩, -⟩ := hD d hd
      exact mem_filter.2 ⟨mem_univ _, h1, h4, h3⟩)]
    have hfib : ∀ T' ∈ TT, (∑ d ∈ D.filter (fun d => d.1 = T'),
        ∏ T'' ∈ ((d.2 \ {T, d.1}) \ H), piLev U k w T'') * ((U k).card : ℝ) ≤
        2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) := by
      intro T' _
      rcases (D.filter (fun d => d.1 = T')).eq_empty_or_nonempty with hF0 | ⟨d1, hd1⟩
      · rw [hF0, sum_empty, zero_mul]; positivity
      obtain ⟨hd1D, hd1T⟩ := mem_filter.1 hd1
      obtain ⟨hE1, ⟨-, hne1, -, -, hT1, hT1'⟩, hH1⟩ := hD d1 hd1D
      rw [hd1T] at hne1 hT1' hH1
      have hHT : Disjoint H {T, T'} := disjoint_of_subset_left hH1 sdiff_disjoint
      have hQc : (H ∪ {T, T'}).card = H.card + 2 := by
        rw [card_union_of_disjoint hHT, card_pair hne1.symm]
      have hvj : vj j (H ∪ {T, T'}) = H.card + 5 := by
        rw [vj_mid (by omega) (by omega), hQc]
      have hQne : (H ∪ {T, T'}).Nonempty := ⟨T, mem_union_right _ (mem_insert_self _ _)⟩
      have hmain := sum_data_A1 hU hn hw0 hz h (D.filter (fun d => d.1 = T')) (fun d => d.2)
        (fun d => (d.2 \ {T, d.1}) \ H) hQne (j - 4 - H.card) ?_ ?_
      · rw [hvj, show H.card + 5 + (j - 4 - H.card) = j + 1 by omega, pow_succ] at hmain
        have hwj : w ^ (j - 4 - H.card) ≤ w ^ (j - 4) := pow_le_pow_right₀ hw (by omega)
        have hpos : (0 : ℝ) < ((U k).card : ℝ) ^ j := by positivity
        have h2 : (∑ d ∈ D.filter (fun d => d.1 = T'),
            ∏ T'' ∈ ((d.2 \ {T, d.1}) \ H), piLev U k w T'') * ((U k).card : ℝ) * ((U k).card : ℝ) ^ j
            ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) * ((U k).card : ℝ) ^ j := by
          calc _ = (∑ d ∈ D.filter (fun d => d.1 = T'),
                ∏ T'' ∈ ((d.2 \ {T, d.1}) \ H), piLev U k w T'') *
                (((U k).card : ℝ) ^ j * ((U k).card : ℝ)) := by ring
            _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4 - H.card) * ((U k).card : ℝ) ^ j :=
                hmain
            _ ≤ _ := by gcongr
        exact le_of_mul_le_mul_right h2 hpos
      · intro d hd d' hd' h1 h2
        exact Prod.ext ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm) h1
      · intro d hd
        beta_reduce
        obtain ⟨hdD, hdT⟩ := mem_filter.1 hd
        obtain ⟨hE, ⟨-, hne, -, -, hT, hT'⟩, hH⟩ := hD d hdD
        refine ⟨hE, union_subset (hH.trans sdiff_subset) (insert_subset hT
          (singleton_subset_iff.2 (hdT ▸ hT'))), ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
          rw [hdT] at hx4
          exact mem_sdiff.2 ⟨hx3, fun hq => (mem_union.1 hq).elim hx2 hx4⟩
        · rw [card_sdiff_of_subset hH]
          have := K2_card hne (h.1 _ hE).1 hT hT'
          omega
        · intro x hx
          exfalso
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
          rw [hdT] at hx2
          exact hx2 (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx3, fun hq => hx4 (mem_union_right _ hq)⟩,
            fun hq => hx4 (mem_union_left _ hq)⟩)
    calc ∑ T' ∈ TT, ∑ d ∈ D.filter (fun d => d.1 = T'),
          ∏ T'' ∈ ((d.2 \ {T, d.1}) \ H), piLev U k w T''
        ≤ ∑ _T' ∈ TT, 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) / (U k).card := by
          refine sum_le_sum fun T' hT' => ?_
          rw [le_div_iff₀ (by positivity)]
          exact hfib T' hT'
      _ = (TT.card : ℝ) * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) / (U k).card) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ (U k).card * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) / (U k).card) :=
          mul_le_mul_of_nonneg_right hTTc (by positivity)
      _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) := by
          have hn0 : ((U k).card : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (U k).card).ne'
          field_simp
  · -- Case 1: `|ℋ| = j − 4`; every datum is `𝓢 = ℋ ∪ {T, T'}`
    have hHeq : H.card + 4 = j := le_antisymm (by
      have := card_le_card hH0; omega) hge
    have hφ : ∀ d ∈ D, d.2 \ {T, d.1} = H := by
      intro d hd
      obtain ⟨hE, ⟨-, hne, -, -, hT, hT'⟩, hH⟩ := hD d hd
      exact (eq_of_subset_of_card_le hH (by have := K2_card hne (h.1 _ hE).1 hT hT'; omega)).symm
    rw [sum_congr rfl fun d hd => by rw [hφ d hd, sdiff_self, bot_eq_empty, prod_empty],
      sum_const, nsmul_eq_mul, mul_one]
    have hcount : (D.card : ℝ) ≤ z := by
      rcases Nat.eq_or_lt_of_le hj with hj4 | hj5
      · -- `j = 4`: WS3
        subst hj4
        have hH0' : H = ∅ := card_eq_zero.1 (by omega)
        have hws3 := h.2.2.2.1 rfl T e he heT
        refine le_trans ?_ hws3
        clear hws3
        have hinj : Set.InjOn (fun d : Finset V × Finset (Finset V) => d.2) (D : Set _) := by
          intro d hd d' hd' hdd
          try simp only at hdd
          have h1 := hφ d hd
          have h2 := hφ d' hd'
          rw [hH0'] at h1 h2
          obtain ⟨-, ⟨-, hne, -, -, -, hT'⟩, -⟩ := hD d hd
          obtain ⟨-, ⟨-, hne', -, -, -, hT''⟩, -⟩ := hD d' hd'
          refine Prod.ext ?_ hdd
          have hd1 : d.1 ∈ d.2 \ {T} := mem_sdiff.2 ⟨hT', fun h' => hne (mem_singleton.1 h')⟩
          have hd1' : d'.1 ∈ d.2 \ {T} := mem_sdiff.2 ⟨hdd ▸ hT'', fun h' => hne'
            (mem_singleton.1 h')⟩
          have hsub : d.2 \ {T} ⊆ {d.1} := by
            intro x hx
            by_contra hx'
            have : x ∈ d.2 \ {T, d.1} := by
              obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
              refine mem_sdiff.2 ⟨hx1, fun hx3 => ?_⟩
              rcases mem_insert.1 hx3 with h3 | h3
              · exact hx2 (mem_singleton.2 h3)
              · exact hx' (mem_singleton.2 (mem_singleton.1 h3))
            rw [h1] at this
            exact absurd this (notMem_empty x)
          exact (mem_singleton.1 (hsub hd1)).trans (mem_singleton.1 (hsub hd1')).symm
        have := card_le_card_of_injOn (fun d : Finset V × Finset (Finset V) => d.2)
          (t := 𝔉.filter (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, lev U k T' = k ∧ e ⊆ T'))
          (fun d hd => by
            obtain ⟨hE, ⟨-, -, hk, he', hT, hT'⟩, -⟩ := hD d hd
            exact mem_filter.2 ⟨hE, hT, d.1, hT', lev_eq_k hk, he'⟩) hinj
        exact_mod_cast this
      · -- `j > 4`: WS1 for `𝓡 = ℋ ∪ {T}` with the zero profile
        have hHT : T ∉ H := fun hT => by
          obtain ⟨-, -, hH⟩ := hD d0 hd0
          exact (mem_sdiff.1 (hH hT)).2 (mem_insert_self _ _)
        set R := insert T H with hR
        have hRc : R.card = j - 3 := by rw [card_insert_of_notMem hHT]; omega
        have hvj : vj j R = j := by rw [vj_mid (by omega) (by omega), hRc]; omega
        have hws1 := h.2.1 R ⟨T, mem_insert_self _ _⟩ (fun _ => 0)
        simp only [sum_const_zero, pow_zero, prod_const_one, mul_one, hvj, Nat.sub_self] at hws1
        refine le_trans ?_ hws1
        have hinj : Set.InjOn (fun d : Finset V × Finset (Finset V) => d.2) (D : Set _) := by
          intro d hd d' hd' hdd
          try simp only at hdd
          refine Prod.ext ?_ hdd
          have h1 := hφ d hd
          have h2 := hφ d' hd'
          obtain ⟨-, ⟨-, hne, -, -, -, hT'⟩, -⟩ := hD d hd
          obtain ⟨-, ⟨-, hne', -, -, -, hT''⟩, -⟩ := hD d' hd'
          have key : ∀ x ∈ d.2, x ∉ H → x ≠ T → x = d.1 := by
            intro x hx hxH hxT
            by_contra hx1
            refine hxH ?_
            rw [← h1]
            exact mem_sdiff.2 ⟨hx, fun h3 => (mem_insert.1 h3).elim hxT
              fun h4 => hx1 (mem_singleton.1 h4)⟩
          have hd1H : d.1 ∉ H := fun h3 => by
            rw [← h1] at h3; exact (mem_sdiff.1 h3).2 (mem_insert_of_mem (mem_singleton_self _))
          have hd1H' : d'.1 ∉ H := fun h3 => by
            rw [← h2] at h3; exact (mem_sdiff.1 h3).2 (mem_insert_of_mem (mem_singleton_self _))
          exact (key d'.1 (hdd ▸ hT'') hd1H' hne').symm
        have := card_le_card_of_injOn (fun d : Finset V × Finset (Finset V) => d.2)
          (t := 𝔉.filter (fun 𝓢 => R ⊆ 𝓢 ∧ ∀ i < k,
            ((𝓢 \ R).filter (fun T'' => lev U k T'' = i)).card = 0))
          (fun d hd => by
            obtain ⟨hE, ⟨-, hne, hk, -, hT, hT'⟩, hH⟩ := hD d hd
            refine mem_filter.2 ⟨hE, insert_subset hT (hH.trans sdiff_subset), fun i hi => ?_⟩
            refine card_eq_zero.2 (filter_eq_empty_iff.2 fun x hx hlev => ?_)
            obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
            have hxT : x ≠ T := fun h3 => hx2 (h3 ▸ mem_insert_self _ _)
            have hxH : x ∉ H := fun h3 => hx2 (mem_insert_of_mem h3)
            have hxd : x = d.1 := by
              by_contra hx1'
              refine hxH ?_
              rw [← hφ d hd]
              exact mem_sdiff.2 ⟨hx1, fun h3 => (mem_insert.1 h3).elim hxT
                fun h4 => hx1' (mem_singleton.1 h4)⟩
            rw [hxd, lev_eq_k hk] at hlev
            omega) hinj
        exact_mod_cast this
    calc (D.card : ℝ) ≤ z := hcount
      _ = 1 * z := (one_mul z).symm
      _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (j - 4) * z := mul_le_mul_of_nonneg_right hC hz
      _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 4) := by ring

/-- **Lemma 7.2(2)** (Kwan–Sah–Sawhney–Simkin): for `𝔉_4, …, 𝔉_g` `(y, z)`-well-spread, `w ≥ 1`,
an edge `e` and a triangle `T` with `e ⊄ T`, `κ(𝔎^{(2)}_{e,T}) = O(z w^g)`; explicitly
`κ ≤ g 2^g (g+1)^k z w^g`. -/
theorem lemma_7_2_two (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) {e T : Finset V} (he : e.card = 2)
    (heT : ¬ e ⊆ T) :
    kappa (K2 U k g 𝔉 e T) (piLev U k w) ≤ g * 2 ^ g * ((g : ℝ) + 1) ^ k * z * w ^ g := by
  refine kappa_le fun H => ?_
  unfold K2
  rw [psi_sum]
  calc ∑ j ∈ Icc 4 g, psi (fun 𝓚 => (((univ : Finset (Finset V)) ×ˢ 𝔉 j).filter (fun d =>
        (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ⊆ U k ∧ e ⊆ d.1 ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧
          d.2 \ {T, d.1} = 𝓚)).card) (piLev U k w) H
      ≤ ∑ _j ∈ Icc 4 g, 2 ^ g * ((g : ℝ) + 1) ^ k * z * w ^ g := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
        rw [psi_count_fun]
        refine (k2_bound hU hn hw hz (h j hj4 hjg) hj4 he heT H _ fun d hd => ?_).trans ?_
        · obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
          exact ⟨(mem_product.1 hd1).2, hd2, hd3⟩
        · have h1 : (2 : ℝ) ^ j ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hjg
          have h2 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjg 1) k
          have h3 : w ^ (j - 4) ≤ w ^ g := pow_le_pow_right₀ hw (by omega)
          gcongr
    _ = ((Icc 4 g).card : ℝ) * (2 ^ g * ((g : ℝ) + 1) ^ k * z * w ^ g) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ g * (2 ^ g * ((g : ℝ) + 1) ^ k * z * w ^ g) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : g + 1 - 4 ≤ g)
    _ = g * 2 ^ g * ((g : ℝ) + 1) ^ k * z * w ^ g := by ring

end KSSS.Sec7
