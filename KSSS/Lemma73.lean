/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma62
public import KSSS.Lemma72a

/-!
# Lemma 7.3: the special nibble weight

An absorber with distinguished set `X` is embedded in `K_N` (`N = |V|`); `𝓑` is its set of triangles,
`X₀ = V(H) ∖ X`, and `𝔉_j^𝓑` the configurations completed to Erdős configurations by absorber triangles
(`IsAbsConfig`). The property Ab2 is the hypothesis of Lemma 6.2 (bound `M` on the sets `𝓛_𝓡`). The
weight system is `π_T = 1/N`.

For an edge `e` and a vertex set `W`, both disjoint from `X₀`, and a triangle `T`, the multiset
`𝔎̃_{e,T,W}` (`Ktil`) collects, for every triangle `T' ≠ T` containing `e` with third vertex in `W` and
every `𝓢 ∈ 𝔉_j^𝓑` (`4 ≤ j ≤ g`) with `T, T' ∈ 𝓢`, one copy of `𝓢 ∖ {T, T'}`.

**Lemma 7.3** (`lemma_7_3`): `κ(𝔎̃_{e,T,W}) ≤ g (3(g + M) + 2^g C N^β |W| / N)` with
`C = 3 · 2^{C(g,3)} (2^M + 2)`, i.e. `O_g(1 + |W| N^{β−1})` (`M = O_g(1)` by Theorem 3.1).

Case 1 (`|ℋ| = j − 4`, every datum is `𝓢 = ℋ ∪ {T, T'}`) uses Ab2 for `𝓡 = ℋ ∪ {T}`: the witness
`𝓚` lies in `𝓛_𝓡`, and by Lemma 2.1(1) the vertex set of `𝓡 ∪ 𝓚` is that of the whole Erdős
configuration, so the third vertex of `T'` lies in `V(𝓡) ∪ V(𝓛_𝓡)`. Case 2 is Lemma 7.1(1) with
`k = 0` and the well-spreadness of Lemma 6.2.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The multiset `𝔎̃_{e,T,W}` of Lemma 7.3: for every triangle `T' ≠ T` containing the edge `e`
with third vertex in `W` and every `𝓢 ∈ 𝔉_j^𝓑` (`4 ≤ j ≤ g`) with `T, T' ∈ 𝓢`, one copy of
`𝓢 ∖ {T, T'}` (data `(T', 𝓢)`). -/
noncomputable def Ktil (g : ℕ) (𝓑 : Finset (Finset V)) (e T W : Finset V)
    (𝓚 : Finset (Finset V)) : ℕ :=
  ∑ j ∈ Icc 4 g, ((fan e W ×ˢ univ.filter (IsAbsConfig g j 𝓑)).filter (fun d =>
    (d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧ d.2 \ {T, d.1} = 𝓚)).card

theorem piLev_univ (T : Finset V) :
    piLev (fun _ : ℕ => (univ : Finset V)) 0 1 T = 1 / (Fintype.card V : ℝ) := by
  show (1 : ℝ) / ((univ : Finset V).card : ℝ) = _
  rw [card_univ]

theorem isVortex_univ : IsVortex (fun _ : ℕ => (univ : Finset V)) 0 :=
  ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩

/-- Case 2 of Lemma 7.3 for one `j`: `|ℋ| + 4 < j`. -/
theorem ktil_case2 (hN : 1 ≤ Fintype.card V) {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}
    (hz : 0 ≤ z) (h : IsWellSpread (fun _ : ℕ => (univ : Finset V)) 0 j y z 𝔉)
    {e T W : Finset V} (H : Finset (Finset V)) (hHj : H.card + 4 < j)
    (D : Finset (Finset V × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.1 ∈ fan e W ∧ d.2 ∈ 𝔉 ∧ (d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧
      H ⊆ d.2 \ {T, d.1}) :
    (∑ d ∈ D, ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ))) *
      (Fintype.card V : ℝ) ≤ W.card * (2 ^ j * z) := by
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  have hn : 1 ≤ ((fun _ : ℕ => (univ : Finset V)) 0).card := by
    show 1 ≤ (univ : Finset V).card; rw [card_univ]; exact hN
  rw [← sum_fiberwise_of_maps_to (g := fun d => d.1) (t := fan e W) (fun d hd => (hD d hd).1),
    sum_mul]
  have hfib : ∀ T' ∈ fan e W, (∑ d ∈ D.filter (fun d => d.1 = T'),
      ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) ≤
      2 ^ j * z := by
    intro T' _
    rcases (D.filter (fun d => d.1 = T')).eq_empty_or_nonempty with hF0 | ⟨d1, hd1⟩
    · rw [hF0, sum_empty, zero_mul]; positivity
    obtain ⟨hd1D, hd1T⟩ := mem_filter.1 hd1
    obtain ⟨-, hE1, ⟨hne1, hT1, hT1'⟩, hH1⟩ := hD d1 hd1D
    rw [hd1T] at hne1 hT1' hH1
    have hHT : Disjoint H {T, T'} := disjoint_of_subset_left hH1 sdiff_disjoint
    have hQc : (H ∪ {T, T'}).card = H.card + 2 := by
      rw [card_union_of_disjoint hHT, card_pair hne1.symm]
    have hvj : vj j (H ∪ {T, T'}) = H.card + 5 := by
      rw [vj_mid (by omega) (by omega), hQc]
    have hQne : (H ∪ {T, T'}).Nonempty := ⟨T, mem_union_right _ (mem_insert_self _ _)⟩
    have hmain := sum_data_A1 isVortex_univ hn zero_le_one hz h (D.filter (fun d => d.1 = T'))
      (fun d => d.2) (fun d => (d.2 \ {T, d.1}) \ H) hQne (j - 4 - H.card) ?_ ?_
    · rw [hvj, show H.card + 5 + (j - 4 - H.card) = j + 1 by omega, pow_succ] at hmain
      simp only [piLev_univ, one_pow, mul_one, pow_zero] at hmain
      have hn' : ((fun _ : ℕ => (univ : Finset V)) 0).card = Fintype.card V := card_univ
      rw [hn'] at hmain
      have hpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ j := by positivity
      have h2 : (∑ d ∈ D.filter (fun d => d.1 = T'),
          ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ))) * (Fintype.card V : ℝ) *
          (Fintype.card V : ℝ) ^ j ≤ 2 ^ j * z * (Fintype.card V : ℝ) ^ j := by
        calc _ = (∑ d ∈ D.filter (fun d => d.1 = T'),
              ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ))) *
              ((Fintype.card V : ℝ) ^ j * (Fintype.card V : ℝ)) := by ring
          _ ≤ _ := hmain
      exact le_of_mul_le_mul_right h2 hpos
    · intro d hd d' hd' h1 h2
      exact Prod.ext ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm) h1
    · intro d hd
      beta_reduce
      obtain ⟨hdD, hdT⟩ := mem_filter.1 hd
      obtain ⟨-, hE, ⟨hne, hT, hT'⟩, hH⟩ := hD d hdD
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
      · intro x _
        exact subset_univ x
  calc ∑ T' ∈ fan e W, (∑ d ∈ D.filter (fun d => d.1 = T'),
        ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ))) * (Fintype.card V : ℝ)
      ≤ ∑ _T' ∈ fan e W, 2 ^ j * z := sum_le_sum hfib
    _ = ((fan e W).card : ℝ) * (2 ^ j * z) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ W.card * (2 ^ j * z) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast card_fan_le e W) (by positivity)

open Classical in
/-- Case 1 of Lemma 7.3 for one `j`: `|ℋ| + 4 = j`; at most `3(g + M)` data. -/
theorem ktil_case1 (g M : ℕ) (𝓑 : Finset (Finset V)) (X₀ : Finset V)
    (hAb2 : ∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
      ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
        ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
          (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T)
    {j : ℕ} {e T W : Finset V} (he : e.card = 2) (heX : Disjoint e X₀) (hWX : Disjoint W X₀)
    (H : Finset (Finset V)) (hHj : H.card + 4 = j)
    (D : Finset (Finset V × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.1 ∈ fan e W ∧ IsAbsConfig g j 𝓑 d.2 ∧ (d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧
      H ⊆ d.2 \ {T, d.1}) :
    (D.card : ℝ) ≤ 3 * ((g : ℝ) + M) := by
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, card_empty, Nat.cast_zero]; positivity
  -- every datum is `𝓢 = ℋ ∪ {T, T'}`
  have hS : ∀ d ∈ D, d.2 \ {T, d.1} = H := by
    intro d hd
    obtain ⟨-, hA, ⟨hne, hT, hT'⟩, hH⟩ := hD d hd
    refine (eq_of_subset_of_card_le hH ?_).symm
    have := K2_card hne hA.1 hT hT'
    omega
  have hR : ∀ d ∈ D, d.2 \ {d.1} = insert T H := by
    intro d hd
    obtain ⟨-, -, ⟨hne, hT, -⟩, -⟩ := hD d hd
    have h1 := hS d hd
    ext x
    constructor
    · intro hx
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      by_cases hxT : x = T
      · rw [hxT]; exact mem_insert_self _ _
      · refine mem_insert_of_mem ?_
        rw [← h1]
        refine mem_sdiff.2 ⟨hx1, fun h3 => ?_⟩
        rcases mem_insert.1 h3 with h4 | h4
        · exact hxT h4
        · exact hx2 h4
    · intro hx
      rcases mem_insert.1 hx with rfl | hxH
      · exact mem_sdiff.2 ⟨hT, fun h3 => hne (mem_singleton.1 h3).symm⟩
      · rw [← h1] at hxH
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hxH
        exact mem_sdiff.2 ⟨hx1, fun h3 => hx2 (mem_insert_of_mem h3)⟩
  -- Ab2 for `𝓡 = ℋ ∪ {T}`
  obtain ⟨-, hA0, ⟨hne0, hT0, hT0'⟩, -⟩ := hD d0 hd0
  have hRsub : insert T H ⊆ d0.2 := by rw [← hR d0 hd0]; exact sdiff_subset
  have hRtri : IsTriSys (insert T H) := fun X hX => (absConfig_ws0 hA0).2.1 X (hRsub hX)
  have hRc : (insert T H).card ≤ g := by
    obtain ⟨hc, 𝓚, -, -, hjg, -⟩ := hA0
    have := card_le_card hRsub
    omega
  obtain ⟨L, hLc, hL⟩ := hAb2 (insert T H) hRtri hRc
  set Lt := L.filter (fun X => X.card = 3) with hLt
  -- the third vertex lies in `V(𝓡) ∪ V(𝓛)`
  have hmem : ∀ d ∈ D, d.1 ∈ fan e (vset (insert T H) ∪ vset Lt) := by
    intro d hd
    obtain ⟨hfan, hA, ⟨hne, hT, hT'⟩, -⟩ := hD d hd
    obtain ⟨v, hvW, hve, hvT⟩ := mem_fan.1 hfan
    obtain ⟨hc, 𝓚, hKB, hKS, hjg, hE⟩ := hA
    have hRE : insert T H ⊆ d.2 ∪ 𝓚 := by rw [← hR d hd]; exact sdiff_subset.trans subset_union_left
    have hKL : ∀ X ∈ 𝓚, X ∈ L := by
      rcases hL (j + 𝓚.card) hjg (d.2 ∪ 𝓚) hE hRE with h1 | ⟨X, hX, hXR, hXB, u, hu, huX⟩
      · exact fun X hX => h1 X (mem_union_right _ hX) (hKB hX)
      · exfalso
        rcases mem_union.1 hX with hXS | hXK
        · have hXd : X = d.1 := by
            by_contra hXd
            refine hXR ?_
            rw [← hR d hd]
            exact mem_sdiff.2 ⟨hXS, fun h3 => hXd (mem_singleton.1 h3)⟩
          rw [hXd, ← hvT] at huX
          rcases mem_insert.1 huX with rfl | hue
          · exact disjoint_left.1 hWX hvW hu
          · exact disjoint_left.1 heX hue hu
        · exact hXB (hKB hXK)
    -- `V((𝓢 ∪ 𝓚) ∖ {T'}) = V(𝓢 ∪ 𝓚)`
    have hEc : (d.2 ∪ 𝓚).card = d.2.card + 𝓚.card := card_union_of_disjoint hKS.symm
    have hd1E : d.1 ∈ d.2 ∪ 𝓚 := mem_union_left _ hT'
    have hsubE : (d.2 ∪ 𝓚).erase d.1 ⊆ d.2 ∪ 𝓚 := erase_subset _ _
    have hcE : ((d.2 ∪ 𝓚).erase d.1).card + 1 = (d.2 ∪ 𝓚).card := card_erase_add_one hd1E
    have h5 := hE.1
    have hEc2 := hE.2.2.1
    have hge := hE.2.2.2.2 _ hsubE (by omega) (by omega)
    have hvs : vset ((d.2 ∪ 𝓚).erase d.1) = vset (d.2 ∪ 𝓚) := by
      refine eq_of_subset_of_card_le ?_ ?_
      · intro x hx
        obtain ⟨X, hX, hxX⟩ := mem_vset.1 hx
        exact mem_vset.2 ⟨X, erase_subset _ _ hX, hxX⟩
      · rw [hE.2.2.2.1]; omega
    have hvE : v ∈ vset (d.2 ∪ 𝓚) := mem_vset.2 ⟨d.1, hd1E, hvT ▸ mem_insert_self v e⟩
    rw [← hvs] at hvE
    obtain ⟨X, hX, hvX⟩ := mem_vset.1 hvE
    obtain ⟨hXne, hXE⟩ := mem_erase.1 hX
    refine mem_fan.2 ⟨v, ?_, hve, hvT⟩
    rcases mem_union.1 hXE with hXS | hXK
    · refine mem_union_left _ (mem_vset.2 ⟨X, ?_, hvX⟩)
      rw [← hR d hd]
      exact mem_sdiff.2 ⟨hXS, fun h3 => hXne (mem_singleton.1 h3)⟩
    · refine mem_union_right _ (mem_vset.2 ⟨X, mem_filter.2 ⟨hKL X hXK, ?_⟩, hvX⟩)
      exact hE.2.1 X hXE
  -- injectivity of `d ↦ T'`
  have hinj : Set.InjOn (fun d : Finset V × Finset (Finset V) => d.1) (D : Set _) := by
    intro d hd d' hd' hdd
    try simp only at hdd
    refine Prod.ext hdd ?_
    have h1 := hR d hd
    have h2 := hR d' hd'
    obtain ⟨-, -, ⟨-, -, hT1⟩, -⟩ := hD d hd
    obtain ⟨-, -, ⟨-, -, hT2⟩, -⟩ := hD d' hd'
    rw [← insert_erase hT1, ← insert_erase hT2, ← sdiff_singleton_eq_erase,
      ← sdiff_singleton_eq_erase, h1, h2, hdd]
  have h1 := card_le_card_of_injOn (fun d : Finset V × Finset (Finset V) => d.1)
    (t := fan e (vset (insert T H) ∪ vset Lt)) (fun d hd => hmem d hd) hinj
  have h2 : (vset (insert T H) ∪ vset Lt).card ≤ 3 * (g + M) := by
    refine (card_union_le _ _).trans ?_
    have h3 := card_vset_le_of_tri hRtri
    have h4 := card_vset_le_of_tri (𝓡 := Lt) (fun X hX => (mem_filter.1 hX).2)
    have h5 : Lt.card ≤ M := (card_filter_le _ _).trans hLc
    omega
  have := h1.trans ((card_fan_le e _).trans h2)
  exact_mod_cast this

open Classical in
/-- Lemma 7.3 for one `j` and one planted set `ℋ`. -/
theorem ktil_j_bound (g M : ℕ) (𝓑 : Finset (Finset V)) (X₀ : Finset V)
    (hAb2 : ∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
      ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
        ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
          (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β)
    {e T W : Finset V} (he : e.card = 2) (heX : Disjoint e X₀) (hWX : Disjoint W X₀)
    {j : ℕ} (hj4 : 4 ≤ j) (hjg : j ≤ g) (H : Finset (Finset V))
    (D : Finset (Finset V × Finset (Finset V)))
    (hDm : ∀ d ∈ D, d.1 ∈ fan e W ∧ IsAbsConfig g j 𝓑 d.2 ∧
      (d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧ H ⊆ d.2 \ {T, d.1}) :
    ∑ d ∈ D, ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ)) ≤
      3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) *
        (Fintype.card V : ℝ) ^ β * W.card / Fintype.card V := by
  have hN : 1 ≤ Fintype.card V := by
    have := card_le_univ e; omega
  have hN1 : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < Fintype.card V := by linarith
  have hn : 1 ≤ ((fun _ : ℕ => (univ : Finset V)) 0).card := by
    show 1 ≤ (univ : Finset V).card; rw [card_univ]; exact hN
  have hNb : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ β := Real.rpow_nonneg hN0.le β
  have hB1 : 0 ≤ 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) * (Fintype.card V : ℝ) ^ β *
      W.card / Fintype.card V := by positivity
  have hg0 : (0 : ℝ) ≤ 3 * ((g : ℝ) + M) := by positivity
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; positivity
  obtain ⟨-, hA0, ⟨hne0, hT0, hT0'⟩, hH0⟩ := hDm d0 hd0
  have hc0 := K2_card hne0 hA0.1 hT0 hT0'
  have hHc : H.card + 4 ≤ j := by have := card_le_card hH0; omega
  rcases Nat.lt_or_ge (H.card + 4) j with hlt | hge
  · -- Case 2
    have hws := lemma_6_2 isVortex_univ hn g M 𝓑 X₀ hAb2 (fun h0 => absurd h0 (lt_irrefl 0))
      β hβ0 hβ1 hB j hj4
    simp only [card_univ, Nat.cast_zero, zero_add, one_pow, mul_one] at hws
    have hz0 : 0 ≤ 3 * 2 ^ (g.choose 3) * (2 ^ M + 2) * (Fintype.card V : ℝ) ^ β := by
      positivity
    have h2 := ktil_case2 hN hz0 hws H hlt D fun d hd => by
      obtain ⟨h1, h2, h3, h4⟩ := hDm d hd
      exact ⟨h1, mem_filter.2 ⟨mem_univ _, h2⟩, h3, h4⟩
    have h3 : ∑ d ∈ D, ∏ T'' ∈ (d.2 \ {T, d.1}) \ H, (1 / (Fintype.card V : ℝ)) ≤
        2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) * (Fintype.card V : ℝ) ^ β * W.card /
          Fintype.card V := by
      rw [le_div_iff₀ hN0]
      refine h2.trans ?_
      have : (2 : ℝ) ^ j ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hjg
      have hW : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
      calc (W.card : ℝ) * (2 ^ j * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2) *
            (Fintype.card V : ℝ) ^ β))
          ≤ W.card * (2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2) *
            (Fintype.card V : ℝ) ^ β)) := by gcongr
        _ = _ := by ring
    linarith
  · -- Case 1
    have hHeq : H.card + 4 = j := le_antisymm hHc hge
    have hφ : ∀ d ∈ D, (d.2 \ {T, d.1}) \ H = ∅ := by
      intro d hd
      obtain ⟨-, hA, ⟨hne, hT, hT'⟩, hH⟩ := hDm d hd
      have := eq_of_subset_of_card_le hH (by have := K2_card hne hA.1 hT hT'; omega)
      rw [← this, sdiff_self, bot_eq_empty]
    rw [sum_congr rfl fun d hd => by rw [hφ d hd, prod_empty], sum_const, nsmul_eq_mul,
      mul_one]
    have := ktil_case1 g M 𝓑 X₀ hAb2 he heX hWX H hHeq D hDm
    linarith

open Classical in
/-- **Lemma 7.3** (Kwan–Sah–Sawhney–Simkin): let `𝓑` be the triangles of an absorber satisfying Ab2
(with bound `M`, `X₀ = V(H) ∖ X`) embedded in `K_N`, `(|𝓑| + 1)^{2g} ≤ N^β` (`0 ≤ β ≤ 1`), and
`π_T = 1/N`. For an edge `e` and a vertex set `W`, both disjoint from `X₀`, and a triangle `T`,
`κ(𝔎̃_{e,T,W}) = O_g(1 + |W| N^{β−1})`; explicitly
`κ ≤ g (3(g + M) + 2^g C N^β |W| / N)` with `C = 3 · 2^{C(g,3)} (2^M + 2)`. -/
theorem lemma_7_3 (g M : ℕ) (𝓑 : Finset (Finset V)) (X₀ : Finset V)
    (hAb2 : ∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
      ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
        ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
          (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T)
    (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β)
    {e T W : Finset V} (he : e.card = 2) (heX : Disjoint e X₀) (hWX : Disjoint W X₀) :
    kappa (Ktil g 𝓑 e T W) (fun _ => 1 / (Fintype.card V : ℝ)) ≤
      g * (3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) *
        (Fintype.card V : ℝ) ^ β * W.card / Fintype.card V) := by
  have hN0 : (0 : ℝ) < Fintype.card V := by
    have := card_le_univ e
    have : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast (show 1 ≤ Fintype.card V by omega)
    linarith
  have hNb : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ β := Real.rpow_nonneg hN0.le β
  refine kappa_le fun H => ?_
  unfold Ktil
  rw [psi_sum]
  calc _ ≤ ∑ _j ∈ Icc 4 g, (3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) *
        (Fintype.card V : ℝ) ^ β * W.card / Fintype.card V) := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
        rw [psi_count_fun]
        exact ktil_j_bound g M 𝓑 X₀ hAb2 β hβ0 hβ1 hB he heX hWX hj4 hjg H _ fun d hd => by
          obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
          exact ⟨(mem_product.1 hd1).1, (mem_filter.1 (mem_product.1 hd1).2).2, hd2, hd3⟩
    _ = ((Icc 4 g).card : ℝ) * (3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) *
          (2 ^ M + 2)) * (Fintype.card V : ℝ) ^ β * W.card / Fintype.card V) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : g + 1 - 4 ≤ g)

end KSSS.Sec7
