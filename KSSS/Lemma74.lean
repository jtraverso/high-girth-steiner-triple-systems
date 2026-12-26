/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Fan
public import KSSS.Decomp

/-!
# Lemma 7.4: configurations through a triangle, with uncovered edges

Ground set: triangles (weight `1/|U_{lev T}|`) and edges of `K_N[U_k]` (weight `p`); both are
`Finset V`s, distinguished by their size (`piB`). For a triangle `T` of `K_N[U_k]`, the multiset
`𝔅_{T,j,j'}` collects, for `𝓢 ∈ 𝔉_{j'}` and a partition `𝓢 = {T} ∪ 𝓩 ∪ 𝓕` with `|𝓩| = j − 3` and
`𝓩` inside `U_k`, the set `E(𝓩) ∪ 𝓕` of `3(j − 3)` edges and `j' − j` triangles.

**Lemma 7.4** (`lemma_7_4`): if `z/n ≤ y p^{3(j−3)}` then
`κ(𝔅_{T,j,j'}) ≤ 2^{j'} (j'+1)^k y p^{3(j−3)} n^{j−3}`.

Remark (erratum, harmless): in Case 1 of the paper's proof (`ℋ³ ≠ ∅`) Lemma 7.1(1) must be applied
with `𝓠 = {T} ∪ ℋ³` (the planted triangles need not lie in `U_k`), which gives the same bound
`O(z n^{j−4})`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j j' : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- The weight system of Lemma 7.4: `π_e = p` for edges (`2`-sets), `π_T = 1/|U_{lev T}|` for
triangles. -/
noncomputable def piB (U : ℕ → Finset V) (k : ℕ) (p : ℝ) (x : Finset V) : ℝ :=
  if x.card = 2 then p else lam U k x

/-- The multiset `𝔅_{T,j,j'}` of Lemma 7.4: data `(𝓢, 𝓕)` with `𝓢 ∈ 𝔉_{j'}`, `T ∈ 𝓢`,
`𝓕 ⊆ 𝓢 ∖ {T}` of size `j' − j` and `𝓩 = (𝓢 ∖ {T}) ∖ 𝓕` inside `U_k` (so `|𝓩| = j − 3`); the
copy is `E(𝓩) ∪ 𝓕`. -/
def Bcfg (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (T : Finset V) (j j' : ℕ)
    (𝓚 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ (univ : Finset (Finset (Finset V)))).filter (fun d =>
    (T ∈ d.1 ∧ d.2 ⊆ d.1 \ {T} ∧ d.2.card = j' - j ∧ ∀ T'' ∈ (d.1 \ {T}) \ d.2, T'' ⊆ U k) ∧
    edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2 = 𝓚)).card

theorem lam_nonneg (T : Finset V) : 0 ≤ lam U k T := by unfold lam; positivity

theorem card_edgesOf_lin {Z : Finset (Finset V)} (htri : IsTriSys Z) (hlin : IsLinear Z) :
    (edgesOf Z).card = 3 * Z.card := by
  unfold edgesOf
  rw [card_biUnion]
  · rw [sum_congr rfl fun T hT => by rw [tEdges, card_powersetCard, htri T hT], sum_const,
      smul_eq_mul, show Nat.choose 3 2 = 3 by decide, mul_comm]
  · intro T hT T' hT' hne
    simp only [Function.onFun]
    refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨h1, h2⟩ := mem_tEdges.1 he
    obtain ⟨h1', -⟩ := mem_tEdges.1 he'
    have := card_le_card (subset_inter h1 h1')
    have := hlin T hT T' hT' hne
    omega

/-- Edges weigh `p ≤ 1`: `Π_{(E ∪ F) ∖ ℋ} π ≤ Π_{F ∖ ℋ} λ`. -/
theorem prod_piB_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (E F H : Finset (Finset V))
    (hE : ∀ x ∈ E, x.card = 2) (hF : ∀ x ∈ F, x.card = 3) :
    ∏ x ∈ (E ∪ F) \ H, piB U k p x ≤ ∏ x ∈ F \ H, lam U k x := by
  have hdis : Disjoint (E \ H) (F \ H) := disjoint_left.2 fun x hx hx' => by
    have := hE x (mem_sdiff.1 hx).1
    have := hF x (mem_sdiff.1 hx').1
    omega
  rw [union_sdiff_distrib, prod_union hdis]
  have h1 : ∏ x ∈ E \ H, piB U k p x ≤ 1 := prod_le_one₀
    (fun x hx => by unfold piB; rw [if_pos (hE x (mem_sdiff.1 hx).1)]; exact hp0)
    (fun x hx => by unfold piB; rw [if_pos (hE x (mem_sdiff.1 hx).1)]; exact hp1)
  have h2 : ∏ x ∈ F \ H, piB U k p x = ∏ x ∈ F \ H, lam U k x := prod_congr rfl fun x hx => by
    unfold piB; rw [if_neg (by rw [hF x (mem_sdiff.1 hx).1]; norm_num)]
  rw [h2]
  calc (∏ x ∈ E \ H, piB U k p x) * ∏ x ∈ F \ H, lam U k x
      ≤ 1 * ∏ x ∈ F \ H, lam U k x :=
        mul_le_mul_of_nonneg_right h1 (prod_nonneg fun x _ => lam_nonneg x)
    _ = _ := one_mul _

theorem piLev_one (T : Finset V) : piLev U k 1 T = lam U k T := rfl

/-- The bound of Lemma 7.4 for one planted set `ℋ`. -/
theorem bcfg_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : IsWellSpread U k j' y z 𝔉) (hj : 4 ≤ j)
    (hjj : j ≤ j') {T : Finset V} (hT3 : T.card = 3)
    (hyz : z ≤ y * p ^ (3 * (j - 3)) * (U k).card) (H : Finset (Finset V))
    (D : Finset (Finset (Finset V) × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.1 ∈ 𝔉 ∧ (T ∈ d.1 ∧ d.2 ⊆ d.1 \ {T} ∧ d.2.card = j' - j ∧
      ∀ T'' ∈ (d.1 \ {T}) \ d.2, T'' ⊆ U k) ∧ H ⊆ edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2) :
    ∑ d ∈ D, ∏ x ∈ (edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2) \ H, piB U k p x ≤
      2 ^ j' * ((j' : ℝ) + 1) ^ k * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  set C : ℝ := 2 ^ j' * ((j' : ℝ) + 1) ^ k with hC
  have hC1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ 2 ^ j' := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((j' : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    calc (1 : ℝ) = 1 * 1 := by ring
      _ ≤ C := mul_le_mul h1 h2 (by norm_num) (by positivity)
  have hB0 : 0 ≤ C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by positivity
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; exact hB0
  -- facts about the data
  have hfacts : ∀ d ∈ D, (∀ x ∈ edgesOf ((d.1 \ {T}) \ d.2), x.card = 2) ∧
      (∀ x ∈ d.2, x.card = 3) ∧ ((d.1 \ {T}) \ d.2).card + 3 = j ∧
      IsTriSys ((d.1 \ {T}) \ d.2) ∧ IsLinear ((d.1 \ {T}) \ d.2) := by
    intro d hd
    obtain ⟨hE, ⟨hT, hF, hFc, -⟩, -⟩ := hD d hd
    obtain ⟨hc, htri, hlin⟩ := h.1 _ hE
    refine ⟨fun x hx => (mem_edgesOf.1 hx).1, fun x hx => htri x (mem_sdiff.1 (hF hx)).1, ?_,
      fun x hx => htri x (mem_sdiff.1 (mem_sdiff.1 hx).1).1,
      fun x hx x' hx' => hlin x (mem_sdiff.1 (mem_sdiff.1 hx).1).1 x'
        (mem_sdiff.1 (mem_sdiff.1 hx').1).1⟩
    rw [card_sdiff_of_subset hF, card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton,
      hFc]
    have := card_le_card hF
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton] at this
    omega
  have hf0 := hfacts d0 hd0
  -- the three cases
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · -- `ℋ = ∅`: exact weights
    have hterm : ∀ d ∈ D, ∏ x ∈ (edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2) \ ∅, piB U k p x =
        p ^ (3 * (j - 3)) * ∏ x ∈ d.2, piLev U k 1 x := by
      intro d hd
      obtain ⟨hE2, hF3, hZc, htri, hlin⟩ := hfacts d hd
      have hdis : Disjoint (edgesOf ((d.1 \ {T}) \ d.2)) d.2 := disjoint_left.2 fun x hx hx' => by
        have := hE2 x hx; have := hF3 x hx'; omega
      rw [sdiff_empty, prod_union hdis, prod_congr rfl fun x hx => by
        unfold piB; rw [if_pos (hE2 x hx)], prod_const, card_edgesOf_lin htri hlin]
      congr 1
      · rw [show 3 * ((d.1 \ {T}) \ d.2).card = 3 * (j - 3) by omega]
      · exact prod_congr rfl fun x hx => by
          unfold piB; rw [if_neg (by rw [hF3 x hx]; norm_num)]; rfl
    rw [sum_congr rfl hterm, ← mul_sum]
    have hmain := sum_data_A1_y hU hn zero_le_one hy h D (fun d => d.1) (fun d => d.2) T (j' - j)
      (fun d _ d' _ h1 h2 => Prod.ext h1 h2) (fun d hd => by
        obtain ⟨hE, ⟨hT, hF, hFc, hk⟩, -⟩ := hD d hd
        exact ⟨hE, singleton_subset_iff.2 hT, hF, hFc, hk⟩)
    rw [one_pow, mul_one] at hmain
    have hsum : ∑ d ∈ D, ∏ x ∈ d.2, piLev U k 1 x ≤ C * y * ((U k).card : ℝ) ^ (j - 3) := by
      refine le_of_mul_le_mul_right ?_ (pow_pos hn0 (3 + (j' - j)))
      calc (∑ d ∈ D, ∏ x ∈ d.2, piLev U k 1 x) * ((U k).card : ℝ) ^ (3 + (j' - j))
          ≤ C * y * ((U k).card : ℝ) ^ j' := hmain
        _ = C * y * ((U k).card : ℝ) ^ (j - 3) * ((U k).card : ℝ) ^ (3 + (j' - j)) := by
          rw [mul_assoc (C * y), ← pow_add, show j - 3 + (3 + (j' - j)) = j' by omega]
    calc p ^ (3 * (j - 3)) * ∑ d ∈ D, ∏ x ∈ d.2, piLev U k 1 x
        ≤ p ^ (3 * (j - 3)) * (C * y * ((U k).card : ℝ) ^ (j - 3)) :=
          mul_le_mul_of_nonneg_left hsum (by positivity)
      _ = C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by ring
  -- `ℋ ≠ ∅`: crude bound ignoring the edge weights
  have hcrude : ∀ d ∈ D, ∏ x ∈ (edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2) \ H, piB U k p x ≤
      ∏ x ∈ d.2 \ H, lam U k x := fun d hd =>
    prod_piB_le hp0 hp1 _ _ H (hfacts d hd).1 (hfacts d hd).2.1
  refine (sum_le_sum hcrude).trans ?_
  set H3 := H.filter (fun x => x.card = 3) with hH3
  rcases H3.eq_empty_or_nonempty with hH30 | hH3ne
  · -- only edges planted: `e ∈ ℋ` lies in a triangle `T' ∈ 𝓩`
    obtain ⟨e, he⟩ := hHne
    have he3 : e.card ≠ 3 := fun h3 => by
      have : e ∈ H3 := mem_filter.2 ⟨he, h3⟩
      rw [hH30] at this; exact notMem_empty e this
    have hFH : ∀ d ∈ D, d.2 \ H = d.2 := fun d hd => sdiff_eq_self_of_disjoint
      (disjoint_left.2 fun x hx hxH => by
        have := (hfacts d hd).2.1 x hx
        have : x ∈ H3 := mem_filter.2 ⟨hxH, this⟩
        rw [hH30] at this; exact notMem_empty x this)
    have heZ : ∀ d ∈ D, e.card = 2 ∧ ∃ T' ∈ (d.1 \ {T}) \ d.2, e ⊆ T' := by
      intro d hd
      obtain ⟨-, -, hH⟩ := hD d hd
      rcases mem_union.1 (hH he) with h1 | h1
      · exact mem_edgesOf.1 h1
      · exact absurd ((hfacts d hd).2.1 e h1) he3
    rw [sum_congr rfl fun d hd => by rw [hFH d hd]]
    rcases Nat.eq_or_lt_of_le (show 4 ≤ j' by omega) with hj4 | hj5
    · -- `j' = 4`: WS3
      have hjj4 : j = 4 := by omega
      have hF0 : ∀ d ∈ D, d.2 = ∅ := fun d hd => card_eq_zero.1 (by
        obtain ⟨-, ⟨-, -, hFc, -⟩, -⟩ := hD d hd; omega)
      rw [sum_congr rfl fun d hd => by rw [hF0 d hd, prod_empty], sum_const, nsmul_eq_mul,
        mul_one]
      obtain ⟨hec, T0, hT0, heT0⟩ := heZ d0 hd0
      have heT : ¬ e ⊆ T := by
        intro heT
        obtain ⟨hE, ⟨hT, -, -, -⟩, -⟩ := hD d0 hd0
        have hT0S := (mem_sdiff.1 (mem_sdiff.1 hT0).1)
        have hlin := (h.1 _ hE).2.2 T hT T0 hT0S.1 (fun h' => hT0S.2 (h' ▸ mem_singleton_self T))
        have := card_le_card (subset_inter heT heT0)
        omega
      have hcount : (D.card : ℝ) ≤ z := by
        refine le_trans ?_ (h.2.2.2.1 hj4.symm T e hec heT)
        have := card_le_card_of_injOn (fun d : Finset (Finset V) × Finset (Finset V) => d.1)
          (s := D) (t := 𝔉.filter (fun S => T ∈ S ∧ ∃ T' ∈ S, lev U k T' = k ∧ e ⊆ T'))
          (fun d hd => by
            obtain ⟨hE, ⟨hT, -, -, hk⟩, -⟩ := hD d hd
            obtain ⟨-, T', hT', heT'⟩ := heZ d hd
            exact mem_filter.2 ⟨hE, hT, T', (mem_sdiff.1 (mem_sdiff.1 hT').1).1,
              lev_eq_k (hk T' hT'), heT'⟩)
          (fun d hd d' hd' hdd => Prod.ext hdd (by rw [hF0 d hd, hF0 d' hd']))
        exact_mod_cast this
      calc (D.card : ℝ) ≤ z := hcount
        _ ≤ y * p ^ (3 * (j - 3)) * (U k).card := hyz
        _ = 1 * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by
            rw [hjj4]; simp
        _ ≤ C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by gcongr
    · -- `j' > 4`: sum over the triangles `T' ⊇ e` inside `U_k`
      set TT := univ.filter (fun T' : Finset V => T'.card = 3 ∧ e ⊆ T' ∧ T' ⊆ U k) with hTT
      have hTTc : (TT.card : ℝ) ≤ (U k).card := by
        exact_mod_cast card_tri_edge_le e (U k) (heZ d0 hd0).1
      have hstep : ∑ d ∈ D, ∏ x ∈ d.2, lam U k x ≤
          ∑ T' ∈ TT, ∑ d ∈ D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2), ∏ x ∈ d.2, lam U k x := by
        rw [sum_comm' (t' := D) (s' := fun d => TT.filter (fun T' => T' ∈ (d.1 \ {T}) \ d.2))
          (by intro T' d; simp only [mem_filter]; tauto)]
        refine sum_le_sum fun d hd => ?_
        obtain ⟨-, ⟨-, -, -, hk⟩, -⟩ := hD d hd
        obtain ⟨-, T', hT', heT'⟩ := heZ d hd
        have hmem : T' ∈ TT.filter (fun T' => T' ∈ (d.1 \ {T}) \ d.2) :=
          mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, (hfacts d hd).2.2.2.1 T' hT', heT', hk T' hT'⟩,
            hT'⟩
        rw [sum_const, nsmul_eq_mul]
        have h1 : (1 : ℝ) ≤ (TT.filter (fun T' => T' ∈ (d.1 \ {T}) \ d.2)).card := by
          exact_mod_cast card_pos.2 ⟨T', hmem⟩
        have h2 : 0 ≤ ∏ x ∈ d.2, lam U k x := prod_nonneg fun x _ => lam_nonneg x
        nlinarith
      refine hstep.trans ?_
      have hfib : ∀ T' ∈ TT, (∑ d ∈ D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2),
          ∏ x ∈ d.2, lam U k x) * (U k).card ≤
          C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by
        intro T' _
        rcases (D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2)).eq_empty_or_nonempty with hF0 | ⟨d1, hd1⟩
        · rw [hF0, sum_empty, zero_mul]; exact hB0
        obtain ⟨hd1D, hT'1⟩ := mem_filter.1 hd1
        have hTT' : T ≠ T' := fun h' => (mem_sdiff.1 (mem_sdiff.1 hT'1).1).2 (h' ▸ mem_singleton_self T)
        have hvj : vj j' {T, T'} = 5 := by rw [vj_mid (by rw [card_pair hTT']) (by rw [card_pair hTT']; omega), card_pair hTT']
        have hmain := sum_data_A1 hU hn zero_le_one hz h (D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2))
          (fun d => d.1) (fun d => d.2) (insert_nonempty T {T'}) (j' - j)
          (fun d _ d' _ h1 h2 => Prod.ext h1 h2) (fun d hd => by
            obtain ⟨hdD, hT'd⟩ := mem_filter.1 hd
            obtain ⟨hE, ⟨hT, hF, hFc, hk⟩, -⟩ := hD d hdD
            obtain ⟨hT'1, hT'F⟩ := mem_sdiff.1 hT'd
            obtain ⟨hT'S, -⟩ := mem_sdiff.1 hT'1
            refine ⟨hE, insert_subset hT (singleton_subset_iff.2 hT'S), ?_, hFc, ?_⟩
            · intro x hx
              obtain ⟨hx1, hx2⟩ := mem_sdiff.1 (hF hx)
              refine mem_sdiff.2 ⟨hx1, fun hx3 => ?_⟩
              rcases mem_insert.1 hx3 with h3 | h3
              · exact hx2 (h3 ▸ mem_singleton_self T)
              · exact hT'F ((mem_singleton.1 h3) ▸ hx)
            · intro x hx
              obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
              obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
              exact hk x (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx3, fun h5 => hx4 (by
                rw [mem_singleton.1 h5]; exact mem_insert_self _ _)⟩, hx2⟩))
        rw [hvj, one_pow, mul_one] at hmain
        simp only [piLev_one] at hmain
        have hz' : C * z * ((U k).card : ℝ) ^ j' ≤
            C * (y * p ^ (3 * (j - 3)) * (U k).card) * ((U k).card : ℝ) ^ j' := by gcongr
        refine le_of_mul_le_mul_right ?_ (pow_pos hn0 (4 + (j' - j)))
        calc (∑ d ∈ D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2), ∏ x ∈ d.2, lam U k x) *
              (U k).card * ((U k).card : ℝ) ^ (4 + (j' - j))
            = (∑ d ∈ D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2), ∏ x ∈ d.2, lam U k x) *
              ((U k).card : ℝ) ^ (5 + (j' - j)) := by
              rw [mul_assoc, ← pow_succ', show 4 + (j' - j) + 1 = 5 + (j' - j) by omega]
          _ ≤ C * z * ((U k).card : ℝ) ^ j' := hmain
          _ ≤ C * (y * p ^ (3 * (j - 3)) * (U k).card) * ((U k).card : ℝ) ^ j' := hz'
          _ = C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) *
              ((U k).card : ℝ) ^ (4 + (j' - j)) := by
              have e1 : ((U k).card : ℝ) * ((U k).card : ℝ) ^ j' =
                  ((U k).card : ℝ) ^ (j - 3) * ((U k).card : ℝ) ^ (4 + (j' - j)) := by
                rw [← pow_succ', ← pow_add]; congr 1; omega
              calc C * (y * p ^ (3 * (j - 3)) * ((U k).card : ℝ)) * ((U k).card : ℝ) ^ j'
                  = C * y * p ^ (3 * (j - 3)) * (((U k).card : ℝ) * ((U k).card : ℝ) ^ j') := by
                    ring
                _ = _ := by rw [e1]; ring
      calc ∑ T' ∈ TT, ∑ d ∈ D.filter (fun d => T' ∈ (d.1 \ {T}) \ d.2), ∏ x ∈ d.2, lam U k x
          ≤ ∑ _T' ∈ TT, C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) / (U k).card := by
            refine sum_le_sum fun T' hT' => ?_
            rw [le_div_iff₀ hn0]
            exact hfib T' hT'
        _ = (TT.card : ℝ) * (C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) /
              (U k).card) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (U k).card * (C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) / (U k).card) :=
            mul_le_mul_of_nonneg_right hTTc (by positivity)
        _ = C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by
            field_simp
  · -- a planted triangle: Lemma 7.1(1) with `𝓠 = {T} ∪ ℋ³`
    have hH3F : ∀ d ∈ D, H3 ⊆ d.2 := by
      intro d hd x hx
      obtain ⟨hxH, hx3⟩ := mem_filter.1 hx
      obtain ⟨-, -, hH⟩ := hD d hd
      rcases mem_union.1 (hH hxH) with h1 | h1
      · have := (mem_edgesOf.1 h1).1; omega
      · exact h1
    have hFH : ∀ d ∈ D, d.2 \ H = d.2 \ H3 := by
      intro d hd
      ext x
      simp only [mem_sdiff, hH3, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 h3.1⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, fun h3 => h2 ⟨h3, (hfacts d hd).2.1 x h1⟩⟩
    rw [sum_congr rfl fun d hd => by rw [hFH d hd]]
    have hTH3 : T ∉ H3 := fun hT => by
      obtain ⟨-, ⟨-, hF, -, -⟩, -⟩ := hD d0 hd0
      exact (mem_sdiff.1 (hF (hH3F d0 hd0 hT))).2 (mem_singleton_self T)
    have hH3c : H3.card ≤ j' - j := by
      obtain ⟨-, ⟨-, -, hFc, -⟩, -⟩ := hD d0 hd0
      exact hFc ▸ card_le_card (hH3F d0 hd0)
    have hQc : (insert T H3).card = H3.card + 1 := card_insert_of_notMem hTH3
    have hvj : vj j' (insert T H3) = H3.card + 4 := by
      rw [vj_mid (by rw [hQc]; have := hH3ne.card_pos; omega) (by rw [hQc]; omega), hQc]
    have hmain := sum_data_A1 hU hn zero_le_one hz h D (fun d => d.1) (fun d => d.2 \ H3)
      (insert_nonempty T H3) (j' - j - H3.card)
      (fun d hd d' hd' h1 h2 => Prod.ext h1 (by
        rw [← sdiff_union_of_subset (hH3F d hd), ← sdiff_union_of_subset (hH3F d' hd')]
        try simp only at h2
        rw [h2]))
      (fun d hd => by
        obtain ⟨hE, ⟨hT, hF, hFc, hk⟩, -⟩ := hD d hd
        refine ⟨hE, insert_subset hT ((hH3F d hd).trans (hF.trans sdiff_subset)), ?_, ?_, ?_⟩
        · intro x hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          obtain ⟨hx3, hx4⟩ := mem_sdiff.1 (hF hx1)
          refine mem_sdiff.2 ⟨hx3, fun hx5 => ?_⟩
          rcases mem_insert.1 hx5 with h5 | h5
          · exact hx4 (h5 ▸ mem_singleton_self T)
          · exact hx2 h5
        · rw [card_sdiff_of_subset (hH3F d hd), hFc]
        · intro x hx
          obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
          obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
          refine hk x (mem_sdiff.2 ⟨mem_sdiff.2 ⟨hx3, fun h5 => hx4 (by
            rw [mem_singleton.1 h5]; exact mem_insert_self _ _)⟩, fun h6 => hx2 (mem_sdiff.2
              ⟨h6, fun h7 => hx4 (mem_insert_of_mem h7)⟩)⟩))
    rw [hvj, one_pow, mul_one] at hmain
    simp only [piLev_one] at hmain
    have hz' : C * z * ((U k).card : ℝ) ^ j' ≤
        C * (y * p ^ (3 * (j - 3)) * (U k).card) * ((U k).card : ℝ) ^ j' := by gcongr
    refine le_of_mul_le_mul_right ?_ (pow_pos hn0 (H3.card + 4 + (j' - j - H3.card)))
    calc (∑ d ∈ D, ∏ x ∈ d.2 \ H3, lam U k x) *
          ((U k).card : ℝ) ^ (H3.card + 4 + (j' - j - H3.card))
        ≤ C * z * ((U k).card : ℝ) ^ j' := hmain
      _ ≤ C * (y * p ^ (3 * (j - 3)) * (U k).card) * ((U k).card : ℝ) ^ j' := hz'
      _ = C * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) *
          ((U k).card : ℝ) ^ (H3.card + 4 + (j' - j - H3.card)) := by
          have e1 : ((U k).card : ℝ) * ((U k).card : ℝ) ^ j' =
              ((U k).card : ℝ) ^ (j - 3) * ((U k).card : ℝ) ^ (H3.card + 4 + (j' - j - H3.card)) := by
            rw [← pow_succ', ← pow_add]; congr 1; omega
          calc C * (y * p ^ (3 * (j - 3)) * ((U k).card : ℝ)) * ((U k).card : ℝ) ^ j'
              = C * y * p ^ (3 * (j - 3)) * (((U k).card : ℝ) * ((U k).card : ℝ) ^ j') := by ring
            _ = _ := by rw [e1]; ring

/-- **Lemma 7.4** (Kwan–Sah–Sawhney–Simkin): let `4 ≤ j ≤ j'`, `𝔉_{j'}` `(y, z)`-well-spread,
`0 ≤ p ≤ 1`, `T` a triangle of `K_N[U_k]`, and the weight system `π_T = 1/|U_{lev T}|` on triangles,
`π_e = p` on edges. If `z/n ≤ y p^{3(j−3)}` then
`κ(𝔅_{T,j,j'}) = O(y p^{3(j−3)} n^{j−3})`; explicitly `≤ 2^{j'} (j'+1)^k y p^{3(j−3)} n^{j−3}`. -/
theorem lemma_7_4 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z) (h : IsWellSpread U k j' y z 𝔉) (hj : 4 ≤ j)
    (hjj : j ≤ j') {T : Finset V} (hT3 : T.card = 3)
    (hyz : z ≤ y * p ^ (3 * (j - 3)) * (U k).card) :
    kappa (Bcfg U k 𝔉 T j j') (piB U k p) ≤
      2 ^ j' * ((j' : ℝ) + 1) ^ k * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by
  refine kappa_le fun H => ?_
  unfold Bcfg
  rw [psi_count_fun]
  refine bcfg_bound hU hn hp0 hp1 hy hz h hj hjj hT3 hyz H _ fun d hd => ?_
  obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
  exact ⟨(mem_product.1 hd1).1, hd2, hd3⟩

end KSSS.Sec7
