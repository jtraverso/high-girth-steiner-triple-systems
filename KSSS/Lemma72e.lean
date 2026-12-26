/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma72d

/-!
# Lemma 7.2(4)

For a triangle `T`, `4 ≤ j ≤ g` and `c ≤ j − 4`, the multiset `𝔎^{(4)}_{T,j,c−1}` (`K4`) collects, for
every `𝓢 ∈ 𝔉_j` containing `T`, every `𝓞 ⊆ 𝓢 ∖ {T}` of exactly `j − c − 2` triangles inside `U_k`,
and every `𝓢' ∈ 𝔉_{j'}` (`5 ≤ j' ≤ g`) with `|𝓢' ∩ (𝓞 ∪ {T})| = 2` and `𝓢' ⊄ 𝓢`, one copy of
`(𝓢 ∪ 𝓢') ∖ (𝓞 ∪ {T})`.

**Lemma 7.2(4)** (`lemma_7_2_four`): `κ(𝔎^{(4)}_{T,j,c−1}) · n^{c+3} ≤ g 2^{6g+4} (g+1)^{2k} z² w^{2g} n^j`,
i.e. `κ = O(z² w^{2g} n^{j−c−3})` (`w, z ≥ 1`). The hypothesis `T ⊆ U_k` of the paper is not needed
in this proof (the triangle `T` is never a free factor of the weight).

Classes (as in the paper, trace form): (A) WS1 for `𝓢 ∩ (ℋ ∪ {T})` and `𝓢' ∩ (𝓢 ∪ ℋ)`; (B) the reversed
order, WS1 for `𝓢' ∩ (ℋ ∪ {T})` and `𝓢 ∩ (𝓢' ∪ ℋ ∪ {T})`; (C) `|ℋ| = 1`, `𝓢' ∖ ℋ = 𝓢 ∖ {T}` (WS2).
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {y z : ℝ}

/-- The multiset `𝔎^{(4)}_{T,j,c−1}` of Lemma 7.2(4): data `(𝓞, (𝓢, 𝓢'))`. -/
def K4 (U : ℕ → Finset V) (k g : ℕ) (𝔉 : ℕ → Finset (Finset (Finset V))) (T : Finset V)
    (j c : ℕ) (𝓚 : Finset (Finset V)) : ℕ :=
  ∑ j' ∈ Icc 5 g, (((univ : Finset (Finset (Finset V))) ×ˢ (𝔉 j ×ˢ 𝔉 j')).filter (fun d =>
    (T ∈ d.2.1 ∧ d.1 ⊆ d.2.1 \ {T} ∧ d.1.card = j - c - 2 ∧ (∀ T'' ∈ d.1, T'' ⊆ U k) ∧
      (d.2.2 ∩ insert T d.1).card = 2 ∧ ¬ d.2.2 ⊆ d.2.1) ∧
    (d.2.1 ∪ d.2.2) \ insert T d.1 = 𝓚)).card

theorem arith4 {g j j' k a c M : ℕ} {w z N1 N2 m : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (h1 : 0 ≤ N1)
    (h2 : 0 ≤ N2) (hm : m ≤ 2 ^ g) (hm0 : 0 ≤ m) (hj : j ≤ g) (hj' : j' ≤ g)
    (hac : a + c ≤ 5 * g + 2) :
    w ^ M * m * (2 ^ a * (((j : ℝ) + 1) ^ k * z * N1)) * (2 ^ c * (((j' : ℝ) + 1) ^ k * z * N2)) ≤
      2 ^ (6 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ M * (N1 * N2) := by
  have e1 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1) k
  have e2 : ((j' : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj' 1) k
  have e3 : (2 : ℝ) ^ a * 2 ^ c ≤ 2 ^ (5 * g + 2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hac
  calc _ = m * (2 ^ a * 2 ^ c) * (((j : ℝ) + 1) ^ k * ((j' : ℝ) + 1) ^ k) *
        (z ^ 2 * w ^ M * (N1 * N2)) := by ring
    _ ≤ 2 ^ g * 2 ^ (5 * g + 2) * (((g : ℝ) + 1) ^ k * ((g : ℝ) + 1) ^ k) *
        (z ^ 2 * w ^ M * (N1 * N2)) := by gcongr
    _ = _ := by
        rw [← pow_add, ← pow_add, ← two_mul, show g + (5 * g + 2) = 6 * g + 2 by omega]; ring

omit [Fintype V] in
theorem incl4A {S S' H O : Finset (Finset V)} {T : Finset V} (hTS : T ∈ S) (hO : O ⊆ S \ {T}) :
    ((S \ insert T H) ∪ (S' \ (S ∪ H))) \ O ⊆ ((S ∪ S') \ insert T O) \ H := by
  intro x hx
  simp only [mem_sdiff, mem_union, mem_insert] at hx ⊢
  obtain ⟨hx1 | hx1, hxO⟩ := hx
  · obtain ⟨hxS, hxT⟩ := hx1
    refine ⟨⟨Or.inl hxS, ?_⟩, fun h => hxT (Or.inr h)⟩
    rintro (h | h)
    · exact hxT (Or.inl h)
    · exact hxO h
  · obtain ⟨hxS', hxSH⟩ := hx1
    refine ⟨⟨Or.inr hxS', ?_⟩, fun h => hxSH (Or.inr h)⟩
    rintro (h | h)
    · exact hxSH (Or.inl (h ▸ hTS))
    · exact hxSH (Or.inl (mem_sdiff.1 (hO h)).1)

omit [Fintype V] in
theorem incl4B {S S' H O : Finset (Finset V)} {T : Finset V} :
    ((S' \ insert T H) ∪ (S \ insert T (S' ∪ H))) \ O ⊆ ((S ∪ S') \ insert T O) \ H := by
  intro x hx
  simp only [mem_sdiff, mem_union, mem_insert] at hx ⊢
  obtain ⟨hx1 | hx1, hxO⟩ := hx
  · obtain ⟨hxS', hxT⟩ := hx1
    refine ⟨⟨Or.inr hxS', ?_⟩, fun h => hxT (Or.inr h)⟩
    rintro (h | h)
    · exact hxT (Or.inl h)
    · exact hxO h
  · obtain ⟨hxS, hxT⟩ := hx1
    refine ⟨⟨Or.inl hxS, ?_⟩, fun h => hxT (Or.inr (Or.inr h))⟩
    rintro (h | h)
    · exact hxT (Or.inl h)
    · exact hxO h

set_option maxHeartbeats 1600000 in
/-- Lemma 7.2(4) for one `j'` and one planted set `ℋ`. -/
theorem k4_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 1 ≤ z)
    {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) {T : Finset V} {j c j' : ℕ}
    (hcj : c + 4 ≤ j) (hjg : j ≤ g) (hj' : j' ∈ Icc 5 g) (H : Finset (Finset V))
    (D : Finset (Finset (Finset V) × (Finset (Finset V) × Finset (Finset V))))
    (hD : ∀ d ∈ D, d.2.1 ∈ 𝔉 j ∧ d.2.2 ∈ 𝔉 j' ∧ (T ∈ d.2.1 ∧ d.1 ⊆ d.2.1 \ {T} ∧
      d.1.card = j - c - 2 ∧ (∀ T'' ∈ d.1, T'' ⊆ U k) ∧ (d.2.2 ∩ insert T d.1).card = 2 ∧
      ¬ d.2.2 ⊆ d.2.1) ∧ H ⊆ (d.2.1 ∪ d.2.2) \ insert T d.1) :
    (∑ d ∈ D, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
      ((U k).card : ℝ) ^ (j' + c + 3) ≤
      2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
        (((U k).card : ℝ) ^ j * ((U k).card : ℝ) ^ j') := by
  obtain ⟨hj5', hjg'⟩ := mem_Icc.1 hj'
  have hF := h j (by omega) hjg
  have hF' := h j' (by omega) hjg'
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hw0 : 0 ≤ w := by linarith
  set n : ℝ := ((U k).card : ℝ) with hndef
  set B : ℝ := 2 ^ (6 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
    (n ^ j * n ^ j') with hB
  have hB0 : 0 ≤ B := by
    rw [hB]
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg hw0 _))
      (by positivity)
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty, zero_mul]
    have : (0 : ℝ) ≤ 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg hw0 _)
    positivity
  have hHc : H.card ≤ 2 * g := by
    obtain ⟨hS, hS', -, hH⟩ := hD d0 hd0
    have h1 := card_le_card hH
    have h2 := card_le_card (sdiff_subset (s := d0.2.1 ∪ d0.2.2) (t := insert T d0.1))
    have h3 := card_union_le d0.2.1 d0.2.2
    have h4 := (hF.1 _ hS).1
    have h5 := (hF'.1 _ hS').1
    omega
  have hFc : ∀ d ∈ D, (((d.2.1 ∪ d.2.2) \ insert T d.1) \ H).card ≤ 2 * g := by
    intro d hd
    have h2 := card_le_card (sdiff_subset (s := (d.2.1 ∪ d.2.2) \ insert T d.1) (t := H))
    have h2' := card_le_card (sdiff_subset (s := d.2.1 ∪ d.2.2) (t := insert T d.1))
    have h3 := card_union_le d.2.1 d.2.2
    have h4 := (hF.1 _ (hD d hd).1).1
    have h5 := (hF'.1 _ (hD d hd).2.1).1
    omega
  have hOH : ∀ d ∈ D, Disjoint d.1 H ∧ T ∉ H := by
    intro d hd
    have hH := (hD d hd).2.2.2
    exact ⟨disjoint_left.2 fun x hx hxH => (mem_sdiff.1 (hH hxH)).2 (mem_insert_of_mem hx),
      fun h' => (mem_sdiff.1 (hH h')).2 (mem_insert_self _ _)⟩
  have hO2 : ∀ d ∈ D, 2 ≤ d.1.card := fun d hd => by
    have := (hD d hd).2.2.1.2.2.1; omega
  have hNO : ∀ d ∈ D, j' + c + 3 + d.1.card = j + j' + 1 := fun d hd => by
    have := (hD d hd).2.2.1.2.2.1; omega
  have hpow : ∀ d ∈ D, d.1 ∈ d.2.1.powerset ∧ (d.2.1.powerset).card ≤ 2 ^ j := fun d hd =>
    ⟨mem_powerset.2 ((hD d hd).2.2.1.2.1.trans sdiff_subset), by
      rw [card_powerset]
      exact Nat.pow_le_pow_right (by norm_num) (by have := (hF.1 _ (hD d hd).1).1; omega)⟩
  have h2g : ((2 : ℝ) ^ j) ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hjg
  set C1 : Finset (Finset V) × (Finset (Finset V) × Finset (Finset V)) → Prop := fun d =>
    j + j' + 1 ≤ (d.2.1 \ insert T H).card + (d.2.2 \ (d.2.1 ∪ H)).card +
      vj j (d.2.1 ∩ insert T H) + vj j' (d.2.2 ∩ (d.2.1 ∪ H)) with hC1
  set C2 : Finset (Finset V) × (Finset (Finset V) × Finset (Finset V)) → Prop := fun d =>
    j' + j + 1 ≤ (d.2.2 \ insert T H).card + (d.2.1 \ insert T (d.2.2 ∪ H)).card +
      vj j' (d.2.2 ∩ insert T H) + vj j (d.2.1 ∩ insert T (d.2.2 ∪ H)) with hC2
  rw [← sum_filter_add_sum_filter_not D C1,
    ← sum_filter_add_sum_filter_not (D.filter (fun d => ¬ C1 d)) C2]
  -- class (A)
  have hA1 : (∑ d ∈ D.filter C1, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
      n ^ (j' + c + 3) ≤ B := by
    have := classA_gen hU hn hw hz0 hF hF' (M := 2 * g) (N := j' + c + 3) (m := 2 ^ j)
      (D.filter C1) (fun b => b.1.powerset) Prod.fst Prod.snd (fun b b' h1 h2 => Prod.ext h1 h2)
      (fun d => ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H)
      (insert T H) (fun S => S ∪ H) (j + H.card) (fun d hd' => by
        obtain ⟨hd, hC⟩ := mem_filter.1 hd'
        obtain ⟨hS, hS', ⟨hTS, hO, -, hOU, hS'2, -⟩, -⟩ := hD d hd
        obtain ⟨hOH', hTH⟩ := hOH d hd
        have hne : (d.2.2 ∩ (d.2.1 ∪ H)).Nonempty := by
          have : (d.2.2 ∩ insert T d.1).Nonempty := card_pos.1 (by omega)
          obtain ⟨x, hx⟩ := this
          refine ⟨x, mem_inter.2 ⟨(mem_inter.1 hx).1, mem_union_left _ ?_⟩⟩
          rcases mem_insert.1 (mem_inter.1 hx).2 with h1 | h1
          · rw [h1]; exact hTS
          · exact (mem_sdiff.1 (hO h1)).1
        refine ⟨hS, hS', (hpow d hd).1, (hpow d hd).2, ⟨T, mem_inter.2 ⟨hTS, mem_insert_self _ _⟩⟩,
          hne, ?_, ?_⟩
        · have := card_union_le d.2.1 H
          have := (hF.1 _ hS).1
          omega
        · refine datum_bound2 hU hn hw (incl4A hTS hO)
            (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
              (mem_union_left _ (mem_sdiff.1 hx).1))
            (fun x hx => mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 (hO hx)).1, fun h' =>
              (mem_insert.1 h').elim (fun h'' => (mem_sdiff.1 (hO hx)).2 (mem_singleton.2 h''))
                (disjoint_left.1 hOH' hx)⟩)) hOU (hFc d hd) ?_
          rw [hNO d hd]; exact hC)
    refine this.trans ?_
    have hZ : (insert T H).card + (j + H.card) ≤ 5 * g + 2 := by
      have := card_insert_le T H; omega
    have h2j : (((2 ^ j : ℕ) : ℝ)) ≤ 2 ^ g := by push_cast; exact h2g
    exact arith4 hw0 hz0 (by positivity) (by positivity) h2j (by positivity) hjg hjg' hZ
  -- class (B)
  have hA2 : (∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter C2,
      ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) * n ^ (j' + c + 3) ≤ B := by
    have := classA_gen hU hn hw hz0 hF' hF (M := 2 * g) (N := j' + c + 3) (m := 2 ^ j)
      ((D.filter (fun d => ¬ C1 d)).filter C2) (fun b => b.1.powerset) Prod.snd Prod.fst
      (fun b b' h1 h2 => Prod.ext h2 h1) (fun d => ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H)
      (insert T H) (fun S' => insert T (S' ∪ H)) (j' + H.card + 1) (fun d hd' => by
        obtain ⟨hd1, hC⟩ := mem_filter.1 hd'
        obtain ⟨hd, hnC1⟩ := mem_filter.1 hd1
        obtain ⟨hS, hS', ⟨hTS, hO, -, hOU, hS'2, hS'S⟩, hH⟩ := hD d hd
        obtain ⟨hOH', hTH⟩ := hOH d hd
        obtain ⟨hSH, hS'SH⟩ := side4 (hF.1 _ hS).1 hTS hO (card_pos.1 (by have := hO2 d hd; omega))
          hOH' hTH hS'2 hnC1 (hF'.1 _ hS').1
        have hne1 : (d.2.2 ∩ insert T H).Nonempty := by
          by_contra hcon
          refine hS'S fun x hx => ?_
          rcases mem_union.1 (hS'SH hx) with h1 | h1
          · exact h1
          · exact absurd ⟨x, mem_inter.2 ⟨hx, mem_insert_of_mem h1⟩⟩ hcon
        refine ⟨hS', hS, (hpow d hd).1, (hpow d hd).2, hne1,
          ⟨T, mem_inter.2 ⟨hTS, mem_insert_self _ _⟩⟩, ?_, ?_⟩
        · have := card_insert_le T (d.2.2 ∪ H)
          have := card_union_le d.2.2 H
          have := (hF'.1 _ hS').1
          omega
        · have hb := datum_bound2 (P1 := d.2.2 \ insert T H) (P2 := d.2.1 \ insert T (d.2.2 ∪ H))
            (O := d.1) hU hn hw incl4B
            (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
              (mem_insert_of_mem (mem_union_left _ (mem_sdiff.1 hx).1)))
            (fun x hx => by
              have hxS := (mem_sdiff.1 (hO hx)).1
              have hxT : x ≠ T := fun h' => (mem_sdiff.1 (hO hx)).2 (mem_singleton.2 h')
              have hxH : x ∉ H := disjoint_left.1 hOH' hx
              by_cases hxS' : x ∈ d.2.2
              · exact mem_union_left _ (mem_sdiff.2 ⟨hxS', fun h' =>
                  (mem_insert.1 h').elim hxT hxH⟩)
              · refine mem_union_right _ (mem_sdiff.2 ⟨hxS, fun h' => ?_⟩)
                rcases mem_insert.1 h' with h1 | h1
                · exact hxT h1
                · exact (mem_union.1 h1).elim hxS' hxH)
            hOU (hFc d hd) (N := j' + c + 3) (M := 2 * g) (v1 := vj j' (d.2.2 ∩ insert T H))
            (v2 := vj j (d.2.1 ∩ insert T (d.2.2 ∪ H))) (by rw [hNO d hd]; omega)
          exact hb)
    refine this.trans ?_
    have hZ : (insert T H).card + (j' + H.card + 1) ≤ 5 * g + 2 := by
      have := card_insert_le T H; omega
    have h2j : (((2 ^ j : ℕ) : ℝ)) ≤ 2 ^ g := by push_cast; exact h2g
    have := arith4 (M := 2 * g) (k := k) hw0 hz0 (by positivity : (0 : ℝ) ≤ n ^ j')
      (by positivity : (0 : ℝ) ≤ n ^ j) h2j (by positivity) hjg' hjg hZ
    rw [mul_comm (n ^ j') (n ^ j)] at this
    exact this
  -- class (C)
  have hB3 : (∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter (fun d => ¬ C2 d),
      ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) * n ^ (j' + c + 3) ≤ B := by
    set D3 := (D.filter (fun d => ¬ C1 d)).filter (fun d => ¬ C2 d) with hD3
    have hD3m : ∀ d ∈ D3, d ∈ D ∧ ¬ C1 d ∧ ¬ C2 d := fun d hd =>
      ⟨(mem_filter.1 (mem_filter.1 hd).1).1, (mem_filter.1 (mem_filter.1 hd).1).2,
        (mem_filter.1 hd).2⟩
    rcases D3.eq_empty_or_nonempty with h0 | ⟨d3, hd3⟩
    · rw [h0, sum_empty, zero_mul]; exact hB0
    have hCf : ∀ d ∈ D3, H.card = 1 ∧ d.2.2 \ H = d.2.1 \ {T} ∧ H ⊆ d.2.2 := by
      intro d hd
      obtain ⟨hdD, hn1', hn2'⟩ := hD3m d hd
      obtain ⟨hS, hS', ⟨hTS, hO, -, -, hS'2, hS'S⟩, hH⟩ := hD d hdD
      obtain ⟨hOH', hTH⟩ := hOH d hdD
      obtain ⟨hSH, hS'SH⟩ := side4 (hF.1 _ hS).1 hTS hO (card_pos.1 (by have := hO2 d hdD; omega))
        hOH' hTH hS'2 hn1' (hF'.1 _ hS').1
      have hHK : H ⊆ d.2.1 ∪ d.2.2 := hH.trans sdiff_subset
      obtain ⟨h1, h2⟩ := side4B (hF.1 _ hS).1 (hF'.1 _ hS').1 hTS hO hOH' hTH hS'2 hS'S hHK hSH
        hS'SH hn2'
      refine ⟨h1, h2, fun x hx => ?_⟩
      rcases mem_union.1 (hHK hx) with h3 | h3
      · have : x ∈ d.2.1 ∩ H := mem_inter.2 ⟨h3, hx⟩
        rw [hSH] at this; exact absurd this (notMem_empty _)
      · exact h3
    obtain ⟨hH1, -, -⟩ := hCf d3 hd3
    obtain ⟨T', hT'⟩ := card_eq_one.1 hH1
    have hjj : j' = j := by
      obtain ⟨hdD, -, -⟩ := hD3m d3 hd3
      obtain ⟨hS, hS', ⟨hTS, -⟩, -⟩ := hD d3 hdD
      obtain ⟨-, h2, h3⟩ := hCf d3 hd3
      have c1 := card_sdiff_of_subset h3
      have c2 := card_sdiff_of_subset (singleton_subset_iff.2 hTS)
      rw [h2, c2, card_singleton, hH1] at c1
      have := (hF.1 _ hS).1; have := (hF'.1 _ hS').1; have := card_pos.2 ⟨T, hTS⟩
      omega
    have hper : ∀ d ∈ D3, (∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
        n ^ (j' + c + 3) ≤ w ^ (2 * g) * (∏ x ∈ d.2.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j' := by
      intro d hd
      have hdD := (hD3m d hd).1
      obtain ⟨hS, -, ⟨hTS, hO, -, hOU, -, -⟩, -⟩ := hD d hdD
      obtain ⟨-, h2, -⟩ := hCf d hd
      have hincl : ((d.2.1 \ {T}) ∪ ∅) \ d.1 ⊆ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H := by
        intro x hx
        simp only [union_empty, mem_sdiff, mem_singleton] at hx
        obtain ⟨⟨hxS, hxT⟩, hxO⟩ := hx
        refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨mem_union_left _ hxS, fun h' =>
          (mem_insert.1 h').elim hxT hxO⟩, fun hxH => ?_⟩
        have : x ∈ d.2.1 \ {T} := mem_sdiff.2 ⟨hxS, fun h' => hxT (mem_singleton.1 h')⟩
        rw [← h2] at this
        exact (mem_sdiff.1 this).2 hxH
      have hc : (d.2.1 \ {T}).card + 3 = j := by
        rw [card_sdiff_of_subset (singleton_subset_iff.2 hTS), card_singleton]
        have := (hF.1 _ hS).1; have := card_pos.2 ⟨T, hTS⟩; omega
      have hb := datum_bound2 (P2 := ∅) (v1 := 4) (v2 := j') hU hn hw hincl
        (disjoint_empty_right _) (fun x hx => mem_union_left _ (hO hx)) hOU (hFc d hdD)
        (N := j' + c + 3) (by rw [card_empty, hNO d hdD]; omega)
      rw [prod_empty, one_mul] at hb
      calc _ ≤ _ := hb
        _ = _ := by ring
    have h2 := sum_fiber_snd D3 (fun b => b.1.powerset) (2 ^ j) (fun d hd =>
        ⟨(hpow d (hD3m d hd).1).2, (hpow d (hD3m d hd).1).1⟩)
      (fun b => w ^ (2 * g) * (∏ x ∈ b.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j')
      (fun b => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hw0 _)
        (prod_nlam_nonneg hU hn (b.1 \ {T}))) (pow_nonneg hn0.le _)) (pow_nonneg hn0.le _))
    have hsubW : D3.image Prod.snd ⊆ ws2Pairs (𝔉 j) T T' := by
      intro b hb
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hb
      have hdD := (hD3m d hd).1
      obtain ⟨hS, hS', ⟨hTS, -, -, -, -, hS'S⟩, -⟩ := hD d hdD
      obtain ⟨-, h2, h3⟩ := hCf d hd
      rw [hT'] at h2 h3
      refine mem_filter.2 ⟨mem_product.2 ⟨hS, hjj ▸ hS'⟩, fun h' => hS'S (h' ▸ subset_rfl), hTS,
        h3 (mem_singleton_self _), h2.symm⟩
    have hws := ws2_sum hU hn hF hz0 (by omega) T T'
    have hj2 : ((2 ^ j : ℕ) : ℝ) ≤ 2 ^ g := by push_cast; exact h2g
    calc (∑ d ∈ D3, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
          n ^ (j' + c + 3)
        ≤ ∑ d ∈ D3, w ^ (2 * g) * (∏ x ∈ d.2.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j' := by
          rw [sum_mul]; exact sum_le_sum hper
      _ ≤ ((2 ^ j : ℕ) : ℝ) * ∑ b ∈ D3.image Prod.snd, w ^ (2 * g) *
            (∏ x ∈ b.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j' := h2
      _ = ((2 ^ j : ℕ) : ℝ) * w ^ (2 * g) * n ^ j' * ((∑ b ∈ D3.image Prod.snd,
            ∏ x ∈ b.1 \ {T}, n * lam U k x) * n ^ 4) := by
          rw [sum_mul, mul_sum, mul_sum]
          refine sum_congr rfl fun b _ => by ring
      _ ≤ ((2 ^ j : ℕ) : ℝ) * w ^ (2 * g) * n ^ j' * ((∑ p ∈ ws2Pairs (𝔉 j) T T',
            ∏ x ∈ p.1 \ {T}, n * lam U k x) * n ^ 4) := by
          gcongr
          exact fun p _ _ => prod_nlam_nonneg hU hn _
      _ ≤ ((2 ^ j : ℕ) : ℝ) * w ^ (2 * g) * n ^ j' * (((j : ℝ) + 1) ^ k * z * n ^ j) := by
          gcongr
      _ ≤ B := by
          rw [hB]
          have e1 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ (2 * k) := by
            calc ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjg 1) k
              _ ≤ ((g : ℝ) + 1) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
          have e2 : z ≤ z ^ 2 := by nlinarith
          have e3 : (2 : ℝ) ^ g ≤ 2 ^ (6 * g + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
          have key : ((2 ^ j : ℕ) : ℝ) * ((j : ℝ) + 1) ^ k * z ≤
              2 ^ (6 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 :=
            mul_le_mul (mul_le_mul (hj2.trans e3) e1 (by positivity) (by positivity)) e2 hz0
              (by positivity)
          have hP : 0 ≤ w ^ (2 * g) * (n ^ j * n ^ j') :=
            mul_nonneg (pow_nonneg hw0 _) (mul_nonneg (pow_nonneg hn0.le _) (pow_nonneg hn0.le _))
          calc ((2 ^ j : ℕ) : ℝ) * w ^ (2 * g) * n ^ j' * (((j : ℝ) + 1) ^ k * z * n ^ j)
              = (((2 ^ j : ℕ) : ℝ) * ((j : ℝ) + 1) ^ k * z) * (w ^ (2 * g) * (n ^ j * n ^ j')) := by
                ring
            _ ≤ (2 ^ (6 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2) *
                (w ^ (2 * g) * (n ^ j * n ^ j')) := mul_le_mul_of_nonneg_right key hP
            _ = _ := by ring
  -- combine
  have hsum := add_le_add (add_le_add hA1 hA2) hB3
  rw [← add_mul, ← add_mul] at hsum
  refine (le_of_eq (by ring)).trans (hsum.trans ?_)
  rw [hB]
  have : (0 : ℝ) ≤ 2 ^ (6 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
      (n ^ j * n ^ j') :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg hw0 _))
      (by positivity)
  have e : (2 : ℝ) ^ (6 * g + 4) = 4 * 2 ^ (6 * g + 2) := by
    rw [show 6 * g + 4 = (6 * g + 2) + 2 by omega, pow_add]; norm_num; ring
  rw [e]
  nlinarith

theorem k4_bound' (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 1 ≤ z)
    {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) {T : Finset V} {j c j' : ℕ}
    (hcj : c + 4 ≤ j) (hjg : j ≤ g) (hj' : j' ∈ Icc 5 g) (H : Finset (Finset V))
    (D : Finset (Finset (Finset V) × (Finset (Finset V) × Finset (Finset V))))
    (hD : ∀ d ∈ D, d.2.1 ∈ 𝔉 j ∧ d.2.2 ∈ 𝔉 j' ∧ (T ∈ d.2.1 ∧ d.1 ⊆ d.2.1 \ {T} ∧
      d.1.card = j - c - 2 ∧ (∀ T'' ∈ d.1, T'' ⊆ U k) ∧ (d.2.2 ∩ insert T d.1).card = 2 ∧
      ¬ d.2.2 ⊆ d.2.1) ∧ H ⊆ (d.2.1 ∪ d.2.2) \ insert T d.1) :
    (∑ d ∈ D, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
      ((U k).card : ℝ) ^ (c + 3) ≤
      2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) * ((U k).card : ℝ) ^ j := by
  have hb := k4_bound hU hn hw hz h hcj hjg hj' H D hD
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hpos : (0 : ℝ) < ((U k).card : ℝ) ^ j' := by positivity
  refine le_of_mul_le_mul_right ?_ hpos
  calc _ = (∑ d ∈ D, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ insert T d.1) \ H, piLev U k w x) *
        ((U k).card : ℝ) ^ (j' + c + 3) := by ring
    _ ≤ _ := hb
    _ = _ := by ring

/-- **Lemma 7.2(4)** (Kwan–Sah–Sawhney–Simkin): for `𝔉_4, …, 𝔉_g` `(y, z)`-well-spread (`z ≥ 1`),
`w ≥ 1`, `π_T = w/|U_{lev T}|`, a triangle `T`, `4 ≤ j ≤ g` and `c ≤ j − 4`,
`κ(𝔎^{(4)}_{T,j,c−1}) = O(z² w^{2g} n^{j−c−3})`; explicitly
`κ · n^{c+3} ≤ g 2^{6g+4} (g+1)^{2k} z² w^{2g} n^j`. -/
theorem lemma_7_2_four (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 1 ≤ z) {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) (T : Finset V) {j c : ℕ}
    (hcj : c + 4 ≤ j) (hjg : j ≤ g) :
    kappa (K4 U k g 𝔉 T j c) (piLev U k w) * ((U k).card : ℝ) ^ (c + 3) ≤
      g * 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
        ((U k).card : ℝ) ^ j := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hC : (0 : ℝ) ≤ 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
      ((U k).card : ℝ) ^ j :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (sq_nonneg z)) (pow_nonneg hw0 _))
      (by positivity)
  refine kappa_mul_le fun H => ?_
  unfold K4
  rw [psi_sum, sum_mul]
  calc _ ≤ ∑ _j' ∈ Icc 5 g, 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
        ((U k).card : ℝ) ^ j := by
        refine sum_le_sum fun j' hj' => ?_
        rw [psi_count_fun]
        exact k4_bound' hU hn hw hz h hcj hjg hj' H _ fun d hd => by
          obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
          exact ⟨(mem_product.1 (mem_product.1 hd1).2).1, (mem_product.1 (mem_product.1 hd1).2).2,
            hd2, hd3⟩
    _ = ((Icc 5 g).card : ℝ) * (2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 *
          w ^ (2 * g) * ((U k).card : ℝ) ^ j) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ g * (2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
          ((U k).card : ℝ) ^ j) := by
        refine mul_le_mul_of_nonneg_right ?_ hC
        rw [Nat.card_Icc]
        exact_mod_cast (by omega : g + 1 - 5 ≤ g)
    _ = _ := by ring

end KSSS.Sec7
