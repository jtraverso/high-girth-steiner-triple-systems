/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma72b

/-!
# Lemma 7.2(3): the case analysis and the bound

* `side`: if the inequality (A) fails for the orientation `(𝓢, T)`, then `𝓢 ∩ ℋ = ∅` and
  `𝓢' ⊆ 𝓢 ∪ ℋ ∪ {T'}`;
* `classB_facts`: if (A) fails for both orientations then `ℋ = ∅`, `j = j'` and
  `𝓢 ∖ {T} = 𝓢' ∖ {T'}` (the case (B) of the paper);
* **Lemma 7.2(3)** (`lemma_7_2_three`): `κ(𝔎^{(3)}_{T,T'}) ≤ g³ 2^{5g+4} (g+1)^{2k} z² w^{2g}`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {y z : ℝ}

omit [Fintype V] in
theorem side {j j' : ℕ} {S S' H : Finset (Finset V)} {T T' t : Finset V}
    (hS : S.card + 2 = j) (hS' : S'.card + 2 = j') (hTS : T ∈ S) (htS : t ∈ S)
    (hT'S' : T' ∈ S') (htS' : t ∈ S') (htT : t ≠ T) (htT' : t ≠ T') (hHt : t ∉ H) (hHT : T ∉ H)
    (hC : ¬ (j + j' + 1 ≤ (S \ insert T H).card + (S' \ (S ∪ insert T' H)).card +
      vj j (S ∩ insert T H) + vj j' (S' ∩ (S ∪ insert T' H)))) :
    S ∩ H = ∅ ∧ S' ⊆ S ∪ insert T' H := by
  have e1 := card_sdiff_add_card_inter S (insert T H)
  have e2 := card_sdiff_add_card_inter S' (S ∪ insert T' H)
  have v1 := vj_ge2 (j := j) (X := S ∩ insert T H)
  have v2 := vj_ge2 (j := j') (X := S' ∩ (S ∪ insert T' H))
  have htZ : t ∉ insert T H := fun h => (mem_insert.1 h).elim htT hHt
  have hlt : (S ∩ insert T H).card < S.card :=
    card_lt_card ⟨inter_subset_left, fun h => htZ (mem_inter.1 (h htS)).2⟩
  have hb2 : 2 ≤ (S' ∩ (S ∪ insert T' H)).card := by
    have hsub : ({T', t} : Finset (Finset V)) ⊆ S' ∩ (S ∪ insert T' H) :=
      insert_subset (mem_inter.2 ⟨hT'S', mem_union_right _ (mem_insert_self _ _)⟩)
        (singleton_subset_iff.2 (mem_inter.2 ⟨htS', mem_union_left _ htS⟩))
    have := card_le_card hsub
    rwa [card_pair (Ne.symm htT')] at this
  have ha : (S ∩ insert T H).card = 1 := by
    by_contra ha
    have := vj_ge3 (j := j) ha (by omega)
    omega
  have hb : (S' ∩ (S ∪ insert T' H)).card + 2 = j' := by
    by_contra hb
    have := vj_ge3 (j := j') (by omega) hb
    omega
  constructor
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨X, hX⟩ := card_eq_one.1 ha
    have hT1 : T ∈ S ∩ insert T H := mem_inter.2 ⟨hTS, mem_insert_self _ _⟩
    have hx1 : x ∈ S ∩ insert T H :=
      mem_inter.2 ⟨(mem_inter.1 hx).1, mem_insert_of_mem (mem_inter.1 hx).2⟩
    rw [hX] at hT1 hx1
    rw [mem_singleton.1 hx1, ← mem_singleton.1 hT1] at hx
    exact hHT (mem_inter.1 hx).2
  · have : S' ∩ (S ∪ insert T' H) = S' :=
      eq_of_subset_of_card_le inter_subset_left (by omega)
    rw [← this]; exact inter_subset_right

omit [Fintype V] in
theorem classB_facts {j j' : ℕ} {S S' H : Finset (Finset V)} {T T' t : Finset V}
    (hS : S.card + 2 = j) (hS' : S'.card + 2 = j')
    (hTS : T ∈ S) (htS : t ∈ S) (hT'S : T' ∈ S → T' = T ∨ T' = t)
    (hT'S' : T' ∈ S') (htS' : t ∈ S') (hTS' : T ∈ S' → T = T' ∨ T = t)
    (htT : t ≠ T) (htT' : t ≠ T') (hH : H ⊆ (S ∪ S') \ {T, T', t})
    (hC1 : ¬ (j + j' + 1 ≤ (S \ insert T H).card + (S' \ (S ∪ insert T' H)).card +
      vj j (S ∩ insert T H) + vj j' (S' ∩ (S ∪ insert T' H))))
    (hC2 : ¬ (j' + j + 1 ≤ (S' \ insert T' H).card + (S \ (S' ∪ insert T H)).card +
      vj j' (S' ∩ insert T' H) + vj j (S ∩ (S' ∪ insert T H)))) :
    j = j' ∧ H = ∅ ∧ S \ {T} = S' \ {T'} := by
  have hHt : t ∉ H := fun h => (mem_sdiff.1 (hH h)).2 (by simp)
  have hHT : T ∉ H := fun h => (mem_sdiff.1 (hH h)).2 (by simp)
  have hHT' : T' ∉ H := fun h => (mem_sdiff.1 (hH h)).2 (by simp)
  obtain ⟨a1, a2⟩ := side hS hS' hTS htS hT'S' htS' htT htT' hHt hHT hC1
  obtain ⟨b1, b2⟩ := side hS' hS hT'S' htS' hTS htS htT' htT hHt hHT' hC2
  have hH0 : H = ∅ := by
    refine eq_empty_of_forall_notMem fun x hx => ?_
    rcases mem_union.1 (mem_sdiff.1 (hH hx)).1 with h1 | h1
    · have : x ∈ S ∩ H := mem_inter.2 ⟨h1, hx⟩
      rw [a1] at this; exact notMem_empty _ this
    · have : x ∈ S' ∩ H := mem_inter.2 ⟨h1, hx⟩
      rw [b1] at this; exact notMem_empty _ this
  subst hH0
  have heq : S \ {T} = S' \ {T'} := by
    ext x
    simp only [mem_sdiff, mem_singleton]
    constructor
    · rintro ⟨hxS, hxT⟩
      have h1 := b2 hxS
      simp only [mem_union, mem_insert, notMem_empty, or_false] at h1
      rcases h1 with h1 | h1
      · refine ⟨h1, fun hxT' => ?_⟩
        rw [hxT'] at hxS
        rcases hT'S hxS with h2 | h2
        · exact hxT (hxT'.trans h2)
        · exact htT' h2.symm
      · exact absurd h1 hxT
    · rintro ⟨hxS', hxT'⟩
      have h1 := a2 hxS'
      simp only [mem_union, mem_insert, notMem_empty, or_false] at h1
      rcases h1 with h1 | h1
      · refine ⟨h1, fun hxT => ?_⟩
        rw [hxT] at hxS'
        rcases hTS' hxS' with h2 | h2
        · exact hxT' (hxT.trans h2)
        · exact htT h2.symm
      · exact absurd h1 hxT'
  have hc1 : (S \ {T}).card + 1 = S.card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hTS), card_singleton]
    have := card_pos.2 ⟨T, hTS⟩; omega
  have hc2 : (S' \ {T'}).card + 1 = S'.card := by
    rw [card_sdiff_of_subset (singleton_subset_iff.2 hT'S'), card_singleton]
    have := card_pos.2 ⟨T', hT'S'⟩; omega
  rw [heq] at hc1
  exact ⟨by omega, rfl, heq⟩

theorem arithA {g j j' k a c M : ℕ} {w z N1 N2 : ℝ} (hw : 0 ≤ w) (hz : 0 ≤ z) (h1 : 0 ≤ N1)
    (h2 : 0 ≤ N2) (hj : j ≤ g) (hj' : j' ≤ g) (hac : a + c ≤ 5 * g + 2) :
    w ^ M * j * (2 ^ a * (((j : ℝ) + 1) ^ k * z * N1)) * (2 ^ c * (((j' : ℝ) + 1) ^ k * z * N2)) ≤
      g * 2 ^ (5 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ M * (N1 * N2) := by
  have e1 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj 1) k
  have e2 : ((j' : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hj' 1) k
  have e3 : (2 : ℝ) ^ a * 2 ^ c ≤ 2 ^ (5 * g + 2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) hac
  have e4 : (j : ℝ) ≤ g := by exact_mod_cast hj
  calc _ = (j : ℝ) * (2 ^ a * 2 ^ c) * (((j : ℝ) + 1) ^ k * ((j' : ℝ) + 1) ^ k) *
        (z ^ 2 * w ^ M * (N1 * N2)) := by ring
    _ ≤ (g : ℝ) * 2 ^ (5 * g + 2) * (((g : ℝ) + 1) ^ k * ((g : ℝ) + 1) ^ k) *
        (z ^ 2 * w ^ M * (N1 * N2)) := by gcongr
    _ = _ := by rw [← pow_add, ← two_mul]; ring

set_option maxHeartbeats 1600000 in
/-- Lemma 7.2(3) for one pair `(j, j')` and one planted set `ℋ`. -/
theorem k3_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 1 ≤ z)
    {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) {j j' : ℕ} (hj : j ∈ Icc 4 g)
    (hj' : j' ∈ Icc 4 g) {T T' : Finset V} (H : Finset (Finset V))
    (D : Finset (Finset V × (Finset (Finset V) × Finset (Finset V))))
    (hD : ∀ d ∈ D, d.2.1 ∈ 𝔉 j ∧ d.2.2 ∈ 𝔉 j' ∧ (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ≠ T' ∧
      d.1 ⊆ U k ∧ d.2.1 ≠ d.2.2 ∧ ({T, T', d.1} : Finset (Finset V)) ∩ d.2.1 = {T, d.1} ∧
      ({T, T', d.1} : Finset (Finset V)) ∩ d.2.2 = {T', d.1}) ∧
      H ⊆ (d.2.1 ∪ d.2.2) \ {T, T', d.1}) :
    ∑ d ∈ D, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x ≤
      g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) := by
  obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
  obtain ⟨hj4', hjg'⟩ := mem_Icc.1 hj'
  have hF := h j hj4 hjg
  have hF' := h j' hj4' hjg'
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hz0 : 0 ≤ z := by linarith
  have hw0 : 0 ≤ w := by linarith
  set n : ℝ := ((U k).card : ℝ) with hndef
  set B : ℝ := g * 2 ^ (5 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
    (n ^ j * n ^ j') with hB
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; positivity
  have hHc : H.card ≤ 2 * g := by
    obtain ⟨hS, hS', -, hH⟩ := hD d0 hd0
    have h1 := card_le_card hH
    have h2 := card_le_card (sdiff_subset (s := d0.2.1 ∪ d0.2.2)
      (t := ({T, T', d0.1} : Finset (Finset V))))
    have h3 := card_union_le d0.2.1 d0.2.2
    have h4 := (hF.1 _ hS).1
    have h5 := (hF'.1 _ hS').1
    omega
  have hfa : ∀ d ∈ D, T ∈ d.2.1 ∧ d.1 ∈ d.2.1 ∧ (T' ∈ d.2.1 → T' = T ∨ T' = d.1) ∧
      T' ∈ d.2.2 ∧ d.1 ∈ d.2.2 ∧ (T ∈ d.2.2 → T = T' ∨ T = d.1) := by
    intro d hd
    obtain ⟨-, -, ⟨-, -, -, -, -, h1, h2⟩, -⟩ := hD d hd
    have a := inter3 h1
    have b := inter3 (T := T') (T' := T) (t := d.1) (by rw [insert_comm]; exact h2)
    exact ⟨a.1, a.2.1, a.2.2, b.1, b.2.1, b.2.2⟩
  have hFc : ∀ d ∈ D, (((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H).card ≤ 2 * g := by
    intro d hd
    have h2 := card_le_card (sdiff_subset (s := (d.2.1 ∪ d.2.2) \ {T, T', d.1}) (t := H))
    have h2' := card_le_card (sdiff_subset (s := d.2.1 ∪ d.2.2)
      (t := ({T, T', d.1} : Finset (Finset V))))
    have h3 := card_union_le d.2.1 d.2.2
    have h4 := (hF.1 _ (hD d hd).1).1
    have h5 := (hF'.1 _ (hD d hd).2.1).1
    omega
  have hnotH : ∀ d ∈ D, d.1 ∉ H ∧ T ∉ H ∧ T' ∉ H := by
    intro d hd
    have hH := (hD d hd).2.2.2
    exact ⟨fun h' => (mem_sdiff.1 (hH h')).2 (by simp), fun h' => (mem_sdiff.1 (hH h')).2
      (by simp), fun h' => (mem_sdiff.1 (hH h')).2 (by simp)⟩
  -- the classes
  set C1 : Finset V × (Finset (Finset V) × Finset (Finset V)) → Prop := fun d =>
    j + j' + 1 ≤ (d.2.1 \ insert T H).card + (d.2.2 \ (d.2.1 ∪ insert T' H)).card +
      vj j (d.2.1 ∩ insert T H) + vj j' (d.2.2 ∩ (d.2.1 ∪ insert T' H)) with hC1
  set C2 : Finset V × (Finset (Finset V) × Finset (Finset V)) → Prop := fun d =>
    j' + j + 1 ≤ (d.2.2 \ insert T' H).card + (d.2.1 \ (d.2.2 ∪ insert T H)).card +
      vj j' (d.2.2 ∩ insert T' H) + vj j (d.2.1 ∩ (d.2.2 ∪ insert T H)) with hC2
  rw [← sum_filter_add_sum_filter_not D C1,
    ← sum_filter_add_sum_filter_not (D.filter (fun d => ¬ C1 d)) C2]
  -- class (A), first orientation
  have hA1 : (∑ d ∈ D.filter C1, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x) *
      n ^ (j + j') ≤ B := by
    have := classA_sum hU hn hw hz0 hF hF' (M := 2 * g) (D.filter C1) Prod.fst Prod.snd
      (fun b b' h1 h2 => Prod.ext h1 h2) (fun d => ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H)
      (insert T H) (fun S => S ∪ insert T' H) (j + H.card + 1) (fun d hd' => by
        obtain ⟨hd, hC⟩ := mem_filter.1 hd'
        obtain ⟨hS, hS', ⟨-, htT, htT', htU, -⟩, -⟩ := hD d hd
        obtain ⟨hTS, htS, hT'S, hT'S', htS', -⟩ := hfa d hd
        obtain ⟨htH, -, -⟩ := hnotH d hd
        refine ⟨hS, hS', htS, ⟨T, mem_inter.2 ⟨hTS, mem_insert_self _ _⟩⟩,
          ⟨d.1, mem_inter.2 ⟨htS', mem_union_left _ htS⟩⟩, ?_, ?_⟩
        · have := card_union_le d.2.1 (insert T' H)
          have := card_insert_le T' H
          have := (hF.1 _ hS).1
          omega
        · exact datum_bound hU hn hw (incl_A hTS htS hT'S htT')
            (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
              (mem_union_left _ (mem_sdiff.1 hx).1))
            (mem_sdiff.2 ⟨htS, fun h' => (mem_insert.1 h').elim htT htH⟩) htU (hFc d hd) hC)
    refine this.trans ?_
    have hZ : (insert T H).card + (j + H.card + 1) ≤ 5 * g + 2 := by
      have := card_insert_le T H; omega
    exact arithA hw0 hz0 (by positivity) (by positivity) hjg hjg' hZ
  -- class (A), second orientation
  have hA2 : (∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter C2,
      ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x) * n ^ (j + j') ≤ B := by
    have := classA_sum hU hn hw hz0 hF' hF (M := 2 * g) ((D.filter (fun d => ¬ C1 d)).filter C2)
      Prod.snd Prod.fst (fun b b' h1 h2 => Prod.ext h2 h1)
      (fun d => ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H)
      (insert T' H) (fun S => S ∪ insert T H) (j' + H.card + 1) (fun d hd' => by
        obtain ⟨hd1, hC⟩ := mem_filter.1 hd'
        have hd := (mem_filter.1 hd1).1
        obtain ⟨hS, hS', ⟨-, htT, htT', htU, -⟩, -⟩ := hD d hd
        obtain ⟨hTS, htS, -, hT'S', htS', hTS'⟩ := hfa d hd
        obtain ⟨htH, -, -⟩ := hnotH d hd
        refine ⟨hS', hS, htS', ⟨T', mem_inter.2 ⟨hT'S', mem_insert_self _ _⟩⟩,
          ⟨d.1, mem_inter.2 ⟨htS, mem_union_left _ htS'⟩⟩, ?_, ?_⟩
        · have := card_union_le d.2.2 (insert T H)
          have := card_insert_le T H
          have := (hF'.1 _ hS').1
          omega
        · have hincl := incl_A (S' := d.2.1) (H := H) hT'S' htS' hTS' htT
          have heq : ((d.2.2 ∪ d.2.1) \ {T', T, d.1}) \ H =
              ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H := by rw [union_comm, insert_comm]
          rw [heq] at hincl
          have hb := datum_bound hU hn hw hincl
            (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2
              (mem_union_left _ (mem_sdiff.1 hx).1))
            (mem_sdiff.2 ⟨htS', fun h' => (mem_insert.1 h').elim htT' htH⟩) htU (hFc d hd) hC
          exact hb)
    have eadd : ((U k).card : ℝ) ^ (j' + j) = ((U k).card : ℝ) ^ (j + j') := by rw [add_comm]
    rw [eadd] at this
    refine this.trans ?_
    have hZ : (insert T' H).card + (j' + H.card + 1) ≤ 5 * g + 2 := by
      have := card_insert_le T' H; omega
    have := arithA (M := 2 * g) (k := k) hw0 hz0 (by positivity : (0 : ℝ) ≤ n ^ j')
      (by positivity : (0 : ℝ) ≤ n ^ j) hjg' hjg hZ
    rw [mul_comm (n ^ j') (n ^ j)] at this
    exact this
  -- class (B)
  have hB3 : (∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter (fun d => ¬ C2 d),
      ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x) * n ^ (j + j') ≤ B := by
    set D3 := (D.filter (fun d => ¬ C1 d)).filter (fun d => ¬ C2 d) with hD3
    have hD3m : ∀ d ∈ D3, d ∈ D ∧ ¬ C1 d ∧ ¬ C2 d := fun d hd =>
      ⟨(mem_filter.1 (mem_filter.1 hd).1).1, (mem_filter.1 (mem_filter.1 hd).1).2,
        (mem_filter.1 hd).2⟩
    rcases D3.eq_empty_or_nonempty with h0 | ⟨d3, hd3⟩
    · rw [h0, sum_empty, zero_mul]; positivity
    have hBf : ∀ d ∈ D3, j = j' ∧ H = ∅ ∧ d.2.1 \ {T} = d.2.2 \ {T'} := by
      intro d hd
      obtain ⟨hdD, hn1', hn2'⟩ := hD3m d hd
      obtain ⟨hS, hS', ⟨-, htT, htT', -⟩, hH⟩ := hD d hdD
      obtain ⟨hTS, htS, hT'S, hT'S', htS', hTS'⟩ := hfa d hdD
      exact classB_facts (hF.1 _ hS).1 (hF'.1 _ hS').1 hTS htS hT'S hT'S' htS' hTS' htT htT' hH
        hn1' hn2'
    obtain ⟨hjj, hH0, -⟩ := hBf d3 hd3
    have hper : ∀ d ∈ D3, (∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x) *
        n ^ (j + j') ≤ w ^ (2 * g) * (∏ x ∈ d.2.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j' := by
      intro d hd
      have hdD := (hD3m d hd).1
      obtain ⟨hS, -, ⟨-, htT, htT', htU, -⟩, -⟩ := hD d hdD
      obtain ⟨hTS, htS, hT'S, -, -, -⟩ := hfa d hdD
      have hincl : (d.2.1 \ {T}).erase d.1 ∪ ∅ ⊆ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H := by
        rw [hH0]; exact incl_B hT'S htT'
      have hc : (d.2.1 \ {T}).card + 3 = j := by
        rw [card_sdiff_of_subset (singleton_subset_iff.2 hTS), card_singleton]
        have := (hF.1 _ hS).1; have := card_pos.2 ⟨T, hTS⟩; omega
      have hb := datum_bound (P2 := ∅) (v1 := 4) (v2 := j') hU hn hw hincl (disjoint_empty_right _)
        (mem_sdiff.2 ⟨htS, fun h' => htT (mem_singleton.1 h')⟩) htU (hFc d hdD)
        (N := j + j') (by rw [card_empty]; omega)
      rw [prod_empty, one_mul] at hb
      calc _ ≤ _ := hb
        _ = _ := by ring
    have h2 := sum_fiber_snd D3 Prod.fst j (fun d hd => ⟨by
        have := (hF.1 _ (hD d (hD3m d hd).1).1).1; omega, (hfa d (hD3m d hd).1).2.1⟩)
      (fun b => w ^ (2 * g) * (∏ x ∈ b.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j')
      (fun b => mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg hw0 _)
        (prod_nlam_nonneg hU hn (b.1 \ {T}))) (pow_nonneg hn0.le _)) (pow_nonneg hn0.le _))
    subst hjj
    have hsubW : D3.image Prod.snd ⊆ ws2Pairs (𝔉 j) T T' := by
      intro b hb
      obtain ⟨d, hd, rfl⟩ := mem_image.1 hb
      have hdD := (hD3m d hd).1
      obtain ⟨hS, hS', ⟨-, -, -, -, hne, -⟩, -⟩ := hD d hdD
      obtain ⟨hTS, -, -, hT'S', -, -⟩ := hfa d hdD
      exact mem_filter.2 ⟨mem_product.2 ⟨hS, hS'⟩, hne, hTS, hT'S', (hBf d hd).2.2⟩
    have hws := ws2_sum hU hn hF hz0 hj4 T T'
    calc (∑ d ∈ D3, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x) * n ^ (j + j)
        ≤ ∑ d ∈ D3, w ^ (2 * g) * (∏ x ∈ d.2.1 \ {T}, n * lam U k x) * n ^ 4 * n ^ j := by
          rw [sum_mul]; exact sum_le_sum hper
      _ ≤ j * ∑ b ∈ D3.image Prod.snd, w ^ (2 * g) * (∏ x ∈ b.1 \ {T}, n * lam U k x) *
            n ^ 4 * n ^ j := h2
      _ = j * w ^ (2 * g) * n ^ j * ((∑ b ∈ D3.image Prod.snd,
            ∏ x ∈ b.1 \ {T}, n * lam U k x) * n ^ 4) := by
          rw [sum_mul, mul_sum, mul_sum]
          refine sum_congr rfl fun b _ => by ring
      _ ≤ j * w ^ (2 * g) * n ^ j * ((∑ p ∈ ws2Pairs (𝔉 j) T T',
            ∏ x ∈ p.1 \ {T}, n * lam U k x) * n ^ 4) := by
          gcongr
          exact fun p _ _ => prod_nlam_nonneg hU hn _
      _ ≤ j * w ^ (2 * g) * n ^ j * (((j : ℝ) + 1) ^ k * z * n ^ j) := by gcongr
      _ ≤ B := by
          rw [hB]
          have e1 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ (2 * k) := by
            calc ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
                  pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hjg 1) k
              _ ≤ ((g : ℝ) + 1) ^ (2 * k) := pow_le_pow_right₀ (by linarith) (by omega)
          have e2 : z ≤ z ^ 2 := by nlinarith
          have e3 : (1 : ℝ) ≤ 2 ^ (5 * g + 2) := one_le_pow₀ (by norm_num)
          have e4 : (j : ℝ) ≤ g := by exact_mod_cast hjg
          have key : (j : ℝ) * 1 * ((j : ℝ) + 1) ^ k * z ≤
              g * 2 ^ (5 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul e4 e3 zero_le_one (Nat.cast_nonneg g)) e1
              (by positivity) (by positivity)) e2 hz0 (by positivity)
          have hP : 0 ≤ w ^ (2 * g) * (n ^ j * n ^ j) :=
            mul_nonneg (pow_nonneg hw0 _) (mul_nonneg (pow_nonneg hn0.le _) (pow_nonneg hn0.le _))
          calc j * w ^ (2 * g) * n ^ j * (((j : ℝ) + 1) ^ k * z * n ^ j)
              = ((j : ℝ) * 1 * ((j : ℝ) + 1) ^ k * z) * (w ^ (2 * g) * (n ^ j * n ^ j)) := by ring
            _ ≤ (g * 2 ^ (5 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2) *
                (w ^ (2 * g) * (n ^ j * n ^ j)) := mul_le_mul_of_nonneg_right key hP
            _ = _ := by ring
  -- combine
  have hsum := add_le_add (add_le_add hA1 hA2) hB3
  rw [← add_mul, ← add_mul] at hsum
  have hpos : (0 : ℝ) < n ^ (j + j') := by positivity
  rw [pow_add] at hpos hsum
  have hfin : (∑ d ∈ D.filter C1, ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x +
      (∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter C2,
        ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x +
      ∑ d ∈ (D.filter (fun d => ¬ C1 d)).filter (fun d => ¬ C2 d),
        ∏ x ∈ ((d.2.1 ∪ d.2.2) \ {T, T', d.1}) \ H, piLev U k w x)) * (n ^ j * n ^ j') ≤
      (g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g)) *
        (n ^ j * n ^ j') := by
    calc _ = _ := by ring
      _ ≤ B + B + B := hsum
      _ ≤ _ := by
          rw [hB]
          have : (0 : ℝ) ≤ g * 2 ^ (5 * g + 2) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) *
              (n ^ j * n ^ j') := by positivity
          have e : (2 : ℝ) ^ (5 * g + 4) = 4 * 2 ^ (5 * g + 2) := by
            rw [show 5 * g + 4 = (5 * g + 2) + 2 by omega, pow_add]; norm_num; ring
          rw [e]
          nlinarith
  exact le_of_mul_le_mul_right hfin hpos

/-- **Lemma 7.2(3)** (Kwan–Sah–Sawhney–Simkin): for `𝔉_4, …, 𝔉_g` `(y, z)`-well-spread (`z ≥ 1`),
`w ≥ 1`, `π_T = w/|U_{lev T}|`, and triangles `T, T'`,
`κ(𝔎^{(3)}_{T,T'}) = O(z² w^{2g})`; explicitly `κ ≤ g³ 2^{5g+4} (g+1)^{2k} z² w^{2g}`. -/
theorem lemma_7_2_three (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 1 ≤ z) {g : ℕ} {𝔉 : ℕ → Finset (Finset (Finset V))}
    (h : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (𝔉 j)) (T T' : Finset V) :
    kappa (K3 U k g 𝔉 T T') (piLev U k w) ≤
      g ^ 3 * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) := by
  refine kappa_le fun H => ?_
  unfold K3
  simp only [psi_sum]
  have hC : (0 : ℝ) ≤ g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g) := by
    have : (0 : ℝ) ≤ w := by linarith
    positivity
  calc _ ≤ ∑ _j ∈ Icc 4 g, ∑ _j' ∈ Icc 4 g,
        (g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g)) := by
        refine sum_le_sum fun j hj => sum_le_sum fun j' hj' => ?_
        rw [psi_count_fun]
        exact k3_bound hU hn hw hz h hj hj' H _ fun d hd => by
          obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
          exact ⟨(mem_product.1 (mem_product.1 hd1).2).1, (mem_product.1 (mem_product.1 hd1).2).2,
            hd2, hd3⟩
    _ = ((Icc 4 g).card : ℝ) * (((Icc 4 g).card : ℝ) *
          (g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * w ^ (2 * g))) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ (g : ℝ) * ((g : ℝ) * (g * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 *
          w ^ (2 * g))) := by
        have hI : ((Icc 4 g).card : ℝ) ≤ g := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : g + 1 - 4 ≤ g)
        have hI0 : (0 : ℝ) ≤ ((Icc 4 g).card : ℝ) := Nat.cast_nonneg _
        gcongr
    _ = _ := by ring

end KSSS.Sec7
