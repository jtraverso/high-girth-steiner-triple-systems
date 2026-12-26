/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9RegD

/-!
# §9, stage B (fourth part): the configurations `𝔍*_j` as input of Theorem 8.1

The final families of the rounds, mapped back to sets of triangles: `Jout … j =
{𝒮.map ι : 𝒮 ∈ 𝔍*_j}` (`ι : ↥𝒜* ↪ (triangles)`), with `T = g − 3` rounds. For one outcome of
`(θ, R)` and of the coupling coins `e`, these are the fields of Definition 8.2 (`IsGood84`) that
concern `𝔍`:

* `Jout_sub` (`J_sub`): every `𝒮 ∈ 𝔍*_j` is a set of `j − 2` triangles of `𝒜*`;
* `Jout_lift` (`J_lift`): every `𝒮 ∈ 𝔍*_j` completes, with triangles of `𝓘 ∪ 𝓓`, to a
  configuration of some `𝔉^sup_{j'}` (`Fsup`: either `𝒮 ∈ 𝔍_j` or `𝒮 ∈ 𝔊_j^rand`);
* `Jout_antichain` (`antichain`): no configuration of `⋃_j 𝔍*_j` contains another;
* `Jout_deg_cfg` (`deg_cfg`): from Lemma 4.2(2), every degree is within `2(log |𝒜*|)²` of the
  average `(j − 2)|𝔍*_j|/|𝒜*|`;
* `Jout_card_le` (`J_size`): `|𝔍*_j| ≤ 9|𝒜*| D_{j−4}` from Lemma 4.2(1).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.RegT KSSS.RegC KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

section Out

variable (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
  (As ID : Finset (Finset V))

/-- `𝔍*_j` as sets of triangles (`T` rounds driven by the coins `e`). -/
noncomputable def Jout (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (j : ℕ) :
    Finset (Finset (Finset V)) :=
  (Jst g F As ID T e T (j - 4)).image (fun S => S.map (embW As))

theorem mem_Jout {T : ℕ} {e : Fin T → Finset (Finset V) → Bool} {j : ℕ}
    {𝒮 : Finset (Finset V)} :
    𝒮 ∈ Jout g F As ID T e j ↔ ∃ S ∈ Jst g F As ID T e T (j - 4), S.map (embW As) = 𝒮 := by
  unfold Jout; rw [mem_image]

theorem card_Jout (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (j : ℕ) :
    (Jout g F As ID T e j).card = (Jst g F As ID T e T (j - 4)).card :=
  card_image_of_injective _ (map_injective _)

/-- Degrees in `𝔍*_j` (sets of triangles) are the degrees of the hypergraph on `↥𝒜*`. -/
theorem deg_Jout (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (j : ℕ) (t : ↥As) :
    ((Jout g F As ID T e j).filter (fun 𝒮 => t.1 ∈ 𝒮)).card =
      hdeg (Jst g F As ID T e T (j - 4)) t := by
  unfold Jout hdeg
  rw [filter_image]
  rw [card_image_of_injective _ (map_injective _)]
  congr 1
  refine filter_congr fun S _ => ?_
  constructor
  · intro h
    obtain ⟨b, hb, hbt⟩ := mem_map.1 h
    rw [show b = t from Subtype.ext hbt] at hb
    exact hb
  · intro h
    exact mem_map_of_mem _ h

/-- **`J_sub`**: `𝒮 ⊆ 𝒜*` and `|𝒮| = j − 2`. -/
theorem Jout_sub {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) {j : ℕ} (hj : 4 ≤ j)
    (hjT : j - 4 < T) {𝒮 : Finset (Finset V)} (h𝒮 : 𝒮 ∈ Jout g F As ID T e j) :
    𝒮 ⊆ As ∧ 𝒮.card = j - 2 := by
  obtain ⟨S, hS, rfl⟩ := (mem_Jout g F As ID).1 h𝒮
  refine ⟨fun x hx => ?_, ?_⟩
  · obtain ⟨b, -, rfl⟩ := mem_map.1 hx
    exact b.2
  · rw [card_map, Jfin_card g F As ID T e (j - 4) hjT hS]
    omega

/-- **`J_lift`**: every `𝒮 ∈ 𝔍*_j` completes with triangles of `𝓘 ∪ 𝓓` to a configuration of
`𝔉^sup`. -/
theorem Jout_lift (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) {T : ℕ}
    (e : Fin T → Finset (Finset V) → Bool) {j : ℕ} (hj : 4 ≤ j) (hjg : j ≤ g) (hjT : j - 4 < T)
    {𝒮 : Finset (Finset V)} (h𝒮 : 𝒮 ∈ Jout g F As ID T e j) :
    ∃ j' ∈ Icc 4 g, ∃ 𝒮' ∈ Fsup U k F e j', 𝒮 ⊆ 𝒮' ∧ 𝒮' \ 𝒮 ⊆ ID := by
  obtain ⟨S, hS, rfl⟩ := (mem_Jout g F As ID).1 h𝒮
  have hFsup : ∀ j', F j' ⊆ Fsup U k F e j' := by
    intro j'
    unfold Fsup
    split_ifs
    · exact subset_union_left
    · exact le_rfl
  rcases Jfin_new U k g F As ID hAs T e (j - 4) hjT hS with h | ⟨hVD, hy⟩
  · rw [mem_liftF] at h
    simp only [Jcfg, mem_filter] at h
    obtain ⟨-, j', hj', 𝒮'', h𝒮'', hsub, hID⟩ := h
    exact ⟨j', hj', 𝒮'', hFsup j' h𝒮'', hsub, hID⟩
  · refine ⟨j, mem_Icc.2 ⟨hj, hjg⟩, S.map (embW As), ?_, subset_rfl, by simp⟩
    have hj4 : j - 4 + 4 = j := by omega
    unfold Fsup
    rw [dif_pos ⟨hj, hjT⟩]
    refine mem_union_right _ ?_
    rw [mem_frand]
    rw [hj4] at hVD
    exact ⟨hVD, hy⟩

/-- **`antichain`**: no configuration of `⋃_{4 ≤ j ≤ g} 𝔍*_j` contains another. -/
theorem Jout_antichain {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) (hT : g - 3 ≤ T)
    {𝒮 𝒮' : Finset (Finset V)} (h𝒮 : 𝒮 ∈ (Icc 4 g).biUnion (Jout g F As ID T e))
    (h𝒮' : 𝒮' ∈ (Icc 4 g).biUnion (Jout g F As ID T e)) (hsub : 𝒮' ⊆ 𝒮) : 𝒮' = 𝒮 := by
  obtain ⟨j, hj, h1⟩ := mem_biUnion.1 h𝒮
  obtain ⟨j', hj', h2⟩ := mem_biUnion.1 h𝒮'
  obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
  obtain ⟨hj'4, hj'g⟩ := mem_Icc.1 hj'
  obtain ⟨S, hS, rfl⟩ := (mem_Jout g F As ID).1 h1
  obtain ⟨S', hS', rfl⟩ := (mem_Jout g F As ID).1 h2
  have hsub' : S' ⊆ S := (map_subset_map).1 hsub
  have hc := Jfin_card g F As ID T e (j - 4) (by omega) hS
  have hc' := Jfin_card g F As ID T e (j' - 4) (by omega) hS'
  rcases lt_trichotomy (j' - 4) (j - 4) with hlt | heq | hgt
  · exact absurd hsub' (Jfin_antichain g F As ID T e (by omega) hlt hS hS')
  · have : S' = S := eq_of_subset_of_card_le hsub' (by omega)
    rw [this]
  · have := card_le_card hsub'
    omega

/-- **`J_size`**: `|𝔍*_j| ≤ |𝒜*| · max deg`. -/
theorem Jout_card_le {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) {j : ℕ} (hjT : j - 4 < T)
    {D : ℝ} (hD : ∀ v, (hdeg (Jst g F As ID T e T (j - 4)) v : ℝ) ≤ D) :
    ((Jout g F As ID T e j).card : ℝ) ≤ As.card * D := by
  rw [card_Jout]
  have h1 := card_le_sum_hdeg (A := Jst g F As ID T e T (j - 4)) fun S hS => by
    rw [Jfin_card g F As ID T e (j - 4) hjT hS]; omega
  have h2 : ((∑ v, hdeg (Jst g F As ID T e T (j - 4)) v : ℕ) : ℝ) ≤ ∑ _v : ↥As, D := by
    push_cast; exact sum_le_sum fun v _ => hD v
  rw [sum_const, card_univ, nsmul_eq_mul, Fintype.card_coe] at h2
  exact le_trans (by exact_mod_cast h1) h2

/-- **`deg_cfg`**: if all degrees of `𝔍*_j` are within `L` of each other, every degree is within
`2L` of the average `(j − 2)|𝔍*_j|/|𝒜*|`. -/
theorem Jout_deg_cfg {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) {j : ℕ} (hj : 4 ≤ j)
    (hjT : j - 4 < T) {L : ℝ}
    (hL : ∀ u v, (hdeg (Jst g F As ID T e T (j - 4)) u : ℝ) ≤
      hdeg (Jst g F As ID T e T (j - 4)) v + L)
    {t : Finset V} (ht : t ∈ As) :
    |(((Jout g F As ID T e j).filter (fun 𝒮 => t ∈ 𝒮)).card : ℝ) -
        ((j : ℝ) - 2) * (Jout g F As ID T e j).card / As.card| ≤ 2 * L := by
  set J := Jst g F As ID T e T (j - 4)
  set d : ↥As → ℝ := fun v => (hdeg J v : ℝ)
  have hdt := deg_Jout g F As ID T e j ⟨t, ht⟩
  have havg : ((j : ℝ) - 2) * (Jout g F As ID T e j).card / As.card =
      (∑ v, d v) / (univ : Finset ↥As).card := by
    rw [card_univ, Fintype.card_coe, card_Jout]
    congr 1
    have h1 := sum_hdeg J
    have h2 : ∑ S ∈ J, S.card = ∑ _S ∈ J, (j - 2) :=
      sum_congr rfl fun S hS => by rw [Jfin_card g F As ID T e (j - 4) hjT hS]; omega
    rw [h2, sum_const, smul_eq_mul] at h1
    have h3 : ((∑ v, hdeg J v : ℕ) : ℝ) = ((J.card * (j - 2) : ℕ) : ℝ) := by rw [h1]
    push_cast at h3
    rw [Nat.cast_sub (by omega)] at h3
    simp only [d]
    rw [h3]; push_cast; ring
  rw [hdt, havg]
  have := KSSS.P810.abs_sub_avg_le (univ : Finset ↥As) d (d ⟨t, ht⟩) L L
    (fun u _ => ⟨by have := hL ⟨t, ht⟩ u; simp only [d]; linarith,
      by have := hL u ⟨t, ht⟩; simp only [d]; linarith⟩) (mem_univ ⟨t, ht⟩)
  simpa [d, two_mul] using this

end Out

end KSSS.Sec9
