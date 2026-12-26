/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec7Data

/-!
# Lemma 7.6 (the fan lemma)

For an edge `e ⊆ U_k` the fan `𝒩_e(U_k)` (Definition 7.5, `fan`) has at most `n` triangles, all
inside `U_k` (weight `w/n` each).

* **Lemma 7.6(1)** (`lemma_7_6_one`): `ψ(ℭ^{(1)}_{𝓠,e,j}) ≤ 2^j (j+1)^k z w^{g−1}`;
* **Lemma 7.6(2)** (`lemma_7_6_two`): `ψ(ℭ^{(2)}_{𝓠,e,j}) · n ≤ 2^j (j+1)^k z w^g`;
* **Lemma 7.6(3)** (`lemma_7_6_three`): `ψ(ℭ^{(3)}_{e,e',j}) ≤ (k+2) 2^j (j+1)^k z w^{g−1}`;
* **Lemma 7.6(4)** (`lemma_7_6_four`): `ψ(ℭ^{(4)}_{e,e',j}) · n ≤ (k+2) 2^j (j+1)^k z w^g`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-! ### Helpers -/

theorem fan_subset_U {e T : Finset V} (he : e.card = 2) (heU : e ⊆ U k) (hT : T ∈ fan e (U k)) :
    T ⊆ U k :=
  (fan_spec he hT).2.2.trans (union_subset heU subset_rfl)

/-- Summing over the fibers of a map into a set of at most `n` triangles. -/
theorem sum_le_of_fiber (hn : 1 ≤ (U k).card) {ι : Type*} (D : Finset ι) (τ : ι → Finset V)
    (TT : Finset (Finset V)) (hTT : (TT.card : ℝ) ≤ (U k).card) (hmaps : ∀ d ∈ D, τ d ∈ TT)
    (G : ι → ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hfib : ∀ T ∈ TT, (∑ d ∈ D.filter (fun d => τ d = T), G d) * ((U k).card : ℝ) ≤ B) :
    ∑ d ∈ D, G d ≤ B := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : ((U k).card : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (U k).card).ne'
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc ∑ T ∈ TT, ∑ d ∈ D.filter (fun d => τ d = T), G d
      ≤ ∑ _T ∈ TT, B / (U k).card := by
        refine sum_le_sum fun T hT => ?_
        rw [le_div_iff₀ (by linarith)]
        exact hfib T hT
    _ = (TT.card : ℝ) * (B / (U k).card) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (U k).card * (B / (U k).card) := mul_le_mul_of_nonneg_right hTT (by positivity)
    _ = B := by field_simp

/-- WS1 with the zero profile: `#{𝓢 ⊇ 𝓡 : 𝓢 ∖ 𝓡 inside U_k} ≤ z n^{j − v^j(𝓡)}`. -/
theorem ws1_zero (h : IsWellSpread U k j y z 𝔉) {R : Finset (Finset V)} (hR : R.Nonempty) :
    ((𝔉.filter (fun S => R ⊆ S ∧ ∀ T ∈ S \ R, T ⊆ U k)).card : ℝ) ≤
      z * ((U k).card : ℝ) ^ (j - vj j R) := by
  have hws1 := h.2.1 R hR (fun _ => 0)
  simp only [sum_const_zero, pow_zero, prod_const_one, mul_one] at hws1
  refine le_trans ?_ hws1
  have hsub : 𝔉.filter (fun S => R ⊆ S ∧ ∀ T ∈ S \ R, T ⊆ U k) ⊆
      𝔉.filter (fun S => R ⊆ S ∧ ∀ i < k,
        ((S \ R).filter (fun T => lev U k T = i)).card = 0) := by
    intro S hS
    obtain ⟨hS1, hRS, hk⟩ := mem_filter.1 hS
    refine mem_filter.2 ⟨hS1, hRS, fun i hi => card_eq_zero.2
      (filter_eq_empty_iff.2 fun T hT hlev => ?_)⟩
    rw [lev_eq_k (hk T hT)] at hlev
    omega
  exact_mod_cast card_le_card hsub

/-! ### Lemma 7.6 (1) and (2) -/

/-- The multiset `ℭ^{(1)}_{𝓠,e,j}`: for every `𝓢 ∈ 𝔉_j` and every partition `𝓢 = {T} ∪ 𝓠 ∪ 𝓕`
with `T ∈ 𝒩_e(U_k)` (so `|𝓕| = j − 3 − |𝓠|`), one copy of `𝓕` (data `(𝓢, T)`). -/
def C1 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (𝓠 : Finset (Finset V))
    (e : Finset V) (𝓕 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ fan e (U k)).filter (fun d => (d.2 ∈ d.1 ∧ 𝓠 ⊆ d.1 ∧ d.2 ∉ 𝓠) ∧
    d.1 \ insert d.2 𝓠 = 𝓕)).card

/-- The multiset `ℭ^{(2)}_{𝓠,e,j}`: as `ℭ^{(1)}`, with a copy of `𝓕 ∪ {T}` instead of `𝓕`. -/
def C2 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (𝓠 : Finset (Finset V))
    (e : Finset V) (𝓕 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ fan e (U k)).filter (fun d => (d.2 ∈ d.1 ∧ 𝓠 ⊆ d.1 ∧ d.2 ∉ 𝓠) ∧
    d.1 \ 𝓠 = 𝓕)).card

theorem c1_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) {g : ℕ} (hjg : j ≤ g) {Q : Finset (Finset V)}
    (hQ : Q.Nonempty) {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k)
    (D : Finset (Finset (Finset V) × Finset V))
    (hD : ∀ d ∈ D, d.1 ∈ 𝔉 ∧ d.2 ∈ fan e (U k) ∧ d.2 ∈ d.1 ∧ Q ⊆ d.1 ∧ d.2 ∉ Q) :
    ∑ d ∈ D, ∏ T ∈ d.1 \ insert d.2 Q, piLev U k w T ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hQ1 := hQ.card_pos
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; positivity
  obtain ⟨hE0, -, hT0, hQ0, hTQ0⟩ := hD d0 hd0
  have hc0 : (insert d0.2 Q).card = Q.card + 1 := card_insert_of_notMem hTQ0
  have hS0 := (h.1 _ hE0).1
  have hQj : Q.card + 3 ≤ j := by
    have := card_le_card (insert_subset hT0 hQ0); omega
  have hC : (1 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (g - 1) := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ w ^ (g - 1) := one_le_pow₀ hw
    calc (1 : ℝ) = 1 * 1 * 1 := by ring
      _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (g - 1) := by gcongr
  rcases Nat.lt_or_ge (Q.card + 3) j with hlt | hge
  · -- Case 1: `|𝓠| ≤ j − 4`; sum over `T ∈ 𝒩_e(U_k)`
    refine sum_le_of_fiber hn D (fun d => d.2) (fan e (U k))
      (by exact_mod_cast card_fan_le e (U k)) (fun d hd => (hD d hd).2.1) _ (by positivity)
      fun T _ => ?_
    rcases (D.filter (fun d => d.2 = T)).eq_empty_or_nonempty with hF0 | ⟨d1, hd1⟩
    · rw [hF0, sum_empty, zero_mul]; positivity
    obtain ⟨hd1D, hd1T⟩ := mem_filter.1 hd1
    obtain ⟨-, -, -, -, hTQ1⟩ := hD d1 hd1D
    rw [hd1T] at hTQ1
    have hQ'c : (insert T Q).card = Q.card + 1 := card_insert_of_notMem hTQ1
    have hvj : vj j (insert T Q) = Q.card + 4 := by
      rw [vj_mid (by omega) (by omega), hQ'c]
    have hmain := sum_data_A1 hU hn hw0 hz h (D.filter (fun d => d.2 = T)) (fun d => d.1)
      (fun d => d.1 \ insert d.2 Q) (insert_nonempty T Q) (j - 3 - Q.card) ?_ ?_
    · rw [hvj, show Q.card + 4 + (j - 3 - Q.card) = j + 1 by omega, pow_succ] at hmain
      have hwj : w ^ (j - 3 - Q.card) ≤ w ^ (g - 1) := pow_le_pow_right₀ hw (by omega)
      have hpos : (0 : ℝ) < ((U k).card : ℝ) ^ j := by positivity
      refine le_of_mul_le_mul_right ?_ hpos
      calc (∑ d ∈ D.filter (fun d => d.2 = T), ∏ T' ∈ d.1 \ insert d.2 Q, piLev U k w T') *
            ((U k).card : ℝ) * ((U k).card : ℝ) ^ j
          = (∑ d ∈ D.filter (fun d => d.2 = T), ∏ T' ∈ d.1 \ insert d.2 Q, piLev U k w T') *
            (((U k).card : ℝ) ^ j * ((U k).card : ℝ)) := by ring
        _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (j - 3 - Q.card) * ((U k).card : ℝ) ^ j :=
            hmain
        _ ≤ _ := by gcongr
    · intro d hd d' hd' h1 _
      exact Prod.ext h1 ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm)
    · intro d hd
      beta_reduce
      obtain ⟨hdD, hdT⟩ := mem_filter.1 hd
      obtain ⟨hE, -, hT, hQd, hTQ⟩ := hD d hdD
      rw [hdT] at hT ⊢
      refine ⟨hE, insert_subset hT hQd, subset_rfl, ?_, ?_⟩
      · rw [card_sdiff_of_subset (insert_subset hT hQd), card_insert_of_notMem (hdT ▸ hTQ)]
        have := (h.1 _ hE).1
        omega
      · intro x hx; simp at hx
  · -- Case 2: `|𝓠| = j − 3`; every datum is `𝓢 = 𝓠 ∪ {T}`
    have hQeq : Q.card + 3 = j := le_antisymm hQj hge
    have hφ : ∀ d ∈ D, d.1 \ insert d.2 Q = ∅ := by
      intro d hd
      obtain ⟨hE, -, hT, hQd, hTQ⟩ := hD d hd
      have h1 := card_le_card (insert_subset hT hQd)
      rw [card_insert_of_notMem hTQ] at h1
      have h2 := (h.1 _ hE).1
      rw [sdiff_eq_empty_iff_subset]
      exact (eq_of_subset_of_card_le (insert_subset hT hQd)
        (by rw [card_insert_of_notMem hTQ]; omega)).symm.subset
    rw [sum_congr rfl fun d hd => by rw [hφ d hd, prod_empty], sum_const, nsmul_eq_mul, mul_one]
    have hinj : Set.InjOn (fun d : Finset (Finset V) × Finset V => d.1) (D : Set _) := by
      intro d hd d' hd' hdd
      try simp only at hdd
      refine Prod.ext hdd ?_
      obtain ⟨-, -, hT, -, hTQ⟩ := hD d hd
      obtain ⟨-, -, hT', -, hTQ'⟩ := hD d' hd'
      have h1 := hφ d hd
      have h2 : d'.2 ∈ d.1 := hdd ▸ hT'
      by_contra hne
      have : d'.2 ∈ d.1 \ insert d.2 Q :=
        mem_sdiff.2 ⟨h2, fun h3 => (mem_insert.1 h3).elim (fun h4 => hne h4.symm) hTQ'⟩
      rw [h1] at this
      exact notMem_empty _ this
    have hcount : (D.card : ℝ) ≤ z := by
      rcases Nat.lt_or_ge 1 Q.card with hQ2 | hQ2
      · -- `|𝓠| ≥ 2`: WS1 with the zero profile
        have hvj : vj j Q = j := by rw [vj_mid (by omega) (by omega)]; omega
        have h1 := ws1_zero h hQ
        rw [hvj, Nat.sub_self, pow_zero, mul_one] at h1
        refine le_trans ?_ h1
        have := card_le_card_of_injOn (fun d : Finset (Finset V) × Finset V => d.1)
          (t := 𝔉.filter (fun S => Q ⊆ S ∧ ∀ T ∈ S \ Q, T ⊆ U k)) (fun d hd => by
            obtain ⟨hE, hTf, hT, hQd, hTQ⟩ := hD d hd
            refine mem_filter.2 ⟨hE, hQd, fun T' hT' => ?_⟩
            have : T' = d.2 := by
              by_contra hne
              have h3 : T' ∈ d.1 \ insert d.2 Q := mem_sdiff.2 ⟨(mem_sdiff.1 hT').1,
                fun h4 => (mem_insert.1 h4).elim hne (mem_sdiff.1 hT').2⟩
              rw [hφ d hd] at h3
              exact notMem_empty _ h3
            rw [this]
            exact fan_subset_U he heU hTf) hinj
        exact_mod_cast this
      · -- `|𝓠| = 1`, `j = 4`: WS3
        have hQ1' : Q.card = 1 := by omega
        obtain ⟨Tq, rfl⟩ := card_eq_one.1 hQ1'
        have hj4 : j = 4 := by omega
        have heTq : ¬ e ⊆ Tq := by
          intro heT
          obtain ⟨hE, hTf, hT, hQd, hTQ⟩ := hD d0 hd0
          have hlin := (h.1 _ hE).2.2 d0.2 hT Tq (singleton_subset_iff.1 hQd)
            (fun h' => hTQ (h' ▸ mem_singleton_self _))
          have : e ⊆ d0.2 ∩ Tq := subset_inter (fan_spec he hTf).2.1 heT
          have := card_le_card this
          omega
        refine le_trans ?_ (h.2.2.2.1 hj4 Tq e he heTq)
        have := card_le_card_of_injOn (fun d : Finset (Finset V) × Finset V => d.1)
          (t := 𝔉.filter (fun S => Tq ∈ S ∧ ∃ T' ∈ S, lev U k T' = k ∧ e ⊆ T'))
          (fun d hd => by
            obtain ⟨hE, hTf, hT, hQd, -⟩ := hD d hd
            exact mem_filter.2 ⟨hE, singleton_subset_iff.1 hQd, d.2, hT,
              lev_eq_k (fan_subset_U he heU hTf), (fan_spec he hTf).2.1⟩) hinj
        exact_mod_cast this
    calc (D.card : ℝ) ≤ z := hcount
      _ = 1 * z := (one_mul z).symm
      _ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * w ^ (g - 1) * z := mul_le_mul_of_nonneg_right hC hz
      _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1) := by ring

/-- **Lemma 7.6(1)** (the fan lemma, Kwan–Sah–Sawhney–Simkin): for `𝔉_j` `(y, z)`-well-spread
(`4 ≤ j ≤ g`), `w ≥ 1`, an edge `e ⊆ U_k` and a nonempty set `𝓠` of triangles,
`ψ(ℭ^{(1)}_{𝓠,e,j}) = O(z w^{g−1})`; explicitly `≤ 2^j (j+1)^k z w^{g−1}`. -/
theorem lemma_7_6_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {g : ℕ} (hjg : j ≤ g) {𝓠 : Finset (Finset V)}
    (hQ : 𝓠.Nonempty) {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k) :
    psi (C1 U k 𝔉 𝓠 e) (piLev U k w) ∅ ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1) := by
  unfold C1
  rw [psi_count_fun]
  simp only [sdiff_empty]
  refine c1_bound hU hn hw hz h hjg hQ he heU _ fun d hd => ?_
  obtain ⟨hd1, ⟨h1, h2, h3⟩, -⟩ := mem_filter.1 hd
  exact ⟨(mem_product.1 hd1).1, (mem_product.1 hd1).2, h1, h2, h3⟩

/-- `ψ(ℭ^{(2)}) · n = w ψ(ℭ^{(1)})`: the extra triangle `T ∈ 𝒩_e(U_k)` has weight `w/n`. -/
theorem psi_C2_eq (hn : 1 ≤ (U k).card) (w : ℝ) {𝓠 : Finset (Finset V)} {e : Finset V}
    (he : e.card = 2) (heU : e ⊆ U k) :
    psi (C2 U k 𝔉 𝓠 e) (piLev U k w) ∅ * (U k).card = w * psi (C1 U k 𝔉 𝓠 e) (piLev U k w) ∅ := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : ((U k).card : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (U k).card).ne'
  unfold C1 C2
  rw [psi_count_fun, psi_count_fun, sum_mul, mul_sum]
  simp only [empty_subset, and_true, sdiff_empty]
  refine sum_congr rfl fun d hd => ?_
  obtain ⟨hd1, hT, -, hTQ⟩ := mem_filter.1 hd
  have hTU := fan_subset_U he heU (mem_product.1 hd1).2
  have hins : d.1 \ 𝓠 = insert d.2 (d.1 \ insert d.2 𝓠) := by
    ext x
    simp only [mem_sdiff, mem_insert]
    constructor
    · rintro ⟨h1, h2⟩
      by_cases hx : x = d.2
      · exact Or.inl hx
      · exact Or.inr ⟨h1, fun h3 => h3.elim hx h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨hT, hTQ⟩
      · exact ⟨h1, fun h3 => h2 (Or.inr h3)⟩
  rw [hins, prod_insert (fun h' => (mem_sdiff.1 h').2 (mem_insert_self _ _))]
  unfold piLev
  rw [lev_eq_k hTU]
  field_simp

/-- **Lemma 7.6(2)**: `ψ(ℭ^{(2)}_{𝓠,e,j}) = O(z w^g / n)`; explicitly
`ψ · n ≤ 2^j (j+1)^k z w^g`. -/
theorem lemma_7_6_two (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {g : ℕ} (hjg : j ≤ g) (hg : 1 ≤ g)
    {𝓠 : Finset (Finset V)} (hQ : 𝓠.Nonempty) {e : Finset V} (he : e.card = 2)
    (heU : e ⊆ U k) :
    psi (C2 U k 𝔉 𝓠 e) (piLev U k w) ∅ * (U k).card ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g := by
  rw [psi_C2_eq hn w he heU]
  have h1 := lemma_7_6_one hU hn hw hz h hjg hQ he heU
  calc w * psi (C1 U k 𝔉 𝓠 e) (piLev U k w) ∅
      ≤ w * (2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1)) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ (g - 1 + 1) := by ring
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ g := by rw [Nat.sub_add_cancel hg]

end KSSS.Sec7
