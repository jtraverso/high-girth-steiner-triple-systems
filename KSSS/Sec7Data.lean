/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec7Core

/-!
# §7: tools for maximum weights

* `kappa_mul_le`: `κ · N ≤ B` from `ψ(·, ℋ) · N ≤ B` for all `ℋ`;
* `psi_sum`, `psi_count_fun`: weights of sums of multisets and of multisets `{φ(d) : d ∈ D, C d}`;
* `sum_data_A1`, `sum_data_A1_y`: the data form of Lemma 7.1(1) — an injective family of data
  `d ↦ (𝓔_d, 𝓕_d)` with `𝓔_d ∈ 𝔉`, `𝓠 ⊆ 𝓔_d`, `𝓕_d ⊆ 𝓔_d ∖ 𝓠`, `|𝓕_d| = f`, rest inside `U_k`
  has `Σ_d Π_{𝓕_d} π · n^{v^j(𝓠) + f} ≤ 2^j (j+1)^k z w^f n^j` (this is how the paper applies
  Lemma 7.1(1) through "multiset inclusions");
* **Definition 7.5** (`fan`): the fan `𝒩_e(S)`; triangle counts through an edge.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

theorem kappa_mul_le {W : Type*} [Fintype W] [DecidableEq W] {x : Finset W → ℕ} {π : W → ℝ}
    {N B : ℝ} (h : ∀ H, psi x π H * N ≤ B) : kappa x π * N ≤ B := by
  obtain ⟨H, -, hH⟩ := exists_mem_eq_sup' (univ_nonempty (α := Finset W)) (psi x π)
  unfold kappa; rw [hH]; exact h H

theorem kappa_le {W : Type*} [Fintype W] [DecidableEq W] {x : Finset W → ℕ} {π : W → ℝ}
    {B : ℝ} (h : ∀ H, psi x π H ≤ B) : kappa x π ≤ B :=
  Finset.sup'_le _ _ fun H _ => h H

theorem psi_sum {W : Type*} [Fintype W] [DecidableEq W] {ι : Type*} (s : Finset ι)
    (x : ι → Finset W → ℕ) (π : W → ℝ) (H : Finset W) :
    psi (fun S => ∑ i ∈ s, x i S) π H = ∑ i ∈ s, psi (x i) π H := by
  unfold psi
  simp only [Nat.cast_sum, sum_mul]
  exact sum_comm

theorem psi_nonneg {W : Type*} [Fintype W] [DecidableEq W] (x : Finset W → ℕ) {π : W → ℝ}
    (hπ : ∀ T, 0 ≤ π T) (H : Finset W) : 0 ≤ psi x π H :=
  sum_nonneg fun S _ => mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun T _ => hπ T)

theorem piLev_nonneg {w : ℝ} (hw : 0 ≤ w) (T : Finset V) : 0 ≤ piLev U k w T := by
  unfold piLev; positivity

/-- The weight of a multiset `{φ(d) : d ∈ D, C d}`. -/
theorem psi_count_fun {ι : Type*} (D : Finset ι) (C : ι → Prop) [DecidablePred C]
    (φ : ι → Finset (Finset V)) (π : Finset V → ℝ) (H : Finset (Finset V)) :
    psi (fun K => (D.filter (fun d => C d ∧ φ d = K)).card) π H =
      ∑ d ∈ D.filter (fun d => C d ∧ H ⊆ φ d), ∏ T ∈ φ d \ H, π T := by
  rw [psi_count, sum_filter]
  refine sum_congr rfl fun d _ => ?_
  split_ifs with hd
  · have : univ.filter (fun K => (C d ∧ φ d = K) ∧ H ⊆ K) = {φ d} := by
      ext K
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨⟨-, rfl⟩, -⟩; rfl
      · rintro rfl; exact ⟨⟨hd.1, rfl⟩, hd.2⟩
    rw [this, sum_singleton]
  · refine sum_eq_zero fun K hK => ?_
    obtain ⟨⟨h1, rfl⟩, h2⟩ := (mem_filter.1 hK).2
    exact absurd ⟨h1, h2⟩ hd

variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- The data form of Lemma 7.1(1), before applying WS1. -/
theorem sum_data_le (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w) (h0 : ∀ E ∈ 𝔉, E.card + 2 = j)
    {ι : Type*} (D : Finset ι) (E F : ι → Finset (Finset V)) (Q : Finset (Finset V)) (f : ℕ)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, E d = E d' → F d = F d' → d = d')
    (hd : ∀ d ∈ D, E d ∈ 𝔉 ∧ Q ⊆ E d ∧ F d ⊆ E d \ Q ∧ (F d).card = f ∧
      ∀ T ∈ (E d \ Q) \ F d, T ⊆ U k) :
    (∑ d ∈ D, ∏ T ∈ F d, piLev U k w T) * ((U k).card : ℝ) ^ f ≤
      2 ^ j * w ^ f *
        ∑ E' ∈ 𝔉.filter (fun E' => Q ⊆ E'), ∏ T ∈ E' \ Q, ((U k).card : ℝ) * lam U k T := by
  rw [← sum_fiberwise_of_maps_to (g := E) (t := 𝔉.filter (fun E' => Q ⊆ E'))
    (fun d hd' => mem_filter.2 ⟨(hd d hd').1, (hd d hd').2.1⟩), sum_mul, mul_sum]
  refine sum_le_sum fun E' hE' => ?_
  have hinjF : Set.InjOn F (D.filter (fun d => E d = E') : Set ι) := by
    intro d hd1 d' hd2 hFF
    exact hinj d (mem_filter.1 hd1).1 d' (mem_filter.1 hd2).1
      ((mem_filter.1 hd1).2.trans (mem_filter.1 hd2).2.symm) hFF
  rw [← sum_image (f := fun G => ∏ T ∈ G, piLev U k w T) hinjF]
  refine (sum_split_le hn hw (E' \ Q) f _ fun G hG => ?_).trans ?_
  · obtain ⟨d, hd', rfl⟩ := mem_image.1 hG
    obtain ⟨hDd, hEd⟩ := mem_filter.1 hd'
    obtain ⟨-, -, h1, h2, h3⟩ := hd d hDd
    rw [← hEd]
    exact ⟨h1, h2, h3⟩
  · have hc : (E' \ Q).card ≤ j :=
      (card_le_card sdiff_subset).trans (by have := h0 E' (mem_filter.1 hE').1; omega)
    have hP : 0 ≤ ∏ T ∈ E' \ Q, ((U k).card : ℝ) * lam U k T :=
      prod_nonneg fun T _ => by unfold lam; positivity
    have h2 : (2 : ℝ) ^ (E' \ Q).card ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hc
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hP

/-- **Lemma 7.1(1), data form** (`z`-bound). -/
theorem sum_data_A1 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉)
    {ι : Type*} (D : Finset ι) (E F : ι → Finset (Finset V)) {Q : Finset (Finset V)}
    (hQ : Q.Nonempty) (f : ℕ)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, E d = E d' → F d = F d' → d = d')
    (hd : ∀ d ∈ D, E d ∈ 𝔉 ∧ Q ⊆ E d ∧ F d ⊆ E d \ Q ∧ (F d).card = f ∧
      ∀ T ∈ (E d \ Q) \ F d, T ⊆ U k) :
    (∑ d ∈ D, ∏ T ∈ F d, piLev U k w T) * ((U k).card : ℝ) ^ (vj j Q + f) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by
  have h1 := sum_data_le hn hw (fun E hE => (h.1 E hE).1) D E F Q f hinj hd
  have h2 := ws1_sum hU hn h hz hQ
  rw [pow_add]
  calc (∑ d ∈ D, ∏ T ∈ F d, piLev U k w T) * (((U k).card : ℝ) ^ vj j Q * ((U k).card : ℝ) ^ f)
      = ((∑ d ∈ D, ∏ T ∈ F d, piLev U k w T) * ((U k).card : ℝ) ^ f) *
          ((U k).card : ℝ) ^ vj j Q := by ring
    _ ≤ (2 ^ j * w ^ f * ∑ E' ∈ 𝔉.filter (fun E' => Q ⊆ E'),
          ∏ T ∈ E' \ Q, ((U k).card : ℝ) * lam U k T) * ((U k).card : ℝ) ^ vj j Q :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ j * w ^ f * ((∑ E' ∈ 𝔉.filter (fun E' => Q ⊆ E'),
          ∏ T ∈ E' \ Q, ((U k).card : ℝ) * lam U k T) * ((U k).card : ℝ) ^ vj j Q) := by ring
    _ ≤ 2 ^ j * w ^ f * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by ring

/-- **Lemma 7.1(1), data form** (`y`-bound, `𝓠 = {T}`). -/
theorem sum_data_A1_y (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (hy : 0 ≤ y) (h : IsWellSpread U k j y z 𝔉)
    {ι : Type*} (D : Finset ι) (E F : ι → Finset (Finset V)) (T : Finset V) (f : ℕ)
    (hinj : ∀ d ∈ D, ∀ d' ∈ D, E d = E d' → F d = F d' → d = d')
    (hd : ∀ d ∈ D, E d ∈ 𝔉 ∧ {T} ⊆ E d ∧ F d ⊆ E d \ {T} ∧ (F d).card = f ∧
      ∀ T' ∈ (E d \ {T}) \ F d, T' ⊆ U k) :
    (∑ d ∈ D, ∏ T' ∈ F d, piLev U k w T') * ((U k).card : ℝ) ^ (3 + f) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * y * w ^ f * ((U k).card : ℝ) ^ j := by
  have h1 := sum_data_le hn hw (fun E hE => (h.1 E hE).1) D E F {T} f hinj hd
  have h2 := ws4_sum hU hn h hy T
  have hfe : 𝔉.filter (fun E => ({T} : Finset (Finset V)) ⊆ E) = 𝔉.filter (fun E => T ∈ E) :=
    filter_congr fun E _ => singleton_subset_iff
  rw [hfe] at h1
  rw [pow_add]
  calc (∑ d ∈ D, ∏ T' ∈ F d, piLev U k w T') * (((U k).card : ℝ) ^ 3 * ((U k).card : ℝ) ^ f)
      = ((∑ d ∈ D, ∏ T' ∈ F d, piLev U k w T') * ((U k).card : ℝ) ^ f) *
          ((U k).card : ℝ) ^ 3 := by ring
    _ ≤ (2 ^ j * w ^ f * ∑ E' ∈ 𝔉.filter (fun E' => T ∈ E'),
          ∏ T' ∈ E' \ {T}, ((U k).card : ℝ) * lam U k T') * ((U k).card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ j * w ^ f * ((∑ E' ∈ 𝔉.filter (fun E' => T ∈ E'),
          ∏ T' ∈ E' \ {T}, ((U k).card : ℝ) * lam U k T') * ((U k).card : ℝ) ^ 3) := by ring
    _ ≤ 2 ^ j * w ^ f * (((j : ℝ) + 1) ^ k * y * ((U k).card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * y * w ^ f * ((U k).card : ℝ) ^ j := by ring

/-- `v^j(𝓠) = |𝓠| + 3` for `2 ≤ |𝓠| ≤ j − 3`. -/
theorem vj_mid {Q : Finset (Finset V)} (h2 : 2 ≤ Q.card) (h3 : Q.card + 3 ≤ j) :
    vj j Q = Q.card + 3 := by
  unfold vj; rw [if_neg (by omega)]

/-! ### Fans and triangles through an edge -/

/-- **Definition 7.5**: the fan `𝒩_e(S)` of an edge `e` with respect to a vertex set `S`: the
triangles `e ∪ {v}`, `v ∈ S ∖ e`. -/
def fan (e S : Finset V) : Finset (Finset V) := (S \ e).image (fun v => insert v e)

theorem mem_fan {e S T : Finset V} : T ∈ fan e S ↔ ∃ v ∈ S, v ∉ e ∧ insert v e = T := by
  unfold fan; simp only [mem_image, mem_sdiff, and_assoc]

theorem card_fan_le (e S : Finset V) : (fan e S).card ≤ S.card :=
  card_image_le.trans (card_le_card sdiff_subset)

theorem fan_spec {e S T : Finset V} (he : e.card = 2) (hT : T ∈ fan e S) :
    T.card = 3 ∧ e ⊆ T ∧ T ⊆ e ∪ S := by
  obtain ⟨v, hv, hve, rfl⟩ := mem_fan.1 hT
  exact ⟨by rw [card_insert_of_notMem hve, he], subset_insert v e,
    insert_subset (mem_union_right _ hv) subset_union_left⟩

/-- Triangles `T ⊇ e` with `T ⊆ S` number at most `|S|`. -/
theorem card_tri_edge_le (e S : Finset V) (he : e.card = 2) :
    (univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T ∧ T ⊆ S)).card ≤ S.card := by
  have h := card_le_card_of_injOn (fun T : Finset V => T \ e)
    (s := univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T ∧ T ⊆ S)) (t := S.powersetCard 1)
    (fun T hT => by
      obtain ⟨h1, h2, h3⟩ := (mem_filter.1 hT).2
      refine mem_powersetCard.2 ⟨sdiff_subset.trans h3, ?_⟩
      rw [card_sdiff_of_subset h2, h1, he])
    (fun T hT T' hT' hTT => by
      have h2 := (mem_filter.1 hT).2.2.1
      have h2' := (mem_filter.1 hT').2.2.1
      try simp only at hTT
      rw [← sdiff_union_of_subset h2, ← sdiff_union_of_subset h2', hTT])
  rwa [card_powersetCard, Nat.choose_one_right] at h

/-- `Σ_{T ⊇ e} π_T ≤ (k + 1) w` over all triangles through an edge `e`. -/
theorem sum_tri_edge_piLev_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (e : Finset V) (he : e.card = 2) :
    ∑ T ∈ univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T), piLev U k w T ≤
      ((k : ℝ) + 1) * w := by
  rw [← sum_fiberwise_of_maps_to (g := lev U k) (t := range (k + 1))
    (fun T _ => mem_range.2 (Nat.lt_succ_of_le (lev_le T)))]
  calc ∑ i ∈ range (k + 1), ∑ T ∈ (univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T)).filter
        (fun T => lev U k T = i), piLev U k w T
      ≤ ∑ _i ∈ range (k + 1), w := by
        refine sum_le_sum fun i hi => ?_
        have hik : i ≤ k := Nat.lt_succ_iff.1 (mem_range.1 hi)
        have hUi : (1 : ℝ) ≤ (U i).card := by
          have := card_U_le hU hik; exact_mod_cast (show 1 ≤ (U i).card by omega)
        rw [sum_congr rfl fun T hT => by
          unfold piLev; rw [(mem_filter.1 hT).2], sum_const, nsmul_eq_mul]
        have hc : (((univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T)).filter
            (fun T => lev U k T = i)).card : ℝ) ≤ (U i).card := by
          have hsub : (univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T)).filter
              (fun T => lev U k T = i) ⊆
              univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T ∧ T ⊆ U i) := by
            intro T hT
            obtain ⟨hT1, hT2⟩ := mem_filter.1 hT
            obtain ⟨-, h1, h2⟩ := mem_filter.1 hT1
            have := subset_U_lev hU T
            rw [hT2] at this
            exact mem_filter.2 ⟨mem_univ _, h1, h2, this⟩
          exact_mod_cast (card_le_card hsub).trans (card_tri_edge_le e (U i) he)
        calc (((univ.filter (fun T : Finset V => T.card = 3 ∧ e ⊆ T)).filter
              (fun T => lev U k T = i)).card : ℝ) * (w / (U i).card)
            ≤ (U i).card * (w / (U i).card) := mul_le_mul_of_nonneg_right hc (by positivity)
          _ = w := by
              have : ((U i).card : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < (U i).card).ne'
              field_simp
    _ = ((k : ℝ) + 1) * w := by rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

end KSSS.Sec7
