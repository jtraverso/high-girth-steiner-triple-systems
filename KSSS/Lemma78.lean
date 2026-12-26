/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma78a

/-!
# Lemma 7.8: the moment bound for link graphs

**Lemma 7.8** (`lemma_7_8`): with the weights `piM` (`a` in place of `n^γ`), if
`z w^{g+1} ≤ y n` (`w = a n/(r p² m)`, `n = |U_k|`, `m = |U_{k+1}|`), `r a n ≤ p m` and `p a ≤ 1`,
then `κ(𝔐_{e,j}) ≤ (k+2) 8^j (j+1)^k y` (`0 < r, p ≤ 1`, `a ≥ 1`, `y ≥ 1`).

The proof follows the paper: the exact weight for `ℋ = ∅`, the exceptional case (one planted
triangle containing `e` together with planted edges of that triangle), and for the other planted sets
the crude bound `w^{|𝓢∖ℋ³|} Π_{𝓢∖ℋ³} λ` and the five cases of the paper (`psi_c1`, `psi_c2`,
`psi_c3a`, `psi_c3b`, and the trivial case `|ℋ³| = j − 2`). The marking `Φ` is encoded by the pair
`(𝓐, 𝓑)` of the sets marked `2` and `3`; the number of markings is bounded by `4^j`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- Fibers over the markings `(𝓐, 𝓑)`: at most `4^j` of them. -/
theorem sum_fiber_pairs {α γ : Type*} [DecidableEq α] [DecidableEq γ]
    (D : Finset (α × (Finset γ × Finset γ))) (σ : α → Finset γ) (hσ : ∀ d ∈ D, (σ d.1).card ≤ j)
    (hsub : ∀ d ∈ D, d.2.1 ⊆ σ d.1 ∧ d.2.2 ⊆ σ d.1) (G : α → ℝ) (hG : ∀ b, 0 ≤ G b) :
    ∑ d ∈ D, G d.1 ≤ 4 ^ j * ∑ b ∈ D.image Prod.fst, G b := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem Prod.fst hd), mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨d0, hd0, hd0b⟩ := mem_image.1 hb
  have hσb : (σ b).card ≤ j := hd0b ▸ hσ d0 hd0
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG b)
  have hinj : Set.InjOn Prod.snd
      (D.filter (fun d => d.1 = b) : Set (α × (Finset γ × Finset γ))) := by
    intro d hd d' hd' h
    exact Prod.ext ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm) h
  have h1 := card_le_card_of_injOn Prod.snd (s := D.filter (fun d => d.1 = b))
    (t := (σ b).powerset ×ˢ (σ b).powerset) (fun d hd => by
      have hd' := mem_filter.1 hd
      rw [← hd'.2]
      exact mem_product.2 ⟨mem_powerset.2 (hsub d hd'.1).1, mem_powerset.2 (hsub d hd'.1).2⟩)
    hinj
  rw [card_product, card_powerset] at h1
  calc ((D.filter (fun d => d.1 = b)).card : ℝ) ≤ 2 ^ (σ b).card * 2 ^ (σ b).card := by
        exact_mod_cast h1
    _ = 4 ^ (σ b).card := by rw [← mul_pow]; norm_num
    _ ≤ 4 ^ j := pow_le_pow_right₀ (by norm_num) hσb

theorem lin_eq {S : Finset (Finset V)} (hlin : IsLinear S) {X Y e : Finset V} (hX : X ∈ S)
    (hY : Y ∈ S) (heX : e ⊆ X) (heY : e ⊆ Y) (he : e.card = 2) : X = Y := by
  by_contra hne
  have h1 := hlin X hX Y hY hne
  have h2 := card_le_card (subset_inter heX heY)
  omega

/-- `Π_𝓢 λ · n = Π_{𝓢∖{T}} λ` for `T ∈ 𝓢` inside `U_k`. -/
theorem prod_lam_n (hn : 1 ≤ (U k).card) {S : Finset (Finset V)} {T : Finset V} (hT : T ∈ S)
    (hTU : T ⊆ U k) :
    (∏ x ∈ S, lam U k x) * (U k).card = ∏ x ∈ S \ {T}, lam U k x := by
  rw [← prod_sdiff (singleton_subset_iff.2 hT), prod_singleton, mul_assoc, mul_comm (lam U k T),
    nlam_eq_one hn hTU, mul_one]

/-! ### The cases for a planted set `ℋ ≠ ∅` -/

/-- Case 1: no planted triangle, a planted edge `e'` (fan lemma (3)). -/
theorem psi_c1 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {e e' : Finset V} (he : e.card = 2)
    (he' : e'.card = 2) (hee : e ≠ e') (heU : e ⊆ U k) (G : Finset (Finset (Finset V) × Finset V))
    (hG : ∀ b ∈ G, b.1 ∈ 𝔉 ∧ b.2 ∈ fan e (U k) ∧ b.2 ∈ b.1 ∧ ∃ T'' ∈ b.1, e' ⊆ T'') :
    (∑ b ∈ G, ∏ x ∈ b.1, lam U k x) * (U k).card ≤
      ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
  rw [sum_mul, sum_congr rfl fun b hb => prod_lam_n hn (hG b hb).2.2.1
    (fan_subset_U he heU (hG b hb).2.1)]
  have hc := c3_bound hU hn le_rfl hz h hj he he' hee heU G hG
  simp only [piLev_one, one_pow, mul_one] at hc
  exact hc

/-- Case 3 of the paper: planted triangles, none in `𝒩_e(U_k)` (fan lemma (2)). -/
theorem psi_c2 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k)
    {H3 : Finset (Finset V)} (hH3 : H3.Nonempty) (G : Finset (Finset (Finset V) × Finset V))
    (hG : ∀ b ∈ G, b.1 ∈ 𝔉 ∧ b.2 ∈ fan e (U k) ∧ b.2 ∈ b.1 ∧ H3 ⊆ b.1 ∧ b.2 ∉ H3) :
    (∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (U k).card ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z := by
  have heq : ∀ b ∈ G, (∏ x ∈ b.1 \ H3, lam U k x) * (U k).card =
      ∏ x ∈ b.1 \ insert b.2 H3, lam U k x := by
    intro b hb
    obtain ⟨-, hT, hTS, -, hTH⟩ := hG b hb
    rw [prod_lam_n hn (mem_sdiff.2 ⟨hTS, hTH⟩) (fan_subset_U he heU hT)]
    congr 1
    ext x; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
  rw [sum_mul, sum_congr rfl heq]
  have hc := c1_bound hU hn le_rfl hz h le_rfl hH3 he heU G fun b hb => by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hG b hb
    exact ⟨h1, h2, h3, h4, h5⟩
  simp only [piLev_one, one_pow, mul_one] at hc
  exact hc

/-- Case 4 of the paper: `T ∈ ℋ³` and `2 ≤ |ℋ³| ≤ j − 3` (Lemma 7.1(1)). -/
theorem psi_c3b (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) {X : Finset V} {H3 : Finset (Finset V)}
    (h2 : 2 ≤ H3.card) (h3 : H3.card + 3 ≤ j) (G : Finset (Finset (Finset V) × Finset V))
    (hG : ∀ b ∈ G, b.1 ∈ 𝔉 ∧ b.2 = X ∧ H3 ⊆ b.1) :
    (∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (U k).card ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hH3ne : H3.Nonempty := card_pos.1 (by omega)
  have hmain := sum_data_A1 hU hn zero_le_one hz h G (fun b => b.1) (fun b => b.1 \ H3) hH3ne
    (j - 2 - H3.card) (fun b hb b' hb' h1 _ => Prod.ext h1
      ((hG b hb).2.1.trans (hG b' hb').2.1.symm)) (fun b hb => by
      beta_reduce
      obtain ⟨hE, -, hH⟩ := hG b hb
      refine ⟨hE, hH, subset_rfl, ?_, ?_⟩
      · rw [card_sdiff_of_subset hH]; have := (h.1 _ hE).1; omega
      · intro x hx; simp at hx)
  rw [vj_mid h2 h3, show H3.card + 3 + (j - 2 - H3.card) = j + 1 by omega, pow_succ] at hmain
  simp only [piLev_one, one_pow, mul_one] at hmain
  have h4 : (∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (U k).card * ((U k).card : ℝ) ^ j ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
    calc _ = (∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (((U k).card : ℝ) ^ j * (U k).card) := by
          ring
      _ ≤ _ := hmain
  exact le_of_mul_le_mul_right h4 (pow_pos hn0 j)

/-- Case 2 of the paper: `ℋ³ = {T}` and a planted edge `e' ⊄ T`. -/
theorem psi_c3a (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {X e' : Finset V} (hX : X ⊆ U k)
    (he' : e'.card = 2) (heX : ¬ e' ⊆ X) (G : Finset (Finset (Finset V) × Finset V))
    (hG : ∀ b ∈ G, b.1 ∈ 𝔉 ∧ b.2 = X ∧ X ∈ b.1 ∧ (∃ T'' ∈ b.1, T'' ≠ X ∧ e' ⊆ T'') ∧
      (∃ T' ∈ b.1, T' ≠ X ∧ T' ⊆ U k)) :
    (∑ b ∈ G, ∏ x ∈ b.1 \ {X}, lam U k x) * (U k).card ≤
      ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hC1 : (1 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k := by
    have h1 : (1 : ℝ) ≤ 2 ^ j := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
    nlinarith
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have hinjG : Set.InjOn Prod.fst (G : Set (Finset (Finset V) × Finset V)) := fun b hb b' hb' hbb =>
    Prod.ext hbb ((hG b hb).2.1.trans (hG b' hb').2.1.symm)
  rcases Nat.eq_or_lt_of_le hj with hj4 | hj5
  · -- `j = 4`: WS3 for `(X, e')`
    have hterm : ∀ b ∈ G, (∏ x ∈ b.1 \ {X}, lam U k x) * (U k).card = 1 := by
      intro b hb
      obtain ⟨hE, -, hXS, ⟨T'', hT''S, hT''X, -⟩, ⟨T', hT'S, hT'X, hT'U⟩⟩ := hG b hb
      have hc : (b.1 \ {X}).card = 1 := by
        rw [card_sdiff_of_subset (singleton_subset_iff.2 hXS), card_singleton]
        have := (h.1 _ hE).1; omega
      obtain ⟨Y, hY⟩ := card_eq_one.1 hc
      have hT'Y : T' = Y := mem_singleton.1 (hY ▸ mem_sdiff.2 ⟨hT'S, fun h' => hT'X
        (mem_singleton.1 h')⟩)
      rw [hY, prod_singleton, ← hT'Y, mul_comm]
      exact nlam_eq_one hn hT'U
    rw [sum_mul, sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one]
    have hws3 := h.2.2.2.1 hj4.symm X e' he' heX
    have h1 := card_le_card_of_injOn Prod.fst
      (t := 𝔉.filter (fun S => X ∈ S ∧ ∃ T' ∈ S, lev U k T' = k ∧ e' ⊆ T'))
      (fun b hb => by
        obtain ⟨hE, -, hXS, ⟨T'', hT''S, hT''X, he'T⟩, ⟨T', hT'S, hT'X, hT'U⟩⟩ := hG b hb
        refine mem_filter.2 ⟨hE, hXS, T'', hT''S, ?_, he'T⟩
        -- `𝓢 ∖ {X} = {T'} = {T''}`
        have hc : (b.1 \ {X}).card = 1 := by
          rw [card_sdiff_of_subset (singleton_subset_iff.2 hXS), card_singleton]
          have := (h.1 _ hE).1; omega
        obtain ⟨Y, hY⟩ := card_eq_one.1 hc
        have h1 : T' = Y := mem_singleton.1 (hY ▸ mem_sdiff.2 ⟨hT'S, fun h' => hT'X
          (mem_singleton.1 h')⟩)
        have h2 : T'' = Y := mem_singleton.1 (hY ▸ mem_sdiff.2 ⟨hT''S, fun h' => hT''X
          (mem_singleton.1 h')⟩)
        rw [h2, ← h1]
        exact lev_eq_k hT'U) hinjG
    calc (G.card : ℝ) ≤ z := le_trans (by exact_mod_cast h1) hws3
      _ = 1 * 1 * z := by ring
      _ ≤ ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k) * z := by gcongr
      _ = _ := by ring
  · -- `j ≥ 5`: sum over the triangle `T'' ⊇ e'`
    set TT := univ.filter (fun T : Finset V => T.card = 3 ∧ e' ⊆ T) with hTT
    have hsumTT := sum_tri_edge_piLev_le hU hn zero_le_one e' he'
    simp only [piLev_one, mul_one] at hsumTT
    -- the inner bound for a fixed `T''`
    have hinner : ∀ Y ∈ TT, (∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X),
        ∏ x ∈ b.1 \ {X, Y}, lam U k x) * (U k).card ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z := by
      intro Y _
      rcases (G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X)).eq_empty_or_nonempty with h0 | ⟨b0, hb0⟩
      · rw [h0, sum_empty, zero_mul]; positivity
      have hYX := (mem_filter.1 hb0).2.2
      have hQc : ({X, Y} : Finset (Finset V)).card = 2 := card_pair hYX.symm
      have hmain := sum_data_A1 hU hn zero_le_one hz h (G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X))
        (fun b => b.1) (fun b => b.1 \ {X, Y}) (Q := {X, Y}) ⟨X, mem_insert_self _ _⟩ (j - 4)
        (fun b hb b' hb' h1 _ => hinjG (mem_filter.1 hb).1 (mem_filter.1 hb').1 h1)
        (fun b hb => by
          beta_reduce
          obtain ⟨hb1, hYS, -⟩ := mem_filter.1 hb
          obtain ⟨hE, -, hXS, -, -⟩ := hG b hb1
          refine ⟨hE, insert_subset hXS (singleton_subset_iff.2 hYS), subset_rfl, ?_, ?_⟩
          · rw [card_sdiff_of_subset (insert_subset hXS (singleton_subset_iff.2 hYS)), hQc]
            have := (h.1 _ hE).1; omega
          · intro x hx; simp at hx)
      rw [vj_mid (by omega) (by omega), hQc, show 2 + 3 + (j - 4) = j + 1 by omega,
        pow_succ] at hmain
      simp only [piLev_one, one_pow, mul_one] at hmain
      have h4 : (∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X), ∏ x ∈ b.1 \ {X, Y}, lam U k x) *
          (U k).card * ((U k).card : ℝ) ^ j ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
        calc _ = (∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X), ∏ x ∈ b.1 \ {X, Y}, lam U k x) *
              (((U k).card : ℝ) ^ j * (U k).card) := by ring
          _ ≤ _ := hmain
      exact le_of_mul_le_mul_right h4 (pow_pos hn0 j)
    -- every term is dominated by the sum over `T''`
    have hdom : ∀ b ∈ G, ∏ x ∈ b.1 \ {X}, lam U k x ≤
        ∑ Y ∈ TT, if Y ∈ b.1 ∧ Y ≠ X then lam U k Y * ∏ x ∈ b.1 \ {X, Y}, lam U k x else 0 := by
      intro b hb
      obtain ⟨hE, -, hXS, ⟨T'', hT''S, hT''X, he'T⟩, -⟩ := hG b hb
      have hT''TT : T'' ∈ TT := mem_filter.2 ⟨mem_univ _, (h.1 _ hE).2.1 T'' hT''S, he'T⟩
      have hsplit : ∏ x ∈ b.1 \ {X}, lam U k x =
          lam U k T'' * ∏ x ∈ b.1 \ {X, T''}, lam U k x := by
        have hmem : T'' ∈ b.1 \ {X} := mem_sdiff.2 ⟨hT''S, fun h' => hT''X (mem_singleton.1 h')⟩
        have hs : (b.1 \ {X}).erase T'' = b.1 \ {X, T''} := by
          ext x; simp only [mem_erase, mem_sdiff, mem_insert, mem_singleton]; tauto
        rw [← mul_prod_erase _ _ hmem, hs]
      rw [hsplit]
      have := single_le_sum (f := fun Y => if Y ∈ b.1 ∧ Y ≠ X then
          lam U k Y * ∏ x ∈ b.1 \ {X, Y}, lam U k x else 0)
        (fun Y _ => by
          split_ifs
          · exact mul_nonneg (lam_nonneg Y) (prod_nonneg fun x _ => lam_nonneg x)
          · exact le_rfl) hT''TT
      simp only [if_pos (show T'' ∈ b.1 ∧ T'' ≠ X from ⟨hT''S, hT''X⟩)] at this
      exact this
    have hswap : ∑ b ∈ G, ∑ Y ∈ TT, (if Y ∈ b.1 ∧ Y ≠ X then
        lam U k Y * ∏ x ∈ b.1 \ {X, Y}, lam U k x else 0) =
        ∑ Y ∈ TT, lam U k Y * ∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X),
          ∏ x ∈ b.1 \ {X, Y}, lam U k x := by
      rw [sum_comm]
      refine sum_congr rfl fun Y _ => ?_
      rw [mul_sum, sum_filter]
    have hfin : ∑ Y ∈ TT, lam U k Y * ((∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X),
        ∏ x ∈ b.1 \ {X, Y}, lam U k x) * (U k).card) ≤
        ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
      calc _ ≤ ∑ Y ∈ TT, lam U k Y * (2 ^ j * ((j : ℝ) + 1) ^ k * z) :=
            sum_le_sum fun Y hY => mul_le_mul_of_nonneg_left (hinner Y hY) (lam_nonneg Y)
        _ = (∑ Y ∈ TT, lam U k Y) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by rw [sum_mul]
        _ ≤ ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
            refine mul_le_mul_of_nonneg_right ?_ (by positivity)
            simpa [piLev_one] using hsumTT
    calc (∑ b ∈ G, ∏ x ∈ b.1 \ {X}, lam U k x) * (U k).card
        ≤ (∑ b ∈ G, ∑ Y ∈ TT, (if Y ∈ b.1 ∧ Y ≠ X then
            lam U k Y * ∏ x ∈ b.1 \ {X, Y}, lam U k x else 0)) * (U k).card :=
          mul_le_mul_of_nonneg_right (sum_le_sum hdom) hn0.le
      _ = ∑ Y ∈ TT, lam U k Y * ((∑ b ∈ G.filter (fun b => Y ∈ b.1 ∧ Y ≠ X),
            ∏ x ∈ b.1 \ {X, Y}, lam U k x) * (U k).card) := by
          rw [hswap, sum_mul]
          refine sum_congr rfl fun Y _ => by ring
      _ ≤ ((k : ℝ) + 1) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := hfin
      _ ≤ _ := by gcongr; linarith

theorem le_two_pow_self (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ 2 ^ n := Nat.one_le_pow _ _ (by norm_num)
    rw [pow_succ]; omega

theorem piM_nonneg {r p ag : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p) (ha : 0 ≤ ag) (x : Finset V × Fin 4) :
    0 ≤ piM U k r p ag x := by
  unfold piM
  split_ifs
  · exact hp
  · exact mul_nonneg hr hp
  · positivity
  · exact mul_nonneg hp (lam_nonneg _)
  · exact div_nonneg ha (mul_nonneg (mul_nonneg hr (sq_nonneg p)) (Nat.cast_nonneg _))

/-! ### Lemma 7.8 -/

/-- The bound of Lemma 7.8 for one planted set `ℋ`. -/
theorem mcfg_bound (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) (hm : 0 < (U (k + 1)).card)
    {r p ag : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 1 ≤ ag)
    (hy : 1 ≤ y) (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {g : ℕ} (hjg : j ≤ g)
    {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k) (he1 : (e ∩ U (k + 1)).card = 1)
    (hzw : z * (ag * (U k).card / (r * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1)
    (H : Finset (Finset V × Fin 4))
    (D : Finset ((Finset (Finset V) × Finset V) × (Finset (Finset V) × Finset (Finset V))))
    (hD : ∀ d ∈ D, (d.1.1 ∈ 𝔉 ∧ d.1.2 ∈ fan e (U (k + 1))) ∧
      (d.1.2 ∈ d.1.1 ∧ (∃ T' ∈ d.1.1, T' ≠ d.1.2 ∧ T' ⊆ U k) ∧ d.2.1 ⊆ d.1.1 \ {d.1.2} ∧
      d.2.2 ⊆ d.1.1 \ {d.1.2} ∧ Disjoint d.2.1 d.2.2 ∧ (d.2.1 ∪ d.2.2).Nonempty ∧
      ∀ T' ∈ d.2.2, T' ⊆ U k ∧ (T' \ U (k + 1)).card = 1 ∧ (T' ∩ U (k + 1)).card = 2) ∧
      H ⊆ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2) :
    ∑ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H, piM U k r p ag x ≤
      ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y := by
  have hUk : IsVortex U k := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hk1 : U (k + 1) ⊆ U k := hU.2 k (by omega)
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hm0 : (0 : ℝ) < (U (k + 1)).card := by exact_mod_cast hm
  have hmn : ((U (k + 1)).card : ℝ) ≤ (U k).card := by exact_mod_cast card_le_card hk1
  have hy0 : 0 ≤ y := by linarith
  have hC1 : (1 : ℝ) ≤ ((j : ℝ) + 1) ^ k := one_le_pow₀ (by linarith)
  have hk2 : (1 : ℝ) ≤ (k : ℝ) + 2 := by have := (Nat.cast_nonneg k : (0 : ℝ) ≤ k); linarith
  have h8 : (8 : ℝ) ^ j = 4 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have hfinal : ∀ X : ℝ, X ≤ 8 ^ j * ((j : ℝ) + 1) ^ k * y →
      X ≤ ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y := by
    intro X hX
    have : 0 ≤ (8 : ℝ) ^ j * ((j : ℝ) + 1) ^ k * y := by positivity
    nlinarith
  set w := ag * (U k).card / (r * p ^ 2 * (U (k + 1)).card) with hw
  have hw1 : 1 ≤ w := by
    have hrp : r * p ^ 2 ≤ 1 := mul_le_one₀ hr1 (by positivity) (pow_le_one₀ hp.le hp1)
    rw [hw, le_div_iff₀ (by positivity), one_mul]
    calc r * p ^ 2 * (U (k + 1)).card ≤ 1 * (U k).card := mul_le_mul hrp hmn hm0.le zero_le_one
      _ ≤ ag * (U k).card := by gcongr
  have hπ3 : ag / (r * p ^ 2 * (U (k + 1)).card) ≤ w / (U k).card := by
    rw [hw, div_div, mul_div_mul_right _ _ hn0.ne']
  have hσ : ∀ d ∈ D, (d.1.1 \ {d.1.2}).card ≤ j := fun d hd =>
    (card_le_card sdiff_subset).trans (by have := (h.1 _ (hD d hd).1.1).1; omega)
  have hsub : ∀ d ∈ D, d.2.1 ⊆ d.1.1 \ {d.1.2} ∧ d.2.2 ⊆ d.1.1 \ {d.1.2} := fun d hd =>
    ⟨(hD d hd).2.1.2.2.1, (hD d hd).2.1.2.2.2.1⟩
  have hlam0 : ∀ S : Finset (Finset V), 0 ≤ ∏ x ∈ S, lam U k x :=
    fun S => prod_nonneg fun x _ => lam_nonneg x
  have hfacts : ∀ d ∈ D, IsLinear d.1.1 ∧ d.1.2 ∈ fan e (U k) ∧ d.1.2 ⊆ U k ∧ e ⊆ d.1.2 := by
    intro d hd
    obtain ⟨⟨hS, hT⟩, -, -⟩ := hD d hd
    have hTk := fan_mono hk1 hT
    exact ⟨(h.1 _ hS).2.2, hTk, fan_subset_U he heU hTk, (fan_spec he hT).2.1⟩
  set G := D.image Prod.fst with hG
  have hGD : ∀ b ∈ G, ∃ d ∈ D, d.1 = b := fun b hb => mem_image.1 hb
  rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
  · rw [hD0, sum_empty]; positivity
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · -- exact weights
    have h1 : ∀ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ ∅, piM U k r p ag x ≤
        p * ag / (U (k + 1)).card * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := by
      intro d hd
      rw [sdiff_empty]
      obtain ⟨⟨hS, hT⟩, ⟨hTS, -, hA, hB, hAB, hABne, hBw⟩, -⟩ := hD d hd
      obtain ⟨-, htri, hlin⟩ := h.1 _ hS
      have hfan := fan_facts (r := r) (p := p) he heU he1 hk1 hT
      unfold mcfg4
      rw [prod_union (disjoint_tpart_rpart hlin hTS hB hfan.2.2.2.1),
        prod_tpart he heU he1 hk1 hT]
      have h2 := prod_rpart_le hUk hn hr hp hp1 hm (by linarith) hra hlin htri hA hB hAB hABne
        (fun T' hT' => ⟨(hBw T' hT').1, (hBw T' hT').2.2⟩)
      calc p * (r * p) * (ag / (r * p ^ 2 * (U (k + 1)).card)) *
            ∏ x ∈ rpart d.1.2 d.1.1 d.2.1 d.2.2, piM U k r p ag x
          ≤ p * (r * p) * (ag / (r * p ^ 2 * (U (k + 1)).card)) *
            (p * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = p * ag / (U (k + 1)).card * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := by
            field_simp
    have h2 := sum_fiber_pairs D (fun b => b.1 \ {b.2}) hσ hsub
      (fun b => p * ag / (U (k + 1)).card * ∏ x ∈ b.1 \ {b.2}, lam U k x)
      (fun b => mul_nonneg (by positivity) (hlam0 _))
    have h3 := sum_pairs_y hUk hn hy0 h hj G (fan e (U (k + 1))) fun b hb => by
      obtain ⟨d, hd, rfl⟩ := hGD b hb
      exact ⟨(hD d hd).1.1, (hD d hd).2.1.1, (hD d hd).1.2⟩
    have hfc : ((fan e (U (k + 1))).card : ℝ) ≤ (U (k + 1)).card := by
      exact_mod_cast card_fan_le e (U (k + 1))
    refine hfinal _ ?_
    calc ∑ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ ∅, piM U k r p ag x
        ≤ ∑ d ∈ D, p * ag / (U (k + 1)).card * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := sum_le_sum h1
      _ ≤ 4 ^ j * ∑ b ∈ G, p * ag / (U (k + 1)).card * ∏ x ∈ b.1 \ {b.2}, lam U k x := h2
      _ = 4 ^ j * (p * ag / (U (k + 1)).card) * ∑ b ∈ G, ∏ x ∈ b.1 \ {b.2}, lam U k x := by
          rw [← mul_sum]; ring
      _ ≤ 4 ^ j * (p * ag / (U (k + 1)).card) *
            ((U (k + 1)).card * (2 ^ j * ((j : ℝ) + 1) ^ k * y)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans ?_) (by positivity)
          exact mul_le_mul_of_nonneg_right hfc (by positivity)
      _ = 8 ^ j * ((j : ℝ) + 1) ^ k * y * (p * ag) := by
          rw [h8]; field_simp
      _ ≤ 8 ^ j * ((j : ℝ) + 1) ^ k * y * 1 := by gcongr
      _ = _ := mul_one _
  -- planted triangles and edges
  set H3 := (H.filter (fun x => x.2 ≠ 0)).image Prod.fst with hH3
  have hH3S : ∀ d ∈ D, H3 ⊆ d.1.1 := by
    intro d hd X hX
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
    obtain ⟨hxH, hx0⟩ := mem_filter.1 hx
    obtain ⟨-, ⟨hTS, -, hA, hB, -⟩, hH⟩ := hD d hd
    rcases mem_mcfg4_marked (hH hxH) hx0 with ⟨-, a2⟩ | ⟨-, a2⟩ | ⟨-, a2⟩
    · rcases a2 with a2 | a2
      · rw [a2]; exact hTS
      · exact (mem_sdiff.1 (hB a2)).1
    · exact (mem_sdiff.1 (hA a2)).1
    · exact (mem_sdiff.1 (mem_sdiff.1 a2).1).1
  have hedge : ∀ d ∈ D, ∀ x ∈ H, x.2 = 0 →
      (x.1 ∈ (tEdges d.1.2).erase e ∨ ∃ T' ∈ d.2.2, x.1 ∈ tEdges T') := by
    intro d hd x hx hx0
    rcases mem_mcfg4_edge ((hD d hd).2.2 hx) hx0 with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (mem_biUnion.1 h1)
  by_cases hex : H3.card = 1 ∧ ∀ X ∈ H3, e ⊆ X ∧ ∀ x ∈ H, x.2 = 0 → x.1 ⊆ X
  · -- the exceptional case
    obtain ⟨X, hX⟩ := card_eq_one.1 hex.1
    have hXH3 : X ∈ H3 := by rw [hX]; exact mem_singleton_self X
    have hXe := hex.2 X hXH3
    have hTX : ∀ d ∈ D, d.1.2 = X := by
      intro d hd
      have hXS : X ∈ d.1.1 := hH3S d hd hXH3
      obtain ⟨hlin, -, -, heT⟩ := hfacts d hd
      exact (lin_eq hlin hXS (hD d hd).2.1.1 hXe.1 heT he).symm
    have h1 : ∀ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H, piM U k r p ag x ≤
        ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := by
      intro d hd
      obtain ⟨⟨hS, hT⟩, ⟨hTS, -, hA, hB, hAB, hABne, hBw⟩, hH⟩ := hD d hd
      obtain ⟨-, htri, hlin⟩ := h.1 _ hS
      have hfan := fan_facts (r := r) (p := p) he heU he1 hk1 hT
      have hdisj := disjoint_tpart_rpart (A := d.2.1) hlin hTS hB hfan.2.2.2.1
      have hT3 : (d.1.2, (3 : Fin 4)) ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 := by
        unfold mcfg4 tpart
        exact mem_union_left _ (mem_union_right _ (mem_singleton_self _))
      have hT3H : (d.1.2, (3 : Fin 4)) ∈ H := by
        obtain ⟨x, hx, hxX⟩ := mem_image.1 hXH3
        obtain ⟨hxH, hx0⟩ := mem_filter.1 hx
        have hx1 : x.1 = d.1.2 := hxX.trans (hTX d hd).symm
        have := mcfg4_marked_unique hA hB hAB (hH hxH) hx0 hT3 (by simp) hx1
        rw [← this]; exact hxH
      have hHt : H ⊆ tpart e d.1.2 := by
        intro x hx
        by_cases hx0 : x.2 = 0
        · have hxX := hXe.2 x hx hx0
          rw [← hTX d hd] at hxX
          rcases hedge d hd x hx hx0 with h2 | ⟨T', hT'B, hxT'⟩
          · unfold tpart
            exact mem_union_left _ (mem_image.2 ⟨x.1, h2, Prod.ext rfl hx0.symm⟩)
          · exfalso
            have hT'S := hB hT'B
            have hne : d.1.2 ≠ T' := fun h' => (mem_sdiff.1 hT'S).2 (mem_singleton.2 h'.symm)
            have hxT := mem_tEdges.2 ⟨hxX, (mem_tEdges.1 hxT').2⟩
            exact disjoint_left.1 (tEdges_disjoint_of_lin hlin hTS (mem_sdiff.1 hT'S).1 hne)
              hxT hxT'
        · have hx1 : x.1 = d.1.2 := by
            have : x.1 ∈ H3 := mem_image.2 ⟨x, mem_filter.2 ⟨hx, hx0⟩, rfl⟩
            rw [hX] at this; rw [mem_singleton.1 this, hTX d hd]
          have := mcfg4_marked_unique hA hB hAB (hH hx) hx0 hT3 (by simp) hx1
          rw [this]
          unfold tpart
          exact mem_union_right _ (mem_singleton_self _)
      have hsplit : mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H =
          (tpart e d.1.2 \ H) ∪ rpart d.1.2 d.1.1 d.2.1 d.2.2 := by
        unfold mcfg4
        rw [union_sdiff_distrib, sdiff_eq_self_of_disjoint (disjoint_of_subset_right hHt hdisj.symm)]
      rw [hsplit, prod_union (disjoint_of_subset_left sdiff_subset hdisj)]
      have ht : ∏ x ∈ tpart e d.1.2 \ H, piM U k r p ag x ≤ 1 := by
        refine prod_le_one₀ (fun x _ => piM_nonneg hr.le hp.le (by linarith) x) (fun x hx => ?_)
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        unfold tpart at hx1
        rcases mem_union.1 hx1 with h3 | h3
        · obtain ⟨y', -, rfl⟩ := mem_image.1 h3
          rw [piM_zero]
          split_ifs
          · exact hp1
          · calc r * p ≤ 1 * 1 := mul_le_mul hr1 hp1 hp.le zero_le_one
              _ = 1 := one_mul 1
        · rw [mem_singleton.1 h3] at hx2; exact absurd hT3H hx2
      have h2 := prod_rpart_le hUk hn hr hp hp1 hm (by linarith) hra hlin htri hA hB hAB hABne
        (fun T' hT' => ⟨(hBw T' hT').1, (hBw T' hT').2.2⟩)
      calc (∏ x ∈ tpart e d.1.2 \ H, piM U k r p ag x) *
            ∏ x ∈ rpart d.1.2 d.1.1 d.2.1 d.2.2, piM U k r p ag x
          ≤ 1 * (p * ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x) :=
            mul_le_mul ht h2 (prod_nonneg fun x _ => piM_nonneg hr.le hp.le (by linarith) x)
              zero_le_one
        _ ≤ ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := by
            rw [one_mul]; exact mul_le_of_le_one_left (hlam0 _) hp1
    have h2 := sum_fiber_pairs D (fun b => b.1 \ {b.2}) hσ hsub
      (fun b => ∏ x ∈ b.1 \ {b.2}, lam U k x) (fun b => hlam0 _)
    have h3 := sum_pairs_y hUk hn hy0 h hj G {X} fun b hb => by
      obtain ⟨d, hd, rfl⟩ := hGD b hb
      exact ⟨(hD d hd).1.1, (hD d hd).2.1.1, mem_singleton.2 (hTX d hd)⟩
    refine hfinal _ ?_
    calc _ ≤ ∑ d ∈ D, ∏ x ∈ d.1.1 \ {d.1.2}, lam U k x := sum_le_sum h1
      _ ≤ 4 ^ j * ∑ b ∈ G, ∏ x ∈ b.1 \ {b.2}, lam U k x := h2
      _ ≤ 4 ^ j * (1 * (2 ^ j * ((j : ℝ) + 1) ^ k * y)) := by
          refine mul_le_mul_of_nonneg_left (h3.trans (le_of_eq ?_)) (by positivity)
          rw [card_singleton, Nat.cast_one]
      _ = _ := by rw [h8]; ring
  -- the crude bound
  have hcr : ∀ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H, piM U k r p ag x ≤
      w ^ (d.1.1 \ H3).card * ∏ x ∈ d.1.1 \ H3, lam U k x := by
    intro d hd
    obtain ⟨⟨hS, hT⟩, ⟨hTS, -, hA, hB, hAB, -, hBw⟩, hH⟩ := hD d hd
    exact prod_mcfg4_crude hUk hn hr.le hr1 hp.le hp1 (by linarith) hw1 hπ3 hTS
      (hfacts d hd).2.2.1 hA hB hAB (fun T' hT' => (hBw T' hT').1) H hH
  by_cases h5 : j ≤ H3.card + 2
  · -- `|ℋ³| = j − 2`: `𝓢 = ℋ³`
    have hS5 : ∀ d ∈ D, d.1.1 \ H3 = ∅ := by
      intro d hd
      have hsub3 := hH3S d hd
      have hc := (h.1 _ (hD d hd).1.1).1
      have := eq_of_subset_of_card_le hsub3 (by omega)
      rw [this, sdiff_self, bot_eq_empty]
    have h1 : ∀ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H, piM U k r p ag x ≤ 1 := by
      intro d hd
      have := hcr d hd
      rwa [hS5 d hd, card_empty, pow_zero, prod_empty, mul_one] at this
    have h2 := sum_fiber_pairs D (fun b => b.1 \ {b.2}) hσ hsub (fun _ => (1 : ℝ))
      (fun _ => zero_le_one)
    have hGc : (G.card : ℝ) ≤ 2 ^ j := by
      have hsubG : G ⊆ {H3} ×ˢ H3 := by
        intro b hb
        obtain ⟨d, hd, rfl⟩ := hGD b hb
        have hS : d.1.1 = H3 :=
          subset_antisymm (sdiff_eq_empty_iff_subset.1 (hS5 d hd)) (hH3S d hd)
        refine mem_product.2 ⟨mem_singleton.2 hS, ?_⟩
        rw [← hS]; exact (hD d hd).2.1.1
      have h3 := card_le_card hsubG
      rw [card_product, card_singleton, one_mul] at h3
      have h4 : H3.card ≤ j := by
        have := card_le_card (hH3S d0 hd0); have := (h.1 _ (hD d0 hd0).1.1).1; omega
      exact_mod_cast (h3.trans h4).trans (le_two_pow_self j)
    refine hfinal _ ?_
    calc _ ≤ ∑ d ∈ D, (1 : ℝ) := sum_le_sum h1
      _ ≤ 4 ^ j * ∑ b ∈ G, (1 : ℝ) := h2
      _ = 4 ^ j * G.card := by rw [sum_const, nsmul_eq_mul, mul_one]
      _ ≤ 4 ^ j * 2 ^ j := by gcongr
      _ = 8 ^ j * 1 * 1 := by rw [h8]; ring
      _ ≤ 8 ^ j * ((j : ℝ) + 1) ^ k * y := by gcongr
  -- `|ℋ³| ≤ j − 3`: the weight `w^{|𝓢∖ℋ³|} ≤ w^{g+1}`
  have h1 : ∀ d ∈ D, ∏ x ∈ mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 \ H, piM U k r p ag x ≤
      w ^ (g + 1) * ∏ x ∈ d.1.1 \ H3, lam U k x := fun d hd =>
    (hcr d hd).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hw1
      ((card_le_card sdiff_subset).trans (by have := (h.1 _ (hD d hd).1.1).1; omega)))
      (hlam0 _))
  have h2 := sum_fiber_pairs D (fun b => b.1 \ {b.2}) hσ hsub
    (fun b => w ^ (g + 1) * ∏ x ∈ b.1 \ H3, lam U k x)
    (fun b => mul_nonneg (by positivity) (hlam0 _))
  have hΨ : (∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (U k).card ≤
      ((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
    have hB0 : (0 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z := by positivity
    by_cases hH30 : H3 = ∅
    · -- Case 1: only edges planted
      obtain ⟨x, hx⟩ := hHne
      have hx0 : x.2 = 0 := by
        by_contra hx0
        have : x.1 ∈ H3 := mem_image.2 ⟨x, mem_filter.2 ⟨hx, hx0⟩, rfl⟩
        rw [hH30] at this; exact notMem_empty _ this
      have hx' : ∀ d ∈ D, (∃ T'' ∈ d.1.1, x.1 ∈ tEdges T'') ∧ x.1 ≠ e := by
        intro d hd
        obtain ⟨-, ⟨hTS, -, -, hB, -⟩, -⟩ := hD d hd
        obtain ⟨hlin, -, -, heT⟩ := hfacts d hd
        rcases hedge d hd x hx hx0 with h2 | ⟨T', hT'B, hxT'⟩
        · exact ⟨⟨d.1.2, hTS, (mem_erase.1 h2).2⟩, (mem_erase.1 h2).1⟩
        · have hT'S := hB hT'B
          refine ⟨⟨T', (mem_sdiff.1 hT'S).1, hxT'⟩, fun hxe => ?_⟩
          rw [hxe] at hxT'
          have := lin_eq hlin (mem_sdiff.1 hT'S).1 hTS (mem_tEdges.1 hxT').1 heT he
          exact (mem_sdiff.1 hT'S).2 (mem_singleton.2 this)
      obtain ⟨⟨T0, -, hxT0⟩, hxe0⟩ := hx' d0 hd0
      have hc := psi_c1 hUk hn hz h hj he (mem_tEdges.1 hxT0).2 (Ne.symm hxe0) heU G
        fun b hb => by
          obtain ⟨d, hd, rfl⟩ := hGD b hb
          obtain ⟨⟨T'', hT''S, hxT''⟩, -⟩ := hx' d hd
          exact ⟨(hD d hd).1.1, (hfacts d hd).2.1, (hD d hd).2.1.1, T'', hT''S,
            (mem_tEdges.1 hxT'').1⟩
      rw [hH30]
      simp only [sdiff_empty]
      exact hc
    have hH3ne : H3.Nonempty := nonempty_iff_ne_empty.2 hH30
    by_cases hfan3 : ∃ X ∈ H3, X ∈ fan e (U k)
    · obtain ⟨X, hXH, hXf⟩ := hfan3
      have hXe : e ⊆ X := (fan_spec he hXf).2.1
      have hTX : ∀ d ∈ D, d.1.2 = X := fun d hd =>
        (lin_eq (hfacts d hd).1 (hH3S d hd hXH) (hD d hd).2.1.1 hXe (hfacts d hd).2.2.2 he).symm
      have hXU : X ⊆ U k := fan_subset_U he heU hXf
      rcases Nat.lt_or_ge H3.card 2 with h1c | h2c
      · -- Case 2: `ℋ³ = {X}` and a planted edge `e' ⊄ X`
        have hH3X : H3 = {X} := by
          obtain ⟨Y, hY⟩ := card_eq_one.1 (by have := hH3ne.card_pos; omega : H3.card = 1)
          rw [hY] at hXH ⊢; rw [mem_singleton.1 hXH]
        have hnex : ∃ x ∈ H, x.2 = 0 ∧ ¬ x.1 ⊆ X := by
          by_contra hcon
          push_neg at hcon
          refine hex ⟨by rw [hH3X, card_singleton], fun Y hY => ?_⟩
          rw [hH3X, mem_singleton] at hY
          rw [hY]
          exact ⟨hXe, fun x hx hx0 => hcon x hx hx0⟩
        obtain ⟨x, hx, hx0, hxX⟩ := hnex
        have hx' : ∀ d ∈ D, ∃ T'' ∈ d.1.1, T'' ≠ X ∧ x.1 ⊆ T'' ∧ x.1.card = 2 := by
          intro d hd
          rcases hedge d hd x hx hx0 with h2 | ⟨T', hT'B, hxT'⟩
          · exfalso
            refine hxX ?_
            rw [← hTX d hd]
            exact (mem_tEdges.1 (mem_erase.1 h2).2).1
          · have hT'S := (hD d hd).2.1.2.2.2.1 hT'B
            refine ⟨T', (mem_sdiff.1 hT'S).1, fun h' => (mem_sdiff.1 hT'S).2
              (mem_singleton.2 (h'.trans (hTX d hd).symm)), (mem_tEdges.1 hxT').1,
              (mem_tEdges.1 hxT').2⟩
        obtain ⟨-, -, -, -, hx2⟩ := hx' d0 hd0
        have hc := psi_c3a hUk hn hz h hj hXU hx2 hxX G fun b hb => by
          obtain ⟨d, hd, rfl⟩ := hGD b hb
          obtain ⟨T'', hT''S, hT''X, hxT'', -⟩ := hx' d hd
          obtain ⟨T', hT'S, hT'T, hT'U⟩ := (hD d hd).2.1.2.1
          refine ⟨(hD d hd).1.1, hTX d hd, ?_, ⟨T'', hT''S, hT''X, hxT''⟩, ⟨T', hT'S, ?_, hT'U⟩⟩
          · rw [← hTX d hd]; exact (hD d hd).2.1.1
          · rw [← hTX d hd]; exact hT'T
        rw [hH3X]; exact hc
      · -- Case 4: `2 ≤ |ℋ³| ≤ j − 3`
        have hc := psi_c3b hUk hn hz h h2c (by omega) G fun b hb => by
          obtain ⟨d, hd, rfl⟩ := hGD b hb
          exact ⟨(hD d hd).1.1, hTX d hd, hH3S d hd⟩
        refine hc.trans ?_
        nlinarith
    · -- Case 3: no planted triangle in `𝒩_e(U_k)`
      push_neg at hfan3
      have hc := psi_c2 hUk hn hz h he heU hH3ne G fun b hb => by
        obtain ⟨d, hd, rfl⟩ := hGD b hb
        exact ⟨(hD d hd).1.1, (hfacts d hd).2.1, (hD d hd).2.1.1, hH3S d hd,
          fun hT => hfan3 _ hT (hfacts d hd).2.1⟩
      refine hc.trans ?_
      nlinarith
  calc _ ≤ ∑ d ∈ D, w ^ (g + 1) * ∏ x ∈ d.1.1 \ H3, lam U k x := sum_le_sum h1
    _ ≤ 4 ^ j * ∑ b ∈ G, w ^ (g + 1) * ∏ x ∈ b.1 \ H3, lam U k x := h2
    _ = 4 ^ j * w ^ (g + 1) * ((∑ b ∈ G, ∏ x ∈ b.1 \ H3, lam U k x) * (U k).card) /
          (U k).card := by
        rw [← mul_sum]; field_simp
    _ ≤ 4 ^ j * w ^ (g + 1) * (((k : ℝ) + 2) * (2 ^ j * ((j : ℝ) + 1) ^ k * z)) /
          (U k).card := by gcongr
    _ = ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * (z * w ^ (g + 1)) / (U k).card := by
        rw [h8]; ring
    _ ≤ ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * (y * (U k).card) / (U k).card := by gcongr
    _ = _ := by field_simp

/-- **Lemma 7.8** (Kwan–Sah–Sawhney–Simkin): let `U₀ ⊇ ⋯ ⊇ U_k ⊇ U_{k+1}` be a vortex
(`n = |U_k| ≥ 1`, `m = |U_{k+1}| ≥ 1`), `𝔉_j` `(y, z)`-well-spread with respect to `U₀ ⊇ ⋯ ⊇ U_k`
(`4 ≤ j ≤ g`, `y ≥ 1`), `0 < r, p ≤ 1`, `a ≥ 1` (in place of `n^γ`), and `e` an edge between
`U_k ∖ U_{k+1}` and `U_{k+1}`. With the weights `piM`: if `z (a n/(r p² m))^{g+1}/n ≤ y`,
`r a ≤ p m/n` and `p a ≤ 1`, then `κ(𝔐_{e,j}) = O(y)`; explicitly `κ ≤ (k+2) 8^j (j+1)^k y`. -/
theorem lemma_7_8 (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) (hm : 0 < (U (k + 1)).card)
    {r p ag : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hp : 0 < p) (hp1 : p ≤ 1) (ha : 1 ≤ ag)
    (hy : 1 ≤ y) (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {g : ℕ} (hjg : j ≤ g)
    {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k) (he1 : (e ∩ U (k + 1)).card = 1)
    (hzw : z * (ag * (U k).card / (r * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1) :
    kappa (Mcfg U k 𝔉 e) (piM U k r p ag) ≤ ((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y := by
  refine kappa_le fun H => ?_
  unfold Mcfg
  rw [psi_count_fun']
  refine mcfg_bound hU hn hm hr hr1 hp hp1 ha hy hz h hj hjg he heU he1 hzw hra hpa H _
    fun d hd => ?_
  obtain ⟨hd1, hd2, hd3⟩ := mem_filter.1 hd
  exact ⟨mem_product.1 (mem_product.1 hd1).1, hd2, hd3⟩

end KSSS.Sec7
