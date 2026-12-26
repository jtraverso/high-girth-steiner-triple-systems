/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Ext2b

/-!
# Prop. 8.10(2) (Kwan–Sah–Sawhney–Simkin): extension statistics

For the initial sparsification of Prop. 8.10 (data `Gab`, `Aab`, `Jab`), a set `Q ⊆ E(G)` of at
most six edges and a set `U` with either (i) `|U| ≥ N^{1/2}`, or (ii) `U ∩ X₀ = ∅`, no edge of `Q`
meets `V(H)` (nor `X₀`) and `|U| ≥ N^ζ`: with `P = Pnib g`, `B̃ = 24 P a` (`a = aq g`),
`w = |U|^{1/B̃}`, for every `t` with `3t ≤ (1 − |U|^{−1/B̃})|E|` at which no edge of `Q` is covered,
the number of `u ∈ U` with `xyu ∈ 𝒜(t)` for every `xy ∈ Q` is
`(1 ± |U|^{−1/B̃}) p(t)^{|V(Q)|} e^{−|Q|ρ(t)} |U|`, except with probability
`≤ exp(−N^α) + N² exp(−|U|^{1/2}) + 4N⁶ (2gs)^{2gs}/|U|^{s/B̃}` for every `s`
(in particular `N^{−ω_ζ(1)}`).

* **`prop_8_10_2_param`**, **`prop_8_10_2`**.
-/

@[expose] public section

namespace KSSS.P810

open Finset Pseudorandom KSSS KSSS.Regime KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-! ### Prop. 8.10(2) -/

/-- The exponent `B̃ = 24 P a` of Prop. 8.10(2). -/
noncomputable def Bq (g : ℕ) : ℕ := 24 * Pnib g * aq g

/-- The threshold `n₀` of Prop. 8.10(2). -/
noncomputable def n8102 (g M : ℕ) (ζ : ℝ) : ℕ :=
  max (n810 g M) (max ⌈W8102 g M ^ (2 * Bq g)⌉₊ ⌈W8102 g M ^ ((Bq g : ℝ) / ζ)⌉₊)

universe u

set_option maxHeartbeats 8000000 in
/-- **Prop. 8.10(2), explicit constants, general form** (issue 67): in case (ii) the edges of `Q` may
meet `V(H)`; it is enough that they avoid `X₀ = V(H) ∖ X` and that the triangles `eu`, `e ∈ Q`,
`u ∈ U ∖ e`, are available at the start. -/
theorem prop_8_10_2_gen (g : ℕ) (hg : 4 ≤ g) (M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (V : Type u)
    [Fintype V] [DecidableEq V]
    (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hn0 : n8102 g M ζ ≤ Fintype.card V) (Q : Finset (Finset V)) (hQ : Q ⊆ Gab EH)
    (hQ6 : Q.card ≤ 6) (U : Finset V)
    (hcase : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
      (Disjoint U X₀ ∧ (∀ e ∈ Q, Disjoint e X₀ ∧ ∀ u ∈ U, u ∉ e → insert u e ∈ Aab EH 𝓑) ∧
        (Fintype.card V : ℝ) ^ ζ ≤ U.card)) (s : ℕ) :
    pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊
        (Aab EH 𝓑).card.factorial)
      (fun ω => ∃ t : ℕ,
        3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-((Bq g : ℕ) : ℝ)⁻¹)) * (Gab EH).card ∧
        Q ⊆ uncov (Gab EH) (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω) ∧
        (U.card : ℝ) ^ (-((Bq g : ℕ) : ℝ)⁻¹) * (U.card * phiQ g (vset Q).card Q.card
            (Gab EH).card (Aab EH 𝓑).card (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t) <
          |((YQ Q U (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)).card : ℝ) -
            U.card * phiQ g (vset Q).card Q.card (Gab EH).card (Aab EH 𝓑).card
              (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t|) ≤
      Real.exp (-((Fintype.card V : ℝ) ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) +
        (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) +
        4 * (Fintype.card V : ℝ) ^ 6 *
          (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / ((U.card : ℝ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s) := by
  classical
  -- `P` is large
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hPg : 64 * (g + 10) ≤ Pnib g := by
    have h1 : 16 * g ^ 2 * (g + 10) ≤ Rpar g (Cpar (Cg g)) := by
      unfold Rpar; exact Nat.mul_le_mul_left _ (by omega)
    have h2 : 16 ≤ g ^ 2 := by nlinarith
    have h3 : 16 * 16 * (g + 10) ≤ 16 * g ^ 2 * (g + 10) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h2)
    have h4 : Pnib g = Ppar g (Cpar (Cg g)) := rfl
    omega
  have hP4 : 4 ≤ Pnib g := by omega
  have hmain := prop_8_10_param g hg M V 𝓑 EH VH X₀ hAb hB hEH hsize hVH
    ((le_max_left _ _).trans hn0)
  -- goodness of the data (as in the main part)
  have hn810 : n810 g M ≤ Fintype.card V := (le_max_left _ _).trans hn0
  have hY3 : 3 ≤ Y0 g := by unfold Y0; omega
  have hNnat : 1 ≤ Fintype.card V := by
    have h1 : Y0 g ^ 4 ≤ n810 g M := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 ≤ Y0 g ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hN0' : (0 : ℝ) < (Fintype.card V : ℝ) := by exact_mod_cast hNnat
  have hP0 : (0 : ℝ) < (Pnib g : ℝ) := by exact_mod_cast (show 0 < Pnib g by omega)
  have hb0eq : ((2 * Pnib g : ℕ) : ℝ)⁻¹ = (Pnib g : ℝ)⁻¹ / 2 := by push_cast; ring
  have hb0 : (0 : ℝ) < ((2 * Pnib g : ℕ) : ℝ)⁻¹ := by rw [hb0eq]; positivity
  have hb04 : ((2 * Pnib g : ℕ) : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ (Pnib g : ℝ) := by exact_mod_cast hP4
    push_cast
    norm_num
    linarith
  have hYr : (Y0 g : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : Y0 g ^ 4 ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hn810
    have h2 : ((Y0 g : ℝ) ^ 4) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h3
    rwa [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  have hZr : C6 g M ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹ := by
    have h1 : ⌈C6 g M⌉₊ ^ (2 * Pnib g) ≤ Fintype.card V :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn810
    have h2 : ((⌈C6 g M⌉₊ : ℝ) ^ (2 * Pnib g)) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2
      (show (0 : ℝ) ≤ ((2 * Pnib g : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h3
    exact (Nat.le_ceil _).trans h3
  have hgood := good810 hg hAb hB hEH hb0 hb04 hsize hVH hYr hZr
  have hFw := hgood.wellSpread
  have hJsz : ∀ j ∈ Icc 4 g, ((Jab g EH 𝓑 j).card : ℝ) ≤
      Cg g * ((Aab EH 𝓑).card : ℝ) ^ (j - 2) / ((Gab EH).card : ℝ) ^ (j - 3) :=
    hgood.J_size () one_ne_zero
  have hCg0 : (0 : ℝ) ≤ Cg g := by unfold Cg; positivity
  -- the lift
  have hind : Induced (fun _ => (univ : Finset V)) 0 g (Jab g EH 𝓑) ∅ (Aab EH 𝓑)
      ((Icc 4 g).biUnion (Jab g EH 𝓑)) (fun E => E.card + 2) id := by
    refine ⟨fun E hE => ?_, fun E hE => ?_, fun E _ => subset_rfl, fun E _ => by simp,
      fun E hE => ?_, disjoint_empty_left _, fun T hT => ⟨(mem_Aab.1 hT).1, subset_univ _⟩,
      fun j hj S hS => ?_⟩
    · obtain ⟨j, hj, hEj⟩ := mem_biUnion.1 hE
      show E.card + 2 ∈ Icc 4 g
      rw [(Jab_sub hEj).2]; exact hj
    · obtain ⟨j, hj, hEj⟩ := mem_biUnion.1 hE
      show E ∈ Jab g EH 𝓑 (E.card + 2)
      rw [(Jab_sub hEj).2]; exact hEj
    · obtain ⟨j, hj, hEj⟩ := mem_biUnion.1 hE
      exact (Jab_sub hEj).1
    · exact ((hFw j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).1 S hS).2.2
  have hlin : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' →
      (T ∩ T').card ≤ 1 := fun 𝓔 h𝓔 => hind.linear h𝓔
  have hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), 2 ≤ 𝓔.card := by
    intro 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    have := (Jab_sub hE).2
    have := (mem_Icc.1 hj).1
    omega
  have hE2 : ∀ e ∈ Gab EH, e.card = 2 := fun e he => (mem_Gab.1 he).1
  have hA03 : ∀ T ∈ Aab EH 𝓑, T.card = 3 := fun T hT => (mem_Aab.1 hT).1
  have hA0E : ∀ T ∈ Aab EH 𝓑, tEdges T ⊆ Gab EH := fun T hT => (mem_Aab.1 hT).2.1
  have hQ2 : ∀ e ∈ Q, e.card = 2 := fun e he => hE2 e (hQ he)
  have hm12 : (vset Q).card ≤ 12 := (card_vset_le Q hQ2).trans (by omega)
  have h𝔍abs : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), ∃ j ∈ Icc 4 g, IsAbsConfig g j 𝓑 𝓔 := by
    intro 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    exact ⟨j, hj, (mem_Jpr.1 (mem_Jab.1 hE).1).1⟩
  have hGab2 := card_Gab_ge hEH
  have hGab1 : (Gab EH).card ≤ (Fintype.card V).choose 2 := by
    have := card_le_card (sdiff_subset : Gab EH ⊆ (univ : Finset V).powersetCard 2)
    rwa [card_powersetCard, card_univ] at this
  have hUN : U.card ≤ Fintype.card V := card_le_univ U
  have hA3E := three_A_ge (𝓑 := 𝓑) hB hEH
  have hidx3 : (idx3 (fun _ => (univ : Finset V)) 0).card ≤ Fintype.card V ^ 6 := by
    unfold idx3 triU
    rw [card_product, card_powersetCard, card_univ]
    calc (Fintype.card V).choose 3 * (Fintype.card V).choose 3 ≤
        Fintype.card V ^ 3 * Fintype.card V ^ 3 :=
          Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
      _ = Fintype.card V ^ 6 := by ring
  have hidx2 : (idx2 (fun _ => (univ : Finset V)) 0).card ≤ Fintype.card V ^ 6 := by
    unfold idx2 edgU triU
    refine (card_filter_le _ _).trans ?_
    rw [card_product, card_powersetCard, card_powersetCard, card_univ]
    calc (Fintype.card V).choose 2 * (Fintype.card V).choose 3 ≤
        Fintype.card V ^ 2 * Fintype.card V ^ 3 :=
          Nat.mul_le_mul (Nat.choose_le_pow _ _) (Nat.choose_le_pow _ _)
      _ = Fintype.card V ^ 5 := by ring
      _ ≤ Fintype.card V ^ 6 := Nat.pow_le_pow_right hNnat (by omega)
  have hidxQ : ((Q ×ˢ triU (fun _ => (univ : Finset V)) 0).filter
      (fun p => ¬ p.1 ⊆ p.2)).card ≤ Fintype.card V ^ 6 := by
    refine (card_filter_le _ _).trans ?_
    unfold triU
    rw [card_product, card_powersetCard, card_univ]
    have hN6 : 6 ≤ Fintype.card V := by
      have h1 : Y0 g ^ 4 ≤ Fintype.card V :=
        ((le_max_right _ _).trans (le_max_right _ _)).trans hn810
      have h2 : 3 ^ 4 ≤ Y0 g ^ 4 := Nat.pow_le_pow_left hY3 4
      omega
    calc Q.card * (Fintype.card V).choose 3 ≤ Fintype.card V * Fintype.card V ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.choose_le_pow _ _)
      _ = Fintype.card V ^ 4 := by ring
      _ ≤ Fintype.card V ^ 6 := Nat.pow_le_pow_right hNnat (by omega)
  -- generalize the constants
  unfold n8102 at hn0
  unfold Bq at hn0 ⊢
  have hWge := W8102_ge g M
  obtain ⟨W, hW⟩ : ∃ W, W8102 g M = W := ⟨_, rfl⟩
  rw [hW] at hn0 hWge
  obtain ⟨hW1, hW2, hW3, hW4, hW5⟩ := hWge
  have hK1 := Kq_one g
  have hKge := Kq_ge g
  have hKz1 := Kz_one g M
  have hrl0 := rlg_pos g
  have hrl1 := rlg_le_one g
  unfold aq at hn0 ⊢
  obtain ⟨K, hK⟩ : ∃ K, Kq g = K := ⟨_, rfl⟩
  rw [hK] at hn0 hK1 hKge hW1 hW4 ⊢
  obtain ⟨P, hP⟩ : ∃ P, Pnib g = P := ⟨_, rfl⟩
  rw [hP] at hmain hn0 hPg hP4 hVH hb0eq hb0 hb04 hFw hsize ⊢
  set a := K + 14 with ha
  -- generalize `N`
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  rw [hN] at hmain hn0 hVH hcase hGab1 hGab2 hUN hA3E hidx3 hidx2 hidxQ hNnat hN0' ⊢
  have hNr0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  have hD0 : 24 * P * a ≠ 0 := by have : 0 < P := by omega
                                  positivity
  have hDP : 24 * P ≠ 0 := by omega
  -- `x = N^{1/(24P)}`, `w = |U|^{1/(24Pa)}`
  obtain ⟨x, hx⟩ : ∃ x, (N : ℝ) ^ (((24 * P : ℕ) : ℝ)⁻¹) = x := ⟨_, rfl⟩
  have hxN : x ^ (24 * P) = (N : ℝ) := by rw [← hx]; exact Real.rpow_inv_natCast_pow hNr0 hDP
  obtain ⟨w, hw⟩ : ∃ w, (U.card : ℝ) ^ (((24 * P * a : ℕ) : ℝ)⁻¹) = w := ⟨_, rfl⟩
  have hwu : w ^ (24 * P * a) = (U.card : ℝ) := by
    rw [← hw]; exact Real.rpow_inv_natCast_pow hu0 hD0
  have hx0 : 0 ≤ x := by rw [← hx]; positivity
  have hw0' : 0 ≤ w := by rw [← hw]; positivity
  -- `W^{24Pa} ≤ |U|`, hence `W ≤ w`
  have hW0 : 0 < W := by linarith
  have hWu : W ^ (24 * P * a) ≤ (U.card : ℝ) := by
    rcases hcase with h | ⟨_, _, h⟩
    · have h1 : W ^ (2 * (24 * P * a)) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_left _ _).trans (le_max_right _ _)).trans hn0)
      have h2 := Real.rpow_le_rpow (by positivity) h1 (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rw [pow_mul, ← Real.rpow_natCast (W ^ 2), ← Real.rpow_mul (by positivity)] at h2
      have e : (W ^ 2) ^ ((((24 * P * a : ℕ) : ℝ)) * (1 / 2)) = W ^ (24 * P * a) := by
        rw [← Real.rpow_natCast W 2, ← Real.rpow_mul hW0.le, ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [e] at h2
      exact h2.trans h
    · have h1 : W ^ (((24 * P * a : ℕ) : ℝ) / ζ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans (le_max_right _ _)).trans hn0)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hζ.le
      rw [← Real.rpow_mul hW0.le, div_mul_cancel₀ _ hζ.ne', Real.rpow_natCast] at h2
      exact h2.trans h
  have hWw : W ≤ w := by
    rw [← hwu] at hWu
    exact le_of_pow_le_pow_left₀ hD0 hw0' hWu
  have hw32 : 32 ≤ w := hW5.trans hWw
  have hw1 : 1 ≤ w := by linarith
  have hw0 : 0 < w := by linarith
  -- `w ≤ x`, `w^a ≤ x`
  have hwa : w ^ a ≤ x := by
    have h1 : (w ^ a) ^ (24 * P) ≤ x ^ (24 * P) := by
      rw [← pow_mul, show a * (24 * P) = 24 * P * a by ring, hwu, hxN]; exact_mod_cast hUN
    exact le_of_pow_le_pow_left₀ hDP hx0 h1
  have hwwa : w ≤ w ^ a := le_self_pow₀ hw1 (by omega)
  have hwx : w ≤ x := hwwa.trans hwa
  have hx32 : 32 ≤ x := hw32.trans hwx
  have hx1 : 1 ≤ x := by linarith
  -- the exponents
  have hδeq : (N : ℝ) ^ (-((2 * P : ℕ) : ℝ)⁻¹) = (x ^ 12)⁻¹ :=
    rpow_neg_eq_pow_of hNr0 hx 12 (by push_cast; field_simp <;> ring)
  have hVHx : (VH.card : ℝ) ≤ x ^ 12 := by
    rw [rpow_eq_pow_of hNr0 hx 12 (by push_cast; field_simp <;> ring)] at hVH; exact hVH
  have hνeq : (N : ℝ) ^ (-((P : ℕ) : ℝ)⁻¹) = (x ^ 24)⁻¹ :=
    rpow_neg_eq_pow_of hNr0 hx 24 (by push_cast; field_simp <;> ring)
  have ha0r : (a : ℝ) ≠ 0 := by rw [ha]; positivity
  have hP0r : (P : ℝ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have hpmeq : (U.card : ℝ) ^ (-((24 * P * a : ℕ) : ℝ)⁻¹) = w⁻¹ := by
    rw [Real.rpow_neg hu0, hw]
  have hhalfN : (N : ℝ) ^ ((1 : ℝ) / 2) = x ^ (12 * P) :=
    rpow_eq_pow_of hNr0 hx (12 * P) (by push_cast; field_simp <;> ring)
  have hhalfU : (U.card : ℝ) ^ ((1 : ℝ) / 2) = w ^ (12 * P * a) :=
    rpow_eq_pow_of hu0 hw (12 * P * a) (by push_cast; field_simp <;> ring)
  have hzeq : (N : ℝ) ^ (2 * ((2 * P : ℕ) : ℝ)⁻¹) = x ^ 24 :=
    rpow_eq_pow_of hNr0 hx 24 (by push_cast; field_simp <;> ring)
  rw [hδeq, hhalfN] at hmain
  rw [hpmeq, hhalfU, hw]
  -- sizes
  have hxNle : x ≤ (N : ℝ) := by rw [← hxN]; exact le_self_pow₀ hx1 (by omega)
  obtain ⟨L, hL⟩ : ∃ L, ⌈(1 - (N : ℝ) ^ (-((P : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊ = L :=
    ⟨_, rfl⟩
  rw [hL] at hmain ⊢
  have hLlo : (1 - (x ^ 24)⁻¹) * (Gab EH).card / 3 ≤ L := by
    rw [← hL, hνeq]; exact Nat.le_ceil _
  have hLhi : (L : ℝ) < (1 - (x ^ 24)⁻¹) * (Gab EH).card / 3 + 1 := by
    rw [← hL, hνeq]
    refine Nat.ceil_lt_add_one ?_
    have hxi : (x ^ 24)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hx1)
    have : 0 ≤ 1 - (x ^ 24)⁻¹ := by linarith
    positivity
  have hE1 : (N : ℝ) * (N - 1) / 2 ≤ (Gab EH).card + (VH.card : ℝ) ^ 2 := by
    have h1 : ((N.choose 2 : ℕ) : ℝ) ≤ (Gab EH).card + (VH.card : ℝ) ^ 2 := by exact_mod_cast hGab2
    rwa [Nat.cast_choose_two] at h1
  have hE2' : ((Gab EH).card : ℝ) ≤ (N : ℝ) * (N - 1) / 2 := by
    have h1 : ((Gab EH).card : ℝ) ≤ ((N.choose 2 : ℕ) : ℝ) := by exact_mod_cast hGab1
    rwa [Nat.cast_choose_two] at h1
  obtain ⟨hx12, hEge, hEN, hA3, hA, hLpos', hLE, hLN, hLt, hLNA⟩ :=
    sizes8102 hx32 hP4 hxN (Nat.cast_nonneg _) hVHx hE1 hE2' hA3E hLlo hLhi hw1 hwx
  have hE : (0 : ℝ) < (Gab EH).card := lt_of_lt_of_le hN0' hEN
  have hEpos : 0 < (Gab EH).card := by exact_mod_cast hE
  have hApos : 0 < (Aab EH 𝓑).card := by exact_mod_cast hA
  have hLpos : 0 < L := by exact_mod_cast hLpos'
  have hrl0 := rlg_pos g
  have hwL : (L : ℝ) * (Fintype.card V : ℝ) ≤
      (4 * w ^ 3 / rlg g) * (3 / 4 * ((Aab EH 𝓑).card : ℝ) * w⁻¹ ^ 3 * rlow g (Cg g)) := by
    rw [hN]
    have e : (4 * w ^ 3 / rlg g) * (3 / 4 * ((Aab EH 𝓑).card : ℝ) * w⁻¹ ^ 3 * rlow g (Cg g)) =
        3 * ((Aab EH 𝓑).card : ℝ) := by
      have : rlow g (Cg g) = rlg g := rfl
      rw [this]; field_simp
    rw [e]; exact hLNA
  -- the well-spread data in terms of `x`
  have hFw' : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread (fun _ => (univ : Finset V)) 0 j (x ^ 24) (x ^ 24)
      (Jab g EH 𝓑 j) := by
    intro j h4 hjg
    have h := hFw j h4 hjg
    simp only [card_univ] at h
    rw [hN, hzeq] at h
    exact h
  have hN1 : 1 ≤ ((fun _ : ℕ => (univ : Finset V)) 0).card := by
    show 1 ≤ (univ : Finset V).card
    rw [card_univ, hN]; exact hNnat
  have hz1 : (1 : ℝ) ≤ x ^ 24 := one_le_pow₀ hx1
  have hpmin : (0 : ℝ) < w⁻¹ := by positivity
  have hδ14 : (x ^ 12)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (32 : ℝ) ≤ x ^ 12 := hx32.trans (le_self_pow₀ hx1 (by norm_num))
    linarith
  have hKz : 0 ≤ Kz g M * w ^ (48 * a + 3 * g + 1) := by
    have := Kz_one g M; positivity
  -- the crude bounds
  have hcrude := crude8102 g hg M 𝓑 EH X₀ hAb (a := a) (L := L) hsize hb0 hb04 (by omega) Q U
    (by rw [hN]; exact hx) (by rw [hN]; exact hxN) hwu hx1 hw1 hx32
    (by rcases hcase with h | ⟨h1, h2, -⟩
        · left; rw [hhalfN] at h; exact h
        · right; exact ⟨h1, fun e he => (h2 e he).1⟩)
    hind hFw' hE2 hA03 hA0E hJ2 hQ2 h𝔍abs hEpos hApos hJsz hwL (by rw [hN]; exact hidx3)
    (by rw [hN]; exact hidx2) (by rw [hN]; exact hidxQ) s
  rw [hN] at hcrude
  obtain ⟨th, hth0, hthle, hcr⟩ := hcrude
  -- the hypotheses of `ext2_whp`
  have hupos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hWu
  set e0 : ℝ := (U.card : ℝ) / w ^ a with he0def
  have hwa1 : 1 ≤ w ^ a := one_le_pow₀ hw1
  have he0 : 0 < e0 := by positivity
  have he0u : e0 ≤ U.card := div_le_self hu0 hwa1
  have hx12 : x ≤ x ^ 12 := le_self_pow₀ hx1 (by norm_num)
  have hδu : (x ^ 12)⁻¹ * U.card ≤ e0 := by
    rw [he0def, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_right ?_ hu0
    exact inv_anti₀ (by positivity) (hwa.trans hx12)
  have hcQ0 : 0 ≤ cQ g (vset Q).card Q.card (Cg g) := by unfold cQ; positivity
  have hcQK : 20 * cQ g (vset Q).card Q.card (Cg g) ≤ K :=
    le_trans (by linarith [cQ_mono (g := g) hCg0 hm12 hQ6]) hKge
  have hcQK' : cQ g (vset Q).card Q.card (Cg g) ≤ K := by linarith
  have hKx : (K : ℝ) ≤ x := by linarith
  have hx3 : x ^ 3 ≤ x ^ (24 * P) := pow_le_pow_right₀ hx1 (by omega)
  have hE48 : x ^ (48 * P) / 4 ≤ (Gab EH).card := by
    rw [show 48 * P = 24 * P * 2 by ring, pow_mul, hxN]; linarith
  have hx48 : 16 * x ^ (24 * P + 3) ≤ x ^ (48 * P) := by
    have h1 : x ^ (48 * P) = x ^ (24 * P + 3) * x ^ (24 * P - 3) := by
      rw [← pow_add]; congr 1; omega
    have h2 : 16 ≤ x ^ (24 * P - 3) :=
      le_trans (by linarith) (le_self_pow₀ hx1 (by omega) : x ≤ x ^ (24 * P - 3))
    rw [h1]
    exact mul_le_mul_of_nonneg_left h2 (by positivity) |>.trans_eq' (by ring)
  have hw2x : w ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hw0.le hwx 2
  have huN : (U.card : ℝ) ≤ x ^ (24 * P) := by rw [hxN]; exact_mod_cast hUN
  have huE : 4 * (K : ℝ) * U.card * w ^ 2 ≤ (Gab EH).card := by
    have h1 : 4 * (K : ℝ) * U.card * w ^ 2 ≤ 4 * x * x ^ (24 * P) * x ^ 2 := by
      gcongr
    have h2 : 4 * x * x ^ (24 * P) * x ^ 2 = 4 * x ^ (24 * P + 3) := by ring
    linarith
  have hcu : cQ g (vset Q).card Q.card (Cg g) * U.card ≤ (Gab EH).card * w⁻¹ * e0 := by
    rw [he0def]
    have h1 : (K : ℝ) * w ^ (a + 1) ≤ (Gab EH).card := by
      have : w ^ (a + 1) ≤ x ^ 2 := by
        rw [pow_succ, sq]; exact mul_le_mul hwa hwx hw0.le hx0
      have : (K : ℝ) * w ^ (a + 1) ≤ x * x ^ 2 := mul_le_mul hKx this (by positivity) hx0
      have : x * x ^ 2 ≤ x ^ (24 * P + 3) := by
        rw [← pow_succ']; exact pow_le_pow_right₀ hx1 (by omega)
      linarith
    have e : (Gab EH).card * w⁻¹ * ((U.card : ℝ) / w ^ a) =
        (U.card : ℝ) * (Gab EH).card / w ^ (a + 1) := by
      rw [div_eq_mul_inv, div_eq_mul_inv, pow_succ, mul_inv]; ring
    rw [e, le_div_iff₀ (by positivity)]
    calc cQ g (vset Q).card Q.card (Cg g) * U.card * w ^ (a + 1) ≤
        (K : ℝ) * U.card * w ^ (a + 1) := by gcongr
      _ = (U.card : ℝ) * ((K : ℝ) * w ^ (a + 1)) := by ring
      _ ≤ (U.card : ℝ) * (Gab EH).card := mul_le_mul_of_nonneg_left h1 hu0
  have hWv := th3_le (g := g) hw1 hwx hrl0
  have hWv0 : 0 ≤ th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w := by unfold th3; positivity
  have hA3x : x ^ (24 * P) / 2 ≤ 3 * ((Aab EH 𝓑).card : ℝ) / (Gab EH).card := by
    rw [hxN]; exact hA3
  have hov := ov2_arith (m := (vset Q).card) (q := Q.card) (Kr := (K : ℝ)) (Wk := Wk g) hx1 hw1 hwx
    hwa hrl0 hK1 (Wk_nonneg g) hWv0 hWv (by omega) (by omega) hm12 hQ6 hA3x
    (hW3.trans (hWw.trans hwx))
  have hOv : 20 * U.card * (3 * Q.card + ovQ (vset Q).card Q.card (x ^ (12 * P))
      (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w)) ≤ K * (w⁻¹ ^ 2 * Real.exp (-((g : ℝ) ^ 2 * Cg g)) *
        (3 * ((Aab EH 𝓑).card : ℝ) / (Gab EH).card)) * e0 := by
    have hrl' : rlg g = Real.exp (-((g : ℝ) ^ 2 * Cg g)) := rfl
    rw [← hrl', he0def]
    have := mul_le_mul_of_nonneg_left hov hu0
    calc 20 * (U.card : ℝ) * (3 * Q.card + ovQ (vset Q).card Q.card (x ^ (12 * P))
          (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w)) = (U.card : ℝ) * (20 * (3 * Q.card +
            ovQ (vset Q).card Q.card (x ^ (12 * P)) (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w))) := by ring
      _ ≤ (U.card : ℝ) * ((K : ℝ) * (w⁻¹ ^ 2 * rlg g * (3 * ((Aab EH 𝓑).card : ℝ) / (Gab EH).card)) /
          w ^ a) := this
      _ = _ := by ring
  have h15 : 15 * (Q.card : ℝ) ≤ (Gab EH).card * w⁻¹ := by
    have hq : (Q.card : ℝ) ≤ 6 := by exact_mod_cast hQ6
    rw [← div_eq_mul_inv, le_div_iff₀ hw0]
    have : 90 * x ≤ (Gab EH).card := by
      have hxx : 90 ≤ x * x := by nlinarith only [hx32]
      have h1 : 90 * x ≤ x ^ 3 := by
        calc 90 * x ≤ (x * x) * x := mul_le_mul_of_nonneg_right hxx hx0
          _ = x ^ 3 := by ring
      have h2 : x ^ 3 ≤ (N : ℝ) := by rw [← hxN]; exact pow_le_pow_right₀ hx1 (by omega)
      linarith
    have hq0 : (0 : ℝ) ≤ Q.card := Nat.cast_nonneg _
    nlinarith only [hq, hwx, this, hw0, hq0]
  -- the initial count
  have hinit : |((YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) - U.card| ≤ e0 / 2 := by
    have hY0le : ((YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ U.card := by
      exact_mod_cast card_le_card (fun u hu => (mem_YQ.1 hu).1 : YQ Q U ⟨∅, Aab EH 𝓑⟩ ⊆ U)
    rw [abs_sub_comm, abs_of_nonneg (by linarith), card_U_sub_YQ0, he0def, div_div,
      le_div_iff₀ (by positivity)]
    have hvs : ((vset Q).card : ℝ) ≤ 12 := by exact_mod_cast hm12
    rcases hcase with h | ⟨-, hQX, -⟩
    · rw [hhalfN] at h
      have h1 : ((U \ YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ x ^ 12 + 12 := by
        have := card_le_card (U_sdiff_YQ0_sub hB hEH hQ U)
        have h2 := card_union_le VH (vset Q)
        have : ((U \ YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ VH.card + (vset Q).card := by
          exact_mod_cast this.trans h2
        linarith
      have h3 : (x ^ 12 + 12) * (w ^ a * 2) ≤ x ^ (12 * P) := by
        have h4 : (x ^ 12 + 12) * (w ^ a * 2) ≤ (2 * x ^ 12) * (x * 2) := by
          have : 12 ≤ x ^ 12 := by linarith
          exact mul_le_mul (by linarith) (by linarith [hwa]) (by positivity) (by positivity)
        have h5 : (2 * x ^ 12) * (x * 2) ≤ x ^ 14 := by
          have : x ^ 14 = x * x * x ^ 12 := by ring
          rw [this]
          have hx12p : (0 : ℝ) < x ^ 12 := by positivity
          have h4x : 4 * x ≤ x * x := by nlinarith only [hx32]
          calc (2 * x ^ 12) * (x * 2) = (4 * x) * x ^ 12 := by ring
            _ ≤ (x * x) * x ^ 12 := mul_le_mul_of_nonneg_right h4x hx12p.le
        have h6 : x ^ 14 ≤ x ^ (12 * P) := pow_le_pow_right₀ hx1 (by omega)
        linarith
      have : 0 ≤ w ^ a * 2 := by positivity
      nlinarith only [h1, h3, h, this]
    · have h1 : ((U \ YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ 12 := by
        have := card_le_card (U_sdiff_YQ0_subA (fun e he => (hQX e he).2))
        have : ((U \ YQ Q U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ (vset Q).card := by exact_mod_cast this
        linarith
      have h3 : 12 * (w ^ a * 2) ≤ (U.card : ℝ) := by
        rw [← hwu]
        have hwa0 : 0 < w ^ a := by positivity
        have h4 : 24 * w ^ a ≤ w ^ (a + 1) := by
          rw [pow_succ]
          calc 24 * w ^ a ≤ w * w ^ a := mul_le_mul_of_nonneg_right (by linarith) hwa0.le
            _ = w ^ a * w := by ring
        have h5 : w ^ (a + 1) ≤ w ^ (24 * P * a) := pow_le_pow_right₀ hw1
          (Nat.le_trans (by omega : a + 1 ≤ 24 * a) (Nat.mul_le_mul_right a (by omega)))
        linarith
      have : 0 ≤ w ^ a * 2 := by positivity
      nlinarith only [h1, h3, this]
  -- `ext2_whp`
  have hext := ext2_whp (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) Q (g := g) (L := L) (δ := (x ^ 12)⁻¹)
    (h := x ^ (12 * P)) (pmin := w⁻¹) (e0 := e0) (W := th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w) (Z := 3 + th)
    (C := Cg g) (K := K) U hE2 hA03 hA0E hQ2 hlin hJ2 hEpos hApos hLpos hpmin (by positivity) hδ14
    (by positivity) hWv0 (by linarith) hCg0 hJsz hcQK hδu he0u hcu hOv h15 he0 hLt hinit
  -- the Freedman exponent
  have hH : 2 * a + (48 * a + 3 * g + 1) + 2 ≤ 12 * P * a := by
    have h1 : 768 * (g + 10) * a ≤ 12 * P * a := Nat.mul_le_mul_right _ (by omega)
    have h2 : g ≤ g * a := Nat.le_mul_of_pos_right g (by omega)
    have ha1 : 1 ≤ a := by omega
    nlinarith only [h1, h2, ha1]
  have hD2 : 24 * P * a = 2 * (12 * P * a) := by ring
  have hwuH : w ^ (2 * (12 * P * a)) = (U.card : ℝ) := by rw [← hD2]; exact hwu
  obtain ⟨hCb, hLsb⟩ := cb_sb2_arith (u := U.card) (L := L) (c := cQ g (vset Q).card Q.card (Cg g))
    (Kr := (K : ℝ)) (Zc := 3 + Q.card * (3 + th)) (K := K) (a := a) hw1 (by linarith) hu0 hcQ0 hcQK'
    (Nat.cast_nonneg _) hLE (by linarith) huE (by omega)
  have hZc : 3 + Q.card * (3 + th) + 2 ≤ 29 * Kz g M * w ^ (48 * a + 3 * g + 1) := by
    have hq : (Q.card : ℝ) ≤ 6 := by exact_mod_cast hQ6
    have hKz1' : 1 ≤ Kz g M * w ^ (48 * a + 3 * g + 1) :=
      one_le_mul_of_one_le_of_one_le (Kz_one g M) (one_le_pow₀ hw1)
    have : (Q.card : ℝ) * (3 + th) ≤ 6 * (3 + th) :=
      mul_le_mul_of_nonneg_right hq (by linarith)
    linarith
  have hCb0 : 0 < CbQ (3 + Q.card * (3 + th)) U.card (cQ g (vset Q).card Q.card (Cg g))
      (Gab EH).card w⁻¹ (3 * K * e0 / ((Gab EH).card * w⁻¹ ^ (K + 1))) := by
    unfold CbQ
    have : 0 ≤ (Q.card : ℝ) * (3 + th) := by positivity
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card (Cg g) / ((Gab EH).card * w⁻¹) := by
      positivity
    have : 0 ≤ (U.card : ℝ) * cQ g (vset Q).card Q.card (Cg g) / ((Gab EH).card * w⁻¹) ^ 2 := by
      positivity
    have : 0 ≤ 3 * (K : ℝ) * e0 / ((Gab EH).card * w⁻¹ ^ (K + 1)) := by positivity
    linarith
  have hLsb0 : 0 ≤ (L : ℝ) * sbQ U.card (cQ g (vset Q).card Q.card (Cg g)) K (Gab EH).card w⁻¹
      (3 * K * e0 / ((Gab EH).card * w⁻¹ ^ (K + 1))) := by
    unfold sbQ; positivity
  have hLsb' : (L : ℝ) * sbQ U.card (cQ g (vset Q).card Q.card (Cg g)) K (Gab EH).card w⁻¹
      (3 * K * e0 / ((Gab EH).card * w⁻¹ ^ (K + 1))) ≤ 7 * (K : ℝ) * w ^ (2 * (12 * P * a)) * w := by
    rw [hwuH]; exact hLsb
  have hexpo := expo2_arith (Kz := Kz g M) (a := a) (e := 48 * a + 3 * g + 1) (H := 12 * P * a)
    hw1 hK1 (Kz_one g M) (hW1.trans hWw) hH hCb0 hCb hZc hLsb0 hLsb'
  have hext' : pProb (unifP L (Aab EH 𝓑).card.factorial) (fun ω =>
      Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g (x ^ 12)⁻¹ (x ^ (12 * P)) ω ∧
      (∀ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - w⁻¹) * (Gab EH).card →
        CrudeQ ((Icc 4 g).biUnion (Jab g EH 𝓑)) Q U (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w) (3 + th)
          (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)) ∧
      ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - w⁻¹) * (Gab EH).card ∧
        Q ⊆ uncov (Gab EH) (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω) ∧
        e0 / pt (Gab EH).card t ^ K <
          |((YQ Q U (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)).card : ℝ) -
            U.card * phiQ g (vset Q).card Q.card (Gab EH).card (Aab EH 𝓑).card
              (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t|) ≤
      (N : ℝ) ^ 2 * Real.exp (-(w ^ (12 * P * a))) := by
    refine hext.trans ?_
    have he0w : e0 = w ^ (2 * (12 * P * a)) / w ^ a := by rw [he0def, hwuH]
    rw [he0w]
    have h1 : Real.exp (-((w ^ (2 * (12 * P * a)) / w ^ a / 2) ^ 2 /
        (2 * (2 * CbQ (3 + Q.card * (3 + th)) U.card (cQ g (vset Q).card Q.card (Cg g))
          (Gab EH).card w⁻¹ (3 * K * (w ^ (2 * (12 * P * a)) / w ^ a) /
            ((Gab EH).card * w⁻¹ ^ (K + 1)))) *
          (w ^ (2 * (12 * P * a)) / w ^ a / 2 + 2 * ((L : ℝ) * sbQ U.card
            (cQ g (vset Q).card Q.card (Cg g)) K (Gab EH).card w⁻¹
            (3 * K * (w ^ (2 * (12 * P * a)) / w ^ a) / ((Gab EH).card * w⁻¹ ^ (K + 1)))))))) ≤
        Real.exp (-(w ^ (12 * P * a))) := by
      refine Real.exp_le_exp.2 (neg_le_neg ?_)
      rw [he0w] at hexpo
      exact hexpo
    calc ((L : ℝ) + 1) * (2 * Real.exp (-((w ^ (2 * (12 * P * a)) / w ^ a / 2) ^ 2 /
        (2 * (2 * CbQ (3 + Q.card * (3 + th)) U.card (cQ g (vset Q).card Q.card (Cg g))
          (Gab EH).card w⁻¹ (3 * K * (w ^ (2 * (12 * P * a)) / w ^ a) /
            ((Gab EH).card * w⁻¹ ^ (K + 1)))) *
          (w ^ (2 * (12 * P * a)) / w ^ a / 2 + 2 * ((L : ℝ) * sbQ U.card
            (cQ g (vset Q).card Q.card (Cg g)) K (Gab EH).card w⁻¹
            (3 * K * (w ^ (2 * (12 * P * a)) / w ^ a) / ((Gab EH).card * w⁻¹ ^ (K + 1)))))))))
        ≤ ((L : ℝ) + 1) * (2 * Real.exp (-(w ^ (12 * P * a)))) := by gcongr
      _ = (2 * ((L : ℝ) + 1)) * Real.exp (-(w ^ (12 * P * a))) := by ring
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-(w ^ (12 * P * a))) := by gcongr
  -- the union of the three events
  have hPMF := isPMF_unifP (L := L) (Nat.factorial_pos (Aab EH 𝓑).card)
  have hr6 : 0 < rlg g ^ 6 := by positivity
  refine le_trans (pProb_mono hPMF (fun ω hω => ?_))
    (le_trans ((pProb_or_le hPMF _ _).trans (add_le_add ((pProb_or_le hPMF _ _).trans
      (add_le_add hmain hcr)) hext')) (le_of_eq ?_))
  · obtain ⟨t, ht1, hQt, ht2⟩ := hω
    by_cases hC : Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g (x ^ 12)⁻¹ (x ^ (12 * P)) ω
    · by_cases hCr : ∃ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - w⁻¹) * (Gab EH).card ∧
          ¬ CrudeQ ((Icc 4 g).biUnion (Jab g EH 𝓑)) Q U (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w) (3 + th)
            (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)
      · exact Or.inl (Or.inr ⟨hC, hCr⟩)
      · push_neg at hCr
        refine Or.inr ⟨hC, fun t' ht' hcut => hCr t' ht' hcut, t, ht1, hQt, lt_of_le_of_lt ?_ ht2⟩
        have hp : w⁻¹ ≤ pt (Gab EH).card t := by
          unfold pt; rw [le_div_iff₀ hE]; linarith
        have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
        have h3t : 3 * (t : ℝ) ≤ (Gab EH).card := by
          have : 0 ≤ w⁻¹ * (Gab EH).card := by positivity
          linarith
        have hρ := KSSS.Process.rho_le (g := g) (J := fun j => ((Jab g EH 𝓑 j).card : ℝ)) hE hA hCg0
          (fun j _ => Nat.cast_nonneg _) hJsz ht0 h3t
        have hρ0 := KSSS.Process.rho_nonneg' (g := g) (J := fun j => ((Jab g EH 𝓑 j).card : ℝ)) hA
          (fun j _ => Nat.cast_nonneg _) ht0
        have hφ : pt (Gab EH).card t ^ (vset Q).card * rlg g ^ 6 ≤
            phiQ g (vset Q).card Q.card (Gab EH).card (Aab EH 𝓑).card
              (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t := by
          unfold phiQ
          have hp0 : 0 ≤ pt (Gab EH).card t := le_trans (by positivity) hp
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
          have hrl6 : rlg g ^ 6 = Real.exp (-((g : ℝ) ^ 2 * Cg g) * 6) := by
            unfold rlg rlow; rw [← Real.exp_nat_mul]; ring_nf
          rw [hrl6, Real.exp_le_exp]
          have hq : (Q.card : ℝ) ≤ 6 := by exact_mod_cast hQ6
          have : (Q.card : ℝ) * rho g ((Aab EH 𝓑).card : ℝ) (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t ≤
              6 * ((g : ℝ) ^ 2 * Cg g) :=
            mul_le_mul hq hρ hρ0 (by norm_num)
          linarith
        exact rel2_arith hw1 hu0 hp hφ hm12 rfl hr6 (hW2.trans hWw)
    · exact Or.inl (Or.inl hC)
  · ring

/-- **Prop. 8.10(2), explicit constants**, with the hypotheses of the paper. -/
theorem prop_8_10_2_param (g : ℕ) (hg : 4 ≤ g) (M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (V : Type u)
    [Fintype V] [DecidableEq V]
    (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hn0 : n8102 g M ζ ≤ Fintype.card V) (Q : Finset (Finset V)) (hQ : Q ⊆ Gab EH)
    (hQ6 : Q.card ≤ 6) (U : Finset V)
    (hcase : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
      (Disjoint U X₀ ∧ (∀ e ∈ Q, Disjoint e VH ∧ Disjoint e X₀) ∧
        (Fintype.card V : ℝ) ^ ζ ≤ U.card)) (s : ℕ) :
    pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊
        (Aab EH 𝓑).card.factorial)
      (fun ω => ∃ t : ℕ,
        3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-((Bq g : ℕ) : ℝ)⁻¹)) * (Gab EH).card ∧
        Q ⊆ uncov (Gab EH) (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω) ∧
        (U.card : ℝ) ^ (-((Bq g : ℕ) : ℝ)⁻¹) * (U.card * phiQ g (vset Q).card Q.card
            (Gab EH).card (Aab EH 𝓑).card (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t) <
          |((YQ Q U (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)).card : ℝ) -
            U.card * phiQ g (vset Q).card Q.card (Gab EH).card (Aab EH 𝓑).card
              (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t|) ≤
      Real.exp (-((Fintype.card V : ℝ) ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) +
        (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) +
        4 * (Fintype.card V : ℝ) ^ 6 *
          (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / ((U.card : ℝ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s) :=
  prop_8_10_2_gen g hg M hζ V 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0 Q hQ hQ6 U
    (hcase.imp_right fun ⟨h1, h2, h3⟩ => ⟨h1, fun e he => ⟨(h2 e he).2, fun _ _ hue =>
      insert_mem_Aab hB hEH (hQ he) hue (Or.inr (h2 e he).1)⟩, h3⟩) s

/-- **Prop. 8.10(2)** (Kwan–Sah–Sawhney–Simkin): in the initial sparsification, for a set `Q ⊆ E(G)`
of at most six edges and a set `U` with (i) `|U| ≥ N^{1/2}`, or (ii) `U ∩ X₀ = ∅`, no edge of `Q`
meets `V(H)` or `X₀`, and `|U| ≥ N^ζ`, the number of `u ∈ U` with `xyu ∈ 𝒜(t)` for every
`xy ∈ Q` is `(1 ± |U|^{−1/B̃}) p(t)^{|V(Q)|} e^{−|Q|ρ(t)} |U|` for every
`t ≤ τ̃_cut = (1 − |U|^{−1/B̃})|E|/3` at which no edge of `Q` is covered, except with probability
`≤ exp(−N^α) + N² exp(−|U|^{1/2}) + 4N⁶ (2gs)^{2gs}/|U|^{s/B̃}` for every `s ∈ ℕ` (in particular
`N^{−ω_ζ(1)}`). -/
theorem prop_8_10_2 (g : ℕ) (hg : 4 ≤ g) (M : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ, 0 < α ∧ ∃ B : ℝ, 0 < B ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V),
        (∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
          ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
            ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
              (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T) →
        (∀ K ∈ 𝓑, K ⊆ VH) → (∀ f ∈ EH, f ⊆ VH) →
        ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β →
        (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ β → n₀ ≤ Fintype.card V →
        ∀ (Q : Finset (Finset V)) (U : Finset V), Q ⊆ Gab EH → Q.card ≤ 6 →
          ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
            (Disjoint U X₀ ∧ (∀ e ∈ Q, Disjoint e VH ∧ Disjoint e X₀) ∧
              (Fintype.card V : ℝ) ^ ζ ≤ U.card)) →
        ∀ s : ℕ,
        pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-ν)) * (Gab EH).card / 3⌉₊
            (Aab EH 𝓑).card.factorial)
          (fun ω => ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-B⁻¹)) * (Gab EH).card ∧
            Q ⊆ uncov (Gab EH) (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω) ∧
            (U.card : ℝ) ^ (-B⁻¹) * (U.card * phiQ g (vset Q).card Q.card (Gab EH).card
                (Aab EH 𝓑).card (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t) <
              |((YQ Q U (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)).card : ℝ) -
                U.card * phiQ g (vset Q).card Q.card (Gab EH).card (Aab EH 𝓑).card
                  (fun j => ((Jab g EH 𝓑 j).card : ℝ)) t|) ≤
          Real.exp (-((Fintype.card V : ℝ) ^ α)) +
            (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) +
            4 * (Fintype.card V : ℝ) ^ 6 *
              (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / ((U.card : ℝ) ^ B⁻¹) ^ s) := by
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
  have hP : 0 < Pnib g := by unfold Pnib; omega
  have hDa : 0 < Dalpha g (Pnib g) 1 := by unfold Dalpha; positivity
  have hB : 0 < Bq g := by unfold Bq aq; positivity
  refine ⟨((2 * Pnib g : ℕ) : ℝ)⁻¹, by positivity, ((Pnib g : ℕ) : ℝ)⁻¹, by positivity,
    ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹, by positivity, ((Bq g : ℕ) : ℝ), by positivity,
    fun ζ hζ => ⟨n8102 g M ζ,
    fun V _ _ 𝓑 EH VH X₀ hAb hB' hEH hsize hVH hn0 Q U hQ hQ6 hcase s => ?_⟩⟩
  exact prop_8_10_2_param g hg M hζ V 𝓑 EH VH X₀ hAb hB' hEH hsize hVH hn0 Q hQ hQ6 U hcase s

end KSSS.P810
