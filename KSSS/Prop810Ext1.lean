/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810
public import KSSS.Ext810

/-!
# Prop. 8.10(1) (Kwan–Sah–Sawhney–Simkin): degrees into a vortex set

For the initial sparsification of Prop. 8.10 (data `Gab`, `Aab`, `Jab`), a vertex `v` and a set `U`
with either (i) `|U| ≥ N^{1/2}` or (ii) `v ∉ V(H)` and `|U| ≥ N^ζ`: with `P = Pnib g`,
`B̃ = 24P`, `p(t) = (|E| − 3t)/|E|`, for every `t` with `3t ≤ (1 − |U|^{−1/B̃})|E|` (i.e.
`t ≤ τ̃_cut`) the number of `u ∈ U` with `uv ∈ E(t)` is `(1 ± |U|^{−1/(8P)}) p(t)|U|`, except with
probability `≤ exp(−N^α) + N² exp(−|U|^{1/2})` (`α` that of the main part).

* `rpow_eq_pow_of`, `rpow_neg_eq_pow_of`: `a^{k/D} = (a^{1/D})^k`;
* `ext1_exp_arith`: the Freedman exponent is at least `|U|^{1/2}` (plain variables, `w = |U|^{1/(24P)}`);
* `card_U_sdiff_Y0`: initially only `v` and (if `v ∈ V(H)`) the vertices of `V(H)` are missing;
* **`prop_8_10_1_param`**, **`prop_8_10_1`**.
-/

@[expose] public section

namespace KSSS.P810

open Finset KSSS KSSS.Regime KSSS.Process KSSS.Traj Pseudorandom

theorem rpow_eq_pow_of {a b : ℝ} (ha : 0 ≤ a) {D : ℕ} (hb : a ^ ((D : ℝ)⁻¹) = b) (k : ℕ)
    {q : ℝ} (hq : q = (k : ℝ) * (D : ℝ)⁻¹) : a ^ q = b ^ k := by
  rw [hq, mul_comm, Real.rpow_mul_natCast ha, hb]

theorem rpow_neg_eq_pow_of {a b : ℝ} (ha : 0 ≤ a) {D : ℕ} (hb : a ^ ((D : ℝ)⁻¹) = b) (k : ℕ)
    {q : ℝ} (hq : q = (k : ℝ) * (D : ℝ)⁻¹) : a ^ (-q) = (b ^ k)⁻¹ := by
  rw [Real.rpow_neg ha, rpow_eq_pow_of ha hb k hq]

/-- The Freedman exponent of Prop. 8.10(1) is at least `|U|^{1/2} = w^{12P}`. -/
theorem ext1_exp_arith (P : ℕ) (hP : 4 ≤ P) {w Cb Ls : ℝ} (hw : 2 ≤ w) (hCb0 : 0 < Cb)
    (hCb : Cb ≤ 4) (hLs0 : 0 ≤ Ls) (hLs : Ls ≤ 14 * w ^ (24 * P) * w ^ 3) :
    w ^ (12 * P) ≤ (w ^ (24 * P) / w ^ 6 / 2) ^ 2 /
      (2 * (2 * Cb) * (w ^ (24 * P) / w ^ 6 / 2 + 2 * Ls)) := by
  have hw0 : 0 < w := by linarith
  obtain ⟨m, hm⟩ : ∃ m, w ^ (12 * P) = m := ⟨_, rfl⟩
  have hu : w ^ (24 * P) = m ^ 2 := by rw [← hm, ← pow_mul]; ring_nf
  have hm0 : 0 < m := by rw [← hm]; positivity
  have hm15 : 1856 * w ^ 15 ≤ m := by
    have h1 : m = w ^ 15 * w ^ (12 * P - 15) := by rw [← hm, ← pow_add]; congr 1; omega
    have h2 : (2 : ℝ) ^ 11 ≤ w ^ (12 * P - 15) :=
      calc (2 : ℝ) ^ 11 ≤ w ^ 11 := pow_le_pow_left₀ (by norm_num) hw 11
        _ ≤ w ^ (12 * P - 15) := pow_le_pow_right₀ (by linarith) (by omega)
    rw [h1]
    have : 0 < w ^ 15 := by positivity
    nlinarith
  rw [hm, hu]
  have hw6 : 1 ≤ w ^ 6 := one_le_pow₀ (by linarith)
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ (by linarith)
  have he0 : 0 < m ^ 2 / w ^ 6 / 2 := by positivity
  have hem : m ^ 2 / w ^ 6 / 2 ≤ m ^ 2 * w ^ 3 := by
    have h1 : m ^ 2 / w ^ 6 / 2 ≤ m ^ 2 := by
      rw [div_div, div_le_iff₀ (by positivity)]
      have : 0 ≤ m ^ 2 := by positivity
      nlinarith
    have h2 : m ^ 2 ≤ m ^ 2 * w ^ 3 := le_mul_of_one_le_right (by positivity) hw3
    linarith
  have hD : 2 * (2 * Cb) * (m ^ 2 / w ^ 6 / 2 + 2 * Ls) ≤ 464 * m ^ 2 * w ^ 3 := by
    have hLs' : Ls ≤ 14 * (m ^ 2 * w ^ 3) := by rw [hu] at hLs; linarith
    have h1 : m ^ 2 / w ^ 6 / 2 + 2 * Ls ≤ 29 * (m ^ 2 * w ^ 3) := by linarith
    have h2 : 2 * (2 * Cb) ≤ 16 := by linarith
    calc 2 * (2 * Cb) * (m ^ 2 / w ^ 6 / 2 + 2 * Ls) ≤ 16 * (29 * (m ^ 2 * w ^ 3)) :=
          mul_le_mul h2 h1 (by positivity) (by norm_num)
      _ = 464 * m ^ 2 * w ^ 3 := by ring
  rw [le_div_iff₀ (by positivity)]
  calc m * (2 * (2 * Cb) * (m ^ 2 / w ^ 6 / 2 + 2 * Ls)) ≤ m * (464 * m ^ 2 * w ^ 3) :=
        mul_le_mul_of_nonneg_left hD hm0.le
    _ ≤ (m ^ 2 / w ^ 6 / 2) ^ 2 := by
        rw [div_div, div_pow, le_div_iff₀ (by positivity)]
        have e1 : m * (464 * m ^ 2 * w ^ 3) * (w ^ 6 * 2) ^ 2 = m ^ 3 * (1856 * w ^ 15) := by ring
        have e2 : (m ^ 2) ^ 2 = m ^ 3 * m := by ring
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_left hm15 (by positivity)

/-- The constants `C` and `L s` of Prop. 8.10(1). -/
theorem cb_sb_arith {E u w L : ℝ} (hE : 0 < E) (hu : 0 ≤ u) (hw : 1 ≤ w)
    (hE9 : 9 * (u * w ^ 3) ≤ E) (hLE : L ≤ E) (hL0 : 0 ≤ L) :
    CbY E w⁻¹ u (u / w ^ 6) ≤ 4 ∧ L * sbY E w⁻¹ u (u / w ^ 6) ≤ 14 * u * w ^ 3 := by
  have hw0 : 0 < w := by linarith
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ hw
  have hw6 : 1 ≤ w ^ 6 := one_le_pow₀ hw
  have he0u : u / w ^ 6 ≤ u := div_le_self hu hw6
  have h1 : u / w ^ 6 * w ^ 3 ≤ u * w ^ 3 := mul_le_mul_of_nonneg_right he0u (by positivity)
  have h2 : u ≤ u * w ^ 3 := le_mul_of_one_le_right hu hw3
  have h3 : u * w ≤ u * w ^ 3 := mul_le_mul_of_nonneg_left (le_self_pow₀ hw (by norm_num)) hu
  have eC : 6 * (u / w ^ 6) / (E * w⁻¹ ^ 3) = 6 * (u / w ^ 6 * w ^ 3) / E := by
    field_simp
  have eS : 5 * u / (w⁻¹ * E) = 5 * (u * w) / E := by field_simp
  constructor
  · unfold CbY
    rw [eC]
    have : 3 * u / E + 6 * (u / w ^ 6 * w ^ 3) / E ≤ 1 := by
      rw [← add_div, div_le_one hE]; linarith
    linarith
  · unfold sbY
    rw [eC, eS, ← add_div, ← add_div]
    have hs : (5 * (u * w) + 3 * u + 6 * (u / w ^ 6 * w ^ 3)) / E ≤ 14 * (u * w ^ 3) / E :=
      div_le_div_of_nonneg_right (by linarith) hE.le
    have hs0 : 0 ≤ (5 * (u * w) + 3 * u + 6 * (u / w ^ 6 * w ^ 3)) / E := by positivity
    calc L * ((5 * (u * w) + 3 * u + 6 * (u / w ^ 6 * w ^ 3)) / E) ≤ E * (14 * (u * w ^ 3) / E) :=
          mul_le_mul hLE hs hs0 hE.le
      _ = 14 * u * w ^ 3 := by field_simp

/-- `ẽ(t) ≤ |U|^{−1/(8P)} p(t)|U|` when `p(t) ≥ w⁻¹`. -/
theorem rel_err_arith {u w q : ℝ} (hu : 0 ≤ u) (hw : 0 < w) (hq : w⁻¹ ≤ q) :
    u / w ^ 6 / q ^ 2 ≤ (w ^ 3)⁻¹ * (q * u) := by
  have hq0 : 0 < q := lt_of_lt_of_le (by positivity) hq
  have hqw : 1 ≤ q * w := by
    rw [inv_le_iff_one_le_mul₀ hw] at hq; linarith
  have h3 : 1 ≤ (q * w) ^ 3 := one_le_pow₀ hqw
  have e : u / w ^ 6 / q ^ 2 = (w ^ 3)⁻¹ * (q * u) / (q * w) ^ 3 := by
    field_simp
  rw [e]
  exact div_le_self (by positivity) h3

section Init

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Initially, the vertices of `U` missing from `Y(0)` are `v` and, if `v ∈ V(H)`, vertices of
`V(H)`. -/
theorem card_U_sdiff_Y0 {EH : Finset (Finset V)} {VH : Finset V} (hEH : ∀ f ∈ EH, f ⊆ VH)
    (A0 : Finset (Finset V)) (v : V) (U : Finset V) :
    (U.card : ℝ) - (Yv (Gab EH) v U ⟨∅, A0⟩).card ≤ 1 + (if v ∈ VH then (VH.card : ℝ) else 0) := by
  classical
  have h := card_filter_add_card_filter_not (s := U)
    (fun u => ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V))
  have h' : ((Yv (Gab EH) v U ⟨∅, A0⟩).card : ℝ) +
      (U.filter (fun u => ¬ ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V))).card =
        U.card := by exact_mod_cast h
  have hsub : U.filter (fun u => ¬ ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V)) ⊆
      insert v (if v ∈ VH then VH else ∅) := by
    intro u hu
    obtain ⟨-, hn⟩ := mem_filter.1 hu
    have hnG : ({v, u} : Finset V) ∉ Gab EH := fun hG => hn (mem_sdiff.2 ⟨hG, fun hc => by
      obtain ⟨-, T, hT, -⟩ := mem_edgesOf.1 hc
      exact absurd hT (Finset.notMem_empty T)⟩)
    by_cases huv : u = v
    · exact mem_insert.2 (Or.inl huv)
    · have h2 : ({v, u} : Finset V).card = 2 := card_pair (Ne.symm huv)
      have hEHm : ({v, u} : Finset V) ∈ EH := by
        by_contra hc; exact hnG (mem_Gab.2 ⟨h2, hc⟩)
      have hsubVH := hEH _ hEHm
      have hv : v ∈ VH := hsubVH (mem_insert_self _ _)
      have hu' : u ∈ VH := hsubVH (mem_insert_of_mem (mem_singleton_self _))
      rw [if_pos hv]
      exact mem_insert_of_mem hu'
  have hc := card_le_card hsub
  have hc2 := card_insert_le v (if v ∈ VH then VH else ∅)
  have hc3 : ((U.filter (fun u => ¬ ({v, u} : Finset V) ∈
      uncov (Gab EH) (⟨∅, A0⟩ : PState V))).card : ℝ) ≤
        ((if v ∈ VH then VH else ∅ : Finset V).card : ℝ) + 1 := by exact_mod_cast hc.trans hc2
  have hc4 : ((if v ∈ VH then VH else ∅ : Finset V).card : ℝ) =
      (if v ∈ VH then (VH.card : ℝ) else 0) := by
    split_ifs <;> simp
  linarith

/-- If no edge of `H` joins `v` to `U`, initially only `v` can be missing from `Y(0)`. -/
theorem card_U_sdiff_Y0' {EH : Finset (Finset V)} (A0 : Finset (Finset V)) {v : V} {U : Finset V}
    (hv : ∀ u ∈ U, ({v, u} : Finset V) ∉ EH) :
    (U.card : ℝ) - (Yv (Gab EH) v U ⟨∅, A0⟩).card ≤ 1 := by
  classical
  have h := card_filter_add_card_filter_not (s := U)
    (fun u => ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V))
  have h' : ((Yv (Gab EH) v U ⟨∅, A0⟩).card : ℝ) +
      (U.filter (fun u => ¬ ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V))).card =
        U.card := by exact_mod_cast h
  have hsub : U.filter (fun u => ¬ ({v, u} : Finset V) ∈ uncov (Gab EH) (⟨∅, A0⟩ : PState V)) ⊆
      {v} := by
    intro u hu
    obtain ⟨huU, hn⟩ := mem_filter.1 hu
    by_contra huv
    rw [mem_singleton] at huv
    exact hn (mem_sdiff.2 ⟨mem_Gab.2 ⟨card_pair (Ne.symm huv), hv u huU⟩, fun hc => by
      obtain ⟨-, T, hT, -⟩ := mem_edgesOf.1 hc
      exact absurd hT (Finset.notMem_empty T)⟩)
  have hc := card_le_card hsub
  rw [card_singleton] at hc
  have hc3 : ((U.filter (fun u => ¬ ({v, u} : Finset V) ∈
      uncov (Gab EH) (⟨∅, A0⟩ : PState V))).card : ℝ) ≤ 1 := by exact_mod_cast hc
  linarith

end Init

/-- The threshold `n₀` of Prop. 8.10(1). -/
noncomputable def n8101 (g M : ℕ) (ζ : ℝ) : ℕ :=
  max (n810 g M) (max (2 ^ (48 * Pnib g)) ⌈(2 : ℝ) ^ (((24 * Pnib g : ℕ) : ℝ) / ζ)⌉₊)

universe u

set_option maxHeartbeats 1600000 in
/-- **Prop. 8.10(1), explicit constants, general form** (issue 67): in case (ii) the vertex `v` may
lie in `V(H)`; it is enough that no edge of `H` joins `v` to `U`. -/
theorem prop_8_10_1_gen (g : ℕ) (hg : 4 ≤ g) (M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (V : Type u)
    [Fintype V] [DecidableEq V]
    (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hn0 : n8101 g M ζ ≤ Fintype.card V) (v : V) (U : Finset V)
    (hcase : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
      ((∀ u ∈ U, ({v, u} : Finset V) ∉ EH) ∧ (Fintype.card V : ℝ) ^ ζ ≤ U.card)) :
    pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊
        (Aab EH 𝓑).card.factorial)
      (fun ω => ∃ t : ℕ,
        3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-((24 * Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card ∧
        (U.card : ℝ) ^ (-((8 * Pnib g : ℕ) : ℝ)⁻¹) * (pt (Gab EH).card t * U.card) <
          |((U.filter (fun u => ({v, u} : Finset V) ∈ uncov (Gab EH)
              (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω))).card : ℝ) -
            pt (Gab EH).card t * U.card|) ≤
      Real.exp (-((Fintype.card V : ℝ) ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) +
        (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) := by
  classical
  have hP4 : 4 ≤ Pnib g := by
    obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
    obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
    have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
    unfold Pnib; omega
  have hmain := prop_8_10_param g hg M V 𝓑 EH VH X₀ hAb hB hEH hsize hVH
    ((le_max_left _ _).trans hn0)
  have hn48 : 2 ^ (48 * Pnib g) ≤ Fintype.card V :=
    ((le_max_left _ _).trans (le_max_right _ _)).trans hn0
  have hnζ : ⌈(2 : ℝ) ^ (((24 * Pnib g : ℕ) : ℝ) / ζ)⌉₊ ≤ Fintype.card V :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hn0
  have hGab2 := card_Gab_ge hEH
  have hGab1 : (Gab EH).card ≤ (Fintype.card V).choose 2 := by
    have := card_le_card (sdiff_subset : Gab EH ⊆ (univ : Finset V).powersetCard 2)
    rwa [card_powersetCard, card_univ] at this
  have hUN : U.card ≤ Fintype.card V := card_le_univ U
  -- the initial count of `Y`
  have hY0 := card_U_sdiff_Y0 hEH (Aab EH 𝓑) v U
  -- an edge of `G` and its degree
  have hdeg : ∀ e ∈ Gab EH, Fintype.card V ≤ ((Aab EH 𝓑).filter (fun T => e ⊆ T)).card + 2 +
      VH.card := fun e he => deg_edge_lower hB hEH he
  -- the configurations have at least two triangles
  have hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), 2 ≤ 𝓔.card := by
    intro 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    have := (Jab_sub hE).2
    have := (mem_Icc.1 hj).1
    omega
  have hE2 : ∀ e ∈ Gab EH, e.card = 2 := fun e he => (mem_Gab.1 he).1
  have hA03 : ∀ T ∈ Aab EH 𝓑, T.card = 3 := fun T hT => (mem_Aab.1 hT).1
  have hA0E : ∀ T ∈ Aab EH 𝓑, tEdges T ⊆ Gab EH := fun T hT => (mem_Aab.1 hT).2.1
  -- generalize `P` and `N`
  obtain ⟨P, hP⟩ : ∃ P, Pnib g = P := ⟨_, rfl⟩
  rw [hP] at hmain hn48 hnζ hP4 hVH ⊢
  obtain ⟨N, hN⟩ : ∃ N, Fintype.card V = N := ⟨_, rfl⟩
  rw [hN] at hmain hn48 hnζ hVH hcase hGab1 hGab2 hUN hdeg ⊢
  have hPr : (P : ℝ) ≠ 0 := by exact_mod_cast (show P ≠ 0 by omega)
  have hD0 : 24 * P ≠ 0 := by omega
  have hNr0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hu0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
  -- `x = N^{1/(24P)}`
  obtain ⟨x, hx⟩ : ∃ x, (N : ℝ) ^ (((24 * P : ℕ) : ℝ)⁻¹) = x := ⟨_, rfl⟩
  have hxN : x ^ (24 * P) = (N : ℝ) := by rw [← hx]; exact Real.rpow_inv_natCast_pow hNr0 hD0
  have hx4 : 4 ≤ x := by
    have h1 : ((4 : ℝ) ^ (24 * P)) ≤ (N : ℝ) := by
      have : (4 : ℝ) ^ (24 * P) = ((2 ^ (48 * P) : ℕ) : ℝ) := by
        push_cast; rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]; ring_nf
      rw [this]; exact_mod_cast hn48
    have h2 := Real.rpow_le_rpow (by positivity) h1
      (show (0 : ℝ) ≤ ((24 * P : ℕ) : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) hD0, hx] at h2
  have hx1 : 1 ≤ x := by linarith
  -- `|U| ≥ 2^{24P}`
  have hulo : (2 : ℝ) ^ (24 * P) ≤ U.card := by
    rcases hcase with h | ⟨_, h⟩
    · rw [rpow_eq_pow_of hNr0 hx (12 * P) (by push_cast; field_simp <;> ring)] at h
      have : (2 : ℝ) ^ (24 * P) ≤ x ^ (12 * P) :=
        calc (2 : ℝ) ^ (24 * P) = 4 ^ (12 * P) := by
              rw [show 24 * P = 2 * (12 * P) by ring, pow_mul]; norm_num
          _ ≤ x ^ (12 * P) := pow_le_pow_left₀ (by norm_num) hx4 _
      linarith
    · have h1 : (2 : ℝ) ^ (((24 * P : ℕ) : ℝ) / ζ) ≤ (N : ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hnζ)
      have h2 := Real.rpow_le_rpow (by positivity) h1 hζ.le
      rw [← Real.rpow_mul (by norm_num), div_mul_cancel₀ _ hζ.ne', Real.rpow_natCast] at h2
      linarith
  -- `w = |U|^{1/(24P)}`
  obtain ⟨w, hw⟩ : ∃ w, (U.card : ℝ) ^ (((24 * P : ℕ) : ℝ)⁻¹) = w := ⟨_, rfl⟩
  have hwu : w ^ (24 * P) = (U.card : ℝ) := by
    rw [← hw]; exact Real.rpow_inv_natCast_pow hu0 hD0
  have hw2 : 2 ≤ w := by
    have h2 := Real.rpow_le_rpow (by positivity) hulo
      (show (0 : ℝ) ≤ ((24 * P : ℕ) : ℝ)⁻¹ by positivity)
    rwa [Real.pow_rpow_inv_natCast (by norm_num) hD0, hw] at h2
  have hw0 : 0 < w := by linarith
  have hwx : w ≤ x := by
    rw [← hw, ← hx]; exact Real.rpow_le_rpow hu0 (by exact_mod_cast hUN) (by positivity)
  -- the exponents
  have hδeq : (N : ℝ) ^ (-((2 * P : ℕ) : ℝ)⁻¹) = (x ^ 12)⁻¹ :=
    rpow_neg_eq_pow_of hNr0 hx 12 (by push_cast; field_simp <;> ring)
  have hVHx : (VH.card : ℝ) ≤ x ^ 12 := by
    rw [rpow_eq_pow_of hNr0 hx 12 (by push_cast; field_simp <;> ring)] at hVH; exact hVH
  have hνeq : (N : ℝ) ^ (-((P : ℕ) : ℝ)⁻¹) = (x ^ 24)⁻¹ :=
    rpow_neg_eq_pow_of hNr0 hx 24 (by push_cast; field_simp <;> ring)
  have hpmeq : (U.card : ℝ) ^ (-((24 * P : ℕ) : ℝ)⁻¹) = w⁻¹ := by
    rw [Real.rpow_neg hu0, hw]
  have hceq : (U.card : ℝ) ^ (-((8 * P : ℕ) : ℝ)⁻¹) = (w ^ 3)⁻¹ :=
    rpow_neg_eq_pow_of hu0 hw 3 (by push_cast; field_simp <;> ring)
  have hhalf : (U.card : ℝ) ^ ((1 : ℝ) / 2) = w ^ (12 * P) :=
    rpow_eq_pow_of hu0 hw (12 * P) (by push_cast; field_simp <;> ring)
  rw [hδeq] at hmain
  rw [hpmeq, hceq, hhalf]
  -- sizes: `N ≥ x^{24P}`, `|E| ≥ N²/4`, `|E| ≤ N²/2`
  have hx24 : x ^ 24 ≤ (N : ℝ) := by
    rw [← hxN]; exact pow_le_pow_right₀ hx1 (by omega)
  have hx13 : 4 * x ^ 12 ≤ (N : ℝ) := by
    have h1 : x ^ 13 ≤ x ^ 24 := pow_le_pow_right₀ hx1 (by omega)
    have h2 : x ^ 13 = x * x ^ 12 := by ring
    have h3 : 4 * x ^ 12 ≤ x * x ^ 12 := mul_le_mul_of_nonneg_right hx4 (by positivity)
    linarith
  have hx12 : 1 ≤ x ^ 12 := one_le_pow₀ hx1
  have hx12' : 4 ≤ x ^ 12 := le_trans hx4 (le_self_pow₀ hx1 (by norm_num))
  have hN6 : (6 : ℝ) ≤ N := by linarith
  have hEge : (N : ℝ) ^ 2 / 4 ≤ (Gab EH).card := by
    have h1 : ((N.choose 2 : ℕ) : ℝ) ≤ (Gab EH).card + (VH.card : ℝ) ^ 2 := by exact_mod_cast hGab2
    rw [Nat.cast_choose_two] at h1
    have h2 : (VH.card : ℝ) ^ 2 ≤ (N : ℝ) := by
      have : (VH.card : ℝ) ^ 2 ≤ (x ^ 12) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hVHx 2
      have e : (x ^ 12) ^ 2 = x ^ 24 := by ring
      linarith
    nlinarith
  have hEle : ((Gab EH).card : ℝ) ≤ (N : ℝ) ^ 2 / 2 := by
    have h1 : ((Gab EH).card : ℝ) ≤ ((N.choose 2 : ℕ) : ℝ) := by exact_mod_cast hGab1
    rw [Nat.cast_choose_two] at h1
    nlinarith
  have hEpos : 0 < (Gab EH).card := by
    have : (0 : ℝ) < (Gab EH).card := lt_of_lt_of_le (by positivity) hEge
    exact_mod_cast this
  have hE : (0 : ℝ) < (Gab EH).card := by exact_mod_cast hEpos
  -- `𝒜 ≠ ∅`
  have hApos : 0 < (Aab EH 𝓑).card := by
    obtain ⟨e, he⟩ := card_pos.1 hEpos
    have h1 := hdeg e he
    have h2 : VH.card + 3 ≤ N := by
      have : (VH.card : ℝ) + 3 ≤ N := by linarith
      exact_mod_cast this
    have h3 : 0 < ((Aab EH 𝓑).filter (fun T => e ⊆ T)).card := by omega
    exact lt_of_lt_of_le h3 (card_le_card (filter_subset _ _))
  -- the length `L` of the process
  obtain ⟨L, hL⟩ : ∃ L, ⌈(1 - (N : ℝ) ^ (-((P : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊ = L :=
    ⟨_, rfl⟩
  rw [hL] at hmain ⊢
  have hx24' : (x ^ 24)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ x ^ 24 := le_trans hx4 (le_self_pow₀ hx1 (by norm_num))
    linarith
  have hLlo : (1 - (x ^ 24)⁻¹) * (Gab EH).card / 3 ≤ L := by
    rw [← hL, hνeq]; exact Nat.le_ceil _
  have hLhi : (L : ℝ) < (1 - (x ^ 24)⁻¹) * (Gab EH).card / 3 + 1 := by
    rw [← hL, hνeq]
    exact Nat.ceil_lt_add_one (by
      have : 0 ≤ 1 - (x ^ 24)⁻¹ := by linarith
      positivity)
  have hxinv0 : 0 ≤ (x ^ 24)⁻¹ := by positivity
  have hLpos : 0 < L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by
      have : 0 < 1 - (x ^ 24)⁻¹ := by linarith
      positivity) hLlo
    exact_mod_cast this
  have hLE : (L : ℝ) ≤ (Gab EH).card := by nlinarith
  have hLN : 2 * ((L : ℝ) + 1) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hLt : (1 - w⁻¹) * (Gab EH).card ≤ 3 * L := by
    have h1 : (x ^ 24)⁻¹ ≤ w⁻¹ := by
      rw [inv_le_inv₀ (by positivity) hw0]
      exact hwx.trans (le_self_pow₀ hx1 (by norm_num))
    nlinarith
  -- the parameters of `ext1_whp`
  have hδ14 : (x ^ 12)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ x ^ 12 := le_trans hx4 (le_self_pow₀ hx1 (by norm_num))
    linarith
  have hw6x : w ^ 6 ≤ x ^ 6 := pow_le_pow_left₀ hw0.le hwx 6
  have hx6 : 8 ≤ x ^ 6 := le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) hx4 6)
  have hdel : 8 * (x ^ 12)⁻¹ * U.card ≤ U.card / w ^ 6 := by
    rw [div_eq_mul_inv, mul_comm (U.card : ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ hu0
    rw [mul_inv_le_iff₀ (by positivity), le_inv_mul_iff₀ (by positivity)]
    calc w ^ 6 * 8 ≤ x ^ 6 * x ^ 6 := mul_le_mul hw6x hx6 (by norm_num) (by positivity)
      _ = x ^ 12 := by ring
  have hupos : (0 : ℝ) < U.card := lt_of_lt_of_le (by positivity) hulo
  have he0 : 0 < (U.card : ℝ) / w ^ 6 := by positivity
  have hinit : |((Yv (Gab EH) v U ⟨∅, Aab EH 𝓑⟩).card : ℝ) - U.card| ≤ U.card / w ^ 6 / 2 := by
    have hY0le : ((Yv (Gab EH) v U ⟨∅, Aab EH 𝓑⟩).card : ℝ) ≤ U.card := by
      exact_mod_cast card_filter_le _ _
    rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    have hw24 : w ^ (24 * P) = w ^ 6 * w ^ (24 * P - 6) := by rw [← pow_add]; congr 1; omega
    have hU6 : (U.card : ℝ) / w ^ 6 = w ^ (24 * P - 6) := by
      rw [← hwu, hw24]; field_simp
    rw [hU6]
    have hw26 : w ^ 26 ≤ w ^ (24 * P - 6) := pow_le_pow_right₀ (by linarith) (by omega)
    have hw24' : 4 * w ^ 24 ≤ w ^ 26 := by
      have : w ^ 26 = w ^ 2 * w ^ 24 := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    have hw1 : 1 ≤ w ^ 24 := one_le_pow₀ (by linarith)
    rcases hcase with h | ⟨hv, _⟩
    · -- case (i): `x ≤ w²`, so `|V(H)| ≤ x^{12} ≤ w^{24}`
      rw [rpow_eq_pow_of hNr0 hx (12 * P) (by push_cast; field_simp <;> ring), ← hwu] at h
      have hxw : x ≤ w ^ 2 := by
        have e1 : x ^ (12 * P) = (x) ^ (12 * P) := rfl
        have e2 : w ^ (24 * P) = (w ^ 2) ^ (12 * P) := by rw [← pow_mul]; ring_nf
        rw [e2] at h
        exact le_of_pow_le_pow_left₀ (by omega) (by positivity) h
      have hx12w : x ^ 12 ≤ w ^ 24 := by
        have := pow_le_pow_left₀ (by linarith) hxw 12
        rwa [← pow_mul] at this
      split_ifs at hY0 <;> linarith
    · have hY1 := card_U_sdiff_Y0' (Aab EH 𝓑) hv
      linarith
  -- `ext1_whp`
  have hext := ext1_whp (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) (g := g) (L := L) (δ := (x ^ 12)⁻¹)
    (h := (N : ℝ) ^ ((1 : ℝ) / 2)) (pmin := w⁻¹) (e0 := (U.card : ℝ) / w ^ 6) v U hE2 hA03 hA0E
    hJ2 hEpos hApos hLpos (by positivity) (by positivity) hδ14 hdel he0 hLt hinit
  -- the Freedman exponent
  have hw3 : 1 ≤ w ^ 3 := one_le_pow₀ (by linarith)
  have huw : (U.card : ℝ) * w ^ 3 ≤ (N : ℝ) * x ^ 3 :=
    mul_le_mul (by exact_mod_cast hUN) (pow_le_pow_left₀ hw0.le hwx 3) (by positivity) hNr0
  have hNx : 36 * ((N : ℝ) * x ^ 3) ≤ (N : ℝ) ^ 2 / 4 := by
    have h1 : 144 * x ^ 3 ≤ (N : ℝ) := by
      have h2 : x ^ 7 ≤ x ^ 24 := pow_le_pow_right₀ hx1 (by omega)
      have h3 : 144 * x ^ 3 ≤ x ^ 7 := by
        have : x ^ 7 = x ^ 4 * x ^ 3 := by ring
        rw [this]
        have : (256 : ℝ) ≤ x ^ 4 := by
          calc (256 : ℝ) = 4 ^ 4 := by norm_num
            _ ≤ x ^ 4 := pow_le_pow_left₀ (by norm_num) hx4 4
        nlinarith [pow_pos (show 0 < x by linarith) 3]
      linarith
    nlinarith
  have hE9 : 9 * ((U.card : ℝ) * w ^ 3) ≤ (Gab EH).card := by nlinarith
  have hCb0 : 0 < CbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6) := by unfold CbY; positivity
  have he0u : (U.card : ℝ) / w ^ 6 ≤ U.card := div_le_self hu0 (one_le_pow₀ (by linarith))
  have hsb0 : 0 ≤ sbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6) := by unfold sbY; positivity
  obtain ⟨hCb, hLs'⟩ := cb_sb_arith hE hu0 (by linarith : (1 : ℝ) ≤ w) hE9 hLE (Nat.cast_nonneg L)
  have hLs : (L : ℝ) * sbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6) ≤
      14 * w ^ (24 * P) * w ^ 3 := by rw [hwu]; exact hLs'
  have hexp := ext1_exp_arith P hP4 hw2 hCb0 hCb (mul_nonneg (Nat.cast_nonneg _) hsb0) hLs
  rw [hwu] at hexp
  have hext2 : pProb (unifP L (Aab EH 𝓑).card.factorial) (fun ω =>
      Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g (x ^ 12)⁻¹ ((N : ℝ) ^ ((1 : ℝ) / 2)) ω ∧
        ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - w⁻¹) * (Gab EH).card ∧
          (U.card : ℝ) / w ^ 6 / pt (Gab EH).card t ^ 2 <
            |((Yv (Gab EH) v U (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)).card : ℝ) -
              pt (Gab EH).card t * U.card|) ≤
      (N : ℝ) ^ 2 * Real.exp (-(w ^ (12 * P))) := by
    refine hext.trans ?_
    have h1 : Real.exp (-((U.card / w ^ 6 / 2) ^ 2 /
        (2 * (2 * CbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6)) *
          (U.card / w ^ 6 / 2 + 2 * ((L : ℝ) * sbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6)))))) ≤
        Real.exp (-(w ^ (12 * P))) := Real.exp_le_exp.2 (by linarith)
    calc ((L : ℝ) + 1) * (2 * Real.exp (-((U.card / w ^ 6 / 2) ^ 2 /
          (2 * (2 * CbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6)) *
            (U.card / w ^ 6 / 2 + 2 * ((L : ℝ) * sbY (Gab EH).card w⁻¹ U.card (U.card / w ^ 6)))))))
        ≤ ((L : ℝ) + 1) * (2 * Real.exp (-(w ^ (12 * P)))) := by gcongr
      _ = (2 * ((L : ℝ) + 1)) * Real.exp (-(w ^ (12 * P))) := by ring
      _ ≤ (N : ℝ) ^ 2 * Real.exp (-(w ^ (12 * P))) := by gcongr
  have hPMF := isPMF_unifP (L := L) (Nat.factorial_pos (Aab EH 𝓑).card)
  refine le_trans (pProb_mono hPMF (fun ω hω => ?_))
    ((pProb_or_le hPMF _ _).trans (add_le_add hmain hext2))
  obtain ⟨t, ht1, ht2⟩ := hω
  by_cases hC : Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g (x ^ 12)⁻¹ ((N : ℝ) ^ ((1 : ℝ) / 2)) ω
  · right
    refine ⟨hC, t, ht1, lt_of_le_of_lt ?_ ht2⟩
    have hp : w⁻¹ ≤ pt (Gab EH).card t := by
      unfold pt; rw [le_div_iff₀ hE]; linarith
    exact rel_err_arith hu0 hw0 hp
  · left; exact hC

/-- **Prop. 8.10(1), explicit constants**, with the hypotheses of the paper. -/
theorem prop_8_10_1_param (g : ℕ) (hg : 4 ≤ g) (M : ℕ) {ζ : ℝ} (hζ : 0 < ζ) (V : Type u)
    [Fintype V] [DecidableEq V]
    (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hn0 : n8101 g M ζ ≤ Fintype.card V) (v : V) (U : Finset V)
    (hcase : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
      (v ∉ VH ∧ (Fintype.card V : ℝ) ^ ζ ≤ U.card)) :
    pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊
        (Aab EH 𝓑).card.factorial)
      (fun ω => ∃ t : ℕ,
        3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-((24 * Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card ∧
        (U.card : ℝ) ^ (-((8 * Pnib g : ℕ) : ℝ)⁻¹) * (pt (Gab EH).card t * U.card) <
          |((U.filter (fun u => ({v, u} : Finset V) ∈ uncov (Gab EH)
              (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω))).card : ℝ) -
            pt (Gab EH).card t * U.card|) ≤
      Real.exp (-((Fintype.card V : ℝ) ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) +
        (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) :=
  prop_8_10_1_gen g hg M hζ V 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0 v U
    (hcase.imp_right fun ⟨h1, h2⟩ =>
      ⟨fun _ _ hH => h1 (hEH _ hH (mem_insert_self _ _)), h2⟩)

/-- **Prop. 8.10(1)** (Kwan–Sah–Sawhney–Simkin): in the initial sparsification, for a vertex `v`
and a set `U` with (i) `|U| ≥ N^{1/2}`, or (ii) `v ∉ V(H)` and `|U| ≥ N^ζ`, the number of `u ∈ U`
with `uv ∈ E(t)` is `(1 ± |U|^{−c}) p(t)|U|` for every `t ≤ τ̃_cut = (1 − |U|^{−1/B̃})|E|/3`, except
with probability `≤ exp(−N^α) + N² exp(−|U|^{1/2})` (in particular `N^{−ω_ζ(1)}`). -/
theorem prop_8_10_1 (g : ℕ) (hg : 4 ≤ g) (M : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ, 0 < α ∧ ∃ B : ℝ, 0 < B ∧ ∃ c : ℝ, 0 < c ∧
      ∀ ζ : ℝ, 0 < ζ → ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V),
        (∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
          ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
            ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
              (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T) →
        (∀ K ∈ 𝓑, K ⊆ VH) → (∀ f ∈ EH, f ⊆ VH) →
        ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β →
        (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ β → n₀ ≤ Fintype.card V →
        ∀ (v : V) (U : Finset V),
          ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ U.card ∨
            (v ∉ VH ∧ (Fintype.card V : ℝ) ^ ζ ≤ U.card)) →
        pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-ν)) * (Gab EH).card / 3⌉₊
            (Aab EH 𝓑).card.factorial)
          (fun ω => ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - (U.card : ℝ) ^ (-B⁻¹)) * (Gab EH).card ∧
            (U.card : ℝ) ^ (-c) * (pt (Gab EH).card t * U.card) <
              |((U.filter (fun u => ({v, u} : Finset V) ∈ uncov (Gab EH)
                  (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω))).card : ℝ) -
                pt (Gab EH).card t * U.card|) ≤
          Real.exp (-((Fintype.card V : ℝ) ^ α)) +
            (Fintype.card V : ℝ) ^ 2 * Real.exp (-((U.card : ℝ) ^ ((1 : ℝ) / 2))) := by
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
  have hP : 0 < Pnib g := by unfold Pnib; omega
  have hDa : 0 < Dalpha g (Pnib g) 1 := by unfold Dalpha; positivity
  refine ⟨((2 * Pnib g : ℕ) : ℝ)⁻¹, by positivity, ((Pnib g : ℕ) : ℝ)⁻¹, by positivity,
    ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹, by positivity, ((24 * Pnib g : ℕ) : ℝ), by positivity,
    ((8 * Pnib g : ℕ) : ℝ)⁻¹, by positivity, fun ζ hζ => ⟨n8101 g M ζ,
    fun V _ _ 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0 v U hcase => ?_⟩⟩
  exact prop_8_10_1_param g hg M hζ V 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0 v U hcase

end KSSS.P810
