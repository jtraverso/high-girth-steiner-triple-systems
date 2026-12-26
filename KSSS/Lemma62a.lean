/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.WellSpread

/-!
# Lemma 6.2: summing over the added absorber triangles `𝓚` (Cases 1–3)

`setP … P t` is the set of `𝓢 ⊇ 𝓡` with level profile `t` having a witness `𝓚 ⊆ 𝓑` with property
`P` (so `P = ⊤` gives the configurations counted in WS1, `P = Nonempty` the "derived" ones of
(6.4)). With an exponent `e` bounding `j + |𝓚| − v(𝓚 ∪ 𝓡)` for all witnesses:

* `setP_raw1` (Case 1): `|setP| ≤ (|𝓑| + 1)^g · c · n^{e − Σ t} Π |U_i|^{t_i}`;
* `setP_raw2` (Cases 2 and 3, `k > 0`, using Ab2 and `V(H) ∖ X ⊆ U₀ ∖ U₁`):
  `|setP| · N ≤ c · n^{e − Σ t} Π |U_i|^{t_i} · (2^M N + (|𝓑| + 1)^g n)`;
* `setP_final`: if `(|𝓑| + 1)^{2g} ≤ N^β` with `0 ≤ β ≤ 1`, then
  `|setP| ≤ (2^M + 1) n^β · c · n^{e − Σ t} Π |U_i|^{t_i}`.
-/

@[expose] public section

namespace KSSS

open Finset

/-- At most `(b + 1)^g` subsets of size `≤ g` of a `b`-set. -/
theorem card_small_subsets {α : Type*} [DecidableEq α] (𝓑 : Finset α) (g : ℕ) :
    (𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g)).card ≤ (𝓑.card + 1) ^ g := by
  induction g with
  | zero =>
    rw [pow_zero]
    refine card_le_one.2 fun a ha b hb => ?_
    rw [card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 ha).2),
      card_eq_zero.1 (Nat.le_zero.1 (mem_filter.1 hb).2)]
  | succ g ih =>
    set S := 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g)
    have hsub : 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g + 1) ⊆
        S ∪ (S ×ˢ 𝓑).image (fun p => insert p.2 p.1) := by
      intro 𝓚 h𝓚
      obtain ⟨h1, h2⟩ := mem_filter.1 h𝓚
      by_cases hc : 𝓚.card ≤ g
      · exact mem_union_left _ (mem_filter.2 ⟨h1, hc⟩)
      · obtain ⟨x, hx⟩ : 𝓚.Nonempty := card_pos.1 (by omega)
        refine mem_union_right _ (mem_image.2 ⟨(𝓚.erase x, x), mem_product.2 ⟨mem_filter.2
          ⟨mem_powerset.2 ((erase_subset _ _).trans (mem_powerset.1 h1)), ?_⟩,
          mem_powerset.1 h1 hx⟩, insert_erase hx⟩)
        rw [card_erase_of_mem hx]; omega
    calc _ ≤ _ := card_le_card hsub
      _ ≤ S.card + (S ×ˢ 𝓑).card := (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
      _ = S.card * (𝓑.card + 1) := by rw [card_product]; ring
      _ ≤ (𝓑.card + 1) ^ g * (𝓑.card + 1) := Nat.mul_le_mul_right _ ih
      _ = _ := (pow_succ _ _).symm

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- Property Ab2 of Theorem 3.1 for the absorber triangles `𝓑`, with `X₀ = V(H) ∖ X`. -/
def AbHyp (g M : ℕ) (𝓑 : Finset (Finset V)) (X₀ : Finset V) : Prop :=
  ∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g → ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
    ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
      (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T

open Classical in
/-- The configurations `𝓢 ⊇ 𝓡` with profile `t` having a witness `𝓚 ⊆ 𝓑` with property `P`. -/
noncomputable def setP (U : ℕ → Finset V) (k g j : ℕ) (𝓑 𝓡 : Finset (Finset V))
    (P : Finset (Finset V) → Prop) (t : ℕ → ℕ) : Finset (Finset (Finset V)) :=
  univ.filter (fun 𝓢 => (∃ 𝓚 ⊆ 𝓑, P 𝓚 ∧ Wit g j 𝓢 𝓚) ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i)

theorem mem_setP {g j : ℕ} {𝓑 𝓡 𝓢 : Finset (Finset V)} {P : Finset (Finset V) → Prop}
    {t : ℕ → ℕ} : 𝓢 ∈ setP U k g j 𝓑 𝓡 P t ↔
      (∃ 𝓚 ⊆ 𝓑, P 𝓚 ∧ Wit g j 𝓢 𝓚) ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i := by
  unfold setP; simp only [mem_filter, mem_univ, true_and]

/-- The per-`𝓚` bound with an exponent `e`. -/
theorem term_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j : ℕ) (𝓡 𝓚 : Finset (Finset V))
    (hR : 𝓡.Nonempty) (t : ℕ → ℕ) (e : ℕ)
    (he : ∀ 𝓢, Wit g j 𝓢 𝓚 → 𝓡 ⊆ 𝓢 → j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ e) :
    ((setK U k g j 𝓡 𝓚 t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  rcases (setK U k g j 𝓡 𝓚 t).eq_empty_or_nonempty with h0 | ⟨𝓢, h𝓢⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    exact cstX_nonneg g k e U t
  obtain ⟨hW, hRS, -⟩ := mem_setK.1 h𝓢
  refine (card_setK_le hU hn g j 𝓡 𝓚 hR t).trans ?_
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hp := pow_le_pow_right₀ hn1 (he 𝓢 hW hRS)
  have hP : (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (cst_pos g k).le) hP

/-- The strict per-`𝓚` bound (Case 3) with an exponent `e`. -/
theorem term_strict (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j : ℕ)
    (𝓡 𝓚 : Finset (Finset V)) (hR : 𝓡.Nonempty) (hK : 𝓚.Nonempty) (t : ℕ → ℕ) (hk : 0 < k)
    (ht0 : 0 < t 0) (e : ℕ)
    (he : ∀ 𝓢, Wit g j 𝓢 𝓚 → 𝓡 ⊆ 𝓢 → j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ e) :
    ((setK U k g j 𝓡 𝓚 t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) *
        (Fintype.card V : ℝ) ≤
      cst g k * ((U k).card : ℝ) ^ e * (∏ i ∈ range k, ((U i).card : ℝ) ^ t i) *
        ((U k).card : ℝ) := by
  rcases (setK U k g j 𝓡 𝓚 t).eq_empty_or_nonempty with h0 | ⟨𝓢, h𝓢⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (cstX_nonneg g k e U t) (Nat.cast_nonneg _)
  obtain ⟨hW, hRS, -⟩ := mem_setK.1 h𝓢
  refine (card_setK_strict hU hn g j 𝓡 𝓚 hR hK t hk ht0).trans ?_
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hp := pow_le_pow_right₀ hn1 (he 𝓢 hW hRS)
  have hP : (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hp (cst_pos g k).le) hP) (Nat.cast_nonneg _)

/-- Summing the per-`𝓚` bounds over a family `𝒦` of witnesses. -/
theorem sum_terms_le (𝒦 : Finset (Finset (Finset V))) (g j : ℕ) (𝓡 : Finset (Finset V))
    (t : ℕ → ℕ) (X : ℝ) (Y : ℝ) (hY : (𝒦.card : ℝ) ≤ Y) (hX : 0 ≤ X)
    (hterm : ∀ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ X)
    (s : Finset (Finset (Finset V))) (hcov : s ⊆ 𝒦.biUnion (fun 𝓚 => setK U k g j 𝓡 𝓚 t)) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ Y * X := by
  have h1 : (s.card : ℝ) ≤ ∑ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ) := by
    exact_mod_cast (card_le_card hcov).trans card_biUnion_le
  have hn0 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) := pow_nonneg (Nat.cast_nonneg _) _
  calc (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ (∑ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ)) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) :=
        mul_le_mul_of_nonneg_right h1 hn0
    _ = ∑ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) :=
        sum_mul _ _ _
    _ ≤ ∑ _𝓚 ∈ 𝒦, X := sum_le_sum hterm
    _ = (𝒦.card : ℝ) * X := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Y * X := mul_le_mul_of_nonneg_right hY hX

/-- **Case 1**: sum over all `𝓚 ⊆ 𝓑` with `|𝓚| ≤ g`. -/
theorem setP_raw1 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j : ℕ) (𝓑 𝓡 : Finset (Finset V))
    (hR : 𝓡.Nonempty) (P : Finset (Finset V) → Prop) (t : ℕ → ℕ) (e : ℕ)
    (heP : ∀ 𝓚 𝓢, P 𝓚 → Wit g j 𝓢 𝓚 → 𝓡 ⊆ 𝓢 → j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ e) :
    ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      ((𝓑.card : ℝ) + 1) ^ g *
        (cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by
  classical
  set 𝒦 := 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g ∧ P 𝓚)
  refine sum_terms_le 𝒦 g j 𝓡 t _ _ ?_ (cstX_nonneg g k e U t) ?_ _ ?_
  · have h1 : 𝒦 ⊆ 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g) := fun 𝓚 h =>
      mem_filter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.1⟩
    have : 𝒦.card ≤ (𝓑.card + 1) ^ g := (card_le_card h1).trans (card_small_subsets 𝓑 g)
    exact_mod_cast this
  · exact fun 𝓚 h𝓚 => term_le hU hn g j 𝓡 𝓚 hR t e
      (fun 𝓢 hW hRS => heP 𝓚 𝓢 (mem_filter.1 h𝓚).2.2 hW hRS)
  · intro 𝓢 h𝓢
    obtain ⟨⟨𝓚, hKB, hP, hW⟩, hRS, hprof⟩ := mem_setP.1 h𝓢
    exact mem_biUnion.2 ⟨𝓚, mem_filter.2 ⟨mem_powerset.2 hKB, by have := hW.2.1; omega, hP⟩,
      mem_setK.2 ⟨hW, hRS, hprof⟩⟩

set_option maxHeartbeats 400000 in
/-- **Cases 2 and 3** (`k > 0`). -/
theorem setP_raw2 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (𝓡 : Finset (Finset V)) (hR : 𝓡.Nonempty)
    (P : Finset (Finset V) → Prop) (t : ℕ → ℕ) (e : ℕ)
    (heP : ∀ 𝓚 𝓢, P 𝓚 → Wit g j 𝓢 𝓚 → 𝓡 ⊆ 𝓢 → j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ e)
    (hk : 0 < k) :
    ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) *
        (Fintype.card V : ℝ) ≤
      (cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) *
        (2 ^ M * (Fintype.card V : ℝ) + ((𝓑.card : ℝ) + 1) ^ g * ((U k).card : ℝ)) := by
  classical
  set X := cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i with hXdef
  have hX : 0 ≤ X := cstX_nonneg g k e U t
  set n : ℝ := ((U k).card : ℝ)
  set Nn : ℝ := (Fintype.card V : ℝ)
  set Y : ℝ := ((𝓑.card : ℝ) + 1) ^ g
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN0 : 0 ≤ Nn := Nat.cast_nonneg _
  have hY0 : 0 ≤ Y := by positivity
  have hM1 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  have hS0 : (0 : ℝ) ≤ n ^ (∑ i ∈ range k, t i) := pow_nonneg hn0 _
  by_cases ht0 : t 0 = 0
  · by_cases hRg : IsTriSys 𝓡 ∧ 𝓡.card ≤ g
    · obtain ⟨𝓛, h𝓛M, h𝓛⟩ := hAb 𝓡 hRg.1 hRg.2
      set 𝒦 := 𝓛.powerset.filter P
      have hmain : ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * n ^ (∑ i ∈ range k, t i) ≤ 2 ^ M * X := by
        refine sum_terms_le 𝒦 g j 𝓡 t _ _ ?_ hX ?_ _ ?_
        · have : 𝒦.card ≤ 2 ^ M := (card_filter_le _ _).trans (by
            rw [card_powerset]; exact Nat.pow_le_pow_right (by norm_num) h𝓛M)
          exact_mod_cast this
        · exact fun 𝓚 h𝓚 => term_le hU hn g j 𝓡 𝓚 hR t e
            (fun 𝓢 hW hRS => heP 𝓚 𝓢 (mem_filter.1 h𝓚).2 hW hRS)
        · intro 𝓢 h𝓢
          obtain ⟨⟨𝓚, hKB, hP, hW⟩, hRS, hprof⟩ := mem_setP.1 h𝓢
          refine mem_biUnion.2 ⟨𝓚, mem_filter.2 ⟨mem_powerset.2 ?_, hP⟩,
            mem_setK.2 ⟨hW, hRS, hprof⟩⟩
          rcases h𝓛 (j + 𝓚.card) hW.2.1 (𝓢 ∪ 𝓚) hW.2.2 (hRS.trans subset_union_left) with
            hL | ⟨T, hTE, hTR, hTB, u, hu, huT⟩
          · exact fun T hT => hL T (mem_union_right _ hT) (hKB hT)
          · exfalso
            have hTS : T ∈ 𝓢 := (mem_union.1 hTE).resolve_right (fun h => hTB (hKB h))
            have hlev : lev U k T = 0 := by
              have h1 := lev_le_levV (U := U) (k := k) huT
              have h2 : levV U k u = 0 := by
                by_contra hne
                exact hX₀ hk u hu (hU.anti (by omega) (levV_le u) (mem_U_levV hU u))
              omega
            have hpos : 0 < prof U k 𝓡 𝓢 0 :=
              card_pos.2 ⟨T, mem_filter.2 ⟨mem_sdiff.2 ⟨hTS, hTR⟩, hlev⟩⟩
            have := hprof 0 hk
            omega
      have h2 : 0 ≤ X * (Y * n) := mul_nonneg hX (mul_nonneg hY0 hn0)
      calc ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * n ^ (∑ i ∈ range k, t i) * Nn
          ≤ 2 ^ M * X * Nn := mul_le_mul_of_nonneg_right hmain hN0
        _ ≤ X * (2 ^ M * Nn + Y * n) := by nlinarith
    · have h0 : setP U k g j 𝓑 𝓡 P t = ∅ := by
        refine eq_empty_of_forall_notMem fun 𝓢 h𝓢 => hRg ?_
        obtain ⟨⟨𝓚, -, -, hW⟩, hRS, -⟩ := mem_setP.1 h𝓢
        have hsub : 𝓡 ⊆ 𝓢 ∪ 𝓚 := hRS.trans subset_union_left
        refine ⟨fun T hT => hW.2.2.2.1 T (hsub hT), ?_⟩
        have h1 := card_le_card hsub
        have h2 := hW.2.2.2.2.1
        have h3 := hW.2.1
        omega
      rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_mul]
      exact mul_nonneg hX (by positivity)
  · -- Case 3
    have ht0' : 0 < t 0 := Nat.pos_of_ne_zero ht0
    set 𝒦 := 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g ∧ P 𝓚)
    have hcov : setP U k g j 𝓑 𝓡 P t ⊆ 𝒦.biUnion (fun 𝓚 => setK U k g j 𝓡 𝓚 t) := by
      intro 𝓢 h𝓢
      obtain ⟨⟨𝓚, hKB, hP, hW⟩, hRS, hprof⟩ := mem_setP.1 h𝓢
      exact mem_biUnion.2 ⟨𝓚, mem_filter.2 ⟨mem_powerset.2 hKB, by have := hW.2.1; omega, hP⟩,
        mem_setK.2 ⟨hW, hRS, hprof⟩⟩
    have h1 : ((setP U k g j 𝓑 𝓡 P t).card : ℝ) ≤ ∑ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    have h𝒦 : (𝒦.card : ℝ) ≤ Y := by
      have h1 : 𝒦 ⊆ 𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g) := fun 𝓚 h =>
        mem_filter.2 ⟨(mem_filter.1 h).1, (mem_filter.1 h).2.1⟩
      have : 𝒦.card ≤ (𝓑.card + 1) ^ g := (card_le_card h1).trans (card_small_subsets 𝓑 g)
      have h2 : ((𝒦.card : ℕ) : ℝ) ≤ ((𝓑.card : ℝ) + 1) ^ g := by exact_mod_cast this
      exact h2
    set f : Finset (Finset V) → ℝ := fun 𝓚 =>
      ((setK U k g j 𝓡 𝓚 t).card : ℝ) * n ^ (∑ i ∈ range k, t i) * Nn
    have hsplit := sum_filter_add_sum_filter_not 𝒦 (fun 𝓚 => 𝓚 = ∅) f
    have hA : ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => 𝓚 = ∅), f 𝓚 ≤ X * Nn := by
      have hle1 : (𝒦.filter (fun 𝓚 => 𝓚 = ∅)).card ≤ 1 :=
        card_le_one.2 fun a ha b hb => by rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2]
      calc ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => 𝓚 = ∅), f 𝓚
          ≤ ∑ _𝓚 ∈ 𝒦.filter (fun 𝓚 => 𝓚 = ∅), X * Nn := sum_le_sum fun 𝓚 h𝓚 =>
            mul_le_mul_of_nonneg_right (term_le hU hn g j 𝓡 𝓚 hR t e
              (fun 𝓢 hW hRS => heP 𝓚 𝓢 (mem_filter.1 (mem_filter.1 h𝓚).1).2.2 hW hRS)) hN0
        _ = ((𝒦.filter (fun 𝓚 => 𝓚 = ∅)).card : ℝ) * (X * Nn) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ 1 * (X * Nn) := mul_le_mul_of_nonneg_right (by exact_mod_cast hle1)
            (mul_nonneg hX hN0)
        _ = X * Nn := one_mul _
    have hB : ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => ¬ 𝓚 = ∅), f 𝓚 ≤ Y * (X * n) := by
      calc ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => ¬ 𝓚 = ∅), f 𝓚
          ≤ ∑ _𝓚 ∈ 𝒦.filter (fun 𝓚 => ¬ 𝓚 = ∅), X * n := sum_le_sum fun 𝓚 h𝓚 =>
            term_strict hU hn g j 𝓡 𝓚 hR (nonempty_iff_ne_empty.2 (mem_filter.1 h𝓚).2) t hk ht0'
              e (fun 𝓢 hW hRS => heP 𝓚 𝓢 (mem_filter.1 (mem_filter.1 h𝓚).1).2.2 hW hRS)
        _ = ((𝒦.filter (fun 𝓚 => ¬ 𝓚 = ∅)).card : ℝ) * (X * n) := by
            rw [sum_const, nsmul_eq_mul]
        _ ≤ (𝒦.card : ℝ) * (X * n) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_le _ _) (mul_nonneg hX hn0)
        _ ≤ Y * (X * n) := mul_le_mul_of_nonneg_right h𝒦 (mul_nonneg hX hn0)
    calc ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * n ^ (∑ i ∈ range k, t i) * Nn
        ≤ (∑ 𝓚 ∈ 𝒦, ((setK U k g j 𝓡 𝓚 t).card : ℝ)) * n ^ (∑ i ∈ range k, t i) * Nn :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 hS0) hN0
      _ = ∑ 𝓚 ∈ 𝒦, f 𝓚 := by rw [sum_mul, sum_mul]
      _ = ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => 𝓚 = ∅), f 𝓚 +
            ∑ 𝓚 ∈ 𝒦.filter (fun 𝓚 => ¬ 𝓚 = ∅), f 𝓚 := hsplit.symm
      _ ≤ X * Nn + Y * (X * n) := add_le_add hA hB
      _ ≤ X * (2 ^ M * Nn + Y * n) := by
          have := mul_le_mul_of_nonneg_left hM1 (mul_nonneg hX hN0)
          nlinarith

set_option maxHeartbeats 400000 in
/-- **Lemma 6.2, the combined count**: under `(|𝓑| + 1)^{2g} ≤ N^β`, `0 ≤ β ≤ 1`. -/
theorem setP_final (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j M : ℕ)
    (𝓑 : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hX₀ : 0 < k → ∀ u ∈ X₀, u ∉ U 1) (β : ℝ) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hB : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β)
    (𝓡 : Finset (Finset V)) (hR : 𝓡.Nonempty)
    (P : Finset (Finset V) → Prop) (t : ℕ → ℕ) (e : ℕ)
    (heP : ∀ 𝓚 𝓢, P 𝓚 → Wit g j 𝓢 𝓚 → 𝓡 ⊆ 𝓢 → j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ e) :
    ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      (2 ^ M + 1) * ((U k).card : ℝ) ^ β *
        (cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by
  set X := cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i with hXdef
  have hX : 0 ≤ X := cstX_nonneg g k e U t
  have h1 := setP_raw1 hU hn g j 𝓑 𝓡 hR P t e heP
  have h2 := setP_raw2 hU hn g j M 𝓑 X₀ hAb hX₀ 𝓡 hR P t e heP
  set n : ℝ := ((U k).card : ℝ) with hndef
  set Nn : ℝ := (Fintype.card V : ℝ) with hNdef
  set Y : ℝ := ((𝓑.card : ℝ) + 1) ^ g
  set L := ((setP U k g j 𝓑 𝓡 P t).card : ℝ) * n ^ (∑ i ∈ range k, t i)
  have hn1 : 1 ≤ n := by rw [hndef]; exact_mod_cast hn
  have hnN : n ≤ Nn := by rw [hndef, hNdef]; exact_mod_cast card_le_univ (U k)
  have hY0 : 0 ≤ Y := by positivity
  have hY2 : Y ^ 2 ≤ Nn ^ β := by
    have : Y ^ 2 = ((𝓑.card : ℝ) + 1) ^ (2 * g) := by rw [← pow_mul, mul_comm]
    rw [this]; exact hB
  have hnb : 1 ≤ n ^ β := Real.one_le_rpow hn1 hβ0
  have hM0 : (0 : ℝ) ≤ 2 ^ M := by positivity
  by_cases hsq : Nn ≤ n ^ 2
  · have hYn : Y ≤ n ^ β := by
      have h3 : Nn ^ β ≤ (n ^ 2) ^ β := Real.rpow_le_rpow (by linarith) hsq hβ0
      have h4 : (n ^ 2) ^ β = (n ^ β) ^ 2 := by
        rw [sq, sq, Real.mul_rpow (by linarith) (by linarith)]
      have h5 : Y ^ 2 ≤ (n ^ β) ^ 2 := hY2.trans (h3.trans h4.le)
      exact (pow_le_pow_iff_left₀ hY0 (by linarith) two_ne_zero).1 h5
    calc L ≤ Y * X := h1
      _ ≤ n ^ β * X := mul_le_mul_of_nonneg_right hYn hX
      _ ≤ (2 ^ M + 1) * n ^ β * X := by
          have := mul_nonneg hM0 (mul_nonneg (by linarith : (0 : ℝ) ≤ n ^ β) hX)
          nlinarith
  · push Not at hsq
    have hk : 0 < k := by
      rcases Nat.eq_zero_or_pos k with h0 | h0
      · exfalso
        subst h0
        have hnN' : n = Nn := by
          change ((U 0).card : ℝ) = (Fintype.card V : ℝ)
          rw [hU.1, card_univ]
        have : n * 1 ≤ n * n := mul_le_mul_of_nonneg_left hn1 (by linarith)
        rw [sq] at hsq
        linarith
      · exact h0
    have hNpos : 0 < Nn := by linarith
    have hYN : Y ^ 2 ≤ Nn := hY2.trans (by
      calc Nn ^ β ≤ Nn ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hβ1
        _ = Nn := Real.rpow_one Nn)
    have hYn : Y * n ≤ Nn := by
      have : (Y * n) ^ 2 ≤ Nn ^ 2 := by
        rw [mul_pow, sq Nn]
        exact mul_le_mul hYN hsq.le (by positivity) (by linarith)
      exact (pow_le_pow_iff_left₀ (by positivity) (by linarith) two_ne_zero).1 this
    have h2' := h2 hk
    have h' : L * Nn ≤ ((2 ^ M + 1) * X) * Nn := by
      calc L * Nn ≤ X * (2 ^ M * Nn + Y * n) := h2'
        _ ≤ X * (2 ^ M * Nn + Nn) := mul_le_mul_of_nonneg_left (by linarith) hX
        _ = ((2 ^ M + 1) * X) * Nn := by ring
    have h'' := le_of_mul_le_mul_right h' hNpos
    calc L ≤ (2 ^ M + 1) * X := h''
      _ ≤ (2 ^ M + 1) * n ^ β * X := by
          have := mul_nonneg (by linarith : (0 : ℝ) ≤ 2 ^ M + 1) hX
          nlinarith

end KSSS
