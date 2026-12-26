/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.LevelCount2
public import KSSS.Ab2

/-!
# Well-spread families (Definition 6.1) and the per-`𝓚` counts of Lemma 6.2

* `card_level_gen`: the counting engine of `card_level_le` for an arbitrary fixed vertex set `A`
  and an arbitrary prefix profile `t` (the bounds (6.1)–(6.3) and their strict variant).
* `IsWellSpread`: Definition 6.1 (`WS0`–`WS4`); `IsAbsConfig`: the family `𝔉_j^𝓑` of Lemma 6.2.
* `card_setK_le` / `card_setK_strict`: for a fixed set `𝓚` of added triangles, the configurations
  `𝓢 ⊇ 𝓡` such that `𝓢 ∪ 𝓚` is an Erdős `(j + |𝓚|)`-configuration, with level profile `t`, number
  at most `c · n^{j + |𝓚| − v(𝓚 ∪ 𝓡) − Σ t} Π |U_i|^{t_i}` (bound (6.2)); if `𝓚 ≠ ∅` and `t₀ > 0`
  this improves by the factor `n/N` (Case 3 of the proof).
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- The per-configuration estimate for an arbitrary vertex set `W` with prefix bounds `t`. -/
theorem prod_level_gen (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (W : Finset V) (t : ℕ → ℕ)
    (hpre : ∀ i < k, (W.filter (fun w => levV U k w ≤ i)).card ≤ ∑ l ∈ range (i + 1), t l) :
    (∏ w ∈ W, ((U (levV U k w)).card : ℝ)) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ ((U k).card : ℝ) ^ W.card * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  set a : ℕ → ℝ := fun i => ((U (min i k)).card : ℝ)
  have ha : ∀ i, 0 < a i := fun i => by
    have := card_le_card (hU.anti (min_le_right i k) le_rfl)
    simp only [a]; exact_mod_cast (show 0 < (U (min i k)).card by omega)
  have hak : ∀ i ≤ k, a i = ((U i).card : ℝ) := fun i hi => by simp [a, min_eq_left hi]
  set v : ℕ → ℕ := fun i => (W.filter (fun w => levV U k w = i)).card
  have hmono : ∀ i < k, a (i + 1) ≤ a i := by
    intro i hi
    rw [hak _ hi, hak _ hi.le]
    exact_mod_cast card_le_card (hU.2 i hi)
  have hpre' : ∀ i < k, ∑ l ∈ range (i + 1), v l ≤ ∑ l ∈ range (i + 1), t l := by
    intro i hi
    have h1 := hpre i hi
    rw [card_filter_le_eq_sum] at h1
    exact h1
  have hab := abel_mul a k ha hmono v t hpre'
  have hmaps : ∀ w ∈ W, levV U k w ∈ range (k + 1) := fun w _ =>
    mem_range.2 (by have := levV_le (U := U) (k := k) w; omega)
  have hprod : ∏ i ∈ range (k + 1), a i ^ v i = ∏ w ∈ W, ((U (levV U k w)).card : ℝ) := by
    rw [← prod_fiberwise_of_maps_to hmaps]
    refine prod_congr rfl fun i hi => ?_
    rw [prod_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], prod_const]
    rw [hak i (by have := mem_range.1 hi; omega)]
  have hsum : ∑ i ∈ range (k + 1), v i = W.card := (card_eq_sum_card_fiberwise hmaps).symm
  have hprodt : ∏ i ∈ range k, a i ^ t i = ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    prod_congr rfl fun i hi => by rw [hak i (mem_range.1 hi).le]
  rw [hprod, hsum, hprodt, hak k le_rfl] at hab
  exact hab

set_option maxHeartbeats 400000 in
/-- **The counting engine.** Erdős `J`-configurations containing a fixed vertex set `A`, whose new
vertices satisfy the prefix bounds `t`, number at most
`2^{C(J,3)} (k+1)^J n^{J − |A| − Σ t} Π_{i<k} |U_i|^{t_i}`. -/
theorem card_level_gen (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (J : ℕ) (A : Finset V)
    (s : Finset (Finset (Finset V))) (hs : ∀ 𝓔 ∈ s, IsErdos J 𝓔 ∧ A ⊆ vset 𝓔) (t : ℕ → ℕ)
    (hpre : ∀ 𝓔 ∈ s, ∀ i < k, ((vset 𝓔 \ A).filter (fun w => levV U k w ≤ i)).card ≤
      ∑ l ∈ range (i + 1), t l) :
    (s.card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J * ((U k).card : ℝ) ^ (J - A.card) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  classical
  set n : ℝ := ((U k).card : ℝ)
  set m := J - A.card
  set B : ℝ := n ^ m * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i
  set x : V → ℝ := fun w => 1 / ((U (levV U k w)).card : ℝ)
  have hUpos : ∀ w, (0 : ℝ) < ((U (levV U k w)).card : ℝ) := fun w => by
    exact_mod_cast card_pos.2 ⟨w, mem_U_levV hU w⟩
  have hx0 : ∀ w, 0 ≤ x w := fun w => (div_pos one_pos (hUpos w)).le
  set Wf : Finset (Finset V) → Finset V := fun 𝓔 => vset 𝓔 \ A
  have hWcard : ∀ 𝓔 ∈ s, (Wf 𝓔).card = m := by
    intro 𝓔 h𝓔
    obtain ⟨hE, hA⟩ := hs 𝓔 h𝓔
    simp only [Wf, m]
    rw [card_sdiff_of_subset hA, hE.2.2.2.1]
  have hstep1 : ∀ 𝓔 ∈ s, n ^ (∑ i ∈ range k, t i) ≤ B * ∏ w ∈ Wf 𝓔, x w := by
    intro 𝓔 h𝓔
    have h := prod_level_gen hU hn (Wf 𝓔) t (hpre 𝓔 h𝓔)
    have hP : 0 < ∏ w ∈ Wf 𝓔, ((U (levV U k w)).card : ℝ) := prod_pos fun w _ => hUpos w
    have hx : ∏ w ∈ Wf 𝓔, x w = 1 / ∏ w ∈ Wf 𝓔, ((U (levV U k w)).card : ℝ) := by
      simp only [x]; rw [prod_div_distrib, prod_const_one]
    rw [hx, mul_one_div, le_div_iff₀ hP, mul_comm]
    rw [hWcard 𝓔 h𝓔] at h
    exact h
  have hstep2 : (s.card : ℝ) * n ^ (∑ i ∈ range k, t i) ≤ B * ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hstep1
  have hstep3 : ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w ≤
      2 ^ (J.choose 3) * ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w := by
    rw [sum_comp (fun W => ∏ w ∈ W, x w) Wf, mul_sum]
    refine le_trans (sum_le_sum fun W hW => ?_) (sum_le_sum_of_subset_of_nonneg ?_ fun W _ _ =>
      mul_nonneg (by positivity) (prod_nonneg fun w _ => hx0 w))
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun w _ => hx0 w)
      obtain ⟨𝓔₀, h𝓔₀, rfl⟩ := mem_image.1 hW
      obtain ⟨hE₀, hA₀⟩ := hs 𝓔₀ h𝓔₀
      have hfib : s.filter (fun 𝓔 => Wf 𝓔 = Wf 𝓔₀) ⊆
          s.filter (fun 𝓔 => vset 𝓔 = vset 𝓔₀) := by
        intro 𝓔 h𝓔
        obtain ⟨h1, h2⟩ := mem_filter.1 h𝓔
        obtain ⟨-, hA⟩ := hs 𝓔 h1
        refine mem_filter.2 ⟨h1, ?_⟩
        rw [← union_sdiff_of_subset hA, ← union_sdiff_of_subset hA₀]
        exact congrArg (A ∪ ·) h2
      have := (card_le_card hfib).trans (card_fiber_le s
        (fun 𝓔 h => (hs 𝓔 h).1) (vset 𝓔₀) hE₀.2.2.2.1)
      exact_mod_cast this
    · intro W hW
      obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
      exact mem_powersetCard.2 ⟨subset_univ _, hWcard 𝓔 h𝓔⟩
  have hstep4 : ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w ≤ ((k : ℝ) + 1) ^ J := by
    refine (sum_powersetCard_prod_le x hx0 m).trans ?_
    have h1 := sum_inv_level_le hU
    have h0 : 0 ≤ ∑ w, x w := sum_nonneg fun w _ => hx0 w
    calc (∑ w, x w) ^ m ≤ ((k : ℝ) + 1) ^ m := pow_le_pow_left₀ h0 h1 m
      _ ≤ ((k : ℝ) + 1) ^ J := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
  calc (s.card : ℝ) * n ^ (∑ i ∈ range k, t i) ≤ B * ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w := hstep2
    _ ≤ B * (2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J) :=
        mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep4
          (by positivity))) hB
    _ = 2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J * n ^ m * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
        simp only [B]; ring

/-! ### Definition 6.1 and the family `𝔉_j^𝓑` -/

open Classical in
/-- **Definition 6.1** (`(y, z)`-well-spread, with respect to the vortex `U₀ ⊇ ⋯ ⊇ U_k`,
`n = |U_k|`), for a family `𝔉` of sets of `j − 2` triangles. The bounds of WS1, WS2, WS4 are stated
multiplied by `n^{t₀ + ⋯ + t_{k−1}}`. -/
def IsWellSpread (U : ℕ → Finset V) (k j : ℕ) (y z : ℝ) (𝔉 : Finset (Finset (Finset V))) : Prop :=
  (∀ 𝓢 ∈ 𝔉, 𝓢.card + 2 = j ∧ IsTriSys 𝓢 ∧ IsLinear 𝓢) ∧
  (∀ 𝓡 : Finset (Finset V), 𝓡.Nonempty → ∀ t : ℕ → ℕ,
    ((𝔉.filter (fun 𝓢 => 𝓡 ⊆ 𝓢 ∧
        ∀ i < k, ((𝓢 \ 𝓡).filter (fun T => lev U k T = i)).card = t i)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      z * ((U k).card : ℝ) ^ (j - vj j 𝓡) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) ∧
  (∀ T T' : Finset V, ∀ t : ℕ → ℕ,
    (((𝔉 ×ˢ 𝔉).filter (fun p => p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧
        ∀ i < k, ((p.1 \ {T}).filter (fun T'' => lev U k T'' = i)).card = t i)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      z * ((U k).card : ℝ) ^ (j - 4) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) ∧
  (j = 4 → ∀ T e : Finset V, e.card = 2 → ¬ e ⊆ T →
    ((𝔉.filter (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, lev U k T' = k ∧ e ⊆ T')).card : ℝ) ≤ z) ∧
  (∀ T : Finset V, ∀ t : ℕ → ℕ,
    ((𝔉.filter (fun 𝓢 => T ∈ 𝓢 ∧
        ∀ i < k, ((𝓢 \ {T}).filter (fun T' => lev U k T' = i)).card = t i)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      y * ((U k).card : ℝ) ^ (j - 3) * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i)

/-- `𝓢 ∈ 𝔉_j^𝓑` (Lemma 6.2): `j − 2` triangles which, together with `j' − j` further triangles of
`𝓑`, form an Erdős `j'`-configuration for some `j' ≤ g`. -/
def IsAbsConfig (g j : ℕ) (𝓑 𝓢 : Finset (Finset V)) : Prop :=
  𝓢.card + 2 = j ∧ ∃ 𝓚 ⊆ 𝓑, Disjoint 𝓚 𝓢 ∧ j + 𝓚.card ≤ g ∧ IsErdos (j + 𝓚.card) (𝓢 ∪ 𝓚)

/-- `𝓚` witnesses `𝓢 ∈ 𝔉_j^𝓑`. -/
def Wit (g j : ℕ) (𝓢 𝓚 : Finset (Finset V)) : Prop :=
  Disjoint 𝓚 𝓢 ∧ j + 𝓚.card ≤ g ∧ IsErdos (j + 𝓚.card) (𝓢 ∪ 𝓚)

/-- The number of triangles of `𝓢 ∖ 𝓡` at level `i`. -/
def prof (U : ℕ → Finset V) (k : ℕ) (𝓡 𝓢 : Finset (Finset V)) (i : ℕ) : ℕ :=
  ((𝓢 \ 𝓡).filter (fun T => lev U k T = i)).card

open Classical in
/-- The configurations `𝓢 ⊇ 𝓡` with level profile `t` witnessed by a fixed `𝓚`. -/
noncomputable def setK (U : ℕ → Finset V) (k g j : ℕ) (𝓡 𝓚 : Finset (Finset V)) (t : ℕ → ℕ) :
    Finset (Finset (Finset V)) :=
  univ.filter (fun 𝓢 => Wit g j 𝓢 𝓚 ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i)

/-- The constant `2^{C(g,3)} (k+1)^g`. -/
noncomputable def cst (g k : ℕ) : ℝ := 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g

theorem cst_pos (g k : ℕ) : 0 < cst g k := by unfold cst; positivity

theorem cst_mono {g k J : ℕ} (hJ : J ≤ g) :
    (2 : ℝ) ^ (J.choose 3) * ((k : ℝ) + 1) ^ J ≤ cst g k := by
  unfold cst
  have h1 : (2 : ℝ) ^ (J.choose 3) ≤ 2 ^ (g.choose 3) :=
    pow_le_pow_right₀ (by norm_num) (Nat.choose_le_choose 3 hJ)
  have h2 : ((k : ℝ) + 1) ^ J ≤ ((k : ℝ) + 1) ^ g :=
    pow_le_pow_right₀ (by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k; linarith) hJ
  exact mul_le_mul h1 h2 (by positivity) (by positivity)

theorem mem_setK {g j : ℕ} {𝓡 𝓚 𝓢 : Finset (Finset V)} {t : ℕ → ℕ} :
    𝓢 ∈ setK U k g j 𝓡 𝓚 t ↔ Wit g j 𝓢 𝓚 ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i := by
  unfold setK; simp only [mem_filter, mem_univ, true_and]

omit [Fintype V] [DecidableEq V] in
theorem cstX_nonneg (g k e : ℕ) (U : ℕ → Finset V) (t : ℕ → ℕ) :
    0 ≤ cst g k * ((U k).card : ℝ) ^ e * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
  mul_nonneg (mul_nonneg (cst_pos g k).le (pow_nonneg (Nat.cast_nonneg _) _))
    (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)

/-- The triangles of `𝓔` meeting the new vertices of level `≤ i` are new triangles of level `≤ i`. -/
theorem touch_subset (𝓔 𝓠 : Finset (Finset V)) (A : Finset V) (hA : vset 𝓠 ⊆ A) (i : ℕ) :
    𝓔.filter (fun T => ∃ v ∈ (vset 𝓔 \ A).filter (fun w => levV U k w ≤ i), v ∈ T) ⊆
      (𝓔 \ 𝓠).filter (fun T => lev U k T ≤ i) := by
  intro T hT
  obtain ⟨hTE, w, hw, hwT⟩ := mem_filter.1 hT
  obtain ⟨hwW, hwi⟩ := mem_filter.1 hw
  have hTQ : T ∉ 𝓠 := fun h => (mem_sdiff.1 hwW).2 (hA (subset_vset h hwT))
  exact mem_filter.2 ⟨mem_sdiff.2 ⟨hTE, hTQ⟩, (lev_le_levV hwT).trans hwi⟩

omit [Fintype V] in
theorem sdiff_union_eq {𝓢 𝓚 𝓡 : Finset (Finset V)} (hd : Disjoint 𝓚 𝓢) :
    (𝓢 ∪ 𝓚) \ (𝓚 ∪ 𝓡) = 𝓢 \ 𝓡 := by
  ext T
  simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact ⟨h1, fun h => h2 (Or.inr h)⟩
    · exact absurd (Or.inl h1) h2
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inl h1, fun h => h.elim (fun h' => disjoint_left.1 hd h' h1) h2⟩

omit [Fintype V] in
/-- The profile of `𝓔 = 𝓢 ∪ 𝓚` relative to `𝓠 = 𝓚 ∪ 𝓡`, summed up to level `i`. -/
theorem card_lev_le_eq {𝓢 𝓚 𝓡 : Finset (Finset V)} (hd : Disjoint 𝓚 𝓢) (t : ℕ → ℕ)
    (hprof : ∀ i < k, prof U k 𝓡 𝓢 i = t i) {i : ℕ} (hi : i < k) :
    (((𝓢 ∪ 𝓚) \ (𝓚 ∪ 𝓡)).filter (fun T => lev U k T ≤ i)).card = ∑ l ∈ range (i + 1), t l := by
  rw [card_filter_le_eq_sum, sdiff_union_eq hd]
  exact sum_congr rfl fun l hl => hprof l (by have := mem_range.1 hl; omega)

set_option maxHeartbeats 400000 in
/-- **Bound (6.2)** for a fixed `𝓚`. -/
theorem card_setK_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j : ℕ)
    (𝓡 𝓚 : Finset (Finset V)) (hR : 𝓡.Nonempty) (t : ℕ → ℕ) :
    ((setK U k g j 𝓡 𝓚 t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      cst g k * ((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  classical
  rcases (setK U k g j 𝓡 𝓚 t).eq_empty_or_nonempty with h0 | ⟨𝓢₀, h𝓢₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]
    exact cstX_nonneg g k _ U t
  have hmem : ∀ 𝓢 ∈ setK U k g j 𝓡 𝓚 t, Wit g j 𝓢 𝓚 ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i :=
    fun 𝓢 h => mem_setK.1 h
  have hJg : j + 𝓚.card ≤ g := (hmem 𝓢₀ h𝓢₀).1.2.1
  clear h𝓢₀
  generalize setK U k g j 𝓡 𝓚 t = s at hmem ⊢
  have hinj : Set.InjOn (fun 𝓢 => 𝓢 ∪ 𝓚) s := by
    intro a ha b hb hab
    have hda := (hmem a ha).1.1
    have hdb := (hmem b hb).1.1
    rw [← union_sdiff_cancel_right hda.symm, ← union_sdiff_cancel_right hdb.symm]
    exact congrArg (· \ 𝓚) hab
  set s' := s.image (fun 𝓢 => 𝓢 ∪ 𝓚)
  have hcard : s'.card = s.card := card_image_of_injOn hinj
  have hQsub : ∀ 𝓢 ∈ s, 𝓚 ∪ 𝓡 ⊆ 𝓢 ∪ 𝓚 := fun 𝓢 h𝓢 =>
    union_subset subset_union_right ((hmem 𝓢 h𝓢).2.1.trans subset_union_left)
  have hs' : ∀ 𝓔 ∈ s', IsErdos (j + 𝓚.card) 𝓔 ∧ vset (𝓚 ∪ 𝓡) ⊆ vset 𝓔 := by
    intro 𝓔 h𝓔
    obtain ⟨𝓢, h𝓢, rfl⟩ := mem_image.1 h𝓔
    exact ⟨(hmem 𝓢 h𝓢).1.2.2, vset_mono (hQsub 𝓢 h𝓢)⟩
  have hpre : ∀ 𝓔 ∈ s', ∀ i < k, ((vset 𝓔 \ vset (𝓚 ∪ 𝓡)).filter
      (fun w => levV U k w ≤ i)).card ≤ ∑ l ∈ range (i + 1), t l := by
    intro 𝓔 h𝓔 i hi
    obtain ⟨𝓢, h𝓢, rfl⟩ := mem_image.1 h𝓔
    obtain ⟨⟨hd, -, hE⟩, -, hprof⟩ := hmem 𝓢 h𝓢
    have hQne : (𝓚 ∪ 𝓡).Nonempty := hR.mono subset_union_right
    have h1 := prefix_le hU hE (hQsub 𝓢 h𝓢) hQne i
    rw [card_lev_le_eq hd t hprof hi] at h1
    exact h1
  have h := card_level_gen hU hn (j + 𝓚.card) (vset (𝓚 ∪ 𝓡)) s' hs' t hpre
  rw [hcard] at h
  refine h.trans ?_
  have hc := cst_mono (k := k) hJg
  have h3 : (0 : ℝ) ≤ ((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
      ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
  calc (2 : ℝ) ^ ((j + 𝓚.card).choose 3) * ((k : ℝ) + 1) ^ (j + 𝓚.card) *
        ((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
          ∏ i ∈ range k, ((U i).card : ℝ) ^ t i
      = ((2 : ℝ) ^ ((j + 𝓚.card).choose 3) * ((k : ℝ) + 1) ^ (j + 𝓚.card)) *
        (((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
          ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := by ring
    _ ≤ cst g k * (((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
          ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) := mul_le_mul_of_nonneg_right hc h3
    _ = _ := by ring

set_option maxHeartbeats 400000 in
/-- **Case 3 of the proof of Lemma 6.2**: for `𝓚 ≠ ∅` and `t₀ > 0` the prefix bounds are strict,
which saves a factor `n/N` (stated multiplied by `N = |V|`). -/
theorem card_setK_strict (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (g j : ℕ)
    (𝓡 𝓚 : Finset (Finset V)) (hR : 𝓡.Nonempty) (hK : 𝓚.Nonempty) (t : ℕ → ℕ) (hk : 0 < k)
    (ht0 : 0 < t 0) :
    ((setK U k g j 𝓡 𝓚 t).card : ℝ) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) *
        (Fintype.card V : ℝ) ≤
      cst g k * ((U k).card : ℝ) ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) *
        (∏ i ∈ range k, ((U i).card : ℝ) ^ t i) * ((U k).card : ℝ) := by
  classical
  rcases (setK U k g j 𝓡 𝓚 t).eq_empty_or_nonempty with h0 | ⟨𝓢₀, h𝓢₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul, zero_mul]
    exact mul_nonneg (cstX_nonneg g k _ U t) (Nat.cast_nonneg _)
  have hmem : ∀ 𝓢 ∈ setK U k g j 𝓡 𝓚 t, Wit g j 𝓢 𝓚 ∧ 𝓡 ⊆ 𝓢 ∧ ∀ i < k, prof U k 𝓡 𝓢 i = t i :=
    fun 𝓢 h => mem_setK.1 h
  have hJg : j + 𝓚.card ≤ g := (hmem 𝓢₀ h𝓢₀).1.2.1
  clear h𝓢₀
  generalize setK U k g j 𝓡 𝓚 t = s at hmem ⊢
  have hinj : Set.InjOn (fun 𝓢 => 𝓢 ∪ 𝓚) s := by
    intro a ha b hb hab
    have hda := (hmem a ha).1.1
    have hdb := (hmem b hb).1.1
    rw [← union_sdiff_cancel_right hda.symm, ← union_sdiff_cancel_right hdb.symm]
    exact congrArg (· \ 𝓚) hab
  set s' := s.image (fun 𝓢 => 𝓢 ∪ 𝓚)
  have hcard : s'.card = s.card := card_image_of_injOn hinj
  have hQsub : ∀ 𝓢 ∈ s, 𝓚 ∪ 𝓡 ⊆ 𝓢 ∪ 𝓚 := fun 𝓢 h𝓢 =>
    union_subset subset_union_right ((hmem 𝓢 h𝓢).2.1.trans subset_union_left)
  have hs' : ∀ 𝓔 ∈ s', IsErdos (j + 𝓚.card) 𝓔 ∧ vset (𝓚 ∪ 𝓡) ⊆ vset 𝓔 := by
    intro 𝓔 h𝓔
    obtain ⟨𝓢, h𝓢, rfl⟩ := mem_image.1 h𝓔
    exact ⟨(hmem 𝓢 h𝓢).1.2.2, vset_mono (hQsub 𝓢 h𝓢)⟩
  -- the shifted profile
  set t' : ℕ → ℕ := fun i => if i = 0 then t 0 - 1 else t i with ht'
  have e0 : t' 0 = t 0 - 1 := by simp [ht']
  have es : ∀ l, t' (l + 1) = t (l + 1) := fun l => by simp [ht']
  have hshift : ∀ i, ∑ l ∈ range (i + 1), t' l + 1 = ∑ l ∈ range (i + 1), t l := by
    intro i
    rw [sum_range_succ', sum_range_succ' t]
    simp only [es, e0]
    omega
  have hpre : ∀ 𝓔 ∈ s', ∀ i < k, ((vset 𝓔 \ vset (𝓚 ∪ 𝓡)).filter
      (fun w => levV U k w ≤ i)).card ≤ ∑ l ∈ range (i + 1), t' l := by
    intro 𝓔 h𝓔 i hi
    obtain ⟨𝓢, h𝓢, rfl⟩ := mem_image.1 h𝓔
    obtain ⟨⟨hd, -, hE⟩, hRS, hprof⟩ := hmem 𝓢 h𝓢
    have hsh := hshift i
    have hT := card_lev_le_eq hd t hprof hi
    set Wi := (vset (𝓢 ∪ 𝓚) \ vset (𝓚 ∪ 𝓡)).filter (fun w => levV U k w ≤ i)
    by_cases hW0 : Wi.card = 0
    · omega
    · have hdKR : Disjoint 𝓚 𝓡 := disjoint_of_subset_right hRS hd
      have hQc : 2 ≤ (𝓚 ∪ 𝓡).card := by
        rw [card_union_of_disjoint hdKR]
        have := card_pos.2 hK; have := card_pos.2 hR; omega
      have hQv := hE.card_vset_ge (hQsub 𝓢 h𝓢) (by omega)
      have hWsub : Wi ⊆ vset (𝓢 ∪ 𝓚) := (filter_subset _ _).trans sdiff_subset
      have hWc : Wi.card + 4 ≤ j + 𝓚.card := by
        have h1 : Wi.card ≤ (vset (𝓢 ∪ 𝓚) \ vset (𝓚 ∪ 𝓡)).card := card_le_card (filter_subset _ _)
        rw [card_sdiff_of_subset (vset_mono (hQsub 𝓢 h𝓢)), hE.2.2.2.1] at h1
        have := card_le_card (vset_mono (hQsub 𝓢 h𝓢))
        rw [hE.2.2.2.1] at this
        omega
      have h1 := hE.card_touch hWsub (by omega) hWc
      have h2 : ((𝓢 ∪ 𝓚).filter (fun T => ∃ v ∈ Wi, v ∈ T)).card ≤
          (((𝓢 ∪ 𝓚) \ (𝓚 ∪ 𝓡)).filter (fun T => lev U k T ≤ i)).card :=
        card_le_card (touch_subset (U := U) (k := k) (𝓢 ∪ 𝓚) (𝓚 ∪ 𝓡) (vset (𝓚 ∪ 𝓡))
          Subset.rfl i)
      rw [hT] at h2
      omega
  have h := card_level_gen hU hn (j + 𝓚.card) (vset (𝓚 ∪ 𝓡)) s' hs' t' hpre
  rw [hcard] at h
  -- arithmetic
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have hsum : ∑ i ∈ range (k' + 1), t i = ∑ i ∈ range (k' + 1), t' i + 1 := by
    rw [sum_range_succ', sum_range_succ' t']
    simp only [es, e0]
    omega
  have hN : ((U 0).card : ℝ) = (Fintype.card V : ℝ) := by rw [hU.1, card_univ]
  have hprod : ∏ i ∈ range (k' + 1), ((U i).card : ℝ) ^ t i =
      (∏ i ∈ range (k' + 1), ((U i).card : ℝ) ^ t' i) * (Fintype.card V : ℝ) := by
    rw [prod_range_succ', prod_range_succ' (fun i => ((U i).card : ℝ) ^ t' i)]
    simp only [es, e0]
    have h0 : t 0 = t 0 - 1 + 1 := by omega
    rw [← hN]
    conv_lhs => rw [h0]
    rw [pow_succ _ (t 0 - 1)]
    ring
  have hc := cst_mono (k := k' + 1) hJg
  set n : ℝ := ((U (k' + 1)).card : ℝ)
  set P' := ∏ i ∈ range (k' + 1), ((U i).card : ℝ) ^ t' i
  set Nn : ℝ := (Fintype.card V : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hN0 : 0 ≤ Nn := Nat.cast_nonneg _
  have hP0 : 0 ≤ P' := prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _
  have hm0 : 0 ≤ n ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) := pow_nonneg hn0 _
  have key : (s.card : ℝ) * n ^ (∑ i ∈ range (k' + 1), t' i + 1) * Nn ≤
      cst g (k' + 1) * n ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) * (P' * Nn) * n := by
   rw [pow_succ n]
   calc (s.card : ℝ) * (n ^ (∑ i ∈ range (k' + 1), t' i) * n) * Nn
      = ((s.card : ℝ) * n ^ (∑ i ∈ range (k' + 1), t' i)) * (n * Nn) := by ring
    _ ≤ ((2 : ℝ) ^ ((j + 𝓚.card).choose 3) * ((((k' + 1 : ℕ) : ℝ)) + 1) ^ (j + 𝓚.card) *
          n ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) * P') * (n * Nn) :=
        mul_le_mul_of_nonneg_right h (mul_nonneg hn0 hN0)
    _ ≤ (cst g (k' + 1) * n ^ (j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card) * P') * (n * Nn) := by
        refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hn0 hN0)
        refine mul_le_mul_of_nonneg_right ?_ hP0
        exact mul_le_mul_of_nonneg_right hc hm0
    _ = _ := by ring
  rw [← hsum, ← hprod] at key
  exact key

/-! ### The exponents -/

omit [Fintype V] in
/-- **(6.1)**: `j + |𝓚| − v(𝓚 ∪ 𝓡) ≤ j − v^j(𝓡)`. -/
theorem exp_le_vj {j : ℕ} {𝓢 𝓚 𝓡 : Finset (Finset V)} (hd : Disjoint 𝓚 𝓢)
    (hE : IsErdos (j + 𝓚.card) (𝓢 ∪ 𝓚)) (hRS : 𝓡 ⊆ 𝓢) (hR : 𝓡.Nonempty) :
    j + 𝓚.card - (vset (𝓚 ∪ 𝓡)).card ≤ j - vj j 𝓡 := by
  have hQsub : 𝓚 ∪ 𝓡 ⊆ 𝓢 ∪ 𝓚 := union_subset subset_union_right (hRS.trans subset_union_left)
  have hdKR : Disjoint 𝓚 𝓡 := disjoint_of_subset_right hRS hd
  have hQc : (𝓚 ∪ 𝓡).card = 𝓚.card + 𝓡.card := card_union_of_disjoint hdKR
  have hEc : (𝓢 ∪ 𝓚).card = 𝓢.card + 𝓚.card := by
    rw [union_comm, card_union_of_disjoint hd, add_comm]
  have hc := hE.2.2.1
  have hRle := card_le_card hRS
  have hR1 := card_pos.2 hR
  unfold vj
  split_ifs with hcase
  · have := hE.card_vset_ge hQsub (by omega)
    omega
  · push Not at hcase
    have := hE.2.2.2.2 _ hQsub (by omega) (by omega)
    omega

omit [Fintype V] in
/-- **(6.4)**: for `𝓡 = {T}` and `𝓚 ≠ ∅`, `j + |𝓚| − v(𝓚 ∪ {T}) ≤ j − 4`. -/
theorem exp_le_four {j : ℕ} {𝓢 𝓚 : Finset (Finset V)} {T : Finset V} (hd : Disjoint 𝓚 𝓢)
    (hE : IsErdos (j + 𝓚.card) (𝓢 ∪ 𝓚)) (hT : T ∈ 𝓢) (hK : 𝓚.Nonempty) (hj : 4 ≤ j) :
    j + 𝓚.card - (vset (𝓚 ∪ {T})).card ≤ j - 4 := by
  have hQsub : 𝓚 ∪ {T} ⊆ 𝓢 ∪ 𝓚 :=
    union_subset subset_union_right (singleton_subset_iff.2 (mem_union_left _ hT))
  have hTK : T ∉ 𝓚 := fun h => disjoint_left.1 hd h hT
  have hQc : (𝓚 ∪ {T}).card = 𝓚.card + 1 := by
    rw [union_comm, ← insert_eq, card_insert_of_notMem hTK]
  have := hE.2.2.2.2 _ hQsub (by have := card_pos.2 hK; omega) (by omega)
  omega

end KSSS
