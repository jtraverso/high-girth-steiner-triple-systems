/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9InstA

/-!
# §9.2: the basic candidate count (iteration-typicality + Chernoff over `R`)

"By iteration-typicality and a Chernoff bound using the randomness of `R`, for each `i ≤ m` there
are `(1 + o(1)) n^{−2θ} p² q |U_{k+1}|` choices for a triangle `T_i ∈ 𝒜` consisting of `f_i` and two
edges of `R`." Only the lower bound is needed.

* `twoSucc S a b ω`: the number of `u ∈ S` whose two coins `a u, b u` both succeed;
* **`two_coin_lower`**: if the `2|S|` coordinates are distinct and each succeeds with probability
  `r`, then `Pr[twoSucc ≤ r²|S|/2] ≤ exp(−r³|S|/20)` (Bernstein, `pE_lower_tail`, with variance
  proxy `2r|S|`);
* `basicG A R f`: the triangles of `𝒜` made of `f` and two edges of `R` (the candidates before
  edge-intersections and forbidden configurations are removed);
* `twoSucc_le_basic`: with `S = extIn 𝒜 {f} U_{k+1}` and the coins of `{x,u}, {y,u}`,
  `twoSucc ≤ |basicG 𝒜 R f|`;
* **`basic_lower`**: `Pr_R[|basicG 𝒜 R f| ≤ r²|S|/2] ≤ exp(−r³|S|/20)` for an internal edge
  `f = {x, y}` (the size `|S| = (1 ± ξ)p²q|U_{k+1}|` is IG3, `extIn` of `IterTyp`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight

section TwoCoin

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]

/-- The number of `u ∈ S` whose two coins `a u`, `b u` both succeed. -/
noncomputable def twoSucc (S : Finset κ) (a b : κ → ι) (ω : ι → Bool) : ℝ :=
  ∑ u ∈ S, if ω (a u) = true ∧ ω (b u) = true then (1 : ℝ) else 0

/-- The `2|S|` coordinates `a u, b u` are pairwise distinct. -/
def PairDist (S : Finset κ) (a b : κ → ι) : Prop :=
  (∀ u ∈ S, ∀ u' ∈ S, a u = a u' → u = u') ∧ (∀ u ∈ S, ∀ u' ∈ S, b u = b u' → u = u') ∧
  ∀ u ∈ S, ∀ u' ∈ S, a u ≠ b u'

variable {S : Finset κ} {a b : κ → ι}

theorem twoSucc_update_eq {i : ι} (h : ∀ u ∈ S, a u ≠ i ∧ b u ≠ i) (ω : ι → Bool) (v : Bool) :
    twoSucc S a b (Function.update ω i v) = twoSucc S a b ω := by
  unfold twoSucc
  refine sum_congr rfl fun u hu => ?_
  rw [Function.update_of_ne (h u hu).1, Function.update_of_ne (h u hu).2]

theorem twoSucc_gap (hd : PairDist S a b) :
    CoordGap (twoSucc S a b) (fun i => if ∃ u ∈ S, a u = i ∨ b u = i then 1 else 0) := by
  intro i ω v w
  show |_| ≤ (if ∃ u ∈ S, a u = i ∨ b u = i then (1 : ℝ) else 0)
  by_cases h : ∃ u ∈ S, a u = i ∨ b u = i
  · rw [if_pos h]
    obtain ⟨u0, hu0, hi⟩ := h
    have hoth : ∀ u ∈ S.erase u0, a u ≠ i ∧ b u ≠ i := by
      intro u hu
      obtain ⟨hne, hu⟩ := mem_erase.1 hu
      rcases hi with rfl | rfl
      · exact ⟨fun h => hne (hd.1 u hu u0 hu0 h), fun h => hd.2.2 u0 hu0 u hu h.symm⟩
      · exact ⟨fun h => hd.2.2 u hu u0 hu0 h, fun h => hne (hd.2.1 u hu u0 hu0 h)⟩
    unfold twoSucc
    rw [← add_sum_erase S _ hu0, ← add_sum_erase S _ hu0]
    have hrest : ∀ z : Bool, ∑ u ∈ S.erase u0, (if Function.update ω i z (a u) = true ∧
        Function.update ω i z (b u) = true then (1 : ℝ) else 0) =
        ∑ u ∈ S.erase u0, (if ω (a u) = true ∧ ω (b u) = true then (1 : ℝ) else 0) := by
      intro z
      refine sum_congr rfl fun u hu => ?_
      rw [Function.update_of_ne (hoth u hu).1, Function.update_of_ne (hoth u hu).2]
    rw [hrest v, hrest w, add_sub_add_right_eq_sub, abs_le]
    constructor <;> split_ifs <;> norm_num
  · rw [if_neg h]
    push_neg at h
    rw [twoSucc_update_eq h, twoSucc_update_eq h, sub_self, abs_zero]

theorem twoSucc_rare : CoordRare (twoSucc S a b) (fun _ => ({true} : Finset Bool)) := by
  intro i ω v w hv hw
  have hv' : v = false := by cases v <;> simp_all
  have hw' : w = false := by cases w <;> simp_all
  rw [hv', hw']

/-- The probability that two distinct coins both succeed. -/
theorem pE_pair {π : ι → ℝ} {i j : ι} (hij : i ≠ j) :
    pE (bernLaw π) (fun ω => if ω i = true ∧ ω j = true then (1 : ℝ) else 0) = π i * π j := by
  have h := pE_prod (P := bernLaw π)
    (fun l v => if l = i ∨ l = j then (if v = true then (1 : ℝ) else 0) else 1)
  have hl : ∀ ω : ι → Bool, (∏ l, (if l = i ∨ l = j then (if ω l = true then (1 : ℝ) else 0)
      else 1)) = if ω i = true ∧ ω j = true then (1 : ℝ) else 0 := by
    intro ω
    rw [prod_eq_mul i j hij (fun c _ hc => by rw [if_neg (by tauto)])
      (fun h => absurd (mem_univ i) h) (fun h => absurd (mem_univ j) h)]
    rw [if_pos (Or.inl rfl), if_pos (Or.inr rfl)]
    by_cases hi : ω i = true <;> by_cases hj : ω j = true <;> simp [hi, hj]
  simp only [hl] at h
  rw [h, prod_eq_mul i j hij (fun c _ hc => by simp [bernLaw, hc.1, hc.2])
    (fun h => absurd (mem_univ i) h) (fun h => absurd (mem_univ j) h)]
  simp [bernLaw]

theorem pE_twoSucc {π : ι → ℝ} (hd : PairDist S a b) :
    pE (bernLaw π) (twoSucc S a b) = ∑ u ∈ S, π (a u) * π (b u) := by
  unfold twoSucc
  rw [pE_sum]
  exact sum_congr rfl fun u hu => pE_pair (hd.2.2 u hu u hu)

theorem pProb_le_one' {P : ι → Bool → ℝ} (hP : IsPMF P) (E : (ι → Bool) → Prop) :
    pProb P E ≤ 1 := by
  classical
  unfold pProb pE
  calc ∑ ω, pw P ω * (if E ω then (1 : ℝ) else 0) ≤ ∑ ω, pw P ω :=
        sum_le_sum fun ω _ => by
          have := pw_nonneg hP ω
          split_ifs <;> nlinarith
    _ = 1 := sum_pw hP

/-- The sum of `π` over the coordinates in the pairs. -/
theorem sum_coord_le {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (hd : PairDist S a b) {r : ℝ}
    (ha : ∀ u ∈ S, π (a u) = r) (hb : ∀ u ∈ S, π (b u) = r) :
    ∑ i, π i * (if ∃ u ∈ S, a u = i ∨ b u = i then (1 : ℝ) else 0) ^ 2 ≤ 2 * r * S.card := by
  classical
  have hpt : ∀ i, π i * (if ∃ u ∈ S, a u = i ∨ b u = i then (1 : ℝ) else 0) ^ 2 ≤
      (if i ∈ S.image a then π i else 0) + (if i ∈ S.image b then π i else 0) := by
    intro i
    have h0 := (h i).1
    by_cases hc : ∃ u ∈ S, a u = i ∨ b u = i
    · rw [if_pos hc]
      obtain ⟨u, hu, hi⟩ := hc
      rcases hi with rfl | rfl
      · rw [if_pos (mem_image_of_mem a hu)]; split_ifs <;> linarith
      · rw [if_pos (mem_image_of_mem b hu)]; split_ifs <;> linarith
    · rw [if_neg hc]; split_ifs <;> linarith
  refine (sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← sum_filter, ← sum_filter, filter_mem_eq_inter, filter_mem_eq_inter,
    univ_inter, univ_inter, sum_image (fun u hu u' hu' h => hd.1 u hu u' hu' h),
    sum_image (fun u hu u' hu' h => hd.2.1 u hu u' hu' h), sum_congr rfl ha, sum_congr rfl hb,
    sum_const, nsmul_eq_mul]
  ring

/-- **The two-coin Chernoff bound.** -/
theorem two_coin_lower {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (hd : PairDist S a b) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha : ∀ u ∈ S, π (a u) = r) (hb : ∀ u ∈ S, π (b u) = r) :
    pProb (bernLaw π) (fun ω => twoSucc S a b ω ≤ r ^ 2 * S.card / 2) ≤
      Real.exp (-(r ^ 3 * S.card / 20)) := by
  have hP := isPMF_bernLaw h
  set s : ℝ := (S.card : ℝ) with hs
  set μ := r ^ 2 * s with hμ
  have hE : pE (bernLaw π) (twoSucc S a b) = μ := by
    rw [pE_twoSucc hd, sum_congr rfl fun u hu => by rw [ha u hu, hb u hu], sum_const,
      nsmul_eq_mul, hμ]
    ring
  have hs0 : 0 ≤ s := Nat.cast_nonneg _
  by_cases hpos : 0 < μ
  swap
  · have h0 : r ^ 3 * s = 0 := by
      have : μ = 0 := le_antisymm (not_lt.1 hpos) (by positivity)
      rcases mul_eq_zero.1 this with h1 | h1
      · rw [pow_eq_zero_iff (by norm_num)] at h1; rw [h1]; ring
      · rw [h1, mul_zero]
    rw [h0, zero_div, neg_zero, Real.exp_zero]
    exact pProb_le_one' hP _
  have hl := pE_lower_tail (bernLaw π) hP (twoSucc S a b)
    (fun i => if ∃ u ∈ S, a u = i ∨ b u = i then 1 else 0) π (fun _ => {true}) 1 one_pos
    (fun i => by constructor <;> split_ifs <;> norm_num) (twoSucc_gap hd) twoSucc_rare
    (fun i => by simp [bernLaw]) (μ / 2) (by positivity)
  rw [hE] at hl
  have hV := sum_coord_le h hd ha hb
  set Vv := ∑ i, π i * (if ∃ u ∈ S, a u = i ∨ b u = i then (1 : ℝ) else 0) ^ 2 with hVv
  have hV0 : 0 ≤ Vv := sum_nonneg fun i _ => mul_nonneg (h i).1 (sq_nonneg _)
  have hexp : Real.exp (-((μ / 2) ^ 2 / (2 * (Vv + 1 * (μ / 2))))) ≤
      Real.exp (-(r ^ 3 * s / 20)) := by
    refine Real.exp_le_exp.2 (neg_le_neg ?_)
    have hden : 0 < 2 * (Vv + 1 * (μ / 2)) := by positivity
    rw [le_div_iff₀ hden]
    have hr2 : 0 ≤ r ^ 3 * s := by positivity
    have h1 : r ^ 3 * s / 20 * (2 * (Vv + 1 * (μ / 2))) ≤
        r ^ 3 * s / 20 * (2 * (2 * r * s + 1 * (μ / 2))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have h2 : r ^ 3 * s / 20 * (2 * (2 * r * s + 1 * (μ / 2))) =
        (μ / 2) ^ 2 * ((4 + r) / 5) := by rw [hμ]; ring
    have h3 : (μ / 2) ^ 2 * ((4 + r) / 5) ≤ (μ / 2) ^ 2 :=
      mul_le_of_le_one_right (sq_nonneg _) (by linarith)
    linarith
  refine le_trans ?_ (hl.trans hexp)
  unfold pProb pE
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hP ω)
  beta_reduce
  split_ifs with h1 h2 <;> first | (exfalso; exact h2 (by linarith)) | norm_num

end TwoCoin

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triangles of `𝒜` made of `f` and two edges of `R`. -/
def basicG (A R : Finset (Finset V)) (f : Finset V) : Finset (Finset V) :=
  A.filter (fun T => f ⊆ T ∧ (tEdges T).erase f ⊆ R)

theorem mem_pair_of {x y u : V} {e : Finset V} (he : e ⊆ insert u {x, y}) (he2 : e.card = 2)
    (hne : e ≠ {x, y}) (hxy : x ≠ y) : e = {x, u} ∨ e = {y, u} := by
  have hu : u ∈ e := by
    by_contra hu
    have hsub : e ⊆ {x, y} := fun z hz => by
      rcases mem_insert.1 (he hz) with rfl | h
      · exact absurd hz hu
      · exact h
    exact hne (eq_of_subset_of_card_le hsub (by rw [he2, card_pair hxy]))
  obtain ⟨w, hwe, hwu⟩ := exists_mem_ne (by omega : 1 < e.card) u
  have hw : w = x ∨ w = y := by
    rcases mem_insert.1 (he hwe) with h | h
    · exact absurd h hwu
    · simpa using h
  have heq : ∀ z, e = {z, u} ↔ w = z := by
    intro z
    constructor
    · intro h; rw [h] at hwe; simp at hwe; tauto
    · intro h
      subst h
      exact (eq_of_subset_of_card_le (by intro t ht; simp at ht; rcases ht with rfl | rfl <;>
        assumption) (by rw [he2, card_pair hwu])).symm
  rcases hw with rfl | rfl
  · exact Or.inl ((heq w).2 rfl)
  · exact Or.inr ((heq w).2 rfl)

open Classical in
/-- `twoSucc` counts distinct candidates. -/
theorem twoSucc_le_basic {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)}
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) {x y : V} (hxy : x ≠ y)
    (hfU : ({x, y} : Finset V) ⊆ U k \ U (k + 1)) (ω : Finset V → Bool) :
    twoSucc (extIn A {{x, y}} (U (k + 1))) (fun u => ({x, u} : Finset V))
        (fun u => ({y, u} : Finset V)) ω ≤
      ((basicG A (resR U k G ω) {x, y}).card : ℝ) := by
  have hx := mem_sdiff.1 (hfU (by simp : x ∈ ({x, y} : Finset V)))
  have hy := mem_sdiff.1 (hfU (by simp : y ∈ ({x, y} : Finset V)))
  unfold twoSucc
  rw [sum_boole]
  refine Nat.cast_le.2 (card_le_card_of_injOn (fun u => insert u {x, y}) ?_ ?_)
  · intro u hu
    obtain ⟨hS, hω⟩ := mem_filter.1 hu
    obtain ⟨huU, hA'⟩ := mem_filter.1 hS
    have hTA : insert u {x, y} ∈ A := hA' _ (mem_singleton_self _)
    refine mem_filter.2 ⟨hTA, subset_insert _ _, fun e he => ?_⟩
    obtain ⟨hne, he'⟩ := mem_erase.1 he
    obtain ⟨hsub, he2⟩ := mem_tEdges.1 he'
    have heG : e ∈ G := (hA _ hTA).2 he'
    refine mem_filter.2 ⟨heG, ?_⟩
    rcases mem_pair_of hsub he2 hne hxy with rfl | rfl
    · exact ⟨⟨x, mem_sdiff.2 hx, u, huU, rfl⟩, hω.1⟩
    · exact ⟨⟨y, mem_sdiff.2 hy, u, huU, rfl⟩, hω.2⟩
  · intro u hu u' hu' h
    have huU := (mem_filter.1 (mem_filter.1 hu).1).1
    have hu'U := (mem_filter.1 (mem_filter.1 hu').1).1
    have hmem : u ∈ insert u' ({x, y} : Finset V) := by
      have : u ∈ insert u ({x, y} : Finset V) := mem_insert_self _ _
      simpa [h] using this
    rcases mem_insert.1 hmem with h1 | h1
    · exact h1
    · exfalso
      rcases mem_insert.1 h1 with rfl | h2
      · exact hx.2 huU
      · rw [mem_singleton] at h2; subst h2; exact hy.2 huU

/-- **The basic candidate count**: `Pr_R[|basicG 𝒜 R f| ≤ r²|S|/2] ≤ exp(−r³|S|/20)` for an internal
edge `f = {x, y}` and `S = extIn 𝒜 {f} U_{k+1}`. -/
theorem basic_lower {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)}
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) {x y : V} (hxy : x ≠ y)
    (hfU : ({x, y} : Finset V) ⊆ U k \ U (k + 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    pProb (bernLaw (resPi U k r)) (fun ω => ((basicG A (resR U k G ω) {x, y}).card : ℝ) ≤
      r ^ 2 * (extIn A {{x, y}} (U (k + 1))).card / 2) ≤
      Real.exp (-(r ^ 3 * (extIn A {{x, y}} (U (k + 1))).card / 20)) := by
  classical
  have hx := mem_sdiff.1 (hfU (by simp : x ∈ ({x, y} : Finset V)))
  have hy := mem_sdiff.1 (hfU (by simp : y ∈ ({x, y} : Finset V)))
  have hth : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  set S := extIn A {{x, y}} (U (k + 1))
  have hSU : ∀ u ∈ S, u ∈ U (k + 1) := fun u hu => (mem_filter.1 hu).1
  have hd : PairDist S (fun u => ({x, u} : Finset V)) (fun u => ({y, u} : Finset V)) := by
    have key : ∀ z w w' : V, z ∉ U (k + 1) → w ∈ U (k + 1) → w' ∈ U (k + 1) →
        ({z, w} : Finset V) = {z, w'} → w = w' := by
      intro z w w' hz hw hw' h
      have : w ∈ ({z, w'} : Finset V) := h ▸ (by simp)
      simp at this
      rcases this with rfl | rfl
      · exact absurd hw hz
      · rfl
    refine ⟨fun u hu u' hu' h => key x u u' hx.2 (hSU u hu) (hSU u' hu') h,
      fun u hu u' hu' h => key y u u' hy.2 (hSU u hu) (hSU u' hu') h, fun u hu u' hu' h => ?_⟩
    have h' : ({x, u} : Finset V) = {y, u'} := h
    have : x ∈ ({y, u'} : Finset V) := h' ▸ (by simp)
    simp at this
    rcases this with rfl | rfl
    · exact hxy rfl
    · exact hx.2 (hSU _ hu')
  have hcr : ∀ z, z ∈ U k \ U (k + 1) → ∀ u ∈ S, resPi U k r ({z, u} : Finset V) = r :=
    fun z hz u hu => by unfold resPi; rw [if_pos ⟨z, hz, u, hSU u hu, rfl⟩]
  have h := two_coin_lower hth hd hr0 hr1 (hcr x (mem_sdiff.2 hx)) (hcr y (mem_sdiff.2 hy))
  refine le_trans ?_ h
  unfold pProb pE
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg (isPMF_bernLaw hth) ω)
  have hle := twoSucc_le_basic (G := G) hA hxy hfU ω
  beta_reduce
  split_ifs with h1 h2 <;> first | (exfalso; exact h2 (hle.trans h1)) | norm_num

end KSSS.Sec9
