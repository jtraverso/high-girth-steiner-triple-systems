/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.MatchSparse
public import KSSS.Discrepancy

/-!
# A degree-balanced equipartition (first step of Lemma 5.4)

The proof of Lemma 5.4 takes a uniformly random bipartition `X ∪ Y` into two halves and uses the
hypergeometric Chernoff bound to get `deg_Y(v) = (1 ± 2ξ) p n/2` for all `v`. Only the existence
of such a bipartition is needed (it is fixed before the random subgraph `R` is sampled), and we
obtain it with independent fair coins plus a rebalancing step:

* `bern_upper_tail` / `bern_abs_tail`: two-sided Bernstein bound for a sum of independent
  Bernoulli variables;
* `exists_balanced`: if `2 (n + 1) e^{−t²/(2(n/2 + t))} < 1` then there is `X` with `|X| = k`
  (any `k` with `|k − n/2| ≤ t`... here `2k = n`) and `|deg_X(v) − deg(v)/2| ≤ 2t` for every
  vertex `v`.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

section Bern

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem bern_upper_tail {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (A : Finset ι) {μ t : ℝ}
    (hμ : ∑ i ∈ A, π i = μ) (ht : 0 < t) :
    pProb (bernLaw π) (fun ω => t ≤ succ A ω - μ) ≤ Real.exp (-(t ^ 2 / (2 * (μ + t)))) := by
  have hP := isPMF_bernLaw h
  have hE : pE (bernLaw π) (succ A) = μ := by
    unfold succ
    rw [pE_sum, ← hμ]
    refine sum_congr rfl fun i _ => ?_
    rw [pE_coord hP i (fun b => if b = true then (1 : ℝ) else 0)]
    simp [bernLaw]
  have hgap : CoordGap (succ A) (fun i => if i ∈ A then (1 : ℝ) else 0) := by
    intro i ω a b
    unfold succ
    rw [← sum_sub_distrib]
    by_cases hi : i ∈ A
    · rw [sum_eq_single_of_mem i hi (fun j _ hji => by simp [Function.update_of_ne hji])]
      cases a <;> cases b <;> simp [hi]
    · rw [sum_eq_zero (fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [Function.update_of_ne this])]
      simp [hi]
  have hrare : CoordRare (succ A) (fun _ => ({true} : Finset Bool)) := by
    intro i ω a b ha hb
    have ha' : a = false := by cases a <;> simp_all
    have hb' : b = false := by cases b <;> simp_all
    rw [ha', hb']
  have hV : ∑ i, π i * (if i ∈ A then (1 : ℝ) else 0) ^ 2 = μ := by
    rw [← hμ, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ A)]
    rw [sum_eq_zero (s := univ.filter (fun i => i ∉ A)) (fun i hi => by
      simp [(mem_filter.1 hi).2]), add_zero]
    rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi => by simp [hi]
  have hu := pE_upper_tail (bernLaw π) hP (succ A) _ π _ 1 one_pos
      (fun i => by split_ifs <;> norm_num) hgap hrare (fun i => by simp [bernLaw]) t ht
  rw [hE, hV, one_mul] at hu
  exact hu

theorem bern_abs_tail {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (A : Finset ι) {μ t : ℝ}
    (hμ : ∑ i ∈ A, π i = μ) (ht : 0 < t) :
    pProb (bernLaw π) (fun ω => t ≤ |succ A ω - μ|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (μ + t)))) := by
  have hP := isPMF_bernLaw h
  have hμ0 : 0 ≤ μ := hμ ▸ sum_nonneg fun i _ => (h i).1
  have hl : pProb (bernLaw π) (fun ω => t ≤ μ - succ A ω) ≤
      Real.exp (-(t ^ 2 / (2 * (μ + t)))) := by
    -- the lower tail from the general Bernstein bound
    have hE : pE (bernLaw π) (succ A) = μ := by
      unfold succ
      rw [pE_sum, ← hμ]
      refine sum_congr rfl fun i _ => ?_
      rw [pE_coord hP i (fun b => if b = true then (1 : ℝ) else 0)]
      simp [bernLaw]
    have hgap : CoordGap (succ A) (fun i => if i ∈ A then (1 : ℝ) else 0) := by
      intro i ω a b
      unfold succ
      rw [← sum_sub_distrib]
      by_cases hi : i ∈ A
      · rw [sum_eq_single_of_mem i hi (fun j _ hji => by simp [Function.update_of_ne hji])]
        cases a <;> cases b <;> simp [hi]
      · rw [sum_eq_zero (fun j hj => by
          have : j ≠ i := fun h => hi (h ▸ hj)
          simp [Function.update_of_ne this])]
        simp [hi]
    have hrare : CoordRare (succ A) (fun _ => ({true} : Finset Bool)) := by
      intro i ω a b ha hb
      have ha' : a = false := by cases a <;> simp_all
      have hb' : b = false := by cases b <;> simp_all
      rw [ha', hb']
    have hV : ∑ i, π i * (if i ∈ A then (1 : ℝ) else 0) ^ 2 = μ := by
      rw [← hμ, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ A)]
      rw [sum_eq_zero (s := univ.filter (fun i => i ∉ A)) (fun i hi => by
        simp [(mem_filter.1 hi).2]), add_zero]
      rw [filter_mem_eq_inter, univ_inter]
      exact sum_congr rfl fun i hi => by simp [hi]
    have hu := pE_lower_tail (bernLaw π) hP (succ A) _ π _ 1 one_pos
        (fun i => by split_ifs <;> norm_num) hgap hrare (fun i => by simp [bernLaw]) t ht
    rw [hE, hV, one_mul] at hu
    exact hu
  calc pProb (bernLaw π) (fun ω => t ≤ |succ A ω - μ|)
      ≤ pProb (bernLaw π) (fun ω => t ≤ succ A ω - μ ∨ t ≤ μ - succ A ω) :=
        pProb_mono hP fun ω hω => by
          rcases le_abs'.1 hω with h1 | h1
          · right; linarith
          · left; linarith
    _ ≤ _ := (pProb_or_le hP _ _).trans (by linarith [bern_upper_tail h A hμ ht])

end Bern

section Balanced

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices whose coin shows `true`. -/
def heads (ω : V → Bool) : Finset V := univ.filter (fun u => ω u = true)

theorem card_heads (ω : V → Bool) : ((heads ω).card : ℝ) = succ univ ω := by
  unfold heads succ
  rw [card_filter]; push_cast; rfl

theorem degIn_heads (ω : V → Bool) (v : V) :
    (degIn G (heads ω) v : ℝ) = succ (univ.filter (G.Adj v)) ω := by
  unfold degIn heads succ
  rw [filter_filter, sum_filter, card_filter]
  push_cast
  refine sum_congr rfl fun u _ => ?_
  by_cases h1 : ω u = true <;> by_cases h2 : G.Adj v u <;> simp [h1, h2]

theorem degree_eq_card_filter (v : V) : G.degree v = (univ.filter (G.Adj v)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]

theorem degIn_le_add {X X₀ : Finset V} (h : X ⊆ X₀) (v : V) :
    degIn G X₀ v ≤ degIn G X v + (X₀ \ X).card := by
  unfold degIn
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  by_cases hX : u ∈ X
  · exact mem_union_left _ (mem_filter.2 ⟨hX, h2⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨h1, hX⟩)

theorem degIn_mono {X X₀ : Finset V} (h : X ⊆ X₀) (v : V) : degIn G X v ≤ degIn G X₀ v :=
  card_le_card (filter_subset_filter _ h)

/-- **A degree-balanced equipartition.** If `2 (n + 1) e^{−t²/(2(n/2 + t))} < 1` and `2k = n`, some
`X` with `|X| = k` has `|deg_X(v) − deg(v)/2| ≤ 2t` for every vertex `v`. -/
theorem exists_balanced {t : ℝ} (ht : 0 < t) (k : ℕ) (hk : 2 * k = Fintype.card V)
    (hsmall : 2 * ((Fintype.card V : ℝ) + 1) *
      Real.exp (-(t ^ 2 / (2 * ((Fintype.card V : ℝ) / 2 + t)))) < 1) :
    ∃ X : Finset V, X.card = k ∧ ∀ v, |(degIn G X v : ℝ) - G.degree v / 2| ≤ 2 * t := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  have hπ : ∀ _ : V, (0 : ℝ) ≤ 1 / 2 ∧ (1 / 2 : ℝ) ≤ 1 := fun _ => ⟨by norm_num, by norm_num⟩
  have hP := isPMF_bernLaw hπ
  set B : ℝ := Real.exp (-(t ^ 2 / (2 * (n / 2 + t)))) with hB
  -- a tail bound with mean at most `n/2`
  have htail : ∀ (A : Finset V), pProb (bernLaw (fun _ : V => (1 / 2 : ℝ)))
      (fun ω => t ≤ |succ A ω - A.card / 2|) ≤ 2 * B := by
    intro A
    have hμ : ∑ i ∈ A, (fun _ : V => (1 / 2 : ℝ)) i = A.card / 2 := by
      rw [sum_const, nsmul_eq_mul]; ring
    refine (bern_abs_tail hπ A hμ ht).trans ?_
    have hA : (A.card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ A
    have h0 : 0 < 2 * ((A.card : ℝ) / 2 + t) := by positivity
    have : t ^ 2 / (2 * (n / 2 + t)) ≤ t ^ 2 / (2 * ((A.card : ℝ) / 2 + t)) :=
      div_le_div_of_nonneg_left (by positivity) h0 (by linarith)
    have := Real.exp_le_exp.2 (neg_le_neg this)
    linarith
  -- the bad event
  set bad : (V → Bool) → Prop := fun ω =>
    (∃ v ∈ (univ : Finset V), t ≤ |succ (univ.filter (G.Adj v)) ω -
        ((univ.filter (G.Adj v)).card : ℝ) / 2|) ∨
      t ≤ |succ (univ : Finset V) ω - ((univ : Finset V).card : ℝ) / 2|
  have hbad : pProb (bernLaw (fun _ : V => (1 / 2 : ℝ))) bad < 1 := by
    refine lt_of_le_of_lt ((pProb_or_le hP _ _).trans ?_) hsmall
    have h1 := pProb_exists_le hP (univ : Finset V) (fun v ω => t ≤ |succ (univ.filter (G.Adj v)) ω -
        ((univ.filter (G.Adj v)).card : ℝ) / 2|)
    have h2 : ∑ v ∈ (univ : Finset V), pProb (bernLaw (fun _ : V => (1 / 2 : ℝ)))
        (fun ω => t ≤ |succ (univ.filter (G.Adj v)) ω - ((univ.filter (G.Adj v)).card : ℝ) / 2|)
        ≤ ∑ _v ∈ (univ : Finset V), 2 * B := sum_le_sum fun v _ => htail _
    rw [sum_const, card_univ, nsmul_eq_mul] at h2
    have h3 := htail (univ : Finset V)
    have : 2 * (n + 1) * B = n * (2 * B) + 2 * B := by ring
    rw [hB] at this ⊢
    linarith
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one hP hbad
  simp only [bad, not_or, not_exists, not_le] at hω
  obtain ⟨hdeg, hsize⟩ := hω
  set X₀ := heads ω
  have hX₀ : |(X₀.card : ℝ) - k| < t := by
    have hk' : ((univ : Finset V).card : ℝ) / 2 = k := by
      rw [card_univ]; have : (2 * k : ℝ) = n := by rw [hn]; exact_mod_cast hk
      linarith
    rw [card_heads, ← hk']; exact hsize
  have hdeg' : ∀ v, |(degIn G X₀ v : ℝ) - G.degree v / 2| < t := by
    intro v
    rw [degIn_heads, degree_eq_card_filter]
    exact not_le.1 fun h => hdeg v ⟨mem_univ v, h⟩
  -- rebalancing
  rcases le_total k X₀.card with hle | hle
  · obtain ⟨X, -, hXs, hXc⟩ := exists_subsuperset_card_eq (empty_subset X₀) (by simp) hle
    refine ⟨X, hXc, fun v => ?_⟩
    have h1 := degIn_le_add G hXs v
    have h2 := degIn_mono G hXs v
    have h3 : ((X₀ \ X).card : ℝ) < t := by
      rw [card_sdiff_of_subset hXs, Nat.cast_sub (card_le_card hXs), hXc]
      have := (abs_lt.1 hX₀).2
      linarith
    have h1' : (degIn G X₀ v : ℝ) ≤ degIn G X v + (X₀ \ X).card := by exact_mod_cast h1
    have h2' : (degIn G X v : ℝ) ≤ degIn G X₀ v := by exact_mod_cast h2
    have := hdeg' v
    rw [abs_lt] at this
    rw [abs_le]; constructor <;> linarith
  · obtain ⟨X, hXs, -, hXc⟩ := exists_subsuperset_card_eq (subset_univ X₀) hle
      (by rw [card_univ]; omega)
    refine ⟨X, hXc, fun v => ?_⟩
    have h1 := degIn_le_add G hXs v
    have h2 := degIn_mono G hXs v
    have h3 : ((X \ X₀).card : ℝ) < t := by
      rw [card_sdiff_of_subset hXs, Nat.cast_sub (card_le_card hXs), hXc]
      have := (abs_lt.1 hX₀).1
      linarith
    have h1' : (degIn G X v : ℝ) ≤ degIn G X₀ v + (X \ X₀).card := by exact_mod_cast h1
    have h2' : (degIn G X₀ v : ℝ) ≤ degIn G X v := by exact_mod_cast h2
    have := hdeg' v
    rw [abs_lt] at this
    rw [abs_le]; constructor <;> linarith

end Balanced

end KSSS
