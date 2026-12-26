/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegRound

/-!
# Lemma 4.2: iterating the rounds

**Lemma 4.2 (1)–(2)** (`reg_hypergraph`). Let `k ≥ 2` and `n ≥ n₀(k) = max(72 · 2^{k−1}(k−1), ⌈e^{344}⌉)`.
If `G ⊆ H` are `k`-graphs on `n` vertices with `Δ(H) ≤ C(n−1, k−1)/(36 · 2^k)`, there is a
`k`-graph `G'` disjoint from `H` such that `Δ(G ∪ G') ≤ 9 Δ(G)` and the degrees of `G ∪ G'` differ
by at most `(log n)²`.

The rounds are those of `reg_step`; at each round an outcome of the (positive probability) good
event is chosen, so the statement is the existence form of the lemma. The coupling (3) of the
random `G'` with `G^{(k)}(n, p)` is in `KSSS/RegCoupleThm.lean` (`lemma_4_2_coupled`).
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RegT

theorem nat_le_of_real {x y F : ℕ} (h : (x : ℝ) ≤ y + F / 2) : x ≤ y + F / 2 := by
  have h2 : (2 * x : ℝ) ≤ 2 * y + F := by linarith
  have h3 : 2 * x ≤ 2 * y + F := by exact_mod_cast h2
  omega

theorem hdeg_union_le (A B : Finset (Finset V)) (v : V) : hdeg (A ∪ B) v ≤ hdeg A v + hdeg B v := by
  unfold hdeg; rw [filter_union]; exact card_union_le _ _

theorem hdeg_mono {A B : Finset (Finset V)} (h : A ⊆ B) (v : V) : hdeg A v ≤ hdeg B v :=
  card_le_card (filter_subset_filter _ h)

theorem hdeg_sdiff (A G : Finset (Finset V)) (h : G ⊆ A) (v : V) :
    hdeg (A \ G) v + hdeg G v = hdeg A v := by
  unfold hdeg
  rw [← card_union_of_disjoint (disjoint_filter_filter sdiff_disjoint), ← filter_union,
    sdiff_union_of_subset h]

/-- The iteration, by strong induction on the spread bound `F`. -/
theorem reg_iter {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    (hexp : ∀ F : ℕ, Real.log (Fintype.card V) ^ 2 < F →
      3 * Fintype.card V * Real.exp (-(F / 342)) < 1)
    (G H : Finset (Finset V)) (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤
      ((Fintype.card V - 1).choose (j + 1) : ℝ)) :
    ∀ F : ℕ, ∀ A : Finset (Finset V), G ⊆ A → (∀ e ∈ A \ G, e.card = j + 2) →
      Disjoint (A \ G) H → (∀ u v, hdeg A u ≤ hdeg A v + F) →
      (∀ v, hdeg A v + 8 * F ≤ hdeg G v + 8 * univ.sup (hdeg G)) → F ≤ univ.sup (hdeg G) →
      ∃ A' : Finset (Finset V), G ⊆ A' ∧ (∀ e ∈ A' \ G, e.card = j + 2) ∧ Disjoint (A' \ G) H ∧
        (∀ u v, (hdeg A' u : ℝ) ≤ hdeg A' v + Real.log (Fintype.card V) ^ 2) ∧
        ∀ v, hdeg A' v ≤ hdeg G v + 8 * univ.sup (hdeg G) := by
  set F₀ := univ.sup (hdeg G) with hF₀
  set c : ℝ := ((Fintype.card V - 1).choose (j + 1) : ℝ) with hc
  intro F
  induction F using Nat.strong_induction_on with
  | _ F ih =>
  intro A hGA hAk hAH hs hinv hFF₀
  by_cases hsmall : (F : ℝ) ≤ Real.log (Fintype.card V) ^ 2
  · refine ⟨A, hGA, hAk, hAH, fun u v => ?_, fun v => le_trans (Nat.le_add_right _ _) (hinv v)⟩
    have : (hdeg A u : ℝ) ≤ hdeg A v + F := by exact_mod_cast hs u v
    linarith
  push_neg at hsmall
  have hF : 0 < F := by
    have : (0 : ℝ) < F := lt_of_le_of_lt (sq_nonneg _) hsmall
    exact_mod_cast this
  -- the forbidden graph `H ∪ A`
  have hF₀H : ∀ v, (hdeg G v : ℝ) * (36 * 2 ^ (j + 2)) ≤ c := fun v =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_mono hGH v) (by positivity))
      (hHdeg v)
  have hF₀c : (F₀ : ℝ) * (36 * 2 ^ (j + 2)) ≤ c := by
    have hne : (univ : Finset V).Nonempty := Finset.card_pos.1 (by
      rw [card_univ]; have := le_n_aux hn; omega)
    obtain ⟨u, -, hu⟩ := exists_mem_eq_sup (univ : Finset V) hne (hdeg G)
    rw [hF₀, hu]; exact hF₀H u
  have hH' : ∀ v, (hdeg (H ∪ A) v : ℝ) * (4 * 2 ^ (j + 2)) ≤ c := by
    intro v
    have h1 : hdeg (H ∪ A) v ≤ hdeg H v + hdeg (A \ G) v := by
      have : H ∪ A = H ∪ (A \ G) := by
        ext e; simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · by_cases hg : e ∈ G
            · exact Or.inl (hGH hg)
            · exact Or.inr ⟨h, hg⟩
        · rintro (h | ⟨h, -⟩)
          · exact Or.inl h
          · exact Or.inr h
      rw [this]; exact hdeg_union_le _ _ v
    have h2 := hdeg_sdiff A G hGA v
    have h3 := hinv v
    have h4 : hdeg (A \ G) v ≤ 8 * F₀ := by omega
    have h5 : (hdeg (H ∪ A) v : ℝ) ≤ hdeg H v + 8 * F₀ := by
      have : hdeg (H ∪ A) v ≤ hdeg H v + 8 * F₀ := by omega
      exact_mod_cast this
    have h6 := hHdeg v
    have h7 : (0 : ℝ) ≤ 2 ^ (j + 2) := by positivity
    nlinarith
  have hFc : (F : ℝ) * 2 ^ (j + 2) ≤ c := by
    have : (F : ℝ) ≤ F₀ := by exact_mod_cast hFF₀
    have h7 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    nlinarith
  have hAH' : A ⊆ H ∪ A := subset_union_right
  have hprob := reg_step hn hAH' hH' hFc hF hs
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one (isPMF_bernLaw fun S =>
      (⟨prb_nonneg hs hF (le_n_aux hn) S, prb_le_one hs hF (le_n_aux hn) hFc S⟩ :
        0 ≤ prb A F j S ∧ prb A F j S ≤ 1))
    (lt_of_le_of_lt hprob (hexp F hsmall))
  push_neg at hω
  obtain ⟨hsamp, hspread⟩ := hω
  set A₁ := A ∪ (samp ω \ (H ∪ A))
  have hlt : F / 2 < F := Nat.div_lt_self hF (by norm_num)
  refine ih (F / 2) hlt A₁ (hGA.trans subset_union_left) ?_ ?_ ?_ ?_ (le_trans (Nat.div_le_self _ _) hFF₀)
  · intro e he
    obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    rcases mem_union.1 he1 with h | h
    · exact hAk e (mem_sdiff.2 ⟨h, he2⟩)
    · obtain ⟨h, -⟩ := mem_sdiff.1 h
      simp only [samp, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype] at h
      obtain ⟨S, -, rfl⟩ := h
      exact (mem_powersetCard.1 S.2).2
  · rw [disjoint_left]
    intro e he heH
    obtain ⟨he1, he2⟩ := mem_sdiff.1 he
    rcases mem_union.1 he1 with h | h
    · exact disjoint_left.1 hAH (mem_sdiff.2 ⟨h, he2⟩) heH
    · exact (mem_sdiff.1 h).2 (mem_union_left _ heH)
  · intro u v
    exact nat_le_of_real (hspread u v)
  · intro v
    have h1 : hdeg A₁ v ≤ hdeg A v + hdeg (samp ω) v :=
      (hdeg_union_le _ _ v).trans (Nat.add_le_add_left (hdeg_mono sdiff_subset v) _)
    have h2 : hdeg (samp ω) v ≤ 4 * F := by
      have := hsamp v
      exact_mod_cast this
    have h3 := hinv v
    have h4 : 2 * (F / 2) ≤ F := Nat.mul_div_le F 2
    omega

end RegT

/-- **Lemma 4.2, (1)–(2)** (Kwan–Sah–Sawhney–Simkin), existence form, with
`n₀ = max(72 · 2^{k−1}(k−1), ⌈e^{344}⌉)`. -/
theorem reg_hypergraph (k : ℕ) (hk : 2 ≤ k) : ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V],
    n₀ ≤ Fintype.card V → ∀ G H : Finset (Finset V), (∀ e ∈ H, e.card = k) → G ⊆ H →
      (∀ v, (hdeg H v : ℝ) ≤ ((Fintype.card V - 1).choose (k - 1) : ℝ) / (36 * 2 ^ k)) →
      ∃ G' : Finset (Finset V), (∀ e ∈ G', e.card = k) ∧ Disjoint G' H ∧
        (∀ v, hdeg (G ∪ G') v ≤ 9 * univ.sup (hdeg G)) ∧
        ∀ u v, (hdeg (G ∪ G') u : ℝ) ≤ hdeg (G ∪ G') v + Real.log (Fintype.card V) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨max (72 * 2 ^ (j + 1) * (j + 1)) ⌈Real.exp 344⌉₊, fun V _ _ hn G H hH hGH hHd => ?_⟩
  have hn1 : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V := le_of_max_le_left hn
  have hn2 : Real.exp 344 ≤ Fintype.card V :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_of_max_le_right hn)
  have hnpos : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (Real.exp_pos _) hn2
  have hlog : 344 ≤ Real.log (Fintype.card V) := by
    rw [← Real.log_exp 344]; exact Real.log_le_log (Real.exp_pos _) hn2
  have hexp : ∀ F : ℕ, Real.log (Fintype.card V) ^ 2 < F →
      3 * Fintype.card V * Real.exp (-(F / 342)) < 1 := by
    intro F hF
    have hl3 : Real.log 3 < 2 := by
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      have := Real.add_one_lt_exp (show (2 : ℝ) ≠ 0 by norm_num); linarith
    have h1 : Real.log (3 * Fintype.card V) < F / 342 := by
      rw [Real.log_mul (by norm_num) hnpos.ne']
      nlinarith
    have h2 := Real.exp_lt_exp.2 (show Real.log (3 * Fintype.card V) + -(F / 342) < 0 by linarith)
    rwa [Real.exp_add, Real.exp_log (by positivity), Real.exp_zero] at h2
  have hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤
      ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
    intro v
    have := hHd v
    rw [show j + 2 - 1 = j + 1 by omega, le_div_iff₀ (by positivity)] at this
    exact this
  obtain ⟨A', hGA', hA'k, hA'H, hspread, hdegA⟩ := RegT.reg_iter hn1 hexp G H hGH hHdeg
    (univ.sup (hdeg G)) G subset_rfl (by simp) (by simp)
    (fun u v => le_trans (le_sup (f := hdeg G) (mem_univ u)) (Nat.le_add_left _ _))
    (fun v => le_rfl) le_rfl
  have hU : G ∪ (A' \ G) = A' := union_sdiff_of_subset hGA'
  refine ⟨A' \ G, hA'k, hA'H, fun v => ?_, fun u v => ?_⟩
  · rw [hU]
    have := le_sup (f := hdeg G) (mem_univ v)
    have := hdegA v
    omega
  · rw [hU]; exact hspread u v

end KSSS
