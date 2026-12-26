/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegCouple

/-!
# Lemma 4.2, (1)–(3) (paper form of the coupling)

`lemma_4_2_coupled`: for `k ≥ 2`, `n ≥ n₀(k)`, and `k`-graphs `G ⊆ H` with
`Δ(H) ≤ C(n−1, k−1)/(36 · 2^k)`, let `γ` be the binomial random `k`-graph `G^{(k)}(n, p)`,
`p = 2 · 2^k Δ(G)/C(n−1, k−1)`. There is a probability kernel `κ` from `γ` to a finite space `Ω`
and a random `k`-graph `G'(γ, ω)` with no edge of `H` and **contained in `γ`** (the coupling (3)),
such that (1) `Δ(G ∪ G') ≤ 9Δ(G)` and (2) all degrees of `G ∪ G'` lie within `(log n)²` of each
other, except with probability at most `3 n^k e^{−(log n)²/342} = n^{−ω(1)}`.
-/

@[expose] public section

namespace KSSS.RegC

open Finset Pseudorandom KSSS.RegT

theorem choose_le_pow' (m r : ℕ) : m.choose r ≤ m ^ r := by
  have h1 := Nat.descFactorial_eq_factorial_mul_choose m r
  have h2 := Nat.descFactorial_le_pow m r
  have h3 : 1 ≤ r.factorial := Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero r)
  calc m.choose r ≤ r.factorial * m.choose r := Nat.le_mul_of_pos_left _ h3
    _ = m.descFactorial r := h1.symm
    _ ≤ m ^ r := h2

/-- The number of rounds is at most `n^{k−1}`. -/
theorem nR_le {V : Type*} [Fintype V] [DecidableEq V] {j : ℕ}
    (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) :
    (nR (F0 G) : ℝ) ≤ (Fintype.card V : ℝ) ^ (j + 1) := by
  have hb := F0_bound hn hGH hHdeg
  have hc := choose_pos'' hn
  have h1 : nR (F0 G) ≤ F0 G + 1 := by
    unfold nR; have := Nat.log_le_self 2 (F0 G); omega
  have h2 : ((F0 G + 1 : ℕ) : ℝ) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
    push_cast
    have h1c : (1 : ℝ) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
      have : 0 < (Fintype.card V - 1).choose (j + 1) := by exact_mod_cast hc
      exact_mod_cast this
    have h36 : (36 : ℝ) ≤ 36 * 2 ^ (j + 2) := by
      have : (1 : ℝ) ≤ 2 ^ (j + 2) := one_le_pow₀ (by norm_num)
      linarith
    have hF : (0 : ℝ) ≤ F0 G := Nat.cast_nonneg _
    by_cases h0 : F0 G = 0
    · rw [h0]; push_cast; linarith
    · have : (1 : ℝ) ≤ F0 G := by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
      nlinarith
  have h3 : ((Fintype.card V - 1).choose (j + 1) : ℝ) ≤ (Fintype.card V : ℝ) ^ (j + 1) := by
    have := (choose_le_pow' (Fintype.card V - 1) (j + 1)).trans
      (Nat.pow_le_pow_left (Nat.sub_le _ 1) (j + 1))
    exact_mod_cast this
  calc (nR (F0 G) : ℝ) ≤ ((F0 G + 1 : ℕ) : ℝ) := by exact_mod_cast h1
    _ ≤ _ := h2.trans h3

universe w

open Classical in
/-- **Lemma 4.2, (1)–(3)** (Kwan–Sah–Sawhney–Simkin), with
`n₀ = max(72 · 2^{k−1}(k−1), ⌈e^{344}⌉)`. -/
theorem lemma_4_2_coupled (k : ℕ) (hk : 2 ≤ k) : ∃ n₀ : ℕ, ∀ (V : Type w) [Fintype V]
    [DecidableEq V], n₀ ≤ Fintype.card V → ∀ G H : Finset (Finset V), (∀ e ∈ H, e.card = k) →
      G ⊆ H →
      (∀ v, (hdeg H v : ℝ) ≤ ((Fintype.card V - 1).choose (k - 1) : ℝ) / (36 * 2 ^ k)) →
      ∃ (Ω : Type w) (_ : Fintype Ω)
        (κ : (↥(powersetCard k (univ : Finset V)) → Bool) → Ω → ℝ)
        (G' : (↥(powersetCard k (univ : Finset V)) → Bool) → Ω → Finset (Finset V)),
        (∀ γ ω, 0 ≤ κ γ ω) ∧ (∀ γ, ∑ ω, κ γ ω = 1) ∧
        (∀ γ ω, (∀ e ∈ G' γ ω, e.card = k) ∧ Disjoint (G' γ ω) H ∧
          ∀ e ∈ G' γ ω, ∃ S, γ S = true ∧ S.1 = e) ∧
        ∑ γ, (∏ S, if γ S then 2 * 2 ^ k * ((univ.sup (hdeg G) : ℕ) : ℝ) /
              ((Fintype.card V - 1).choose (k - 1) : ℝ)
            else 1 - 2 * 2 ^ k * ((univ.sup (hdeg G) : ℕ) : ℝ) /
              ((Fintype.card V - 1).choose (k - 1) : ℝ)) *
          ∑ ω, κ γ ω * (if (∀ v, hdeg (G ∪ G' γ ω) v ≤ 9 * univ.sup (hdeg G)) ∧
              ∀ u v, (hdeg (G ∪ G' γ ω) u : ℝ) ≤ hdeg (G ∪ G' γ ω) v +
                Real.log (Fintype.card V) ^ 2 then 0 else 1) ≤
          3 * (Fintype.card V : ℝ) ^ k * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  refine ⟨max (72 * 2 ^ (j + 1) * (j + 1)) ⌈Real.exp 344⌉₊, fun V _ _ hn G H hH hGH hHd => ?_⟩
  have hn1 : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V := le_of_max_le_left hn
  have hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤
      ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
    intro v
    have := hHd v
    rw [show j + 2 - 1 = j + 1 by omega, le_div_iff₀ (by positivity)] at this
    exact this
  set p : ℝ := 2 * 2 ^ (j + 2) * ((univ.sup (hdeg G) : ℕ) : ℝ) /
    ((Fintype.card V - 1).choose (j + 2 - 1) : ℝ) with hp_def
  have hc := choose_pos'' hn1
  have hc' := choose_pos' hn1
  have hb := F0_bound hn1 hGH hHdeg
  have hp0 : 0 ≤ p := by rw [hp_def]; positivity
  have hp1 : p ≤ 1 := by
    rw [hp_def, show j + 2 - 1 = j + 1 by omega, div_le_one hc]
    have : (F0 G : ℝ) = ((univ.sup (hdeg G) : ℕ) : ℝ) := rfl
    have h2 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    nlinarith
  have hp : ∀ S : KSet V (j + 2), S.1 ∉ H →
      2 * 2 ^ (j + 2) * (F0 G : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) ≤
        (fun _ : KSet V (j + 2) => p) S := by
    intro S _
    simp only [hp_def, show j + 2 - 1 = j + 1 by omega]
    have hle : ((Fintype.card V - 1).choose (j + 1) : ℝ) ≤ ((Fintype.card V).choose (j + 1) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
    exact div_le_div_of_nonneg_left (by unfold F0; positivity) hc hle
  obtain ⟨h1, h2, h3, h4⟩ := reg_coupled hn1 G H hGH hHdeg (fun _ => p) (fun _ => ⟨hp0, hp1⟩) hp
  refine ⟨Om V j (F0 G), inferInstance, kern G H j (fun _ => p), Gp G H j, h1, h2,
    fun γ ω => ⟨(h3 γ ω).1, (h3 γ ω).2.1, fun e he => ?_⟩, ?_⟩
  · have := (h3 γ ω).2.2 he
    simp only [samp, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coe_subtype] at this
    exact this
  · refine le_trans (le_of_eq ?_) (h4.trans ?_)
    · rfl
    · have hT := nR_le hn1 hGH hHdeg
      have hε : 0 ≤ 3 * (Fintype.card V : ℝ) * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)) := by
        positivity
      calc (nR (F0 G) : ℝ) * (3 * Fintype.card V *
            Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)))
          ≤ (Fintype.card V : ℝ) ^ (j + 1) * (3 * Fintype.card V *
            Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342))) :=
            mul_le_mul_of_nonneg_right hT hε
        _ = 3 * (Fintype.card V : ℝ) ^ (j + 2) *
            Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)) := by ring

end KSSS.RegC
