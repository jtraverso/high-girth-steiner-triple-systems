/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegWeights
public import KSSS.Equipartition

/-!
# Lemma 4.2: one regularization round

Let `A` be a `k`-graph (`k = j + 2`) whose degrees differ by at most `F`, `M = max deg_A`, and
`w_v = M + F − deg_A(v) ∈ [F, 2F]`. Sample every `k`-set `S` independently with probability
`Π_{u ∈ S} w_u / W` (`W = Σ_{|T| = k − 1} Π_T w`), and add the sampled sets not in a forbidden
`k`-graph `H' ⊇ A` with `Δ(H') ≤ C(n−1, k−1)/(4 · 2^k)`. If `n ≥ 72 · 2^{k−1} (k−1)`, then with
probability at least `1 − 3n e^{−F/342}` the sampled `k`-graph has maximum degree `≤ 4F` and the
degrees of the new graph differ by at most `F/2` (`reg_step`).

The paper states `||E_v ∖ (…)| − w_v| ≤ w_v/4 ≤ F/2` and concludes `F(t+1) ≤ F(t)/2`; a deviation
of `F/2` on both sides only gives `F(t+1) ≤ F(t)`. The removal of forbidden sets only lowers
degrees, so the one-sided accounting `−2Fθ − F/4 − F/9 ≤ deg' − (M + F) ≤ F/9` (`θ ≤ 1/72`) gives
the claimed `F/2` (see `PAPER_NOTES.md`, issue 12).
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V]

namespace RegT

/-- The `k`-sets of `V` as an index type. -/
abbrev KSet (V : Type*) [Fintype V] [DecidableEq V] (k : ℕ) := ↥(powersetCard k (univ : Finset V))

/-- The sampled `k`-graph. -/
def samp {k : ℕ} (ω : KSet V k → Bool) : Finset (Finset V) :=
  (univ.filter (fun S : KSet V k => ω S = true)).map (Function.Embedding.subtype _)

/-- The weights of the round. -/
noncomputable def wt (A : Finset (Finset V)) (F : ℕ) (v : V) : ℝ :=
  ((univ.sup (hdeg A) : ℕ) : ℝ) + F - hdeg A v

/-- The sampling probabilities of the round. -/
noncomputable def prb (A : Finset (Finset V)) (F j : ℕ) (S : KSet V (j + 2)) : ℝ :=
  (∏ u ∈ S.1, wt A F u) / Wt (wt A F) (j + 1)

theorem wt_bounds {A : Finset (Finset V)} {F : ℕ} (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (v : V) :
    (F : ℝ) ≤ wt A F v ∧ wt A F v ≤ 2 * F := by
  unfold wt
  have h1 : hdeg A v ≤ univ.sup (hdeg A) := le_sup (mem_univ v)
  obtain ⟨u, -, hu⟩ := exists_mem_eq_sup (univ : Finset V) ⟨v, mem_univ v⟩ (hdeg A)
  have h2 : univ.sup (hdeg A) ≤ hdeg A v + F := hu ▸ hs u v
  have h1' : (hdeg A v : ℝ) ≤ (univ.sup (hdeg A) : ℕ) := by exact_mod_cast h1
  have h2' : ((univ.sup (hdeg A) : ℕ) : ℝ) ≤ hdeg A v + F := by exact_mod_cast h2
  constructor <;> linarith

/-! ### Degrees of the sampled graphs as Bernoulli sums -/

theorem card_filter_coe {k : ℕ} (P : Finset V → Prop) [DecidablePred P] (ω : KSet V k → Bool) :
    ((((univ.filter (fun S : KSet V k => P S.1)).filter (fun S => ω S = true)).map
      (Function.Embedding.subtype _)).card : ℝ) =
      succ (univ.filter (fun S : KSet V k => P S.1)) ω := by
  rw [card_map]; unfold succ; rw [card_filter]; push_cast; rfl

theorem hdeg_samp {k : ℕ} (ω : KSet V k → Bool) (v : V) :
    (hdeg (samp ω) v : ℝ) = succ (univ.filter (fun S : KSet V k => v ∈ S.1)) ω := by
  rw [← card_filter_coe (fun S => v ∈ S)]
  unfold hdeg samp
  congr 2
  ext e
  simp only [mem_filter, mem_map, mem_univ, true_and, Function.Embedding.coe_subtype]
  constructor
  · rintro ⟨⟨S, hS, rfl⟩, hv⟩; exact ⟨S, ⟨hv, hS⟩, rfl⟩
  · rintro ⟨S, ⟨hv, hS⟩, rfl⟩; exact ⟨⟨S, hS, rfl⟩, hv⟩

theorem hdeg_new {k : ℕ} {A H' : Finset (Finset V)} (hAH : A ⊆ H') (ω : KSet V k → Bool)
    (v : V) : (hdeg (A ∪ (samp ω \ H')) v : ℝ) =
      hdeg A v + succ (univ.filter (fun S : KSet V k => v ∈ S.1 ∧ S.1 ∉ H')) ω := by
  rw [← card_filter_coe (fun S => v ∈ S ∧ S ∉ H')]
  unfold hdeg
  rw [filter_union, card_union_of_disjoint]
  · push_cast
    congr 3
    ext e
    simp only [samp, mem_filter, mem_sdiff, mem_map, mem_univ, true_and,
      Function.Embedding.coe_subtype]
    constructor
    · rintro ⟨⟨⟨S, hS, rfl⟩, hH⟩, hv⟩; exact ⟨S, ⟨⟨hv, hH⟩, hS⟩, rfl⟩
    · rintro ⟨S, ⟨⟨hv, hH⟩, hS⟩, rfl⟩; exact ⟨⟨⟨S, hS, rfl⟩, hH⟩, hv⟩
  · rw [disjoint_left]
    intro e he he'
    exact (mem_sdiff.1 (mem_filter.1 he').1).2 (hAH (mem_filter.1 he).1)

/-! ### Expected degrees -/

theorem sum_subtype_filter {k : ℕ} (P : Finset V → Prop) [DecidablePred P] (g : Finset V → ℝ) :
    ∑ S ∈ univ.filter (fun S : KSet V k => P S.1), g S.1 =
      ∑ S ∈ (powersetCard k (univ : Finset V)).filter P, g S := by
  rw [sum_filter, sum_filter]
  exact sum_coe_sort (powersetCard k (univ : Finset V)) (fun S => if P S then g S else 0)

variable {A H' : Finset (Finset V)} {F j : ℕ}

theorem W_pos (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V) : 0 < Wt (wt A F) (j + 1) := by
  have hW := W_ge (wt_bounds hs) (Nat.cast_nonneg F) (j + 1)
  have : (0 : ℝ) < ((Fintype.card V).choose (j + 1) : ℝ) * (F : ℝ) ^ (j + 1) := by
    have := Nat.choose_pos hn
    positivity
  linarith

theorem prb_nonneg (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V) (S : KSet V (j + 2)) : 0 ≤ prb A F j S :=
  div_nonneg (prod_nonneg fun u _ => (Nat.cast_nonneg F).trans (wt_bounds hs u).1)
    (W_pos hs hF hn).le

/-- `π_S ≤ 2^{j+2} F / C(n, j+1)`. -/
theorem prb_le (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V) (S : KSet V (j + 2)) :
    prb A F j S ≤ 2 ^ (j + 2) * F / ((Fintype.card V).choose (j + 1) : ℝ) := by
  have hW := W_ge (wt_bounds hs) (Nat.cast_nonneg F) (j + 1)
  have hWp := W_pos hs hF hn
  have hc : (0 : ℝ) < ((Fintype.card V).choose (j + 1) : ℝ) := by
    have := Nat.choose_pos hn; positivity
  have hF0 : (0 : ℝ) < F := by exact_mod_cast hF
  have hP := prod_le (wt_bounds hs) (Nat.cast_nonneg F) S.1
  rw [(mem_powersetCard.1 S.2).2] at hP
  unfold prb
  rw [div_le_div_iff₀ hWp hc]
  calc (∏ u ∈ S.1, wt A F u) * ((Fintype.card V).choose (j + 1) : ℝ)
      ≤ (2 * F) ^ (j + 2) * ((Fintype.card V).choose (j + 1) : ℝ) :=
        mul_le_mul_of_nonneg_right hP hc.le
    _ = 2 ^ (j + 2) * F * (((Fintype.card V).choose (j + 1) : ℝ) * (F : ℝ) ^ (j + 1)) := by ring
    _ ≤ 2 ^ (j + 2) * F * Wt (wt A F) (j + 1) := mul_le_mul_of_nonneg_left hW (by positivity)

theorem prb_le_one (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V)
    (hFc : (F : ℝ) * 2 ^ (j + 2) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (S : KSet V (j + 2)) : prb A F j S ≤ 1 := by
  refine (prb_le hs hF hn S).trans ?_
  have hc : (0 : ℝ) < ((Fintype.card V).choose (j + 1) : ℝ) := by
    have := Nat.choose_pos hn; positivity
  rw [div_le_one hc]
  have : ((Fintype.card V - 1).choose (j + 1) : ℝ) ≤ ((Fintype.card V).choose (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
  linarith

/-- The expected degree `μ_v = Σ_{S ∋ v} π_S` lies in `[w_v − 2Fθ, w_v]`. -/
theorem mu_bounds (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V) (v : V) :
    wt A F v - 2 * F * (2 ^ (j + 1) * (j + 1) / Fintype.card V) ≤
      ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1), prb A F j S ∧
    ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1), prb A F j S ≤ wt A F v := by
  have hw := wt_bounds hs
  have hWp := W_pos hs hF hn
  have hsum : ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1), prb A F j S =
      wt A F v * (Wt (wt A F) (j + 1) - Zt (wt A F) (j + 1) v) / Wt (wt A F) (j + 1) := by
    unfold prb
    rw [sum_subtype_filter (fun S => v ∈ S) (fun S => (∏ u ∈ S, wt A F u) / Wt (wt A F) (j + 1)),
      ← sum_div, sum_through_eq]
  rw [hsum]
  have hZ0 := Z_nonneg hw (Nat.cast_nonneg F) (j + 1) v
  have hθ := theta_le hw (by exact_mod_cast hF) j v hn
  have hwv0 : 0 ≤ wt A F v := (Nat.cast_nonneg F).trans (hw v).1
  constructor
  · rw [le_div_iff₀ hWp]
    have h1 : wt A F v * Zt (wt A F) (j + 1) v ≤
        2 * F * (2 ^ (j + 1) * (j + 1) / Fintype.card V * Wt (wt A F) (j + 1)) :=
      mul_le_mul (hw v).2 hθ hZ0 (by positivity)
    nlinarith
  · rw [div_le_iff₀ hWp]
    nlinarith

/-- The expected number of sampled forbidden sets at `v` is at most `F/4`. -/
theorem forbidden_mass (hs : ∀ u v, hdeg A u ≤ hdeg A v + F) (hF : 0 < F)
    (hn : j + 1 ≤ Fintype.card V)
    (hH : ∀ v, (hdeg H' v : ℝ) * (4 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (v : V) :
    ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H'), prb A F j S ≤ (F : ℝ) / 4 := by
  have hc : (0 : ℝ) < ((Fintype.card V).choose (j + 1) : ℝ) := by
    have := Nat.choose_pos hn; positivity
  have hcard : (univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H')).card ≤ hdeg H' v := by
    unfold hdeg
    refine card_le_card_of_injOn (fun S => S.1) (fun S hS => ?_) (fun S _ T _ h => Subtype.ext h)
    obtain ⟨-, h1, h2⟩ := mem_filter.1 hS
    exact mem_filter.2 ⟨h2, h1⟩
  calc ∑ S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H'), prb A F j S
      ≤ ∑ _S ∈ univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H'),
          2 ^ (j + 2) * F / ((Fintype.card V).choose (j + 1) : ℝ) :=
        sum_le_sum fun S _ => prb_le hs hF hn S
    _ = (univ.filter (fun S : KSet V (j + 2) => v ∈ S.1 ∧ S.1 ∈ H')).card *
          (2 ^ (j + 2) * F / ((Fintype.card V).choose (j + 1) : ℝ)) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ hdeg H' v * (2 ^ (j + 2) * F / ((Fintype.card V).choose (j + 1) : ℝ)) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
    _ ≤ (F : ℝ) / 4 := by
        have hle : ((Fintype.card V - 1).choose (j + 1) : ℝ) ≤
            ((Fintype.card V).choose (j + 1) : ℝ) := by
          exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
        have := hH v
        rw [← mul_div_assoc, div_le_div_iff₀ hc (by norm_num)]
        have hF0 : (0 : ℝ) ≤ F := Nat.cast_nonneg F
        nlinarith

end RegT

end KSSS
