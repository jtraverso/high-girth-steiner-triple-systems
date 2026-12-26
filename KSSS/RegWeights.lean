/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib

/-!
# Lemma 4.2: the weights of one regularization round

For vertex weights `w` with `F ≤ w ≤ 2F` and `W = Σ_{|T| = j} Π_{u ∈ T} w_u`, the sampling
probability of a `(j+1)`-set `S` is `Π_{u ∈ S} w_u / W`. Here:

* `sum_filter_mem_powersetCard`: the `(j+1)`-sets through `v` are the sets `insert v T`,
  `T ⊆ V ∖ {v}`, `|T| = j`;
* `sum_through_eq`: `Σ_{S ∋ v} Π_S w = w_v (W − Z_v)`, `Z_v = Σ_{T ∋ v, |T| = j} Π_T w`;
* `Z_le`, `W_ge`: `Z_v ≤ C(n−1, j−1) (2F)^j` and `W ≥ C(n, j) F^j`, so that the expected degree of
  `v` is `w_v (1 − θ_v)` with `0 ≤ θ_v ≤ 2^j j / n` (`theta_le`).
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree of `v` in the hypergraph `A`. -/
def hdeg (A : Finset (Finset V)) (v : V) : ℕ := (A.filter (fun e => v ∈ e)).card

namespace RegT

theorem sum_filter_mem_powersetCard (v : V) (j : ℕ) (f : Finset V → ℝ) :
    ∑ S ∈ (powersetCard (j + 1) (univ : Finset V)).filter (fun S => v ∈ S), f S =
      ∑ T ∈ powersetCard j ((univ : Finset V).erase v), f (insert v T) := by
  refine sum_nbij' (fun S => S.erase v) (fun T => insert v T) ?_ ?_ ?_ ?_ ?_
  · intro S hS
    obtain ⟨h1, h2⟩ := mem_filter.1 hS
    rw [mem_powersetCard] at h1 ⊢
    refine ⟨erase_subset_erase v h1.1, ?_⟩
    rw [card_erase_of_mem h2, h1.2]; rfl
  · intro T hT
    rw [mem_powersetCard] at hT
    have hv : v ∉ T := fun h => by simpa using hT.1 h
    refine mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, mem_insert_self _ _⟩
    rw [card_insert_of_notMem hv, hT.2]
  · intro S hS
    exact insert_erase (mem_filter.1 hS).2
  · intro T hT
    rw [mem_powersetCard] at hT
    have hv : v ∉ T := fun h => by simpa using hT.1 h
    exact erase_insert hv
  · intro S hS
    rw [insert_erase (mem_filter.1 hS).2]

theorem filter_not_mem_powersetCard (v : V) (j : ℕ) :
    (powersetCard j (univ : Finset V)).filter (fun T => v ∉ T) =
      powersetCard j ((univ : Finset V).erase v) := by
  ext T
  simp only [mem_filter, mem_powersetCard, subset_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun x hx => mem_erase.2 ⟨fun h => h2 (h ▸ hx), mem_univ _⟩, h1⟩
  · rintro ⟨h1, h2⟩
    exact ⟨h2, fun h => by simpa using h1 h⟩

/-- `W = Σ_{|T| = j} Π_T w`. -/
noncomputable def Wt (w : V → ℝ) (j : ℕ) : ℝ :=
  ∑ T ∈ powersetCard j (univ : Finset V), ∏ u ∈ T, w u

/-- `Z_v = Σ_{|T| = j, v ∈ T} Π_T w`. -/
noncomputable def Zt (w : V → ℝ) (j : ℕ) (v : V) : ℝ :=
  ∑ T ∈ (powersetCard j (univ : Finset V)).filter (fun T => v ∈ T), ∏ u ∈ T, w u

theorem sum_through_eq (w : V → ℝ) (j : ℕ) (v : V) :
    ∑ S ∈ (powersetCard (j + 1) (univ : Finset V)).filter (fun S => v ∈ S), ∏ u ∈ S, w u =
      w v * (Wt w j - Zt w j v) := by
  rw [sum_filter_mem_powersetCard]
  have h1 : Wt w j - Zt w j v =
      ∑ T ∈ powersetCard j ((univ : Finset V).erase v), ∏ u ∈ T, w u := by
    unfold Wt Zt
    rw [← sum_filter_add_sum_filter_not (powersetCard j (univ : Finset V)) (fun T => v ∈ T),
      filter_not_mem_powersetCard]
    ring
  rw [h1, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  have hv : v ∉ T := fun h => by simpa using (mem_powersetCard.1 hT).1 h
  rw [prod_insert hv]

variable {w : V → ℝ} {F : ℝ}

theorem prod_le (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 ≤ F) (T : Finset V) :
    ∏ u ∈ T, w u ≤ (2 * F) ^ T.card := by
  calc ∏ u ∈ T, w u ≤ ∏ _u ∈ T, 2 * F :=
        prod_le_prod₀ (fun u _ => hF.trans (hw u).1) fun u _ => (hw u).2
    _ = (2 * F) ^ T.card := by rw [prod_const]

theorem le_prod (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 ≤ F) (T : Finset V) :
    F ^ T.card ≤ ∏ u ∈ T, w u := by
  calc F ^ T.card = ∏ _u ∈ T, F := by rw [prod_const]
    _ ≤ ∏ u ∈ T, w u := prod_le_prod₀ (fun _ _ => hF) fun u _ => (hw u).1

theorem W_ge (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 ≤ F) (j : ℕ) :
    ((Fintype.card V).choose j : ℝ) * F ^ j ≤ Wt w j := by
  unfold Wt
  calc ((Fintype.card V).choose j : ℝ) * F ^ j = ∑ _T ∈ powersetCard j (univ : Finset V), F ^ j := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]
    _ ≤ _ := sum_le_sum fun T hT => by
        rw [← (mem_powersetCard.1 hT).2]; exact le_prod hw hF T

theorem Z_le (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 ≤ F) (j : ℕ) (v : V) :
    Zt w (j + 1) v ≤ ((Fintype.card V - 1).choose j : ℝ) * (2 * F) ^ (j + 1) := by
  unfold Zt
  rw [sum_filter_mem_powersetCard]
  calc ∑ T ∈ powersetCard j ((univ : Finset V).erase v), ∏ u ∈ insert v T, w u
      ≤ ∑ _T ∈ powersetCard j ((univ : Finset V).erase v), (2 * F) ^ (j + 1) := by
        refine sum_le_sum fun T hT => ?_
        have hv : v ∉ T := fun h => by simpa using (mem_powersetCard.1 hT).1 h
        have := prod_le hw hF (insert v T)
        rwa [card_insert_of_notMem hv, (mem_powersetCard.1 hT).2] at this
    _ = _ := by
        rw [sum_const, card_powersetCard, card_erase_of_mem (mem_univ v), card_univ,
          nsmul_eq_mul]

theorem Z_nonneg (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 ≤ F) (j : ℕ) (v : V) :
    0 ≤ Zt w j v :=
  sum_nonneg fun T _ => (pow_nonneg hF _).trans (le_prod hw hF T)

/-- `Z_v / W ≤ 2^{j+1} (j+1)/n`. -/
theorem theta_le (hw : ∀ v, F ≤ w v ∧ w v ≤ 2 * F) (hF : 0 < F) (j : ℕ) (v : V)
    (hn : j + 1 ≤ Fintype.card V) :
    Zt w (j + 1) v ≤ 2 ^ (j + 1) * (j + 1) / Fintype.card V * Wt w (j + 1) := by
  set n := Fintype.card V with hn_def
  have hn1 : 1 ≤ n := le_trans (Nat.le_add_left 1 j) hn
  have hid : (n : ℝ) * ((n - 1).choose j : ℝ) = (n.choose (j + 1) : ℝ) * (j + 1) := by
    have := Nat.add_one_mul_choose_eq (n - 1) j
    rw [Nat.sub_add_cancel hn1] at this
    exact_mod_cast this
  have hW := W_ge hw hF.le (j + 1)
  have hZ := Z_le hw hF.le j v
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  rw [div_mul_eq_mul_div, le_div_iff₀ hn0]
  have hF' : (0 : ℝ) ≤ F ^ (j + 1) := by positivity
  calc Zt w (j + 1) v * n ≤ ((n - 1).choose j : ℝ) * (2 * F) ^ (j + 1) * n :=
        mul_le_mul_of_nonneg_right hZ hn0.le
    _ = 2 ^ (j + 1) * (j + 1) * ((n.choose (j + 1) : ℝ) * F ^ (j + 1)) := by
        rw [mul_pow, mul_comm _ (n : ℝ), ← mul_assoc, ← mul_assoc, hid]; ring
    _ ≤ 2 ^ (j + 1) * (j + 1) * Wt w (j + 1) :=
        mul_le_mul_of_nonneg_left hW (by positivity)

end RegT

end KSSS
