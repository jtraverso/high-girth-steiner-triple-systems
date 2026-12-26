/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Counting
public import Mathlib

/-!
# Counting Erdős configurations along a vortex (the engine of Lemma 6.2)

Fix a vortex `V = U₀ ⊇ U₁ ⊇ ⋯ ⊇ U_k`, `n = |U_k|`. The level `lev(T)` of a triangle is the
largest `i ≤ k` with `T ⊆ U_i`. For a nonempty set `𝓠` of triangles and a profile
`t₀, …, t_{k−1}`, the number `#` of Erdős `J`-configurations `𝓔 ⊇ 𝓠` with exactly `t_i` triangles
of `𝓔 ∖ 𝓠` at level `i` (`i < k`) satisfies (`card_level_le`)

  `# · n^{t₀ + ⋯ + t_{k−1}} ≤ 2^{C(J,3)} (k+1)^J · n^{J − |V(𝓠)|} · Π_{i<k} |U_i|^{t_i}`,

i.e. `# ≤ O(n^{J − |V(𝓠)| − Σ t_i} Π |U_i|^{t_i})`, the bound (6.1)–(6.3) of the proof of Lemma 6.2.
The proof follows the paper: with `W = V(𝓔) ∖ V(𝓠)` and `v_i` the number of vertices of `W` at
level `i`, Lemma 2.1(2) gives the prefix bounds `v₀ + ⋯ + v_i ≤ t₀ + ⋯ + t_i` (`prefix_le`), and
summation by parts (`abel_mul`) gives `Π_{w ∈ W} |U_{lev w}| · n^{Σ t} ≤ n^{|W|} Π |U_i|^{t_i}`.
Instead of summing over the profiles `(v_i)`, the configurations are counted with the weights
`1/Π_{w∈W}|U_{lev w}|`, whose total over all `|W|`-sets is at most `(k+1)^{|W|}`.

As a corollary, the Erdős `j`-configurations of `K_V` satisfy WS1 (and WS4) of Definition 6.1 with
`z = 2^{C(j,3)} (k+1)^j` (`erdos_ws1`).
-/

@[expose] public section

namespace KSSS

open Finset

/-! ### Summation by parts -/

theorem abel_add (c d : ℕ → ℝ) (k : ℕ) (hc : ∀ i < k, c (i + 1) ≤ c i)
    (hD : ∀ i < k, ∑ l ∈ range (i + 1), d l ≤ 0) :
    ∑ i ∈ range k, d i * (c i - c k) ≤ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := ih (fun i hi => hc i (by omega)) (fun i hi => hD i (by omega))
    have hid : ∑ i ∈ range (k + 1), d i * (c i - c (k + 1)) =
        ∑ i ∈ range k, d i * (c i - c k) + (∑ i ∈ range (k + 1), d i) * (c k - c (k + 1)) := by
      rw [sum_range_succ, sum_range_succ (fun i => d i), add_mul, sum_mul, ← add_assoc,
        ← sum_add_distrib]
      congr 1
      exact sum_congr rfl fun i _ => by ring
    rw [hid]
    have h2 := hD k (by omega)
    have h3 : 0 ≤ c k - c (k + 1) := by linarith [hc k (by omega)]
    nlinarith

/-- **Summation by parts, multiplicative form.** -/
theorem abel_mul (a : ℕ → ℝ) (k : ℕ) (ha : ∀ i, 0 < a i) (hmono : ∀ i < k, a (i + 1) ≤ a i)
    (v t : ℕ → ℕ) (hpre : ∀ i < k, ∑ l ∈ range (i + 1), v l ≤ ∑ l ∈ range (i + 1), t l) :
    (∏ i ∈ range (k + 1), a i ^ v i) * a k ^ (∑ i ∈ range k, t i) ≤
      a k ^ (∑ i ∈ range (k + 1), v i) * ∏ i ∈ range k, a i ^ t i := by
  set c : ℕ → ℝ := fun i => Real.log (a i)
  have hpow : ∀ i (m : ℕ), a i ^ m = Real.exp (m * c i) := by
    intro i m
    rw [Real.exp_nat_mul, Real.exp_log (ha i)]
  have hL : (∏ i ∈ range (k + 1), a i ^ v i) * a k ^ (∑ i ∈ range k, t i) =
      Real.exp (∑ i ∈ range (k + 1), (v i : ℝ) * c i + (∑ i ∈ range k, (t i : ℝ)) * c k) := by
    rw [Real.exp_add, Real.exp_sum, hpow k]
    push_cast
    congr 1
    exact prod_congr rfl fun i _ => hpow i (v i)
  have hR : a k ^ (∑ i ∈ range (k + 1), v i) * ∏ i ∈ range k, a i ^ t i =
      Real.exp ((∑ i ∈ range (k + 1), (v i : ℝ)) * c k + ∑ i ∈ range k, (t i : ℝ) * c i) := by
    rw [Real.exp_add, Real.exp_sum, hpow k]
    push_cast
    congr 1
    exact prod_congr rfl fun i _ => hpow i (t i)
  rw [hL, hR, Real.exp_le_exp]
  have hab := abel_add c (fun i => (v i : ℝ) - t i) k
    (fun i hi => Real.log_le_log (ha _) (hmono i hi))
    (fun i hi => by
      have := hpre i hi
      have : (∑ l ∈ range (i + 1), (v l : ℝ)) ≤ ∑ l ∈ range (i + 1), (t l : ℝ) := by
        exact_mod_cast this
      rw [sum_sub_distrib]; linarith)
  have hexp : ∑ i ∈ range k, ((v i : ℝ) - t i) * (c i - c k) =
      (∑ i ∈ range k, (v i : ℝ) * c i) - (∑ i ∈ range k, (t i : ℝ) * c i) -
        (∑ i ∈ range k, (v i : ℝ)) * c k + (∑ i ∈ range k, (t i : ℝ)) * c k := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [sum_range_succ (fun i => (v i : ℝ) * c i), sum_range_succ (fun i => (v i : ℝ))]
  linarith

/-! ### Levels -/

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The level of a vertex: the largest `i ≤ k` with `w ∈ U_i`. -/
def levV (U : ℕ → Finset V) (k : ℕ) (w : V) : ℕ := ((range (k + 1)).filter (fun i => w ∈ U i)).sup id

/-- The level of a triangle: the largest `i ≤ k` with `T ⊆ U_i` (Definition 6.1). -/
def lev (U : ℕ → Finset V) (k : ℕ) (T : Finset V) : ℕ :=
  ((range (k + 1)).filter (fun i => T ⊆ U i)).sup id

/-- A vortex `V = U₀ ⊇ U₁ ⊇ ⋯ ⊇ U_k`. -/
def IsVortex (U : ℕ → Finset V) (k : ℕ) : Prop := U 0 = univ ∧ ∀ i < k, U (i + 1) ⊆ U i

variable {U : ℕ → Finset V} {k : ℕ}

theorem IsVortex.anti (hU : IsVortex U k) {i i' : ℕ} (h : i ≤ i') (h' : i' ≤ k) : U i' ⊆ U i := by
  induction i' with
  | zero => obtain rfl : i = 0 := by omega
            exact subset_rfl
  | succ i' ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact subset_rfl
    · exact (hU.2 i' (by omega)).trans (ih (by omega) (by omega))

theorem levV_le (w : V) : levV U k w ≤ k :=
  Finset.sup_le fun i hi => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1)

theorem lev_le (T : Finset V) : lev U k T ≤ k :=
  Finset.sup_le fun i hi => Nat.lt_succ_iff.1 (mem_range.1 (mem_filter.1 hi).1)

theorem mem_U_levV (hU : IsVortex U k) (w : V) : w ∈ U (levV U k w) := by
  have hne : ((range (k + 1)).filter (fun i => w ∈ U i)).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), by rw [hU.1]; exact mem_univ w⟩⟩
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ hne id
  unfold levV; rw [he]; exact (mem_filter.1 hi).2

theorem le_levV {w : V} {i : ℕ} (hi : i ≤ k) (hw : w ∈ U i) : i ≤ levV U k w :=
  le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (by omega), hw⟩)

theorem lev_le_levV {T : Finset V} {w : V} (hw : w ∈ T) : lev U k T ≤ levV U k w := by
  unfold lev
  refine Finset.sup_le fun i hi => ?_
  obtain ⟨h1, h2⟩ := mem_filter.1 hi
  show i ≤ _
  exact le_levV (Nat.lt_succ_iff.1 (mem_range.1 h1)) (h2 hw)

/-! ### Weighted counting of vertex sets -/

theorem sum_powersetCard_prod_le (x : V → ℝ) (hx : ∀ w, 0 ≤ x w) (m : ℕ) :
    ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w ≤ (∑ w, x w) ^ m := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
    have hS : 0 ≤ ∑ w, x w := sum_nonneg fun w _ => hx w
    rcases isEmpty_or_nonempty V with hV | hV
    · have h0 : (univ : Finset V) = ∅ := univ_eq_empty
      rw [h0, powersetCard_eq_empty.2 (by simp)]
      simp
    -- choose an element of every nonempty set
    let pick : Finset V → V := fun W => if h : W.Nonempty then h.choose else Classical.arbitrary V
    have hpick : ∀ W ∈ powersetCard (m + 1) (univ : Finset V), pick W ∈ W := by
      intro W hW
      have hne : W.Nonempty := card_pos.1 (by rw [(mem_powersetCard.1 hW).2]; omega)
      simp only [pick, dif_pos hne]; exact hne.choose_spec
    have hinj : Set.InjOn (fun W => (pick W, W.erase (pick W)))
        (powersetCard (m + 1) (univ : Finset V)) := by
      intro W hW W' hW' h
      simp only [Prod.mk.injEq] at h
      calc W = insert (pick W) (W.erase (pick W)) := (insert_erase (hpick W hW)).symm
        _ = insert (pick W') (W'.erase (pick W')) := by rw [h.2, h.1]
        _ = W' := insert_erase (hpick W' hW')
    calc ∑ W ∈ powersetCard (m + 1) (univ : Finset V), ∏ w ∈ W, x w
        = ∑ W ∈ powersetCard (m + 1) (univ : Finset V),
            x (pick W) * ∏ w ∈ W.erase (pick W), x w :=
          sum_congr rfl fun W hW => (mul_prod_erase W x (hpick W hW)).symm
      _ = ∑ p ∈ (powersetCard (m + 1) (univ : Finset V)).image
            (fun W => (pick W, W.erase (pick W))), x p.1 * ∏ w ∈ p.2, x w := by
          rw [sum_image hinj]
      _ ≤ ∑ p ∈ (univ : Finset V) ×ˢ powersetCard m (univ : Finset V), x p.1 * ∏ w ∈ p.2, x w := by
          refine sum_le_sum_of_subset_of_nonneg ?_ fun p _ _ =>
            mul_nonneg (hx _) (prod_nonneg fun w _ => hx w)
          intro p hp
          obtain ⟨W, hW, rfl⟩ := mem_image.1 hp
          refine mem_product.2 ⟨mem_univ _, mem_powersetCard.2 ⟨subset_univ _, ?_⟩⟩
          rw [card_erase_of_mem (hpick W hW), (mem_powersetCard.1 hW).2]; rfl
      _ = (∑ w, x w) * ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w := by
          rw [sum_product, sum_mul]
          exact sum_congr rfl fun w _ => by rw [mul_sum]
      _ ≤ (∑ w, x w) * (∑ w, x w) ^ m := mul_le_mul_of_nonneg_left ih hS
      _ = (∑ w, x w) ^ (m + 1) := by ring

theorem sum_inv_level_le (hU : IsVortex U k) :
    ∑ w, (1 : ℝ) / (U (levV U k w)).card ≤ k + 1 := by
  rw [← sum_fiberwise_of_maps_to (s := univ) (t := range (k + 1)) (g := levV U k)
    (fun w _ => mem_range.2 (by have := levV_le (U := U) (k := k) w; omega))]
  calc ∑ i ∈ range (k + 1), ∑ w ∈ univ.filter (fun w => levV U k w = i),
        (1 : ℝ) / (U (levV U k w)).card
      ≤ ∑ _i ∈ range (k + 1), (1 : ℝ) := by
        refine sum_le_sum fun i _ => ?_
        rw [sum_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], sum_const, nsmul_eq_mul]
        have hsub : univ.filter (fun w => levV U k w = i) ⊆ U i := by
          intro w hw
          have := mem_U_levV hU w
          rwa [(mem_filter.1 hw).2] at this
        have hc := card_le_card hsub
        rcases Nat.eq_zero_or_pos (U i).card with h0 | hpos
        · rw [h0] at hc ⊢; simp at hc; simp [hc]
        · rw [mul_one_div, div_le_one (by exact_mod_cast hpos)]
          exact_mod_cast hc
    _ = k + 1 := by simp

end KSSS
