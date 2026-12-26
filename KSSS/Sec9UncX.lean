/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreD
public import KSSS.Sec9B2W

/-!
# §9.3: the tail of `|uncX v|` (A3 + Corollary 2.7 with `m = 1`)

The crossing analogue of `degL_tail`: at an outcome where A3 holds, the number of `u ∈ U_{k+1}`
with `vu ∈ G*` left uncovered by the process is below `2γ max(ρ|U_k|, 1)` with probability
`≥ 1 − s^s/γ^s` (`ρ = K(|E| − 3τ)/|E|`). With `Wv_sdiff_le` and `degL_tail` this gives the paper's
"`|N_R(v) △ W_v| ≤ n^{o(1)−β} p|U_{k+1}|`".

* **`uncX_tail`**: the bound over the process at a fixed A3-outcome;
* **`unc_term`**: the same on a guarded event `gd` (shape of `deg_term`), for the union bound.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `uncX` injects into the uncovered `E0`-edges at `v`. -/
theorem uncX_card_le {U : ℕ → Finset V} {k : ℕ} {E0 C : Finset (Finset V)} (v : V) :
    (uncX U k E0 C v).card ≤
      (univ.filter (fun w : {u : V // ({v, u} : Finset V) ∈ E0} =>
        Disjoint ({{v, w.1}} : Finset (Finset V)) (edgesOf C))).card := by
  classical
  refine (card_le_card ?_).trans (card_image_le
    (f := fun w : {u : V // ({v, u} : Finset V) ∈ E0} => w.1))
  intro u hu
  obtain ⟨-, huE, huC⟩ := mem_filter.1 hu
  refine mem_image.2 ⟨⟨u, huE⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
  rw [disjoint_singleton_left]; exact huC

omit [Fintype V] in
/-- Distinct `u` give distinct pairs `{v, u}`. -/
theorem pair_inj_right {v u u' : V} (h : ({v, u} : Finset V) = {v, u'}) : u = u' := by
  have hu : u ∈ ({v, u'} : Finset V) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at hu
  rcases hu with hu | hu
  · have hu' : u' ∈ ({v, u} : Finset V) := h.symm ▸ (by simp)
    simp only [mem_insert, mem_singleton] at hu'
    rcases hu' with hu' | hu'
    · rw [hu, hu']
    · exact hu'.symm
  · exact hu

/-- **The tail of `|uncX v|`** (A3 + Corollary 2.7 with `m = 1`). -/
theorem uncX_tail {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {β K b α : ℝ} {E0 A0 : Finset (Finset V)}
    {Jf : ℕ → Finset (Finset (Finset V))} (hA3 : ¬ A3fail g U k β K b α E0 A0 Jf) {τ : ℕ}
    (hτ : τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊) (v : V)
    (hE0U : ∀ e ∈ E0, e ⊆ U k)
    {ε γ : ℝ} {s : ℕ} (hρ : 0 ≤ K * (((E0.card : ℝ) - 3 * τ) / E0.card)) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεW : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α β ≤ ε ^ s) (hγ : 0 < γ) :
    pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊ A0.card.factorial) (fun ω =>
      2 * γ * max (K * (((E0.card : ℝ) - 3 * τ) / E0.card) * (U k).card) 1 ≤
        ((uncX U k E0 (run ((Icc 4 g).biUnion Jf) A0 τ ω).C v).card : ℝ)) ≤
      (s : ℝ) ^ s / γ ^ s := by
  classical
  set ρ := K * (((E0.card : ℝ) - 3 * τ) / E0.card) with hρdef
  set L := ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊
  have hpmf : IsPMF (unifP L A0.card.factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hRHS : 0 ≤ (s : ℝ) ^ s / γ ^ s := by positivity
  set W := {u : V // ({v, u} : Finset V) ∈ E0}
  by_cases hW : Nonempty W
  · have hfd : ∀ w w' : W, w ≠ w' → Disjoint ({{v, w.1}} : Finset (Finset V)) {{v, w'.1}} := by
      intro w w' hne
      rw [disjoint_singleton]
      intro h
      exact hne (Subtype.ext (pair_inj_right h))
    have hWU : Fintype.card W ≤ (U k).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective (fun w : W => (⟨w.1, hE0U _ w.2 (by simp)⟩ : ↥(U k)))
        fun w w' h => Subtype.ext (congrArg (fun x : ↥(U k) => x.1) h)
    have hWn : (Fintype.card W : ℝ) ≤ (U k).card := by exact_mod_cast hWU
    have hWV : (Fintype.card W : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hWU.trans (card_le_univ _)
    have hεW' : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by push_cast; linarith) hε0) hεW
    have ht := a3_tail hA3 hτ (fun w : W => ({{v, w.1}} : Finset (Finset V))) 1
      (fun w => singleton_subset_iff.2 w.2) (fun w => card_singleton _) hfd hρ hε0 hε1 hεW' hh hγ
    refine le_trans ?_ ht
    unfold pProb pE
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf ω)
    beta_reduce
    have h1 := uncX_card_le (U := U) (k := k) (E0 := E0)
      (C := (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) v
    have h2 : 2 * γ * max (ρ ^ 1 * Fintype.card W) 1 ≤ 2 * γ * max (ρ * (U k).card) 1 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_left (max_le_max (mul_le_mul_of_nonneg_left hWn hρ) le_rfl)
        (by positivity)
    have h1' : (((uncX U k E0 (run ((Icc 4 g).biUnion Jf) A0 τ ω).C v).card : ℕ) : ℝ) ≤
        ((univ.filter (fun w : W => Disjoint ({{v, w.1}} : Finset (Finset V))
          (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))).card : ℝ) := by exact_mod_cast h1
    split_ifs with c1 c2 <;> first | exact absurd (h2.trans (c1.trans h1')) c2 | norm_num
  · refine le_trans (le_of_eq ?_) hRHS
    unfold pProb pE
    refine sum_eq_zero fun ω _ => ?_
    have h0 : (uncX U k E0 (run ((Icc 4 g).biUnion Jf) A0 τ ω).C v).card = 0 := by
      have := uncX_card_le (U := U) (k := k) (E0 := E0)
        (C := (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) v
      have hW0 : (univ : Finset W) = ∅ := univ_eq_empty_iff.2 (not_nonempty_iff.1 hW)
      rw [hW0, filter_empty, card_empty] at this
      omega
    beta_reduce
    rw [if_neg, mul_zero]
    rw [h0, Nat.cast_zero, not_le]
    have : (0 : ℝ) < max (ρ * (U k).card) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity

open Classical in
/-- **The `uncX` failure at one vertex** (on the good event, over the process). -/
theorem unc_term {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {β8 K8 b α8 : ℝ} {E0 A0 : Finset (Finset V)}
    {Jf : ℕ → Finset (Finset (Finset V))} (gd : Prop) [Decidable gd] {a2 : ℝ}
    (hgd : gd → ¬ A3fail g U k β8 K8 b α8 E0 A0 Jf ∧
      0 ≤ K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ∧
      K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ≤ a2) (v : V)
    (hE0U : ∀ e ∈ E0, e ⊆ U k)
    {ε γ : ℝ} {s : ℕ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεW : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α8 β8 ≤ ε ^ s) (hγ : 0 < γ) :
    ∑ ω : Fin (Lp U k β8 E0) → Fin A0.card.factorial, pw (unifP (Lp U k β8 E0) A0.card.factorial) ω *
      (if gd ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((uncX U k E0 (MsOf g U k β8 Jf E0 A0 ω) v).card : ℝ) then 1 else 0) ≤
      (s : ℝ) ^ s / γ ^ s := by
  have hRHS : 0 ≤ (s : ℝ) ^ s / γ ^ s := by positivity
  have hpmf : IsPMF (unifP (Lp U k β8 E0) A0.card.factorial) :=
    isPMF_unifP (Nat.factorial_pos _)
  by_cases hg : gd
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hRHS
    rw [if_neg (fun h => hg h.1), mul_zero]
  obtain ⟨hA3, hρ, hρa⟩ := hgd hg
  have ht := uncX_tail hA3 (τ := Lp U k β8 E0) le_rfl v hE0U hρ hε0 hε1 hεW hh hγ
  refine le_trans ?_ ht
  unfold pProb pE
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf ω)
  have hmono : 2 * γ * max (K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) *
      (U k).card) 1 ≤ 2 * γ * max (a2 * (U k).card) 1 :=
    mul_le_mul_of_nonneg_left (max_le_max (mul_le_mul_of_nonneg_right hρa (Nat.cast_nonneg _))
      le_rfl) (by positivity)
  unfold MsOf
  split_ifs with h1
  · beta_reduce
    split_ifs with h2
    · exact le_rfl
    · exact absurd (hmono.trans h1.2.le) h2
  · exact ite_nonneg01 _

end KSSS.Sec9
