/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9AsmD
public import KSSS.MomentsCor2

/-!
# §9: counting uncovered edges from A3 (A3 + Corollary 2.7)

The paper derives several "w.h.p. few uncovered edges" statements from the probabilistic
guarantee A3 and Corollary 2.7: A4 (link overlaps, §9.1), the edge-intersection bound of §9.2
("every vertex is incident to at most `n^{o(1)−β} p|U_{k+1}|` edges uncovered by `𝓜*`") and the
set `D₁` of §9.3. All of them are instances of one statement:

* `tail_rand`: Corollary 2.7 (`tail_card`) for a random set `ℛ ⊆ 𝒲` on a finite probability space
  with `Pr[𝒰 ⊆ ℛ] ≤ a^{|𝒰|} + h` for `1 ≤ |𝒰| ≤ s` and `h ≤ ε^s`;
* **`a3_tail`**: at an outcome where the conclusion of Theorem 8.1 holds (`¬ A3fail`), for any
  family `(f w)_{w ∈ 𝒲}` of pairwise disjoint `m`-sets of edges of `E`, the number of `w` such
  that no edge of `f w` is covered by the process at time `τ` is at most
  `2γ max(ρ^m |𝒲|, 1)` with probability at least `1 − s^s/γ^s`, where
  `ρ = K(|E| − 3τ)/|E|` (A3 with `Ds = ∅` and `Es = ⋃_{w ∈ 𝒰} f w`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight

/-- **Corollary 2.7 for a random set on a finite probability space**, with an additive error. -/
theorem tail_rand {Ω W : Type*} [Fintype Ω] [Fintype W] [DecidableEq W] [Nonempty W]
    (μ : Ω → ℝ) (hμ0 : ∀ ω, 0 ≤ μ ω) (hμ1 : ∑ ω, μ ω = 1) (Rs : Ω → Finset W) {a h ε γ : ℝ}
    {s : ℕ} (ha : 0 ≤ a) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεW : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1) (hh : h ≤ ε ^ s) (hγ : 0 < γ)
    (hpr : ∀ U : Finset W, 1 ≤ U.card → U.card ≤ s →
      ∑ ω, μ ω * (if U ⊆ Rs ω then 1 else 0) ≤ a ^ U.card + h) :
    ∑ ω, μ ω * (if 2 * γ * max (a * Fintype.card W) 1 ≤ (Rs ω).card then 1 else 0) ≤
      (s : ℝ) ^ s / γ ^ s := by
  classical
  set P : Finset W → ℝ := fun R => ∑ ω, μ ω * (if Rs ω = R then 1 else 0) with hP
  have hP0 : ∀ R, 0 ≤ P R := fun R => sum_nonneg fun ω _ => mul_nonneg (hμ0 ω) ind_nonneg'
  have hsub : ∀ U : Finset W, prSub P U = ∑ ω, μ ω * (if U ⊆ Rs ω then 1 else 0) := by
    intro U
    unfold prSub
    exact sum_law μ Rs (fun R => if U ⊆ R then (1 : ℝ) else 0)
  have hpr' : ∀ U : Finset W, U.card ≤ s → prSub P U ≤ 1 * (a + ε) ^ U.card := by
    intro U hU
    rw [hsub, one_mul]
    rcases Nat.eq_zero_or_pos U.card with h0 | h0
    · rw [card_eq_zero.1 h0]
      simp only [empty_subset, if_true, mul_one, hμ1, card_empty, pow_zero, le_refl]
    · have h1 := hpr U h0 hU
      have h2 : h ≤ ε ^ U.card := hh.trans (pow_le_pow_of_le_one hε0 hε1 hU)
      have h3 := pow_add_pow_le ha hε0 (n := U.card) (by omega)
      linarith
  have ht := tail_card hP0 one_pos ha hε0 hεW hpr' hγ
  rw [one_mul] at ht
  refine le_trans (le_of_eq ?_) ht
  rw [sum_filter]
  refine (sum_law μ Rs (fun R => if 2 * γ * max (a * Fintype.card W) 1 ≤ (R.card : ℝ)
    then (1 : ℝ) else 0)).symm.trans (sum_congr rfl fun R _ => ?_)
  split_ifs <;> simp [hP]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **A3 + Corollary 2.7**: few `m`-sets of a disjoint family are left uncovered by the process. -/
theorem a3_tail {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {β K b α : ℝ} {E0 A0 : Finset (Finset V)}
    {Jf : ℕ → Finset (Finset (Finset V))} (hA3 : ¬ A3fail g U k β K b α E0 A0 Jf) {τ : ℕ}
    (hτ : τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊)
    {W : Type*} [Fintype W] [DecidableEq W] [Nonempty W] (f : W → Finset (Finset V)) (m : ℕ)
    (hf : ∀ w, f w ⊆ E0) (hfm : ∀ w, (f w).card = m)
    (hfd : ∀ w w', w ≠ w' → Disjoint (f w) (f w')) {ε γ : ℝ} {s : ℕ}
    (hρ : 0 ≤ K * (((E0.card : ℝ) - 3 * τ) / E0.card)) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεW : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α β ≤ ε ^ s) (hγ : 0 < γ) :
    pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊ A0.card.factorial) (fun ω =>
      2 * γ * max ((K * (((E0.card : ℝ) - 3 * τ) / E0.card)) ^ m * Fintype.card W) 1 ≤
        ((univ.filter (fun w => Disjoint (f w)
          (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))).card : ℝ)) ≤
      (s : ℝ) ^ s / γ ^ s := by
  classical
  set L := ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊
  set ρ := K * (((E0.card : ℝ) - 3 * τ) / E0.card) with hρdef
  have hpmf : IsPMF (unifP L A0.card.factorial) := isPMF_unifP (Nat.factorial_pos _)
  unfold A3fail at hA3
  push_neg at hA3
  have h3 := hA3 τ hτ
  set Rs : (Fin L → Fin A0.card.factorial) → Finset W := fun ω =>
    univ.filter (fun w => Disjoint (f w) (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))
  have hpr : ∀ Us : Finset W, 1 ≤ Us.card → Us.card ≤ s →
      ∑ ω, pw (unifP L A0.card.factorial) ω * (if Us ⊆ Rs ω then 1 else 0) ≤
        (ρ ^ m) ^ Us.card + 2 * h81 (Fintype.card V) (U k).card b α β := by
    intro Us _ _
    have hcard : (Us.biUnion f).card = m * Us.card := by
      rw [card_biUnion (fun w _ w' _ hww' => hfd w w' hww'), sum_const_nat (fun w _ => hfm w),
        mul_comm]
    have h := h3 ∅ (empty_subset _) (Us.biUnion f) (biUnion_subset.2 fun w _ => hf w)
    rw [card_empty, pow_zero, one_mul, hcard, pow_mul] at h
    refine le_trans (le_of_eq ?_) h
    unfold pProb pE
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    refine ite_one_zero_congr ⟨fun hU => ⟨empty_subset _, ?_⟩, fun hU w hw => ?_⟩
    · rw [disjoint_biUnion_left]
      intro w hw
      exact (mem_filter.1 (hU hw)).2
    · have := (disjoint_biUnion_left _ _ _).1 hU.2 w hw
      exact mem_filter.2 ⟨mem_univ _, this⟩
  have ht := tail_rand (pw (unifP L A0.card.factorial)) (pw_nonneg hpmf) (sum_pw hpmf) Rs
    (pow_nonneg hρ m) hε0 hε1 hεW hh hγ hpr
  refine le_trans (le_of_eq ?_) ht
  unfold pProb pE
  rfl

end KSSS.Sec9
