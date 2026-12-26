/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.SeqProb
public import KSSS.MatchSparse

/-!
# Lemma 4.2(3): finite probability tools for the coupling

* `sum_push`: the image of a product law under a coordinatewise map is the product of the image
  laws.
* `sum_bern_and`: the coordinatewise `AND` of two independent Bernoulli families with
  probabilities `ψ₁, ψ₂` is a Bernoulli family with probabilities `ψ₁ψ₂`.
* `condK`: the conditional law of a random point `x` of a finite set (law `Q`) given a coin of
  probability `p ≥ 1 − Q(x₀)` that is `false` only if `x = x₀`; `mix_condK` is the mixture
  identity `(1 − p)·condK false + p·condK true = Q`.
-/

@[expose] public section

namespace KSSS.RegC

open Finset Pseudorandom

section Push

variable {ι α β : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [Fintype β] [DecidableEq β]

/-- The image of a product law under a coordinatewise map. -/
theorem sum_push (P : ι → α → ℝ) (φ : α → β) (f : (ι → β) → ℝ) :
    ∑ x : ι → α, (∏ i, P i (x i)) * f (fun i => φ (x i)) =
      ∑ y : ι → β, (∏ i, ∑ a ∈ univ.filter (fun a => φ a = y i), P i a) * f y := by
  rw [← Finset.sum_fiberwise (s := (univ : Finset (ι → α))) (g := fun x => fun i => φ (x i))]
  refine Fintype.sum_congr _ _ fun y => ?_
  rw [Finset.prod_univ_sum, sum_mul]
  have hset : (univ : Finset (ι → α)).filter (fun x => (fun i => φ (x i)) = y) =
      Fintype.piFinset (fun i => univ.filter (fun a => φ a = y i)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, funext_iff]
  rw [hset]
  refine sum_congr rfl fun x hx => ?_
  have hxy : (fun i => φ (x i)) = y :=
    funext fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hx i)).2
  rw [hxy]

end Push

section And

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem sum_bern_and (ψ₁ ψ₂ : ι → ℝ) (f : (ι → Bool) → ℝ) :
    ∑ b : ι → Bool, ∑ c : ι → Bool, pw (bernLaw ψ₁) b * pw (bernLaw ψ₂) c *
        f (fun i => b i && c i) =
      ∑ y : ι → Bool, pw (bernLaw (fun i => ψ₁ i * ψ₂ i)) y * f y := by
  set P : ι → Bool × Bool → ℝ := fun i a => bernLaw ψ₁ i a.1 * bernLaw ψ₂ i a.2
  have h1 : ∑ b : ι → Bool, ∑ c : ι → Bool, pw (bernLaw ψ₁) b * pw (bernLaw ψ₂) c *
        f (fun i => b i && c i) =
      ∑ z : ι → Bool × Bool, (∏ i, P i (z i)) * f (fun i => (fun a : Bool × Bool => a.1 && a.2) (z i)) := by
    rw [← Fintype.sum_prod_type', ← (Equiv.arrowProdEquivProdArrow ι (fun _ => Bool) (fun _ => Bool)).sum_comp]
    refine Fintype.sum_congr _ _ fun z => ?_
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, pw, P, prod_mul_distrib]
  rw [h1]
  refine (sum_push P (fun a : Bool × Bool => a.1 && a.2) f).trans ?_
  refine Fintype.sum_congr _ _ fun y => ?_
  congr 1
  unfold pw
  refine Fintype.prod_congr _ _ fun i => ?_
  rw [sum_filter, Fintype.sum_prod_type]
  cases h : y i <;> simp [P, bernLaw] <;> ring

end And

section Cond

variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The conditional law of `x` given the coin (see the module docstring). -/
noncomputable def condK (Q : X → ℝ) (x₀ : X) (p : ℝ) : Bool → X → ℝ
  | false, x => if x = x₀ then 1 else 0
  | true, x => if p = 0 then (if x = x₀ then 1 else 0) else
      (Q x - (1 - p) * (if x = x₀ then 1 else 0)) / p

variable {Q : X → ℝ} {x₀ : X} {p : ℝ}

theorem condK_nonneg (hQ : ∀ x, 0 ≤ Q x) (hp : 1 - Q x₀ ≤ p) (hp0 : 0 ≤ p) (g : Bool) (x : X) :
    0 ≤ condK Q x₀ p g x := by
  cases g
  · simp only [condK]; split_ifs <;> norm_num
  · simp only [condK]
    by_cases hp' : p = 0
    · rw [if_pos hp']; split_ifs <;> norm_num
    · rw [if_neg hp']
      refine div_nonneg ?_ hp0
      by_cases hx : x = x₀
      · subst hx; rw [if_pos rfl]; linarith
      · rw [if_neg hx]; simpa using hQ x

theorem condK_sum (hQ1 : ∑ x, Q x = 1) (g : Bool) : ∑ x, condK Q x₀ p g x = 1 := by
  cases g
  · simp [condK]
  · simp only [condK]
    split_ifs with h
    · simp
    · rw [← sum_div, sum_sub_distrib, hQ1, ← mul_sum]
      simp only [sum_ite_eq', mem_univ, if_true, mul_one]
      field_simp
      ring

theorem condK_false_ne (x : X) (h : condK Q x₀ p false x ≠ 0) : x = x₀ := by
  simp only [condK] at h
  by_contra hx; exact h (if_neg hx)

/-- The mixture identity. -/
theorem mix_condK (hQ : ∀ x, 0 ≤ Q x) (hQ1 : ∑ x, Q x = 1) (hp : 1 - Q x₀ ≤ p) (x : X) :
    (1 - p) * condK Q x₀ p false x + p * condK Q x₀ p true x = Q x := by
  simp only [condK]
  by_cases hp0 : p = 0
  · subst hp0
    simp only [if_true, sub_zero, one_mul, zero_mul, add_zero]
    -- `Q x₀ = 1`, so `Q` is the point mass at `x₀`
    have hle : Q x₀ ≤ 1 := by
      rw [← hQ1]; exact single_le_sum (fun y _ => hQ y) (mem_univ x₀)
    have hx₀ : Q x₀ = 1 := by linarith
    split_ifs with hx
    · rw [hx, hx₀]
    · have hrest : ∑ y ∈ univ.erase x₀, Q y = 0 := by
        rw [← add_sum_erase _ _ (mem_univ x₀), hx₀] at hQ1; linarith
      have := (sum_eq_zero_iff_of_nonneg (fun y _ => hQ y)).1 hrest x
        (mem_erase.2 ⟨hx, mem_univ x⟩)
      rw [this]
  · rw [if_neg hp0]
    field_simp
    ring

end Cond

end KSSS.RegC
