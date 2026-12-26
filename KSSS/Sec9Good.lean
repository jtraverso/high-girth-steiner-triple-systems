/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9B2

/-!
# §9.2: the uniform A3 bounds on the good event of stages A–B

`consist_inst` needs, on a good event, uniform bounds `a₁, a₂` for the two (outcome-dependent)
bases of A3, `K|E(G*)|/|𝒜*|` and `K(|E(G*)| − 3L)/|E(G*)|` (`L = Lp`, the length of the process).

* `size_facts`: `p n² ≤ 4|E(G*)|` and `p² q n |E(G*)| ≤ 24|𝒜*|` (as in `as_card_bounds`);
* `a1_le`: `K|E(G*)|/|𝒜*| ≤ 24K/(p²qn)`;
* `a2_bounds`: `0 ≤ K(|E| − 3L)/|E| ≤ K n^{−β₈}` when `3 ≤ n^{−β₈}|E|`;
* **`good_A3_bounds`**: both, at every outcome of `GoodAB` (the form of `hGood` in `consist_inst`),
  with `a₁ = 24K/(p²qn)`, `a₂ = Kn^{−β₈}`, under the slack `12 ≤ n^{−β₈} p n²`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The two size facts behind `as_card_bounds`. -/
theorem size_facts {U : ℕ → Finset V} {k ℓ g : ℕ} {G A R As : Finset (Finset V)}
    {p q ξ K ε β C : ℝ} (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k)
    (hG : ∀ x ∈ G, x.card = 2 ∧ x ⊆ U k) (hA : ∀ t ∈ A, t.card = 3 ∧ tEdges t ⊆ G)
    (hR : ∀ x ∈ R, IsCross U k x) (hTyp : IterTyp U k ℓ G A p q ξ 4) (hξ0 : 0 ≤ ξ)
    (hξ : ξ ≤ 1 / 8) (hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8)
    (hreg : RegOut (Gstar U k G R) (Astar0 A (Gstar U k G R)) As (U k).card (p * √q))
    (hq0 : 0 < q) (hsl : SlackB g K β ε C ((U k).card : ℝ) p q) :
    p * ((U k).card : ℝ) ^ 2 ≤ 4 * ((Gstar U k G R).card : ℝ) ∧
      p ^ 2 * q * (U k).card * (Gstar U k G R).card ≤ 24 * (As.card : ℝ) := by
  obtain ⟨hn1, hp0, hp1, -, -, -, -, -, -, -, -, -, -, hN1'⟩ := hsl
  set n : ℝ := ((U k).card : ℝ) with hn
  set Gs := Gstar U k G R
  have hn0 : 0 < n := by linarith
  have hGs : ∀ x ∈ Gs, x ∈ G := fun x hx => (mem_Gstar.1 hx).1
  have hGs2 : ∀ x ∈ Gs, x.card = 2 := fun x hx => (hG x (hGs x hx)).1
  have hA' : ∀ t ∈ As, t.card = 3 ∧ tEdges t ⊆ Gs := by
    intro t ht
    obtain ⟨htA, hts⟩ := mem_filter.1 (hreg.1 ht)
    exact ⟨(hA t htA).1, hts⟩
  have hmG := card_Gstar_ge hkℓ hsub hG hR hTyp
  have hm : p * n ^ 2 ≤ 4 * (Gs.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ p * n)
    have h2 := mul_le_mul_of_nonneg_right hξ (by positivity : (0 : ℝ) ≤ p * n * n)
    have h3 : (0 : ℝ) ≤ p * n * n := by positivity
    nlinarith
  have hm0 : 0 < (Gs.card : ℝ) := by
    have : 0 < p * n ^ 2 := by positivity
    linarith
  have hne : Gs.Nonempty := card_pos.1 (by exact_mod_cast hm0)
  refine ⟨hm, ?_⟩
  have hav := avg_regOut hGs2 hA' hne hreg.2
  rw [mul_pow, Real.sq_sqrt hq0.le] at hav
  have hc : 0 ≤ p ^ 2 * q * n / 4 := by positivity
  have hlo := (abs_le.1 hav).1
  have h1 : n ^ (-(1 / 4 : ℝ)) * (p ^ 2 * q * n / 4) ≤ 1 / 2 * (p ^ 2 * q * n / 4) :=
    mul_le_mul_of_nonneg_right hN1' hc
  have h2 : p ^ 2 * q * n / 8 ≤ 3 * (As.card : ℝ) / Gs.card := by linarith
  rw [le_div_iff₀ hm0] at h2
  linarith

/-- The first A3 base. -/
theorem a1_le {K p q n E A : ℝ} (hK : 0 ≤ K) (hp : 0 < p) (hq : 0 < q) (hn : 0 < n) (hA : 0 < A)
    (h24 : p ^ 2 * q * n * E ≤ 24 * A) : K * E / A ≤ 24 * K / (p ^ 2 * q * n) := by
  have hd : 0 < p ^ 2 * q * n := by positivity
  rw [div_le_div_iff₀ hA hd]
  have := mul_le_mul_of_nonneg_left h24 hK
  nlinarith

/-- The second A3 base. -/
theorem a2_bounds (U : ℕ → Finset V) (k : ℕ) {β8 K : ℝ} (E0 : Finset (Finset V)) (hK : 0 ≤ K)
    (h3 : 3 ≤ ((U k).card : ℝ) ^ (-β8) * E0.card) :
    0 ≤ K * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ∧
      K * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ≤ K * ((U k).card : ℝ) ^ (-β8) := by
  set t := ((U k).card : ℝ) ^ (-β8) with ht
  set e : ℝ := (E0.card : ℝ) with he
  have he0 : 0 < e := by
    by_contra h
    have : e = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [this, mul_zero] at h3; linarith
  set x := (1 - t) * e / 3 with hx
  have hL : (Lp U k β8 E0 : ℝ) = ⌈x⌉₊ := rfl
  have hup : x ≤ ⌈x⌉₊ := Nat.le_ceil x
  constructor
  · refine mul_nonneg hK (div_nonneg ?_ he0.le)
    rw [hL]
    by_cases hx0 : 0 ≤ x
    · have := Nat.ceil_lt_add_one hx0
      have : 3 * (⌈x⌉₊ : ℝ) < 3 * x + 3 := by linarith
      have e3 : 3 * x = e - t * e := by rw [hx]; ring
      nlinarith
    · have : ⌈x⌉₊ = 0 := Nat.ceil_eq_zero.2 (le_of_lt (not_le.1 hx0))
      rw [this, Nat.cast_zero, mul_zero, sub_zero]; exact he0.le
  · refine mul_le_mul_of_nonneg_left ?_ hK
    rw [div_le_iff₀ he0, hL]
    have e3 : 3 * x = e - t * e := by rw [hx]; ring
    nlinarith

open Classical in
/-- **The uniform A3 bounds on `GoodAB`** (the hypothesis `hGood` of `consist_inst`). -/
theorem good_A3_bounds {U : ℕ → Finset V} {k ℓ g T : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D : Finset (Finset V)} {p q ξ K ε β C K8 β8 : ℝ} (ω : Finset V → Bool)
    (e : Fin T → Finset (Finset V) → Bool) (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k)
    (hG : ∀ x ∈ G, x.card = 2 ∧ x ⊆ U k) (hA : ∀ t ∈ A, t.card = 3 ∧ tEdges t ⊆ G)
    (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 8) (hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8)
    (hq0 : 0 < q) (hβ1 : β ≤ 1) (hsl : SlackB g K β ε C ((U k).card : ℝ) p q) (hK8 : 0 ≤ K8)
    (h12 : 12 ≤ ((U k).card : ℝ) ^ (-β8) * (p * ((U k).card : ℝ) ^ 2))
    (hgood : GoodAB U k ℓ g F p q ξ K ε β T G A I D ω e) :
    K8 * (GsOf U k G ω).card / (AsOf U k G A p q ω).card ≤
        24 * K8 / (p ^ 2 * q * (U k).card) ∧
      0 ≤ K8 * ((((GsOf U k G ω).card : ℝ) - 3 * Lp U k β8 (GsOf U k G ω)) /
        (GsOf U k G ω).card) ∧
      K8 * ((((GsOf U k G ω).card : ℝ) - 3 * Lp U k β8 (GsOf U k G ω)) /
        (GsOf U k G ω).card) ≤ K8 * ((U k).card : ℝ) ^ (-β8) := by
  obtain ⟨⟨-, hTyp, -⟩, hreg, -, -⟩ := hgood
  have hR : ∀ x ∈ resR U k G ω, IsCross U k x := fun x hx => (mem_filter.1 hx).2.1
  have hsz := size_facts hkℓ hsub hG hA hR hTyp hξ0 hξ hU1 hreg hq0 hsl
  have hcb := as_card_bounds hkℓ hsub hG hA hR hTyp hξ0 hξ hU1 hreg hq0 hβ1 hsl
  have hn1 : (1 : ℝ) ≤ (U k).card := hsl.1
  have hp : 0 < p := hsl.2.1
  have hAs : (0 : ℝ) < (AsOf U k G A p q ω).card := lt_of_lt_of_le (by linarith) hcb.1
  refine ⟨a1_le hK8 hp hq0 (by linarith) hAs hsz.2, a2_bounds U k _ hK8 ?_⟩
  have ht : 0 ≤ ((U k).card : ℝ) ^ (-β8) := Real.rpow_nonneg (by linarith) _
  have := mul_le_mul_of_nonneg_left hsz.1 ht
  show 3 ≤ ((U k).card : ℝ) ^ (-β8) * ((Gstar U k G (resR U k G ω)).card : ℝ)
  nlinarith

end KSSS.Sec9
