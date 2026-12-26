/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutJ
public import KSSS.Sec9NumD

/-!
# §9: the iteration step with the parameters fixed, preparatory lemmas

* `floor_third`, `vsize`: the sizes of a structured vortex (`N ≤ |U_i|^{3^i}` for `N ≥ 64^{3^ℓ}`);
* `lev_ok`: the conditions of `regN_of` at the smaller levels (`p ≥ |U_ℓ|^{−ν}`);
* `IterGood.mono`: monotonicity in the errors and the constant;
* `slackA`: the conditions of `stage_ABC` on the reserve probability;
* `mult_ok`: `(K)^m τ ≤ ε^m` for the errors of Corollary 2.7.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `u ≤ ⌊u^{1−ρ}⌋³` for `u ≥ 64`, `ρ ≤ 1/2`. -/
theorem floor_third {u ρ : ℝ} (hu : 64 ≤ u) (hρ : ρ ≤ 1 / 2) : u ≤ ((⌊u ^ (1 - ρ)⌋₊ : ℕ) : ℝ) ^ 3 := by
  have hu0 : 0 < u := by linarith
  set v : ℝ := u ^ (1 / 6 : ℝ) with hv
  have hv0 : 0 < v := Real.rpow_pos_of_pos hu0 _
  have hv6 : v ^ 6 = u := by
    rw [hv, ← Real.rpow_mul_natCast hu0.le]; norm_num
  have hv2 : 2 ≤ v := by
    by_contra hc
    push_neg at hc
    have : v ^ 6 < 2 ^ 6 := pow_lt_pow_left₀ hc hv0.le (by norm_num)
    rw [hv6] at this; norm_num at this; linarith
  have h1 : v ^ 3 ≤ u ^ (1 - ρ) := by
    rw [hv, ← Real.rpow_mul_natCast hu0.le]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
  have h2 := Nat.lt_floor_add_one (u ^ (1 - ρ))
  have h3 : v ^ 2 ≤ ((⌊u ^ (1 - ρ)⌋₊ : ℕ) : ℝ) := by
    have h4 : v ^ 3 = v * v ^ 2 := by ring
    nlinarith only [h1, h2, h4, hv2]
  calc u = (v ^ 2) ^ 3 := by rw [← hv6]; ring
    _ ≤ _ := pow_le_pow_left₀ (by positivity) h3 3

/-- **The sizes of a structured vortex.** -/
theorem vsize {U : ℕ → Finset V} {ℓ g : ℕ} {ρ β Cws : ℝ} {F : ℕ → Finset (Finset (Finset V))}
    (hS : Structured U ℓ ρ β g Cws F) (hρ : ρ ≤ 1 / 2)
    (hN : 64 ^ 3 ^ ℓ ≤ Fintype.card V) : ∀ i ≤ ℓ, Fintype.card V ≤ (U i).card ^ 3 ^ i := by
  intro i
  induction i with
  | zero =>
    intro _
    rw [hS.1.1, card_univ, pow_zero, pow_one]
  | succ i ih =>
    intro hi
    have h1 := ih (by omega)
    have hu : 64 ≤ (U i).card := by
      by_contra hc
      push_neg at hc
      have h2 : (U i).card ^ 3 ^ i < 64 ^ 3 ^ i := Nat.pow_lt_pow_left hc (by positivity)
      have h3 : 64 ^ 3 ^ i ≤ 64 ^ 3 ^ ℓ := Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_right (by norm_num) (by omega))
      omega
    have h4 := hS.2.1 (i + 1) (by omega) hi
    rw [Nat.add_sub_cancel] at h4
    have h5 : (U i).card ≤ (U (i + 1)).card ^ 3 := by
      have := floor_third (u := ((U i).card : ℝ)) (by exact_mod_cast hu) hρ
      rw [← h4] at this
      exact_mod_cast this
    calc Fintype.card V ≤ (U i).card ^ 3 ^ i := h1
      _ ≤ ((U (i + 1)).card ^ 3) ^ 3 ^ i := Nat.pow_le_pow_left h5 _
      _ = (U (i + 1)).card ^ 3 ^ (i + 1) := by rw [← pow_mul, pow_succ, mul_comm 3]

/-- Uniform exponent. -/
theorem vsize' {U : ℕ → Finset V} {ℓ g : ℕ} {ρ β Cws : ℝ} {F : ℕ → Finset (Finset (Finset V))}
    (hS : Structured U ℓ ρ β g Cws F) (hρ : ρ ≤ 1 / 2) (hN : 64 ^ 3 ^ ℓ ≤ Fintype.card V) {i : ℕ}
    (hi : i ≤ ℓ) : Fintype.card V ≤ (U i).card ^ 3 ^ ℓ := by
  have h := vsize hS hρ hN i hi
  have h1 : 1 ≤ (U i).card := by
    by_contra hc
    have h0 : (U i).card = 0 := by omega
    rw [h0, zero_pow (by positivity)] at h
    have : 0 < 64 ^ 3 ^ ℓ := by positivity
    omega
  exact h.trans (Nat.pow_le_pow_right h1 (Nat.pow_le_pow_right (by norm_num) hi))

/-- A lower bound `x ≤ |U_i|` from `x^{3^ℓ} ≤ N`. -/
theorem card_ge {U : ℕ → Finset V} {ℓ g : ℕ} {ρ β Cws : ℝ} {F : ℕ → Finset (Finset (Finset V))}
    (hS : Structured U ℓ ρ β g Cws F) (hρ : ρ ≤ 1 / 2) (hN : 64 ^ 3 ^ ℓ ≤ Fintype.card V) {i x : ℕ}
    (hi : i ≤ ℓ) (hx : x ^ 3 ^ ℓ ≤ Fintype.card V) : x ≤ (U i).card := by
  by_contra hc
  push_neg at hc
  have h1 := vsize' hS hρ hN hi
  have h2 : (U i).card ^ 3 ^ ℓ < x ^ 3 ^ ℓ := Nat.pow_lt_pow_left hc (by positivity)
  omega

/-- **The conditions at the smaller levels.** -/
theorem lev_ok {U : ℕ → Finset V} {k ℓ g M : ℕ} {ρ β Cws ν e p y : ℝ}
    {F : ℕ → Finset (Finset (Finset V))} (hS : Structured U ℓ ρ β g Cws F) (hk : k < ℓ)
    (hv : 256 ≤ (U ℓ).card) (hM : Fintype.card V ≤ (U ℓ).card ^ M) (hM1 : 1 ≤ M)
    (hν0 : 0 < ν) (hν : ν ≤ 1 / 100) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 100) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 4)
    (he0 : 0 < e) (he : 6 * e * M ≤ 1) (hy : 1 ≤ y) (hp : ((U ℓ).card : ℝ) ^ (-ν) ≤ p) :
    (∀ i, k + 1 ≤ i → i ≤ ℓ → (((U k).card : ℝ) ^ e) ^ 3 ≤ p ^ 4 * (U i).card) ∧
    ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      ((U i).card : ℝ) ^ β ≤ y * p ^ (4 + 1) * (U i').card := by
  set u : ℝ := ((U ℓ).card : ℝ) with hu
  have hu256 : (256 : ℝ) ≤ u := by rw [hu]; exact_mod_cast hv
  have hu0 : 0 < u := by linarith
  have hu1 : 1 ≤ u := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hu0 _) hp
  have hge : ∀ i ≤ ℓ, u ≤ ((U i).card : ℝ) := fun i hi => by
    rw [hu]; exact_mod_cast card_le_card (hS.1.anti hi le_rfl)
  constructor
  · intro i _ hil
    have h1 : ((U k).card : ℝ) ≤ u ^ M := by
      have : (U k).card ≤ (U ℓ).card ^ M := (card_le_univ _).trans hM
      rw [hu]; exact_mod_cast this
    have h2 : (((U k).card : ℝ) ^ e) ^ 3 ≤ u ^ (1 / 2 : ℝ) := by
      calc (((U k).card : ℝ) ^ e) ^ 3 ≤ ((u ^ M) ^ e) ^ 3 :=
            pow_le_pow_left₀ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
              (Real.rpow_le_rpow (Nat.cast_nonneg _) h1 he0.le) 3
        _ = u ^ ((M : ℝ) * e * 3) := by
            rw [← Real.rpow_natCast u M, ← Real.rpow_mul hu0.le, ← Real.rpow_mul_natCast hu0.le]
            norm_num
        _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
    have h3 : u ^ (1 / 2 : ℝ) ≤ p ^ 4 * u := by
      calc u ^ (1 / 2 : ℝ) ≤ u ^ (-ν * 4 + 1) := Real.rpow_le_rpow_of_exponent_le hu1 (by linarith)
        _ = (u ^ (-ν)) ^ 4 * u := by
            rw [Real.rpow_add hu0, Real.rpow_one, ← Real.rpow_mul_natCast hu0.le]; norm_num
        _ ≤ p ^ 4 * u := mul_le_mul_of_nonneg_right
            (pow_le_pow_left₀ (Real.rpow_nonneg hu0.le _) hp 4) hu0.le
    exact h2.trans (h3.trans (mul_le_mul_of_nonneg_left (hge i hil) (by positivity)))
  · intro i hi hil i' hi'
    set v : ℝ := ((U i).card : ℝ) with hvd
    have hvu := hge i hil.le
    have hv256 : (256 : ℝ) ≤ v := hu256.trans hvu
    have hv0 : 0 < v := by linarith
    have hv1 : 1 ≤ v := by linarith
    have hpv : v ^ (-ν) ≤ p := (Real.rpow_le_rpow_of_nonpos hu0 hvu (by linarith)).trans hp
    have h1 : ((U (i + 1)).card : ℝ) ≤ (U i').card := by
      simp only [mem_insert, mem_singleton] at hi'
      rcases hi' with rfl | rfl
      · exact_mod_cast card_le_card (hS.1.2 i' hil)
      · exact le_rfl
    have h2 : v ^ (1 - ρ) / 2 ≤ ((U (i + 1)).card : ℝ) := by
      have h3 := hS.2.1 (i + 1) (by omega) hil
      rw [Nat.add_sub_cancel] at h3
      rw [h3]
      have h4 := Nat.lt_floor_add_one (v ^ (1 - ρ))
      have h5 : (2 : ℝ) ≤ v ^ (1 - ρ) := by
        calc (2 : ℝ) = 256 ^ (1 / 8 : ℝ) := by
              rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ v ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hv256 (by norm_num)
          _ ≤ v ^ (1 - ρ) := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
      linarith
    have h6 : (2 : ℝ) ≤ v ^ (1 / 8 : ℝ) := by
      calc (2 : ℝ) = 256 ^ (1 / 8 : ℝ) := by
            rw [show (256 : ℝ) = 2 ^ (8 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ v ^ (1 / 8 : ℝ) := Real.rpow_le_rpow (by norm_num) hv256 (by norm_num)
    have h7 : 2 * v ^ β ≤ (v ^ (-ν)) ^ 5 * v ^ (1 - ρ) := by
      calc 2 * v ^ β ≤ v ^ (1 / 8 : ℝ) * v ^ β :=
            mul_le_mul_of_nonneg_right h6 (Real.rpow_nonneg hv0.le _)
        _ = v ^ (1 / 8 + β) := (Real.rpow_add hv0 _ _).symm
        _ ≤ v ^ (-ν * 5 + (1 - ρ)) := Real.rpow_le_rpow_of_exponent_le hv1 (by linarith)
        _ = (v ^ (-ν)) ^ 5 * v ^ (1 - ρ) := by
            rw [Real.rpow_add hv0, ← Real.rpow_mul_natCast hv0.le]; norm_num
    have h8 : (v ^ (-ν)) ^ 5 ≤ p ^ 5 := pow_le_pow_left₀ (Real.rpow_nonneg hv0.le _) hpv 5
    have h9 : v ^ β ≤ p ^ 5 * (U i').card := by
      have h10 : (v ^ (-ν)) ^ 5 * v ^ (1 - ρ) ≤ p ^ 5 * (2 * ((U i').card : ℝ)) :=
        mul_le_mul h8 (by linarith) (Real.rpow_nonneg hv0.le _) (by positivity)
      linarith
    calc v ^ β ≤ p ^ 5 * (U i').card := h9
      _ ≤ y * (p ^ 5 * (U i').card) := le_mul_of_one_le_left (by positivity) hy
      _ = y * p ^ (4 + 1) * (U i').card := by ring

/-- **Monotonicity of iteration-goodness.** -/
theorem IterGood.mono {Θ : Type*} [Fintype Θ] {EG : Finset (Finset V)} {U : ℕ → Finset V} {ℓ g k : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p q ξ ξ' C C' b b' : ℝ} {ν : Θ → ℝ}
    {G A I D : Θ → Finset (Finset V)} (h : IterGood EG U ℓ g F k p q ξ C b ν G A I D) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hξ : ξ ≤ ξ') (hC : 0 ≤ C) (hCC' : C ≤ C') (hb : 0 ≤ b) (hbb' : b ≤ b') :
    IterGood EG U ℓ g F k p q ξ' C' b' ν G A I D := by
  classical
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨h1, h2, h3, h4, ⟨h5.1, h5.2.mono hp hC hCC' hb hbb' (fun T => lamU_nonneg T)⟩, le_trans ?_ (h6.trans hξ)⟩
  exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (ite_zero_one_mono fun h' =>
    ⟨h'.1, h'.2.1.mono hp hq hξ, h'.2.2⟩) (h1 θ)

/-- The conditions of `stage_ABC` on `r = n^{−θ}`. -/
theorem slackA {g : ℕ} {σ β θ ρ ν e c₀ n m p q q₀ D ξ CA : ℝ} (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g)
    (h : RegD n m p q q₀ D ρ ν e c₀) (hξ0 : 0 ≤ ξ) (hξ : 64 * D * ξ ≤ 1) (hCA0 : 0 < CA)
    (hCA : 12 * CA ^ 5 ≤ D) :
    n ^ (-(1 / 6 : ℝ)) < p * √q ∧
    4 * (2 * n ^ (-θ) * n) ≤ p ^ 4 * q ^ 6 * n / 4 ∧
    ξ * (p ^ 2 * q * n) + (1 + ξ) * (p ^ 2 * q * m) + 2 * (2 * n ^ (-θ) * n) ≤
      p ^ 2 * q * n / (12 * CA ^ 5) := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have hD := h.hD
  have hD0 : 0 < D := by linarith
  have hD1 : (1 : ℝ) ≤ D := by linarith
  have hp := h.p0
  have hq := h.q0
  have hDq := h.Dq
  have hDi : D⁻¹ ≤ q := by rw [inv_le_iff_one_le_mul₀ hD0]; linarith
  have hθ0 := hE.hθ0
  refine ⟨?_, ?_, ?_⟩
  · have h1 := h.absorb (k := 2) (by norm_num) (a := -(1 / 6 : ℝ)) (b := -ν) (by linarith)
    have h2 : 0 < n ^ (-(1 / 6 : ℝ)) := Real.rpow_pos_of_pos hn0 _
    have h3 : q ≤ √q := Real.le_sqrt_of_sq_le (by nlinarith only [h.hq1, hq])
    have h4 : D * n ^ (-(1 / 6 : ℝ)) < p := by
      refine lt_of_lt_of_le ?_ (h1.trans h.hpν)
      refine mul_lt_mul_of_pos_right ?_ h2
      nlinarith only [hD]
    calc n ^ (-(1 / 6 : ℝ)) = D⁻¹ * (D * n ^ (-(1 / 6 : ℝ))) := by field_simp
      _ < D⁻¹ * p := mul_lt_mul_of_pos_left h4 (inv_pos.2 hD0)
      _ ≤ q * p := mul_le_mul_of_nonneg_right hDi hp.le
      _ ≤ √q * p := mul_le_mul_of_nonneg_right h3 hp.le
      _ = p * √q := mul_comm _ _
  · have h1 := h.absorb (k := 11) (by norm_num) (a := -θ) (b := -ν * 4) (by linarith [hE.hρ, hE.hν, hE.heθ])
    have h2 : n ^ (-ν * 4) ≤ p ^ 4 := by
      have : n ^ (-ν * 4) = (n ^ (-ν)) ^ 4 := by
        rw [← Real.rpow_mul_natCast hn0.le]; norm_num
      rw [this]; exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) h.hpν 4
    have h3 : 1 ≤ D ^ 6 * q ^ 6 := by rw [← mul_pow]; exact one_le_pow₀ hDq
    have h4 : 32 ≤ D ^ 5 := le_trans (by norm_num) (h.two 5)
    have hr0 : 0 ≤ n ^ (-θ) := Real.rpow_nonneg hn0.le _
    have h5 : D ^ 6 * (32 * n ^ (-θ)) ≤ D ^ 6 * (p ^ 4 * q ^ 6) := by
      calc D ^ 6 * (32 * n ^ (-θ)) ≤ D ^ 6 * (D ^ 5 * n ^ (-θ)) := by gcongr
        _ = D ^ 11 * n ^ (-θ) := by ring
        _ ≤ p ^ 4 := h1.trans h2
        _ ≤ p ^ 4 * (D ^ 6 * q ^ 6) := le_mul_of_one_le_right (by positivity) h3
        _ = D ^ 6 * (p ^ 4 * q ^ 6) := by ring
    have h6 := le_of_mul_le_mul_left h5 (by positivity)
    nlinarith only [mul_le_mul_of_nonneg_right h6 hn0.le]
  · -- everything is compared with `p²qn/D`
    set A : ℝ := p ^ 2 * q * n with hA
    have hA0 : 0 < A := by positivity
    have h1 : 64 * D * (ξ * A) ≤ A := by
      calc 64 * D * (ξ * A) = (64 * D * ξ) * A := by ring
        _ ≤ 1 * A := mul_le_mul_of_nonneg_right hξ hA0.le
        _ = A := one_mul _
    have hξ1 : ξ ≤ 1 := by nlinarith only [hξ, hD, hξ0]
    have h2 : 64 * D * ((1 + ξ) * (p ^ 2 * q * m)) ≤ A := by
      have a1 := h.absorb (k := 8) (by norm_num) (a := 1 - ρ) (b := 1) (by linarith [hE.heρ])
      rw [Real.rpow_one] at a1
      have a2 : D ^ 8 * m ≤ n := (mul_le_mul_of_nonneg_left h.hm2 (by positivity)).trans a1
      have a3 : 128 * D ≤ D ^ 8 := by
        calc 128 * D ≤ D ^ 7 * D := mul_le_mul_of_nonneg_right
              (le_trans (by norm_num) (h.two 7)) hD0.le
          _ = D ^ 8 := by ring
      have hm := h.m0
      calc 64 * D * ((1 + ξ) * (p ^ 2 * q * m)) ≤ 64 * D * (2 * (p ^ 2 * q * m)) := by
            gcongr; linarith
        _ = p ^ 2 * q * (128 * D * m) := by ring
        _ ≤ p ^ 2 * q * (D ^ 8 * m) := by gcongr
        _ ≤ p ^ 2 * q * n := mul_le_mul_of_nonneg_left a2 (by positivity)
    have h3 : 64 * D * (2 * (2 * n ^ (-θ) * n)) ≤ A := by
      have a1 := h.absorb (k := 10) (by norm_num) (a := -θ) (b := -ν * 2)
        (by linarith [hE.hρ, hE.hν, hE.heθ])
      have a2 : n ^ (-ν * 2) ≤ p ^ 2 := by
        have : n ^ (-ν * 2) = (n ^ (-ν)) ^ 2 := by
          rw [← Real.rpow_mul_natCast hn0.le]; norm_num
        rw [this]; exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) h.hpν 2
      have a3 : 256 * D ^ 2 ≤ D ^ 10 := by
        calc 256 * D ^ 2 ≤ D ^ 8 * D ^ 2 := mul_le_mul_of_nonneg_right
              (le_trans (by norm_num) (h.two 8)) (by positivity)
          _ = D ^ 10 := by ring
      have hr0 : 0 ≤ n ^ (-θ) := Real.rpow_nonneg hn0.le _
      have a4 : 256 * D * n ^ (-θ) ≤ p ^ 2 * q := by
        have a5 : D * (256 * D * n ^ (-θ)) ≤ D * (p ^ 2 * q) := by
          calc D * (256 * D * n ^ (-θ)) = 256 * D ^ 2 * n ^ (-θ) := by ring
            _ ≤ D ^ 10 * n ^ (-θ) := mul_le_mul_of_nonneg_right a3 hr0
            _ ≤ p ^ 2 := a1.trans a2
            _ ≤ p ^ 2 * (D * q) := le_mul_of_one_le_right (by positivity) hDq
            _ = D * (p ^ 2 * q) := by ring
        exact le_of_mul_le_mul_left a5 hD0
      calc 64 * D * (2 * (2 * n ^ (-θ) * n)) = (256 * D * n ^ (-θ)) * n := by ring
        _ ≤ (p ^ 2 * q) * n := mul_le_mul_of_nonneg_right a4 hn0.le
        _ = A := by rw [hA]
    rw [le_div_iff₀ (by positivity)]
    set S := ξ * A + (1 + ξ) * (p ^ 2 * q * m) + 2 * (2 * n ^ (-θ) * n) with hS
    have hS0 : 0 ≤ S := by
      have := h.m0; have hr0 : 0 ≤ n ^ (-θ) := Real.rpow_nonneg hn0.le _; positivity
    have h4 : 64 * D * S ≤ 3 * A := by
      have : 64 * D * S = 64 * D * (ξ * A) + 64 * D * ((1 + ξ) * (p ^ 2 * q * m)) +
        64 * D * (2 * (2 * n ^ (-θ) * n)) := by rw [hS]; ring
      rw [this]; linarith
    calc S * (12 * CA ^ 5) ≤ S * D := mul_le_mul_of_nonneg_left hCA hS0
      _ ≤ A := by nlinarith only [h4, hA0, mul_nonneg hD0.le hS0]

/-- `K^m τ ≤ (n^{−P})^m` for `τ ≤ n^{−(P+1)m₀}`, `m ≤ m₀`, `K ≤ n`. -/
theorem mult_ok {n K τ : ℝ} {P m m0 : ℕ} (hn : 1 ≤ n) (hK0 : 0 ≤ K) (hK : K ≤ n) (hm : m ≤ m0)
    (hτ0 : 0 ≤ τ) (hτ : τ ≤ (n ^ ((P + 1) * m0))⁻¹) : K ^ m * τ ≤ ((n ^ P)⁻¹) ^ m := by
  have hn0 : 0 < n := by linarith
  have h1 : (n ^ ((P + 1) * m0))⁻¹ ≤ (n ^ ((P + 1) * m))⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_right₀ hn (Nat.mul_le_mul_left _ hm))
  calc K ^ m * τ ≤ n ^ m * (n ^ ((P + 1) * m))⁻¹ :=
        mul_le_mul (pow_le_pow_left₀ hK0 hK m) (hτ.trans h1) hτ0 (by positivity)
    _ = ((n ^ P)⁻¹) ^ m := by
        rw [add_mul, one_mul, pow_add, pow_mul, inv_pow]; field_simp

end KSSS.Sec9
