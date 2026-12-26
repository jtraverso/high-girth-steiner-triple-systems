/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutI

/-!
# §9: the parameter regime of Prop. 9.6, monomial estimates

`n = |U_k|`, `m = |U_{k+1}|`, reserve probability `r = n^{−θ}`, one small exponent `e` with `n^{e}` larger than
a fixed power `D^{60}` of a constant `D ≥ 2` that bounds all constants of the proof, sparsification exponent
`γ = 4e`. The conditions on the exponents (`RegE`) are those of the paper: `θ` small with respect to `β`, and
`ρ, ν, e` small with respect to `θ` (and `e` small with respect to the exponent `c₀` of `p ≤ n^{−c₀}`).

* `RegE`, `RegD`: exponents and the basic inequalities;
* `low`: `n^{1−ρ−iθ−jν} ≤ 2 r^i p^j m`;
* the monomial facts `rpm_ge`, `thU_le`, `agrn_le`, `np_le`, `spP_le`, `thA_le`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Regime KSSS.Crude KSSS.Reg

/-- The conditions on the exponents. -/
structure RegE (g : ℕ) (σ β θ ρ ν e c₀ : ℝ) : Prop where
  hσ1 : σ ≤ 1
  hβ0 : 0 < β
  hβσ : 4 * β ≤ σ
  hθ : 100 * (g : ℝ) * θ = β
  hθ0 : 0 < θ
  hρ0 : 0 < ρ
  hρ : 100 * ρ ≤ θ
  hν0 : 0 < ν
  hν : 100 * ν ≤ ρ
  he0 : 0 < e
  heθ : 100 * e ≤ θ
  hec : 100 * e ≤ c₀
  heρ : e ≤ ρ

/-- The basic inequalities (`D` bounds the constants). -/
structure RegD (n m p q q₀ D ρ ν e c₀ : ℝ) : Prop where
  hn : 1 ≤ n
  hD : 2 ≤ D
  hDn : D ^ 60 ≤ n ^ e
  hm1 : n ^ (1 - ρ) ≤ 2 * m
  hm2 : m ≤ n ^ (1 - ρ)
  hpν : n ^ (-ν) ≤ p
  hpc : p ≤ n ^ (-c₀)
  hq₀ : 0 < q₀
  hqq : q₀ ≤ q
  hq1 : q ≤ 1
  hqD : 1 / q₀ ≤ D

section Facts

variable {g : ℕ} {σ β θ ρ ν e c₀ n m p q q₀ D : ℝ}

theorem RegE.small (h : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g) :
    400 * θ ≤ β ∧ β ≤ 1 / 4 ∧ θ ≤ 1 / 1600 ∧ ρ ≤ 1 / 160000 ∧ ν ≤ 1 / 16000000 ∧ e ≤ 1 / 160000 := by
  have h4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have h1 := h.hθ; have h2 := h.hβσ; have h3 := h.hσ1; have h5 := h.hθ0
  have h6 := h.hρ; have h7 := h.hν; have h8 := h.heθ
  have h9 : 400 * θ ≤ β := by nlinarith only [h1, h4, h5]
  refine ⟨h9, by linarith, by linarith, by linarith, by linarith, by linarith⟩

theorem RegD.n0 (h : RegD n m p q q₀ D ρ ν e c₀) : 0 < n := by linarith [h.hn]

theorem RegD.p0 (h : RegD n m p q q₀ D ρ ν e c₀) : 0 < p :=
  lt_of_lt_of_le (Real.rpow_pos_of_pos h.n0 _) h.hpν

theorem RegD.m0 (h : RegD n m p q q₀ D ρ ν e c₀) : 0 < m := by
  have := Real.rpow_pos_of_pos h.n0 (1 - ρ); linarith [h.hm1]

theorem RegD.p1 (h : RegD n m p q q₀ D ρ ν e c₀) (hc : 0 ≤ c₀) : p ≤ 1 :=
  h.hpc.trans (Real.rpow_le_one_of_one_le_of_nonpos h.hn (by linarith))

theorem RegD.q0 (h : RegD n m p q q₀ D ρ ν e c₀) : 0 < q := lt_of_lt_of_le h.hq₀ h.hqq

/-- `1 ≤ Dq`. -/
theorem RegD.Dq (h : RegD n m p q q₀ D ρ ν e c₀) : 1 ≤ D * q := by
  have h1 : 1 ≤ D * q₀ := (div_le_iff₀ h.hq₀).1 h.hqD
  have h2 : D * q₀ ≤ D * q := mul_le_mul_of_nonneg_left h.hqq (by linarith [h.hD])
  linarith

/-- Constants are absorbed: `D^k ≤ n^δ` for `k ≤ 60`, `e ≤ δ`. -/
theorem RegD.Dpow (h : RegD n m p q q₀ D ρ ν e c₀) {k : ℕ} (hk : k ≤ 60) {δ : ℝ} (hδ : e ≤ δ) :
    D ^ k ≤ n ^ δ :=
  (pow_le_pow_right₀ (by linarith [h.hD]) hk).trans
    (h.hDn.trans (Real.rpow_le_rpow_of_exponent_le h.hn hδ))

/-- Powers of two are at most powers of `D`. -/
theorem RegD.two (h : RegD n m p q q₀ D ρ ν e c₀) (k : ℕ) : (2 : ℝ) ^ k ≤ D ^ k :=
  pow_le_pow_left₀ (by norm_num) h.hD k

/-- **Lower bound for monomials**: `n^{1−ρ−iθ−jν} ≤ 2 r^i p^j m`. -/
theorem RegD.low (h : RegD n m p q q₀ D ρ ν e c₀) (θ : ℝ) (i j : ℕ) :
    n ^ (1 - ρ - i * θ - j * ν) ≤ 2 * ((n ^ (-θ)) ^ i * p ^ j * m) := by
  have hn0 := h.n0
  have e1 : n ^ (1 - ρ - i * θ - j * ν) = (n ^ (-θ)) ^ i * (n ^ (-ν)) ^ j * n ^ (1 - ρ) := by
    rw [← Real.rpow_mul_natCast hn0.le, ← Real.rpow_mul_natCast hn0.le, ← Real.rpow_add hn0,
      ← Real.rpow_add hn0]
    congr 1; ring
  rw [e1]
  have h1 : (n ^ (-ν)) ^ j ≤ p ^ j := pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) h.hpν j
  have h2 : 0 ≤ (n ^ (-θ)) ^ i := pow_nonneg (Real.rpow_nonneg hn0.le _) _
  calc (n ^ (-θ)) ^ i * (n ^ (-ν)) ^ j * n ^ (1 - ρ)
      ≤ (n ^ (-θ)) ^ i * p ^ j * (2 * m) := by
        have h3 : (n ^ (-θ)) ^ i * (n ^ (-ν)) ^ j ≤ (n ^ (-θ)) ^ i * p ^ j :=
          mul_le_mul_of_nonneg_left h1 h2
        exact mul_le_mul h3 h.hm1 (Real.rpow_nonneg hn0.le _)
          (mul_nonneg h2 (pow_nonneg h.p0.le _))
    _ = 2 * ((n ^ (-θ)) ^ i * p ^ j * m) := by ring

/-- `D^k n^a ≤ n^b` when `a + e ≤ b`, `k ≤ 60`. -/
theorem RegD.absorb (h : RegD n m p q q₀ D ρ ν e c₀) {k : ℕ} (hk : k ≤ 60) {a b : ℝ}
    (hab : a + e ≤ b) : D ^ k * n ^ a ≤ n ^ b := by
  have hn0 := h.n0
  calc D ^ k * n ^ a ≤ n ^ (b - a) * n ^ a :=
        mul_le_mul_of_nonneg_right (h.Dpow hk (by linarith)) (Real.rpow_nonneg hn0.le _)
    _ = n ^ b := by rw [← Real.rpow_add hn0]; congr 1; ring

/-- `rpm ≥ D^{50} n^{1/2}`. -/
theorem rpm_ge (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g) (h : RegD n m p q q₀ D ρ ν e c₀) :
    D ^ 50 * n ^ (1 / 2 : ℝ) ≤ n ^ (-θ) * p * m := by
  obtain ⟨-, -, s3, s4, s5, s6⟩ := hE.small hg
  have h1 := h.low θ 1 1
  have h2 := h.absorb (k := 51) (by norm_num) (a := 1 / 2) (b := 1 - ρ - (1 : ℕ) * θ - (1 : ℕ) * ν)
    (by push_cast; linarith)
  simp only [pow_one] at h1
  have h3 := h.hD
  have h4 : 0 ≤ D ^ 50 * n ^ (1 / 2 : ℝ) := by
    have := Real.rpow_nonneg h.n0.le (1 / 2 : ℝ); positivity
  have h5 : D ^ 51 * n ^ (1 / 2 : ℝ) = D * (D ^ 50 * n ^ (1 / 2 : ℝ)) := by ring
  rw [h5] at h2
  have h6 := mul_le_mul_of_nonneg_right h3 h4
  exact le_of_mul_le_mul_left (h6.trans (h2.trans h1)) two_pos

/-- `D^{20}·2n^e·K n^{1−σ} ≤ r²p³m` for `K ≤ D`. -/
theorem thU_mono (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g) (h : RegD n m p q q₀ D ρ ν e c₀) {K : ℝ}
    (hK0 : 0 ≤ K) (hK : K ≤ D) :
    D ^ 20 * (2 * n ^ e * max (K * n ^ (-σ) * n) 1) ≤ (n ^ (-θ)) ^ 2 * p ^ 3 * m := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have hσ1 := hE.hσ1
  have e1 : n ^ (-σ) * n = n ^ (1 - σ) := by
    nth_rewrite 2 [← Real.rpow_one n]
    rw [← Real.rpow_add hn0]; congr 1; ring
  have h1 : (1 : ℝ) ≤ n ^ (1 - σ) := Real.one_le_rpow h.hn (by linarith)
  have hD := h.hD
  have h2 : max (K * n ^ (-σ) * n) 1 ≤ D * n ^ (1 - σ) := by
    refine max_le ?_ ?_
    · rw [mul_assoc, e1]; exact mul_le_mul_of_nonneg_right hK (by linarith)
    · nlinarith only [h1, hD]
  have h3 := h.low θ 2 3
  have h4 := h.absorb (k := 23) (by norm_num) (a := e + (1 - σ))
    (b := 1 - ρ - (2 : ℕ) * θ - (3 : ℕ) * ν) (by
      push_cast
      have := hE.hβσ; have := hE.hρ; have := hE.hν; have := hE.heθ; have := hE.hθ0; linarith)
  rw [Real.rpow_add hn0] at h4
  have he0 : 0 ≤ n ^ e := Real.rpow_nonneg hn0.le _
  have h5 : D ^ 20 * (2 * n ^ e * max (K * n ^ (-σ) * n) 1) ≤
      D ^ 20 * (2 * n ^ e * (D * n ^ (1 - σ))) := by
    have : 0 ≤ D := by linarith
    gcongr
  have h6 : D ^ 20 * (2 * n ^ e * (D * n ^ (1 - σ))) = 2 * (D ^ 21 * (n ^ e * n ^ (1 - σ))) := by
    ring
  have h7 : D ^ 23 * (n ^ e * n ^ (1 - σ)) = D ^ 2 * (D ^ 21 * (n ^ e * n ^ (1 - σ))) := by ring
  have h8 : 0 ≤ D ^ 21 * (n ^ e * n ^ (1 - σ)) := by
    have : 0 ≤ D := by linarith
    have := Real.rpow_nonneg hn0.le (1 - σ); positivity
  rw [h7] at h4
  have h9 : 4 ≤ D ^ 2 := by nlinarith only [hD]
  have h10 := mul_le_mul_of_nonneg_right h9 h8
  linarith

/-- `D^{40} n^{4e}·(8D n^{4e})·r·n ≤ p⁶m`. -/
theorem agrn_le (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g) (h : RegD n m p q q₀ D ρ ν e c₀) :
    D ^ 40 * n ^ (4 * e) * (8 * D * n ^ (4 * e) * n ^ (-θ) * n) ≤ p ^ 6 * m := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have h3 := h.low θ 0 6
  have h4 := h.absorb (k := 45) (by norm_num) (a := 4 * e + 4 * e + -θ + 1)
    (b := 1 - ρ - (0 : ℕ) * θ - (6 : ℕ) * ν) (by
      push_cast; have := hE.hρ; have := hE.hν; have := hE.heθ; have := hE.hθ0; linarith)
  rw [Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_add hn0, Real.rpow_one] at h4
  have h8 : 0 ≤ D ^ 41 * (n ^ (4 * e) * n ^ (4 * e) * n ^ (-θ) * n) := by
    have : 0 ≤ D := by linarith [h.hD]
    have := Real.rpow_nonneg hn0.le (4 * e); have := Real.rpow_nonneg hn0.le (-θ); positivity
  have h7 : D ^ 45 * (n ^ (4 * e) * n ^ (4 * e) * n ^ (-θ) * n) =
      D ^ 4 * (D ^ 41 * (n ^ (4 * e) * n ^ (4 * e) * n ^ (-θ) * n)) := by ring
  rw [h7] at h4
  have h9 : 16 ≤ D ^ 4 := by have := h.two 4; norm_num at this; exact this
  have h10 := mul_le_mul_of_nonneg_right h9 h8
  simp only [pow_zero, one_mul] at h3
  have h11 : D ^ 40 * n ^ (4 * e) * (8 * D * n ^ (4 * e) * n ^ (-θ) * n) =
      8 * (D ^ 41 * (n ^ (4 * e) * n ^ (4 * e) * n ^ (-θ) * n)) := by ring
  rw [h11]
  linarith

/-- `D^{40} n^{4e} p ≤ 1`. -/
theorem np_le (hE : RegE g σ β θ ρ ν e c₀) (h : RegD n m p q q₀ D ρ ν e c₀) :
    D ^ 40 * n ^ (4 * e) * p ≤ 1 := by
  have hn0 := h.n0
  have h4 := h.absorb (k := 40) (by norm_num) (a := 4 * e + -c₀) (b := 0) (by
    have := hE.hec; have := hE.he0; linarith)
  rw [Real.rpow_zero, Real.rpow_add hn0] at h4
  refine le_trans ?_ h4
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h.hpc (Real.rpow_nonneg hn0.le _)) ?_
  exact pow_nonneg (by linarith [h.hD]) _

/-- `4r²n ≥ 1`. -/
theorem rrn_ge (hE : RegE g σ β θ ρ ν e c₀) (hg : 4 ≤ g) (h : RegD n m p q q₀ D ρ ν e c₀) :
    1 ≤ 4 * (n ^ (-θ)) ^ 2 * n := by
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  have hn0 := h.n0
  have e1 : (n ^ (-θ)) ^ 2 * n = n ^ (1 - 2 * θ) := by
    rw [← Real.rpow_mul_natCast hn0.le]
    nth_rewrite 2 [← Real.rpow_one n]
    rw [← Real.rpow_add hn0]; congr 1; push_cast; ring
  have h1 : (1 : ℝ) ≤ n ^ (1 - 2 * θ) := Real.one_le_rpow h.hn (by linarith)
  have h2 : 4 * (n ^ (-θ)) ^ 2 * n = 4 * ((n ^ (-θ)) ^ 2 * n) := by ring
  rw [h2, e1]; linarith

/-- The floor `w₀ = ⌊rpm/4⌋` is between `rpm/8` and `rpm/4`. -/
theorem w0_bounds {X : ℝ} (hX : 4 ≤ X) : X / 8 ≤ (⌊X / 4⌋₊ : ℝ) ∧ (⌊X / 4⌋₊ : ℝ) ≤ X / 4 ∧
    1 ≤ ⌊X / 4⌋₊ := by
  have h1 : (1 : ℝ) ≤ X / 4 := by linarith
  have h2 := Nat.lt_floor_add_one (X / 4)
  have h3 : 1 ≤ ⌊X / 4⌋₊ := Nat.le_floor (by exact_mod_cast h1)
  have h4 : (1 : ℝ) ≤ (⌊X / 4⌋₊ : ℝ) := by exact_mod_cast h3
  exact ⟨by linarith, Nat.floor_le (by linarith), h3⟩

/-- **The retention probability**: `spP(pq, 4e, w₀)·(r p² m) ≤ 8D n^{4e}` for `w₀ ≥ rpm/8`, `w₀ ≤ n`. -/
theorem spP_bound (h : RegD n m p q q₀ D ρ ν e c₀) (he : 0 ≤ e) {r : ℝ} (hr : 0 < r) {w0 : ℕ}
    (hw : r * p * m / 8 ≤ (w0 : ℝ)) (hwn : (w0 : ℝ) ≤ n) :
    spP (p * q) (4 * e) w0 * (r * p ^ 2 * m) ≤ 8 * D * n ^ (4 * e) := by
  have hp := h.p0; have hm := h.m0; have hq := h.q0
  have hX : 0 < r * p * m := by positivity
  have hw0 : (0 : ℝ) < w0 := by linarith
  have h1 : (w0 : ℝ) ^ (4 * e) ≤ n ^ (4 * e) := Real.rpow_le_rpow hw0.le hwn (by linarith)
  have h2 := h.Dq
  unfold spP
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have h3 : r * p ^ 2 * m = p * (r * p * m) := by ring
  have h4 : p * (r * p * m) ≤ p * (8 * (w0 : ℝ)) :=
    mul_le_mul_of_nonneg_left (by linarith) hp.le
  have hn4 : 0 ≤ n ^ (4 * e) := Real.rpow_nonneg h.n0.le _
  rw [h3]
  calc (w0 : ℝ) ^ (4 * e) * (p * (r * p * m)) ≤ n ^ (4 * e) * (p * (8 * (w0 : ℝ))) :=
        mul_le_mul h1 h4 (by positivity) hn4
    _ = (n ^ (4 * e) * (p * (8 * (w0 : ℝ)))) * 1 := (mul_one _).symm
    _ ≤ (n ^ (4 * e) * (p * (8 * (w0 : ℝ)))) * (D * q) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 8 * D * n ^ (4 * e) * (p * q * w0) := by ring

end Facts

end KSSS.Sec9
