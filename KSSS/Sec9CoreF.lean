/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreE

/-!
# §9: the iteration step with the parameters fixed

**`prop96_core`**: the iteration step for one input, with explicit dependence on the exponent `s` of
Corollary 2.7 (allowed up to a constant times `log |U_k|`): if `b ≤ |U_k|^{−B(s+1)}`, the output has
additive error at most `2|U_k|^{−s}` and typicality error `2ξ + 2|U_k|^{−e}`. The proof applies `stage_ABC` to the
input conditioned on IG2–IG4 and `step_num` with the parameters of `regN_of`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

universe u v

theorem etaABC_nonneg {g s₁ : ℕ} {N n m r e β h8 : ℝ} (hg : 4 ≤ g) (hN : 0 ≤ N) (hn : 0 < n)
    (hm : 0 ≤ m) (hh : 0 ≤ h8) : 0 ≤ etaABC g N n m r e β h8 s₁ := by
  have h1 : (0 : ℝ) ≤ (g : ℝ) - 3 := by
    have : (4 : ℝ) ≤ g := by exact_mod_cast hg
    linarith
  have h2 : 0 < n ^ e := Real.rpow_pos_of_pos hn _
  have h4 : 0 ≤ ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ := by positivity
  have h5 : 0 ≤ ∑ r ∈ range (g - 3), 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342)) :=
    sum_nonneg fun r _ => by positivity
  have h6 : 0 ≤ (N ^ 3 + 1) ^ g * (3 * Real.exp (-(n ^ β / 4)) +
      ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊) := by positivity
  have h7 : 0 ≤ ((g - 3 : ℕ) : ℝ) * (n ^ 3 * g * (2 * ((4 * g * s₁ : ℕ) : ℝ) ^ (4 * g * s₁) /
      (n ^ e) ^ s₁)) := by positivity
  have h8' : 0 ≤ m * Real.exp (-(r * n / 4)) := by positivity
  have h9 := mul_nonneg h1 h6
  unfold etaABC
  linarith

open Classical in
set_option maxHeartbeats 4000000 in
/-- **The iteration step at one input.** -/
theorem prop96_core (g : ℕ) (hg : 4 ≤ g) :
    ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β ρ ν : ℝ, 0 < β → β ≤ β₀ → 0 < ρ → 10000 * (g : ℝ) * ρ ≤ β → 0 < ν →
      100 * ν ≤ ρ → ∀ (ℓ : ℕ) (Cws C c₀ q₀ : ℝ), 0 ≤ C → 0 < c₀ → 0 < q₀ →
      ∃ (C' e D Bs : ℝ) (B s₀ N₀ : ℕ), 0 ≤ C' ∧ 0 < e ∧ 0 < D ∧ 0 < Bs ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
          (EG : Finset (Finset V)) (U : ℕ → Finset V)
          (F : ℕ → Finset (Finset (Finset V))) (k : ℕ) (p q ξ b : ℝ) (s : ℕ) (νw : Θ → ℝ)
          (G A I D' : Θ → Finset (Finset V)),
          Structured U ℓ ρ β g Cws F → k < ℓ → N₀ ≤ Fintype.card V →
          ((U ℓ).card : ℝ) ^ (-ν) ≤ p → p ≤ ((U k).card : ℝ) ^ (-c₀) → q₀ ≤ q → q ≤ 1 →
          64 * D * ξ ≤ 1 → s₀ ≤ s → Bs * ((s : ℝ) + 1) ≤ Real.log (U k).card → 0 ≤ b →
          b ≤ (((U k).card : ℝ) ^ (B * (s + 1)))⁻¹ → IterGood EG U ℓ g F k p q ξ C b νw G A I D' →
          StepConcl EG U ℓ g F k p q (2 * ξ + 2 * ((U k).card : ℝ) ^ (-e)) C'
            (2 * (((U k).card : ℝ) ^ s)⁻¹) νw G A I D' := by
  obtain ⟨β8, ⟨hβ80, hβ81⟩, K8, hK8, h8⟩ := stage_ABC.{u, v} g hg 8 (by norm_num)
  obtain ⟨ξ5, hξ5, h5⟩ := lemma_5_4_prob.{u}
  refine ⟨β8 / 4, by positivity, fun β ρ ν hβ0 hβ hρ0 hρ hν0 hν ℓ Cws C c₀ q₀ hC hc₀ hq₀ => ?_⟩
  have hg4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (0 : ℝ) < g := by linarith
  -- the exponents
  set θ : ℝ := β / (100 * g) with hθd
  have hθ : 100 * (g : ℝ) * θ = β := by rw [hθd]; field_simp
  have hθ0 : 0 < θ := by positivity
  have hρθ : 100 * ρ ≤ θ := by
    rw [hθd, le_div_iff₀ (by positivity)]; linarith
  set M : ℕ := 3 ^ ℓ with hMd
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hM1' : (1 : ℝ) ≤ M := by exact_mod_cast hM1
  set e : ℝ := min ρ (min (c₀ / 100) (1 / (6 * M))) with hed
  have he0 : 0 < e := lt_min hρ0 (lt_min (by positivity) (by positivity))
  have heρ : e ≤ ρ := min_le_left _ _
  have hec : 100 * e ≤ c₀ := by
    have : e ≤ c₀ / 100 := (min_le_right _ _).trans (min_le_left _ _)
    linarith
  have heM : 6 * e * M ≤ 1 := by
    have h1 : e ≤ 1 / (6 * M) := (min_le_right _ _).trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h1; linarith
  have hE : RegE g β8 β θ ρ ν e c₀ :=
    { hσ1 := hβ81, hβ0 := hβ0, hβσ := by linarith, hθ := hθ, hθ0 := hθ0, hρ0 := hρ0, hρ := hρθ,
      hν0 := hν0, hν := hν, he0 := he0, heθ := by linarith, hec := hec, heρ := heρ }
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hE.small hg
  obtain ⟨n5, h5n⟩ := h5 (4 * e) (by linarith) (by linarith)
  obtain ⟨α8, hα8, h8k⟩ := h8 M
  choose n0k hn0k using h8k
  clear h8 h5
  -- the constants
  set Ch : ℝ := max C 1 with hChd
  have hCh1 : 1 ≤ Ch := le_max_right _ _
  set Cw : ℝ := 2 * Ch with hCwd
  have hCw0 : 0 ≤ Cw := by linarith
  set y : ℝ := max Cws 1 with hyd
  have hy1 : 1 ≤ y := le_max_right _ _
  set Q : ℝ := max 1 (24 * K8 / q₀) with hQd
  have hQ1 : 1 ≤ Q := le_max_left _ _
  set CA : ℝ := max 2 (4 / q₀ ^ 6) with hCAd
  have hCA2 : 2 ≤ CA := le_max_left _ _
  set K : ℝ := (g : ℝ) * 2 * (2 * Cw) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ ℓ * y with hKd
  have hK0 : 0 ≤ K := by positivity
  have hKc1 : 1 ≤ Kc Cw Q := by
    have h1 : 1 ≤ max Cw 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
    unfold Kc; nlinarith only [h1, hQ1]
  have hCo1 : 1 ≤ Co Cw Q := by
    have h1 : 1 ≤ Kc Cw Q ^ 3 := one_le_pow₀ hKc1
    unfold Co; nlinarith only [h1, hQ1]
  set L1 : ℕ → ℝ := fun k => ∑ j ∈ Icc 4 g, (2 * Kc Cw Q) ^ j *
      (((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y) with hL1d
  set L2 : ℕ → ℝ := fun k => ∑ j ∈ Icc 4 g, (2 * Kc Cw Q) ^ (6 * j) *
      (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y) with hL2d
  set L3 : ℝ := ∑ j ∈ Icc 4 g, (2 * Co Cw Q) ^ (4 + j) * (4 ^ j * ((j : ℝ) + 1) ^ ℓ * y) with hL3d
  have hL10 : ∀ k, 0 ≤ L1 k := fun k => sum_nonneg fun j _ => by positivity
  have hL20 : ∀ k, 0 ≤ L2 k := fun k => sum_nonneg fun j _ => by positivity
  have hL30 : 0 ≤ L3 := sum_nonneg fun j _ => by positivity
  set LS : ℝ := ∑ k ∈ range ℓ, (L1 k + L2 k) with hLSd
  have hLS0 : 0 ≤ LS := sum_nonneg fun k _ => add_nonneg (hL10 k) (hL20 k)
  have hLSk : ∀ k < ℓ, L1 k + L2 k ≤ LS := fun k hk =>
    single_le_sum (f := fun k => L1 k + L2 k) (fun k _ => add_nonneg (hL10 k) (hL20 k))
      (mem_range.2 hk)
  set D : ℝ := 2 + K8 + 1 / q₀ + 1 / ξ5 + n5 + y + 4 * Cw + 12 * CA ^ 5 + LS + L3 + 2 * Co Cw Q with hDd
  have i1 : 0 ≤ 1 / q₀ := by positivity
  have i2 : 0 ≤ 1 / ξ5 := by positivity
  have i3 : (0 : ℝ) ≤ n5 := Nat.cast_nonneg _
  have i4 : 0 ≤ 12 * CA ^ 5 := by positivity
  have hD2 : 2 ≤ D := by rw [hDd]; linarith
  -- the integers
  set P : ℕ := 6 * g * (3 * M + 1) with hPd
  set A₁ : ℕ := ⌈2 * (((P : ℝ) + 1) * (6 * g) + 6) / e⌉₊ with hA₁d
  have hA₁ : ((P : ℝ) + 1) * (6 * g) + 6 ≤ e / 2 * A₁ := by
    have h1 := Nat.le_ceil (2 * (((P : ℝ) + 1) * (6 * g) + 6) / e)
    rw [div_le_iff₀ he0] at h1
    rw [← hA₁d] at h1; linarith
  have hA₁1 : 1 ≤ A₁ := by
    rw [Nat.one_le_iff_ne_zero]; intro h0
    rw [h0, Nat.cast_zero, mul_zero] at hA₁
    have : 0 ≤ ((P : ℝ) + 1) * (6 * g) := by positivity
    linarith
  set T₁ : ℕ := (P + 1) * (6 * g) with hT₁d
  set B : ℕ := T₁ + 3 + ⌈2 * ((T₁ : ℝ) + 3) / α8⌉₊ + ⌈(M : ℝ) / β8⌉₊ + (P + 1) * (4 * g * A₁) with hBd
  set Bs : ℝ := 1000 * ((T₁ : ℝ) + 4 * g * A₁ + 10) with hBsd
  set s₀ : ℕ := ⌈2 * (12 * (M : ℝ) + 2) / e⌉₊ + 1 with hs₀d
  -- the thresholds
  obtain ⟨nS, hnS⟩ := slackB_ev g (β := β) (ν := ν) (c₀ := c₀) (C := 8) hq₀ hK0 he0
    (by linarith) (by linarith) (by linarith) hν0.le (by linarith) (by linarith) le_rfl
  obtain ⟨x1, hx1⟩ := Filter.eventually_atTop.1 (RegL_ev g M ℓ he0 hβ0 hα8)
  obtain ⟨n1, hn1⟩ := ev_rpow (D ^ 60) e he0
  set X0 : ℕ := max (max ⌈x1⌉₊ nS) (max n1 (max ((range ℓ).sup n0k) 256)) with hX0d
  -- the constants become opaque (their values are only used through the equations)
  have hCCh : C ≤ Ch := le_max_left _ _
  have hCwsy : Cws ≤ y := le_max_left _ _
  have hCAq0 : 4 / q₀ ^ 6 ≤ CA := le_max_right _ _
  have hX256 : 256 ≤ X0 := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hXx1 : ⌈x1⌉₊ ≤ X0 := (le_max_left _ _).trans (le_max_left _ _)
  have hXnS : nS ≤ X0 := (le_max_right _ _).trans (le_max_left _ _)
  have hXn1 : n1 ≤ X0 := (le_max_left _ _).trans (le_max_right _ _)
  have hXsup : (range ℓ).sup n0k ≤ X0 :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  clear_value X0 s₀ Bs B T₁ A₁ P D LS L3 L2 L1 K CA y Ch e θ
  refine ⟨2 * (Co Cw Q + Ch), e, D, Bs, B, s₀, max (64 ^ M) (X0 ^ M), by linarith, he0, by linarith,
    by rw [hBsd]; positivity, ?_⟩
  intro V _ _ Θ _ EG U F k p q ξ b s νw G A I D' hS hk hNV hpℓ hpk hqq hq1 hξ hs hBL hb0 hb hin0
  have hN64 : 64 ^ 3 ^ ℓ ≤ Fintype.card V := (le_max_left _ _).trans hNV
  have hNX : X0 ^ 3 ^ ℓ ≤ Fintype.card V := (le_max_right _ _).trans hNV
  have hUX : ∀ i ≤ ℓ, X0 ≤ (U i).card := fun i hi => card_ge hS (by linarith) hN64 hi hNX
  have hUpos : 1 ≤ (U ℓ).card := (by omega : 1 ≤ X0).trans (hUX ℓ le_rfl)
  have hUk1 : IsVortex U (k + 1) := ⟨hS.1.1, fun i hi => hS.1.2 i (by omega)⟩
  have hNM : ((Fintype.card V : ℕ) : ℝ) ≤ ((U k).card : ℝ) ^ M := by
    exact_mod_cast vsize' hS (by linarith) hN64 hk.le
  have hNℓM : Fintype.card V ≤ (U ℓ).card ^ M := vsize' hS (by linarith) hN64 le_rfl
  clear_value M
  -- the basic inequalities
  set n : ℝ := ((U k).card : ℝ) with hnd
  set m : ℝ := ((U (k + 1)).card : ℝ) with hmd
  have hnX : (X0 : ℝ) ≤ n := by rw [hnd]; exact_mod_cast hUX k hk.le
  have hn256 : (256 : ℝ) ≤ n := le_trans (by exact_mod_cast hX256) hnX
  have hn0 : 0 < n := by linarith
  have hn1' : 1 ≤ n := by linarith
  have hx1n : x1 ≤ n := (Nat.le_ceil x1).trans (le_trans (Nat.cast_le.2 hXx1) hnX)
  have hnSn : (nS : ℝ) ≤ n := le_trans (Nat.cast_le.2 hXnS) hnX
  have hn1n : (n1 : ℝ) ≤ n := le_trans (Nat.cast_le.2 hXn1) hnX
  have hn0kn : n0k k ≤ (U k).card := by
    have h1 : n0k k ≤ (range ℓ).sup n0k := le_sup (mem_range.2 hk)
    exact h1.trans (hXsup.trans (hUX k hk.le))
  have hRL := hx1 n hx1n
  have hmk : (U (k + 1)).card = ⌊n ^ (1 - ρ)⌋₊ := by
    have := hS.2.1 (k + 1) (by omega) hk
    rwa [Nat.add_sub_cancel] at this
  have hnρ0 : 0 ≤ n ^ (1 - ρ) := Real.rpow_nonneg hn0.le _
  have hm2 : m ≤ n ^ (1 - ρ) := by rw [hmd, hmk]; exact Nat.floor_le hnρ0
  have hm1 : n ^ (1 - ρ) ≤ 2 * m := by
    have h1 := Nat.lt_floor_add_one (n ^ (1 - ρ))
    have h2 : (1 : ℝ) ≤ m := by
      have : 1 ≤ (U (k + 1)).card := (by omega : 1 ≤ X0).trans (hUX (k + 1) hk)
      rw [hmd]; exact_mod_cast this
    rw [← hmk] at h1; linarith
  have hmn : m ≤ n := by
    rw [hmd, hnd]; exact_mod_cast card_le_card (hS.1.2 k hk)
  have hUℓn : ((U ℓ).card : ℝ) ≤ n := by
    rw [hnd]; exact_mod_cast card_le_card (hS.1.anti hk.le le_rfl)
  have hpn : n ^ (-ν) ≤ p :=
    (Real.rpow_le_rpow_of_nonpos (by exact_mod_cast hUpos) hUℓn (by linarith)).trans hpℓ
  have hR : RegD n m p q q₀ D ρ ν e c₀ :=
    { hn := hn1', hD := hD2, hDn := hn1 n hn1n, hm1 := hm1, hm2 := hm2, hpν := hpn, hpc := hpk,
      hq₀ := hq₀, hqq := hqq, hq1 := hq1, hqD := by rw [hDd]; linarith }
  have hD0 : 0 < D := by linarith
  have hp := hR.p0
  have hp1 := hR.p1 hc₀.le
  have hq := hR.q0
  have hDn' : D ≤ n := by
    have h1 : D ^ 1 ≤ n ^ (1 : ℝ) := hR.Dpow (k := 1) (by norm_num) (by linarith)
    rwa [pow_one, Real.rpow_one] at h1
  -- the input with the constant `Ch`
  have hξ0 : 0 ≤ ξ := le_trans (sum_nonneg fun θ _ => mul_nonneg (hin0.1 θ)
    (by split_ifs <;> norm_num)) hin0.2.2.2.2.2
  have hξ128 : ξ ≤ 1 / 128 := by nlinarith only [hξ, hD2, hξ0]
  have hin := hin0.mono hp.le hq.le le_rfl hC hCCh hb0 le_rfl
  obtain ⟨hν0', hν1', hamb, hEven, hWD, hIG⟩ := id hin
  set S : Θ → Prop := fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D' θ) with hSd
  have hSf : ∑ θ, νw θ * (if S θ then 0 else 1) ≤ ξ := by
    refine le_trans (le_of_eq (sum_congr rfl fun θ _ => ?_)) hIG
    exact congrArg (νw θ * ·) (if_congr Iff.rfl rfl rfl)
  have hmass : 1 / 2 ≤ massW νw S := by linarith [massW_ge hν1' hSf]
  have hZ0 : massW νw S ≠ 0 := by intro h0; rw [h0] at hmass; norm_num at hmass
  have hνcne : ∀ θ, condW νw S θ ≠ 0 → S θ ∧ νw θ ≠ 0 := fun θ h => condW_ne h
  have hWDc : GWD EG U k p Cw b (condW νw S) G I D' := GWD.cond hWD hν0' hmass hb0
  have hwsy : ∀ i ≤ ℓ, ∀ j ∈ Icc 4 g, IsWellSpread U i j y (((U i).card : ℝ) ^ β) (F j) :=
    fun i hi j hj => IsWellSpread.mono (hS.2.2 j hj i hi) hCwsy le_rfl
  -- the exponent `s`
  set L : ℝ := Real.log n with hLd
  have hs1 : 1 ≤ s := (by omega : 1 ≤ s₀).trans hs
  have hs0r : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hT₁0 : (0 : ℝ) ≤ T₁ := Nat.cast_nonneg _
  have hA₁0 : (0 : ℝ) ≤ A₁ := Nat.cast_nonneg _
  have hT₁r : (T₁ : ℝ) = ((P : ℝ) + 1) * (6 * g) := by rw [hT₁d]; push_cast; ring
  have hgA0 : 0 ≤ 4 * (g : ℝ) * A₁ := by positivity
  have hs1' : (0 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hL1T : 1000 * (((T₁ : ℝ) + 10) * ((s : ℝ) + 1)) ≤ L := by
    refine le_trans ?_ hBL
    rw [hBsd]
    nlinarith only [mul_nonneg hgA0 hs1']
  have hL1A : 1000 * ((4 * (g : ℝ) * A₁) * ((s : ℝ) + 1)) ≤ L := by
    refine le_trans ?_ hBL
    rw [hBsd]
    nlinarith only [mul_nonneg hT₁0 hs1', hs1']
  set s₁ : ℕ := A₁ * (s + 1) with hs₁d
  set T : ℕ := T₁ * s with hTd
  have hTr : (T : ℝ) = T₁ * s := by rw [hTd]; push_cast; ring
  have hT3 : 1000 * ((T : ℝ) + 3) ≤ L := by
    refine le_trans ?_ hL1T
    rw [hTr]; nlinarith only [hT₁0, hs0r]
  have hs₁1 : 1 ≤ s₁ := Nat.mul_pos hA₁1 (by omega)
  have has₁ : ((4 * g * s₁ : ℕ) : ℝ) ≤ L := by
    refine le_trans ?_ hL1A
    rw [hs₁d]; push_cast
    nlinarith only [mul_nonneg hgA0 hs1']
  have hes₁ : (T : ℝ) + 6 ≤ e / 2 * s₁ := by
    rw [hs₁d, hTr]; push_cast
    rw [← hT₁r] at hA₁
    have h1 := mul_le_mul_of_nonneg_right hA₁ hs1'
    nlinarith only [h1, hT₁0, hs0r]
  have h6gs : ((6 * g * s : ℕ) : ℝ) ≤ L := by
    refine le_trans ?_ hL1T
    have h1 : (6 * (g : ℝ)) ≤ T₁ := by
      rw [hT₁r]
      have : (0 : ℝ) ≤ P := Nat.cast_nonneg _
      nlinarith only [this, hg0]
    push_cast
    nlinarith only [h1, hs0r, hT₁0]
  have hes : 12 * (M : ℝ) + 2 ≤ e / 2 * s := by
    have h1 := Nat.le_ceil (2 * (12 * (M : ℝ) + 2) / e)
    rw [div_le_iff₀ he0] at h1
    have h2 : ((⌈2 * (12 * (M : ℝ) + 2) / e⌉₊ : ℕ) : ℝ) ≤ s := by
      rw [hs₀d] at hs
      exact Nat.cast_le.2 ((Nat.le_succ _).trans hs)
    have h3 := mul_le_mul_of_nonneg_right h2 he0.le
    linarith
  -- the exponent `B(s + 1)`
  set B' : ℕ := B * (s + 1) with hB'd
  have hBge : T₁ + 3 ≤ B := by rw [hBd]; omega
  have hB1 : T + 3 ≤ B' := by
    calc T + 3 ≤ T₁ * (s + 1) + 3 * (s + 1) :=
          add_le_add (Nat.mul_le_mul_left _ (Nat.le_succ s)) (Nat.le_mul_of_pos_right 3 (Nat.succ_pos s))
      _ = (T₁ + 3) * (s + 1) := by ring
      _ ≤ B' := Nat.mul_le_mul_right _ hBge
  have hB1r : (1 : ℝ) ≤ (s : ℝ) + 1 := by linarith
  have hBr0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hB'r : (B' : ℝ) = B * ((s : ℝ) + 1) := by rw [hB'd]; push_cast; ring
  have hB2 : 2 * ((T : ℝ) + 3) ≤ α8 * B' := by
    have h1 := Nat.le_ceil (2 * ((T₁ : ℝ) + 3) / α8)
    rw [div_le_iff₀ hα8] at h1
    have h2 : ((⌈2 * ((T₁ : ℝ) + 3) / α8⌉₊ : ℕ) : ℝ) ≤ B := by
      rw [hBd]; exact_mod_cast (by omega)
    have h3 := mul_le_mul_of_nonneg_right h2 hα8.le
    have h4 : 2 * ((T₁ : ℝ) + 3) ≤ α8 * B := by linarith
    have h5 := mul_le_mul_of_nonneg_right h4 hs1'
    rw [hTr, hB'r]
    nlinarith only [h5, hs0r, hT₁0]
  have hB3 : (M : ℝ) / β8 ≤ B' := by
    have h1 := Nat.le_ceil ((M : ℝ) / β8)
    have h2 : ((⌈(M : ℝ) / β8⌉₊ : ℕ) : ℝ) ≤ B := by rw [hBd]; exact_mod_cast (by omega)
    rw [hB'r]
    nlinarith only [h1, h2, hBr0, hs0r]
  have hB4 : (P + 1) * (4 * g * s₁) ≤ B' := by
    calc (P + 1) * (4 * g * s₁) = ((P + 1) * (4 * g * A₁)) * (s + 1) := by rw [hs₁d]; ring
      _ ≤ B' := Nat.mul_le_mul_right _ (by rw [hBd]; omega)
  clear_value B' T s₁
  -- the errors
  set N : ℕ := Fintype.card V with hNd
  have hN1 : 1 ≤ N := hUpos.trans (card_le_univ _)
  have hN1r : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  set r : ℝ := n ^ (-θ) with hrd
  have hr0 : 0 < r := Real.rpow_pos_of_pos hn0 _
  have hr1 : r ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn1' (by linarith)
  set h8v : ℝ := h81 (N : ℝ) n b α8 β8 with hh8v
  have hh8v0 : 0 ≤ h8v := h81_nonneg _ _ _ _ _
  set η : ℝ := etaABC g N n m r e β h8v s₁ with hηd
  have hrn : n ^ (1 / 2 : ℝ) ≤ r * n / 4 := by
    have h1 := hR.absorb (k := 2) (by norm_num) (a := 1 / 2) (b := -θ + 1) (by linarith)
    rw [Real.rpow_add hn0, Real.rpow_one] at h1
    have h2 : 0 ≤ n ^ (1 / 2 : ℝ) := Real.rpow_nonneg hn0.le _
    have h3 : (4 : ℝ) ≤ D ^ 2 := by nlinarith only [hD2]
    have h4 := (mul_le_mul_of_nonneg_right h3 h2).trans h1
    rw [le_div_iff₀ (by norm_num), mul_comm]
    exact h4
  have hτ : b + 2 * h8v + b * (2 * h8v) + η ≤ (n ^ T)⁻¹ :=
    err_small hRL hg s2 hα8 hN1r hNM hmn hrn hβ80 hb0 hT3 hs₁1 has₁ hes₁ hb hB1 hB2 hB3
  have hη0 : 0 ≤ η := etaABC_nonneg hg (Nat.cast_nonneg _) hn0 (Nat.cast_nonneg _) hh8v0
  have hbh0 : 0 ≤ b * (2 * h8v) := mul_nonneg hb0 (by linarith)
  have hτ0 : 0 ≤ b + 2 * h8v + b * (2 * h8v) + η := by linarith
  have hTm : T = (P + 1) * (6 * g * s) := by rw [hTd, hT₁d]; ring
  set ε : ℝ := (n ^ P)⁻¹ with hεd
  have hε0 : 0 ≤ ε := by positivity
  have hε1 : ε ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hn1')
  have hn9 : (9 : ℝ) ≤ n := by linarith
  -- property A3 on the conditioned input (stages A–C)
  have hCAq : 4 ≤ CA * q ^ 6 := by
    have h1 := hCAq0
    rw [div_le_iff₀ (by positivity)] at h1
    have h2 : q₀ ^ 6 ≤ q ^ 6 := pow_le_pow_left₀ hq₀.le hqq 6
    have h3 : 0 ≤ CA := by linarith
    nlinarith only [h1, mul_le_mul_of_nonneg_left h2 h3]
  obtain ⟨sl1, sl2, sl3⟩ := slackA hE hg hR hξ0 hξ (by linarith : 0 < CA) (by rw [hDd]; linarith)
  have hp1' : p < 1 := by
    refine lt_of_le_of_lt hpk ?_
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hU18 : (1 + ξ) * m ≤ n / 8 := by
    have a1 := hR.absorb (k := 8) (by norm_num) (a := 1 - ρ) (b := 1) (by linarith)
    rw [Real.rpow_one] at a1
    have a2 : D ^ 8 * m ≤ n := (mul_le_mul_of_nonneg_left hm2 (by positivity)).trans a1
    have a3 : (16 : ℝ) ≤ D ^ 8 := le_trans (by norm_num) (hR.two 8)
    have a4 : 0 ≤ m := Nat.cast_nonneg _
    nlinarith only [mul_le_mul_of_nonneg_right a3 a4, a2, hξ128, a4, mul_le_mul_of_nonneg_right hξ128 a4]
  have h7β : 7 * n ^ β ≤ n ^ β8 := by
    have a1 := hR.absorb (k := 3) (by norm_num) (a := β) (b := β8) (by linarith)
    have a2 : (7 : ℝ) ≤ D ^ 3 := le_trans (by norm_num) (hR.two 3)
    exact (mul_le_mul_of_nonneg_right a2 (Real.rpow_nonneg hn0.le _)).trans a1
  have h4Cw : 4 * Cw ≤ n ^ β8 := by
    have a1 := hR.Dpow (k := 1) (by norm_num) (δ := β8) (by linarith)
    rw [pow_one] at a1
    exact (by rw [hDd]; linarith : 4 * Cw ≤ D).trans a1
  have hyβ : y ≤ n ^ β := by
    have a1 := hR.Dpow (k := 1) (by norm_num) (δ := β) (by linarith)
    rw [pow_one] at a1
    exact (by rw [hDd]; linarith : y ≤ D).trans a1
  have hyr : ∀ r' < g - 3, n ^ β ≤ y * p ^ (3 * (r' + 1)) * n := by
    intro r' hr'
    have h1 : p ^ (3 * g) ≤ p ^ (3 * (r' + 1)) := pow_le_pow_of_le_one hp.le hp1 (by omega)
    have h2 : n ^ (-ν * ((3 * g : ℕ) : ℝ)) ≤ p ^ (3 * g) := by
      rw [Real.rpow_mul_natCast hn0.le]
      exact pow_le_pow_left₀ (Real.rpow_nonneg hn0.le _) hpn _
    have h3 : n ^ β ≤ n ^ (-ν * ((3 * g : ℕ) : ℝ)) * n := by
      nth_rewrite 3 [← Real.rpow_one n]
      rw [← Real.rpow_add hn0]
      refine Real.rpow_le_rpow_of_exponent_le hn1' ?_
      push_cast
      have h4 : (g : ℝ) * ν ≤ g * θ := mul_le_mul_of_nonneg_left (by linarith) hg0.le
      nlinarith only [h4, hθ, s2, hβ0]
    calc n ^ β ≤ n ^ (-ν * ((3 * g : ℕ) : ℝ)) * n := h3
      _ ≤ p ^ (3 * (r' + 1)) * n := mul_le_mul_of_nonneg_right (h2.trans h1) hn0.le
      _ ≤ y * (p ^ (3 * (r' + 1)) * n) := le_mul_of_one_le_left (by positivity) hy1
      _ = y * p ^ (3 * (r' + 1)) * n := by ring
  have hKk : (g : ℝ) * 2 * (2 * Cw) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ k * y ≤ K := by
    have h1 : ((g : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ ℓ := pow_le_pow_right₀ (by linarith) hk.le
    rw [hKd]; gcongr
  have hsl := hnS n p q hnSn hpn hpk hqq hq1
  have hNk : (U k).card ≤ N := card_le_univ _
  have hsq : N ^ 2 ≤ N ^ 3 := Nat.pow_le_pow_right hN1 (by norm_num)
  have hN31 : 1 ≤ N ^ 3 := Nat.one_le_pow _ _ hN1
  have hεb1 : ε * (((U k).card ^ 2 + N ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1 := by
    have h1 : (U k).card ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hNk 2
    rw [hεd, hPd]
    exact eps_ok hn9 hN1 hNM (by omega) (by omega)
  have hεb2 : ε * ((4 * (N ^ 2 + N ^ 3) + 1 : ℕ) : ℝ) ^ (6 * g) ≤ 1 := by
    rw [hεd, hPd]
    exact eps_ok hn9 hN1 hNM (by omega) le_rfl
  have hABC := hn0k k V Θ U ℓ F (condW νw S) G A I D' p q ξ 0 Cw b y ε β K e r CA s₁ hUk1 hk
    (condW_nonneg hν0' S) (condW_sum S hZ0) (fun θ hθ => hamb θ (hνcne θ hθ).2) ⟨EG, hWDc⟩
    (le_of_eq (sum_eq_zero fun θ _ => by
      by_cases hθ : condW νw S θ = 0
      · rw [hθ, zero_mul]
      · exact mul_eq_zero_of_right _ (if_pos (hνcne θ hθ).1)))
    (hwsy k hk.le) hn0kn hNM hp.le hp1' sl1 hq hq1 hξ0 (by linarith) hr0 hr1 hCAq hCA2 hU18 sl2 sl3
    hsl hβ0.le (by linarith) (by linarith) h7β h4Cw (by linarith) hyβ hyr (by linarith) hb0 hε0
    hεb1
    (fun m' hm' => mult_ok hn1' (by positivity) (by
        have : 2 * Cw ≤ D := by rw [hDd]; linarith
        linarith) hm' hb0 (hb.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1' hB4))))
    hKk
  -- the numerical hypotheses
  have hxb := x_bounds hE hg hR (by linarith : ξ ≤ 1 / 2)
  have hη2 : η ≤ (n ^ 2)⁻¹ := by
    have h1 : η ≤ (n ^ T)⁻¹ := by linarith
    refine h1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1' ?_))
    rw [hTm]
    have : 1 ≤ (P + 1) * (g * s) := Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (by omega) hs1)
    calc 2 ≤ 6 * ((P + 1) * (g * s)) := by omega
      _ = (P + 1) * (6 * g * s) := by ring
  have hfin := fin_ok hRL (by omega : 1 ≤ g) (by linarith : e ≤ 1) hs1 (Nat.cast_nonneg N) hNM hη2
    hxb.1 hxb.2.1 hxb.2.2 h6gs hes
  have hlev := lev_ok (k := k) (M := M) (ν := ν) (e := e) (p := p) (y := y) hS hk
    ((by omega : 256 ≤ X0).trans (hUX ℓ le_rfl)) hNℓM hM1 hν0
    (by linarith) hρ0 (by linarith) hβ0.le s2 he0 heM hy1 hpℓ
  have hLk := hLSk k hk
  have hRN := regN_of (V := V) (U := U) (k := k) (ℓ := ℓ) (K8 := K8) (Cw := Cw) (b := b)
    (h9 := 2 * h8v) (η := η) (y := y) (ξ5 := ξ5) (ε := ε) (s := s) (n5 := n5) hg hE hR hK8.le
    (by rw [hDd]; linarith) hy1 hCw0 hξ5 (by rw [hDd]; linarith) (by rw [hDd]; linarith) hξ0 hξ
    (by
      have h1 : L1 k ≤ D := by rw [hDd]; linarith [hL20 k]
      rw [hL1d] at h1
      exact h1)
    (by
      have h1 : L2 k ≤ D := by rw [hDd]; linarith [hL10 k]
      rw [hL2d] at h1
      exact h1)
    (by
      have h1 : L3 ≤ D := by rw [hDd]; linarith
      rw [hL3d] at h1
      exact h1)
    hlev.1 hlev.2 hb0 hη0 (by linarith) hs1 hε0 hε1
    hεb2
    (by
      refine (by linarith : 2 * h8v ≤ (n ^ T)⁻¹).trans ?_
      rw [hεd, inv_pow, ← pow_mul]
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1' ?_)
      rw [hTm]
      calc P * s ≤ (P + 1) * (1 * s) :=
            Nat.mul_le_mul (Nat.le_succ P) (le_of_eq (one_mul s).symm)
        _ ≤ (P + 1) * (6 * g * s) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega)))
    (fun m' hm' => mult_ok hn1' (by linarith) (by
        have : 2 * Co Cw Q ≤ D := by rw [hDd]; linarith
        linarith) hm' hτ0 (by rw [← hTm]; exact hτ))
    hfin
  -- the iteration step
  have hstep := step_num (U := U) (k := k) (ℓ := ℓ) (g := g) (F := F) νw G A I D' (C := Ch) (K := K)
    (εe := e) (C84 := 8) hS.1 hk hUpos (by linarith) hwsy hin hRN hsl
    (fun W G' _ p' => h5n ↥W G' p')
    (le_trans (sum_le_sum fun e' _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_left (ite_zero_one_mono fun h => ⟨h.1, h.2.1⟩)
        (mul_nonneg (condW_nonneg hν0' S x.1) (pw_nonneg (isPMF_bernLaw fun z => by
          unfold resPi; split_ifs <;> constructor <;> linarith) x.2)))
      (PeB_nonneg (hUX k hk.le |>.trans' (by omega)) (by linarith) e')) hABC)
  obtain ⟨Z, hZ, ν', π, M', hz1, hz2, hz3, hz4, hz5⟩ := hstep
  refine ⟨Z, hZ, ν', π, M', hz1, hz2, hz3, hz4, ?_⟩
  refine hz5.mono hp.le hq.le le_rfl (by linarith) le_rfl (by positivity) ?_
  -- the additive error
  have hsT : (n ^ T)⁻¹ ≤ (n ^ s)⁻¹ := by
    refine inv_anti₀ (by positivity) (pow_le_pow_right₀ hn1' ?_)
    rw [hTm]
    calc s = 1 * (1 * s) := by ring
      _ ≤ (P + 1) * (6 * g * s) := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_right _ (by omega))
  have hbτ : b ≤ (n ^ T)⁻¹ := by linarith
  linarith

end KSSS.Sec9
