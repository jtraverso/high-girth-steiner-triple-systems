/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10InitC
public import KSSS.Prop96

/-!
# §10: the initial sparsification gives iteration-good data

* `tendsto_pow_exp`: `N^A e^{−c N^a} → 0`;
* `bI`, `superPoly_bI`: the error `b(N) = 2√(e^{−N^α}) = N^{−ω(1)}` of IG1;
* `xiI`, `tendsto_xiI`: the error `ξ(N) = o(1)` of IG3 and of the failure probability;
* **`init_stage`**: for `N` large, stopping the process of Prop. 8.10 at time `τ = ⌊(1 − p₀)|E|/3⌋`,
  `p₀ = |U_ℓ|^{−min(ν, 1/B̃)}`, gives `(p, q, ξ, C, b)`-iteration-good data for stage `0`, with
  `|U_ℓ|^{−ν} ≤ p ≤ N^{−c₀}` and `q ≥ q₀(g) > 0`.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset Pseudorandom KSSS KSSS.P810 KSSS.Process KSSS.Sec9 KSSS.Regime KSSS.Traj

theorem tendsto_pow_exp (A : ℕ) {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ A * Real.exp (-(c * (N : ℝ) ^ a))) Filter.atTop
      (nhds 0) := by
  have h1 := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero ((A : ℝ) / a) c hc).comp
    ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  refine h1.congr fun N => ?_
  simp only [Function.comp_apply]
  rw [← Real.rpow_mul (Nat.cast_nonneg N), mul_div_cancel₀ _ ha.ne', Real.rpow_natCast, neg_mul]

/-- The error of IG1. -/
noncomputable def bI (g N : ℕ) : ℝ := 2 * Real.sqrt (Real.exp (-((N : ℝ) ^ alI g)))

theorem bI_nonneg (g N : ℕ) : 0 ≤ bI g N := by unfold bI; positivity

theorem superPoly_bI {g : ℕ} (hg : 4 ≤ g) : SuperPoly (bI g) := by
  intro A
  have h1 := (tendsto_pow_exp A (alI_pos hg) (show (0 : ℝ) < 1 / 2 by norm_num)).const_mul 2
  rw [mul_zero] at h1
  filter_upwards [h1.eventually (gt_mem_nhds one_pos), Filter.eventually_ge_atTop 1] with N h2 hN
  have hN' : (0 : ℝ) < (N : ℝ) ^ A := by
    have : (0 : ℝ) < N := by exact_mod_cast hN
    positivity
  have h3 : bI g N = 2 * Real.exp (-(1 / 2 * (N : ℝ) ^ alI g)) := by
    unfold bI
    rw [← Real.exp_half]
    congr 2; ring
  rw [h3, le_inv_comm₀ (by positivity) hN', ← one_div, le_div_iff₀ (by positivity)]
  linarith

/-- The error of IG3 for the initial data, together with the failure probability. -/
noncomputable def xiI (g ℓ s : ℕ) (ζ : ℝ) (N : ℕ) : ℝ :=
  ((N : ℝ) ^ ζ) ^ (-((Bq g : ℕ) : ℝ)⁻¹) + 16 * ℓ * (N : ℝ) ^ 12 * DelI g s ζ N

theorem tendsto_xiI {g ℓ s : ℕ} (hg : 4 ≤ g) {ζ : ℝ} (hζ : 0 < ζ)
    (hs : 20 ≤ ζ * ((Bq g : ℕ) : ℝ)⁻¹ * s) :
    Filter.Tendsto (xiI g ℓ s ζ) Filter.atTop (nhds 0) := by
  have hB : (0 : ℝ) < ((Bq g : ℕ) : ℝ)⁻¹ := by
    have : (0 : ℝ) < ((Bq g : ℕ) : ℝ) := by exact_mod_cast (Bq_ge hg).2
    positivity
  set B' := ((Bq g : ℕ) : ℝ)⁻¹ with hB'
  -- the first term
  have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ ζ) ^ (-B')) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hB).comp ((tendsto_rpow_atTop hζ).comp tendsto_natCast_atTop_atTop)
  have h2 := tendsto_pow_exp 12 (alI_pos hg) one_pos
  have h3 := tendsto_pow_exp 14 (show 0 < ζ * (1 / 2) by positivity) one_pos
  set D : ℝ := ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) with hD
  have hD0 : 0 ≤ D := by positivity
  have h4 : Filter.Tendsto (fun N : ℕ => (4 * D) * ((N : ℝ))⁻¹) Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun N : ℕ => ((N : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := h0.const_mul (4 * D)
    rwa [mul_zero] at this
  have h5 := h1.add (((h2.add h3).add h4).const_mul (16 * (ℓ : ℝ)))
  rw [add_zero, add_zero, mul_zero, add_zero] at h5
  refine squeeze_zero' (Filter.Eventually.of_forall fun N => ?_) ?_ h5
  · unfold xiI DelI; positivity
  filter_upwards [Filter.eventually_ge_atTop 1] with N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have e1 : ((N : ℝ) ^ ζ) ^ ((1 : ℝ) / 2) = (N : ℝ) ^ (ζ * (1 / 2)) := (Real.rpow_mul hN0.le _ _).symm
  have e2 : (((N : ℝ) ^ ζ) ^ B') ^ s = (N : ℝ) ^ (ζ * B' * s) := by
    rw [← Real.rpow_mul hN0.le, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
  have e3 : (N : ℝ) ^ 20 ≤ (N : ℝ) ^ (ζ * B' * s) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; exact hs)
  have e4 : (N : ℝ) ^ 12 * (4 * (N : ℝ) ^ 6 * (D / (((N : ℝ) ^ ζ) ^ B') ^ s)) ≤
      4 * D * (N : ℝ)⁻¹ := by
    have h6 : D / (((N : ℝ) ^ ζ) ^ B') ^ s ≤ D / (N : ℝ) ^ 20 := by
      rw [e2]; exact div_le_div_of_nonneg_left hD0 (by positivity) e3
    calc (N : ℝ) ^ 12 * (4 * (N : ℝ) ^ 6 * (D / (((N : ℝ) ^ ζ) ^ B') ^ s))
        ≤ (N : ℝ) ^ 12 * (4 * (N : ℝ) ^ 6 * (D / (N : ℝ) ^ 20)) := by gcongr
      _ = 4 * D * ((N : ℝ)⁻¹ * (N : ℝ)⁻¹) := by field_simp
      _ ≤ 4 * D * ((N : ℝ)⁻¹ * 1) := by
          have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hN1
          gcongr
      _ = _ := by ring
  unfold xiI DelI
  rw [← hB', ← hD, e1]
  have hℓ : (0 : ℝ) ≤ 16 * ℓ := by positivity
  have h7 : (N : ℝ) ^ 12 * (Real.exp (-((N : ℝ) ^ alI g)) +
      (N : ℝ) ^ 2 * Real.exp (-((N : ℝ) ^ (ζ * (1 / 2)))) +
      4 * (N : ℝ) ^ 6 * (D / (((N : ℝ) ^ ζ) ^ B') ^ s)) ≤
      (N : ℝ) ^ 12 * Real.exp (-(1 * (N : ℝ) ^ alI g)) +
        (N : ℝ) ^ 14 * Real.exp (-(1 * (N : ℝ) ^ (ζ * (1 / 2)))) + 4 * D * (N : ℝ)⁻¹ := by
    rw [one_mul, one_mul, mul_add, mul_add]
    refine add_le_add (add_le_add le_rfl (le_of_eq ?_)) e4
    ring
  have h8 := mul_le_mul_of_nonneg_left h7 hℓ
  rw [← mul_assoc] at h8
  linarith

/-- The threshold for `N` in `init_stage`. -/
theorem init_nums {g M : ℕ} (hg : 4 ≤ g) {V : Type} [Fintype V] [DecidableEq V]
    {𝓑 EH : Finset (Finset V)} {X X₀ : Finset V}
    (h : Planted g M 𝓑 EH X X₀) (hs : SizeOK g 𝓑 (X ∪ X₀)) (hn0 : n810 g M ≤ Fintype.card V)
    (hN9 : 9 ≤ Fintype.card V) : 3 * (Fintype.card V : ℝ) ≤ (Gab EH).card := by
  obtain ⟨hN1, -, -, hb04⟩ := N_facts hg hn0
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have h1 := card_Gab_ge (EH := EH) h.EH_sub
  have h2 : (((Fintype.card V).choose 2 : ℕ) : ℝ) ≤ (Gab EH).card + ((X ∪ X₀).card : ℝ) ^ 2 := by
    exact_mod_cast h1
  rw [Nat.cast_choose_two] at h2
  have h3 : ((X ∪ X₀).card : ℝ) ^ 2 ≤ N := by
    have h4 : ((X ∪ X₀).card : ℝ) ≤ N ^ ((1 : ℝ) / 4) :=
      hs.H.trans (Real.rpow_le_rpow_of_exponent_le hN1 hb04)
    calc ((X ∪ X₀).card : ℝ) ^ 2 ≤ (N ^ ((1 : ℝ) / 4)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h4 2
      _ = N ^ ((1 : ℝ) / 2) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
      _ ≤ N ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one N
  have hN9' : (9 : ℝ) ≤ N := by rw [hN]; exact_mod_cast hN9
  have h5 : 4 * N ≤ N * (N - 1) / 2 := by
    have : N * 8 ≤ N * (N - 1) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith
  linarith

set_option maxHeartbeats 1600000 in
open Classical in
/-- **The initial sparsification gives iteration-good data for stage `0`.** -/
theorem init_stage (g : ℕ) (hg : 4 ≤ g) (M ℓ : ℕ) {ν ζ : ℝ} (hν : 0 < ν) (hζ : 0 < ζ) :
    ∃ (c₀ q₀ : ℝ) (ξ b : ℕ → ℝ) (N₀ : ℕ), 0 < c₀ ∧ 0 < q₀ ∧
      Filter.Tendsto ξ Filter.atTop (nhds 0) ∧ (∀ N, 0 ≤ b N) ∧ SuperPoly b ∧
      ∀ (V : Type) [Fintype V] [DecidableEq V] (U : ℕ → Finset V) (𝓑 EH : Finset (Finset V))
        (X₀ : Finset V), N₀ ≤ Fintype.card V →
        (Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) →
        Planted g M 𝓑 EH (U ℓ) X₀ → SizeOK g 𝓑 (U ℓ ∪ X₀) → VortexOK U ℓ X₀ ζ →
        ∃ p q : ℝ, ((U ℓ).card : ℝ) ^ (-ν) ≤ p ∧ p ≤ (Fintype.card V : ℝ) ^ (-c₀) ∧ q₀ ≤ q ∧ q ≤ 1 ∧
          ∃ (Θ : Type) (_ : Fintype Θ) (μ : Θ → ℝ) (G A I : Θ → Finset (Finset V)),
            IterGood (Gab EH) U ℓ g (Fab g 𝓑) 0 p q (ξ (Fintype.card V)) (Cini g)
              (b (Fintype.card V)) μ G A I (fun _ => ∅) ∧
            ∀ θ, A θ ⊆ Aab EH 𝓑 ∧ I θ ⊆ Aab EH 𝓑 ∧ ∀ e ∈ Gab EH, e ∉ edgesOf (I θ) → e ∈ G θ := by
  obtain ⟨hB24, hB0⟩ := Bq_ge hg
  have hP4 := Pnib_ge hg
  have hBr : (0 : ℝ) < ((Bq g : ℕ) : ℝ) := by exact_mod_cast hB0
  set B' : ℝ := ((Bq g : ℕ) : ℝ)⁻¹ with hB'
  have hB'0 : 0 < B' := by positivity
  have hB'1 : B' ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hB0)
  set ν' := min ν B' with hν'
  have hν'0 : 0 < ν' := lt_min hν hB'0
  set c₀ := ζ * ν' / 2 with hc₀
  have hc₀0 : 0 < c₀ := by positivity
  obtain ⟨s, hs⟩ := exists_nat_ge (20 / (ζ * B'))
  have hs20 : 20 ≤ ζ * B' * s := by
    rw [div_le_iff₀ (by positivity)] at hs; linarith
  obtain ⟨N₁, hN₁⟩ : ∃ N₁ : ℕ, ∀ N ≥ N₁, (2 : ℝ) ≤ (N : ℝ) ^ c₀ :=
    Filter.eventually_atTop.1 (((tendsto_rpow_atTop hc₀0).comp
      tendsto_natCast_atTop_atTop).eventually (Filter.eventually_ge_atTop 2))
  refine ⟨c₀, Real.exp (-((g : ℝ) ^ 2 * Cg g)), xiI g ℓ s ζ, bI g,
    max (n8101 g M ζ) (max (n8102 g M ζ) (max (n081 g 0 (Cg g)) (max 9 N₁))), hc₀0,
    Real.exp_pos _, tendsto_xiI hg hζ hs20, bI_nonneg g, superPoly_bI hg, ?_⟩
  intro V _ _ U 𝓑 EH X₀ hN₀ hN6 h hs h'
  have hn1 : n8101 g M ζ ≤ Fintype.card V := (le_max_left _ _).trans hN₀
  have hN₀' := (le_max_right _ _).trans hN₀
  have hn2 : n8102 g M ζ ≤ Fintype.card V := (le_max_left _ _).trans hN₀'
  have hN₀'' := (le_max_right _ _).trans hN₀'
  have hn3 : n081 g 0 (Cg g) ≤ Fintype.card V := (le_max_left _ _).trans hN₀''
  have hN₀3 := (le_max_right _ _).trans hN₀''
  have hN9 : 9 ≤ Fintype.card V := (le_max_left _ _).trans hN₀3
  have hc2 := hN₁ _ ((le_max_right _ _).trans hN₀3)
  have hn0 : n810 g M ≤ Fintype.card V := (le_max_left _ _).trans hn1
  obtain ⟨hN1, -, -, -⟩ := N_facts hg hn0
  have h3N := init_nums hg h hs hn0 hN9
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set E : ℝ := ((Gab EH).card : ℝ) with hE
  have hN0 : 0 < N := by linarith
  have hE0 : 0 < E := by linarith
  set m : ℝ := ((U ℓ).card : ℝ) with hm
  have hNζ : 1 ≤ N ^ ζ := Real.one_le_rpow hN1 hζ.le
  have hmζ : N ^ ζ ≤ m := h'.size ℓ le_rfl
  have hm1 : 1 ≤ m := hNζ.trans hmζ
  have hmN : m ≤ N := by rw [hm, hN]; exact_mod_cast card_le_univ _
  -- `p₀` and `τ`
  set p₀ : ℝ := m ^ (-ν') with hp₀
  have hp₀0 : 0 < p₀ := Real.rpow_pos_of_pos (by linarith) _
  have hp₀1 : p₀ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hm1 (by linarith)
  set τ : ℕ := ⌊(1 - p₀) * E / 3⌋₊ with hτ
  have hx0 : 0 ≤ (1 - p₀) * E / 3 := by
    have : 0 ≤ 1 - p₀ := by linarith
    positivity
  have hτ1 : 3 * (τ : ℝ) ≤ (1 - p₀) * E := by have := Nat.floor_le hx0; linarith
  have hτ2 : (1 - p₀) * E < 3 * (τ : ℝ) + 3 := by
    have := Nat.lt_floor_add_one ((1 - p₀) * E / 3); linarith
  set p := pt E τ with hp
  have hpE : p * E = E - 3 * τ := by rw [hp]; unfold pt; field_simp
  have hpp : p₀ ≤ p := by
    refine le_of_mul_le_mul_right ?_ hE0
    rw [hpE]; linarith
  have hp0 : 0 ≤ p := hp₀0.le.trans hpp
  -- lower bound of `p₀`
  have hW : ∀ i ≤ ℓ, ((U i).card : ℝ) ^ (-B') ≤ p₀ := by
    intro i hi
    have h1 : m ≤ (U i).card := by
      rw [hm]; exact_mod_cast card_le_card (vortex_anti h'.vortex hi le_rfl)
    calc ((U i).card : ℝ) ^ (-B') ≤ m ^ (-B') :=
          Real.rpow_le_rpow_of_nonpos (by linarith) h1 (by linarith)
      _ ≤ p₀ := Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (min_le_right _ _))
  have hU0 : ((U 0).card : ℝ) = N := by rw [h'.vortex.1, card_univ]
  have hNp : N⁻¹ ≤ p₀ := by
    have h1 := hW 0 (Nat.zero_le _)
    rw [hU0] at h1
    refine le_trans ?_ h1
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hp2 : p ≤ 2 * p₀ := by
    refine le_of_mul_le_mul_right ?_ hE0
    rw [hpE]
    have h1 : 3 ≤ p₀ * E := by
      calc (3 : ℝ) = N⁻¹ * (3 * N) := by field_simp
        _ ≤ p₀ * E := mul_le_mul hNp h3N (by positivity) hp₀0.le
    linarith
  have hpc : p ≤ N ^ (-c₀) := by
    have h1 : p₀ ≤ N ^ (-(2 * c₀)) := by
      calc p₀ ≤ (N ^ ζ) ^ (-ν') := Real.rpow_le_rpow_of_nonpos (by linarith) hmζ (by linarith)
        _ = N ^ (-(2 * c₀)) := by rw [← Real.rpow_mul hN0.le]; congr 1; rw [hc₀]; ring
    have h2 : N ^ (-(2 * c₀)) = N ^ (-c₀) * (N ^ c₀)⁻¹ := by
      rw [← Real.rpow_neg hN0.le, ← Real.rpow_add hN0]; congr 1; ring
    have h3 : (N ^ c₀)⁻¹ ≤ 2⁻¹ := inv_anti₀ (by norm_num) hc2
    have h4 : 0 ≤ N ^ (-c₀) := by positivity
    have h5 := mul_le_mul_of_nonneg_left h3 h4
    rw [← h2] at h5
    linarith
  have hτi : ∀ i ≤ ℓ, 3 * (τ : ℝ) ≤ (1 - ((U i).card : ℝ) ^ (-B')) * E := fun i hi =>
    hτ1.trans (mul_le_mul_of_nonneg_right (by linarith [hW i hi]) hE0.le)
  have hτL : τ ≤ Lini g EH := by
    have h1 := hτi 0 (Nat.zero_le _)
    rw [hU0] at h1
    have h2 := rpow_D_le hN1 (by omega : 0 < Pnib g) (by omega : Pnib g ≤ Bq g)
    have h3 := mul_le_mul_of_nonneg_right (sub_le_sub_left h2 1) hE0.le
    have h4 : (τ : ℝ) ≤ (1 - N ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * E / 3 := by linarith
    have h5 := h4.trans (Nat.le_ceil _)
    unfold Lini
    exact_mod_cast h5
  -- `q`
  have hgood := ini_good hg h hs hn0
  have hA0 : (0 : ℝ) < (Aab EH 𝓑).card := by
    refine lt_of_lt_of_le ?_ (hgood.A_large () one_ne_zero)
    have h1 : (0 : ℝ) < ((univ : Finset V).card : ℝ) := by rw [card_univ]; exact hN0
    exact mul_pos (Real.rpow_pos_of_pos h1 _) hE0
  have hCg0 : (0 : ℝ) ≤ Cg g := by unfold Cg; positivity
  have h3τ : 3 * (τ : ℝ) ≤ E := by
    have : 0 ≤ p₀ * E := by positivity
    linarith
  have hJ0 : ∀ j ∈ Icc 4 g, (0 : ℝ) ≤ ((Jab g EH 𝓑 j).card : ℝ) := fun j _ => Nat.cast_nonneg _
  have hρ := KSSS.Traj.rho_le (g := g) (J := fun j => ((Jab g EH 𝓑 j).card : ℝ)) hE0 hA0 hCg0
    hJ0 (hgood.J_size () one_ne_zero) (Nat.cast_nonneg τ) h3τ
  have hρ1 := KSSS.Traj.exp_neg_rho_le (g := g) (J := fun j => ((Jab g EH 𝓑 j).card : ℝ)) hA0 hJ0
    (Nat.cast_nonneg τ)
  set q := Real.exp (-rho g (Aab EH 𝓑).card (fun j => ((Jab g EH 𝓑 j).card : ℝ)) τ) with hq
  have hq0 : 0 ≤ q := (Real.exp_pos _).le
  refine ⟨p, q, le_trans ?_ hpp, hpc, Real.exp_le_exp.2 (by linarith), hρ1,
    Fin (Lini g EH) → Fin (Aab EH 𝓑).card.factorial, inferInstance, muI g EH 𝓑,
    fun ω => uncov (Gab EH) (ini g EH 𝓑 τ ω), fun ω => (ini g EH 𝓑 τ ω).A,
    fun ω => (ini g EH 𝓑 τ ω).C, ?_, fun ω => ⟨ini_A_sub ω, ini_C_sub ω, fun e he heC =>
      mem_sdiff.2 ⟨he, heC⟩⟩⟩
  · exact Real.rpow_le_rpow_of_exponent_le hm1 (neg_le_neg (min_le_left _ _))
  refine ⟨muI_nonneg g, muI_sum g, fun ω _ => ⟨fun e he => ⟨(init_amb ω).1 e he, ?_⟩,
    (init_amb ω).2, fun T hT => ?_⟩, fun ω _ => init_even ω h hN6,
    ⟨fun ω _ => sdiff_subset, init_wd hg h hs hn0 hn3 hτL hp0 U⟩, ?_⟩
  · rw [h'.vortex.1]; exact subset_univ _
  · rw [union_empty] at hT; exact ini_C_three ω T hT
  -- the failure probability
  have htyp := init_typ (s := s) hg hζ h hs h' hn1 hn2 hp0 hτi
  have hξ1 : 0 ≤ 16 * ℓ * N ^ 12 * DelI g s ζ N := by unfold DelI; positivity
  have hξ2 : 0 ≤ (N ^ ζ) ^ (-B') := by positivity
  rw [← pProb_muI] at htyp
  refine (sum_le_sum fun ω _ => ?_).trans (htyp.trans (le_add_of_nonneg_left hξ2))
  refine mul_le_mul_of_nonneg_left ?_ (muI_nonneg g ω)
  by_cases hT : IterTyp U 0 ℓ (uncov (Gab EH) (ini g EH 𝓑 τ ω)) (ini g EH 𝓑 τ ω).A p q
      ((N ^ ζ) ^ (-B')) 4
  · rw [if_pos ⟨init_ig2 ω, hT.mono hp0 hq0 (le_add_of_nonneg_right hξ1), init_ig4 ω⟩]
    split_ifs <;> norm_num
  · rw [if_pos hT]
    split_ifs <;> norm_num

end KSSS.Sec10
