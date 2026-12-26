/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Thm81Core

/-!
# §8: Theorem 8.1 (Kwan–Sah–Sawhney–Simkin)

The random set `𝓜` is the set of triangles chosen by the generalized high-girth triple process
(Definition 8.3) in `τ ≤ τ_cut = ⌈(1 − n^{−β})|E|/3⌉` steps (`τ = τ_cut` in the statement of the
paper; general `τ` is the extension used in §10, "`O(p(τ))`").

* `core81`: Theorem 8.1 at one outcome of the initial data at which the conclusion of
  Theorem 8.4 fails with probability `≤ h`;
* `h81`: `h(b) = √(b^α + e^{−n^α})` if `b ≤ N^{−1/β}`, `h(b) = 1` otherwise;
* `theorem_8_1_param`: explicit constants `β = 1/P`, `K = 16e^{2+g²C}`, `α = 1/D_α`;
* **`theorem_8_1`** (paper's form) and **`theorem_8_1_tau`** (general `τ ≤ τ_cut`, `O(p(τ))`).

Markov's inequality over the initial data: `Σ_θ ν(θ)·P_θ(¬Concl84) ≤ h²` (Theorem 8.4), so the
outcomes with `P_θ(¬Concl84) > h` have total probability `≤ h`.
-/

@[expose] public section

namespace KSSS.Regime

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-- The constant `K = 16 e^{2 + g²C}` of Theorem 8.1. -/
noncomputable def K81 (g : ℕ) (C : ℝ) : ℝ := 16 * Real.exp (2 + (g : ℝ) ^ 2 * C)

/-- `h(b)` of Theorem 8.1. -/
noncomputable def h81 (N n b α β : ℝ) : ℝ :=
  if b ≤ N ^ (-1 / β) then Real.sqrt (b ^ α + Real.exp (-(n ^ α))) else 1

/-- The lower bound for `w = n^{1/(3P)}`. -/
noncomputable def Wreg (g : ℕ) (C : ℝ) (P : ℕ) : ℝ :=
  max (max (108 * (P : ℝ)) (16 / (3 * rlow g C))) 30

/-- `n₀` of Theorem 8.1. -/
noncomputable def n081 (g k : ℕ) (C : ℝ) : ℕ :=
  max (⌈Xreg g k (Cpar C) ^ Ppar g (Cpar C)⌉₊ + 1)
    (⌈Wreg g C (Ppar g (Cpar C)) ^ (3 * Ppar g (Cpar C))⌉₊ + 1)

/-- `2a ≤ K|E|/|𝒜|` and `2c ≤ K p`. -/
theorem K81_facts (g : ℕ) {C : ℝ} (hC : 0 ≤ C) {E A p : ℝ} (hE : 0 ≤ E) (hA : 0 < A)
    (hp : 0 ≤ p) :
    2 * (Real.exp 2 * (16 * (E / 3) / (rlow g C * A))) ≤ K81 g C * E / A ∧
      2 * (Real.exp 2 * (2 * p)) ≤ K81 g C * p := by
  have hr : rlow g C * Real.exp ((g : ℝ) ^ 2 * C) = 1 := by
    unfold rlow; rw [← Real.exp_add]; simp
  have hr0 : 0 < rlow g C := Real.exp_pos _
  have hK : K81 g C = 16 * Real.exp 2 * Real.exp ((g : ℝ) ^ 2 * C) := by
    unfold K81; rw [Real.exp_add]; ring
  have he1 : 1 ≤ Real.exp ((g : ℝ) ^ 2 * C) := Real.one_le_exp (by positivity)
  have he2 := Real.exp_pos 2
  constructor
  · have e1 : 2 * (Real.exp 2 * (16 * (E / 3) / (rlow g C * A))) =
        32 / 3 * (Real.exp 2 * Real.exp ((g : ℝ) ^ 2 * C) * E / A) := by
      field_simp
      linear_combination (-32 * E) * hr
    have e2 : K81 g C * E / A = 16 * (Real.exp 2 * Real.exp ((g : ℝ) ^ 2 * C) * E / A) := by
      rw [hK]; ring
    rw [e1, e2]
    have : 0 ≤ Real.exp 2 * Real.exp ((g : ℝ) ^ 2 * C) * E / A := by positivity
    linarith
  · rw [hK]
    have : 2 * (Real.exp 2 * (2 * p)) = 4 * Real.exp 2 * p := by ring
    rw [this]
    have h1 : 4 * Real.exp 2 * p ≤ 16 * Real.exp 2 * p := by nlinarith
    have h2 : 16 * Real.exp 2 * p ≤ 16 * Real.exp 2 * Real.exp ((g : ℝ) ^ 2 * C) * p := by
      have := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 16 * Real.exp 2 * p by positivity)
      nlinarith
    linarith

section Core

variable {V : Type*} [DecidableEq V] [Fintype V]

open Classical in
/-- **Theorem 8.1 at one outcome.** -/
theorem core81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    {C w hb : ℝ} {P Q : ℕ} (hC : 0 ≤ C)
    (hw30 : 30 ≤ w) (hwP : 108 * (P : ℝ) ≤ w) (hwK : 16 / (3 * rlow g C) ≤ w)
    (hQP : 2 * Q = 3 * P) (hQ : 15 ≤ Q)
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card)
    (hJ : ∀ j ∈ Icc 4 g,
      ((Jf j).card : ℝ) ≤ C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    (hElo : w ^ (6 * P - 3) ≤ (E0.card : ℝ)) (hEhi : (E0.card : ℝ) ≤ w ^ (6 * P))
    (hAlo : w ^ (3 * P - 3) * (E0.card : ℝ) ≤ A0.card)
    (hb0 : 0 ≤ hb) (hbR : ((1 : ℝ) / 2) ^ ⌊w⌋₊ ≤ hb / 3)
    (hfail : pProb (unifP (tcut (w ^ 3) E0.card) A0.card.factorial)
      (fun ω => ¬ Concl84 Jf E0 A0 g (1 / w ^ 3) (w ^ Q) ω) ≤ hb) :
    (∀ τ ≤ tcut (w ^ 3) E0.card, ∀ Ds ⊆ A0, ∀ Es ⊆ E0,
      pProb (unifP (tcut (w ^ 3) E0.card) A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C)) ≤
      (K81 g C * E0.card / A0.card) ^ Ds.card *
        (K81 g C * (((E0.card : ℝ) - 3 * τ) / E0.card)) ^ Es.card + 2 * hb) ∧
    (∀ Ds ⊆ A0, ∀ Es ⊆ E0,
      pProb (unifP (tcut (w ^ 3) E0.card) A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 (tcut (w ^ 3) E0.card) ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 (tcut (w ^ 3) E0.card) ω).C)) ≤
      (K81 g C * E0.card / A0.card) ^ Ds.card * (K81 g C * (1 / w ^ 3)) ^ Es.card + 2 * hb) := by
  have hw0 : 0 < w := by linarith
  have hw1 : 1 ≤ w := by linarith
  have hP10 : 10 ≤ P := by omega
  have hE : (0 : ℝ) < E0.card := lt_of_lt_of_le (by positivity) hElo
  have hA : (0 : ℝ) < A0.card := lt_of_lt_of_le (by positivity) hAlo
  have hx2 : 2 ≤ w ^ 3 := by
    have : w ≤ w ^ 3 := by
      calc w = w ^ 1 := (pow_one w).symm
        _ ≤ w ^ 3 := pow_le_pow_right₀ hw1 (by norm_num)
    linarith
  have h6x : 6 * w ^ 3 ≤ (E0.card : ℝ) := by
    refine le_trans ?_ hElo
    calc 6 * w ^ 3 ≤ w * w ^ 3 := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = w ^ 4 := by ring
      _ ≤ w ^ (6 * P - 3) := pow_le_pow_right₀ hw1 (by omega)
  obtain ⟨-, -, htcp, -⟩ := tcut_facts hx2 h6x
  have hK0 : 0 < K81 g C := by unfold K81; positivity
  have hM : 0 < A0.card.factorial := Nat.factorial_pos _
  have hPm := isPMF_unifP (L := tcut (w ^ 3) E0.card) hM
  have hrl : 0 < rlow g C := Real.exp_pos _
  have hfloor : ((⌊w⌋₊ : ℕ) : ℝ) ≤ w := Nat.floor_le hw0.le
  -- the claim for general `τ`
  have hmain : ∀ τ ≤ tcut (w ^ 3) E0.card, ∀ Ds ⊆ A0, ∀ Es ⊆ E0,
      pProb (unifP (tcut (w ^ 3) E0.card) A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C)) ≤
      (K81 g C * E0.card / A0.card) ^ Ds.card *
        (K81 g C * (((E0.card : ℝ) - 3 * τ) / E0.card)) ^ Es.card + 2 * hb := by
    intro τ hτ Ds hDs Es hEs
    have hpτ := htcp τ hτ
    have hpτ' : 1 / (2 * w ^ 3) ≤ ((E0.card : ℝ) - 3 * τ) / E0.card := hpτ
    have hp0 : 0 ≤ ((E0.card : ℝ) - 3 * τ) / E0.card :=
      le_trans (by positivity) hpτ'
    have hratio : ((E0.card : ℝ) / 3 - τ) / ((E0.card : ℝ) / 3) =
        ((E0.card : ℝ) - 3 * τ) / E0.card := by
      field_simp
    set X := 16 * ((E0.card : ℝ) / 3) / (rlow g C * A0.card) with hX
    set Y := 2 * (((E0.card : ℝ) - 3 * τ) / E0.card) with hY
    have hX0 : 0 ≤ X := by rw [hX]; positivity
    have hY0 : 0 ≤ Y := by rw [hY]; positivity
    set a := Real.exp 2 * X with ha
    set c := Real.exp 2 * Y with hc
    have ha0 : 0 ≤ a := mul_nonneg (Real.exp_pos _).le hX0
    have hc0 : 0 ≤ c := mul_nonneg (Real.exp_pos _).le hY0
    obtain ⟨hKa, hKc⟩ := K81_facts g hC hE.le hA hp0
    have hRHS0 : 0 ≤ (K81 g C * E0.card / A0.card) ^ Ds.card *
        (K81 g C * (((E0.card : ℝ) - 3 * τ) / E0.card)) ^ Es.card := by positivity
    by_cases hb1 : hb ≤ 1
    · have htr := trunc81 Ds Es (p := pProb (unifP (tcut (w ^ 3) E0.card) A0.card.factorial)
          (fun ω => Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))) ha0 hc0 hb0 hb1 hbR
        (fun Ds' hDs' Es' hEs' hr1 hr2 => ?_)
      · refine htr.trans (add_le_add ?_ le_rfl)
        exact mul_le_mul (pow_le_pow_left₀ (by positivity) hKa _)
          (pow_le_pow_left₀ (by positivity) hKc _)
          (by positivity) (by positivity)
      · -- monotonicity and the bound at small sizes
        have hmono := pProb_mono hPm (S := fun ω => Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))
          (T := fun ω => (Ds' ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
            Disjoint Es' (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) ∧
            Concl84 Jf E0 A0 g (1 / w ^ 3) (w ^ Q) ω) ∨
            ¬ Concl84 Jf E0 A0 g (1 / w ^ 3) (w ^ Q) ω) (fun ω hω => by
              by_cases hc : Concl84 Jf E0 A0 g (1 / w ^ 3) (w ^ Q) ω
              · exact Or.inl ⟨hDs'.trans hω.1, Finset.disjoint_of_subset_left hEs' hω.2, hc⟩
              · exact Or.inr hc)
        refine hmono.trans ((pProb_or_le hPm _ _).trans (add_le_add ?_ hfail))
        by_cases hz : Ds'.card + Es'.card = 0
        · have h1 : Ds'.card = 0 := by omega
          have h2 : Es'.card = 0 := by omega
          rw [h1, h2, pow_zero, pow_zero, mul_one]
          exact pProb_le_one hPm _
        · have hr1' : (Ds'.card : ℝ) ≤ w := le_trans (by exact_mod_cast hr1) hfloor
          have hr2' : (Es'.card : ℝ) ≤ w := le_trans (by exact_mod_cast hr2) hfloor
          obtain ⟨P1, P2, P3, P4⟩ := reg81 (A := (A0.card : ℝ)) (τ := (τ : ℝ)) hw30 hwP hwK hrl
            hQP hQ hElo hEhi hAlo hpτ' hr1' hr2'
          have hone := one_outcome81 Jf E0 A0 g (C := C) (δ := 1 / w ^ 3) (h := w ^ Q)
            (pmin := 1 / (2 * w ^ 3)) Ds' Es' hτ hA0 hAE hE2 hJ2 (hEs'.trans hEs) hE hA hC hJ
            (by positivity) (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith)
            (one_le_pow₀ hw1) (by positivity) (fun t ht => htcp t (ht.trans hτ)) P1 P2 P3 P4
          refine hone.trans ?_
          rw [hratio]
          -- absorb `e²` into the powers
          have hpow : Real.exp 2 ≤ Real.exp 2 ^ (Ds'.card + Es'.card) :=
            le_self_pow₀ (Real.one_le_exp (by norm_num)) hz
          calc Real.exp 2 * X ^ Ds'.card * Y ^ Es'.card
              ≤ Real.exp 2 ^ (Ds'.card + Es'.card) * X ^ Ds'.card * Y ^ Es'.card := by
                gcongr
            _ = a ^ Ds'.card * c ^ Es'.card := by rw [ha, hc]; ring
    · push_neg at hb1
      calc _ ≤ 1 := pProb_le_one hPm _
        _ ≤ 2 * hb := by linarith
        _ ≤ _ := by linarith
  refine ⟨hmain, fun Ds hDs Es hEs => ?_⟩
  refine (hmain _ le_rfl Ds hDs Es hEs).trans (add_le_add ?_ le_rfl)
  have hτc : (1 - 1 / w ^ 3) * (E0.card : ℝ) / 3 ≤ tcut (w ^ 3) E0.card := Nat.le_ceil _
  have hp1 : ((E0.card : ℝ) - 3 * tcut (w ^ 3) E0.card) / E0.card ≤ 1 / w ^ 3 := by
    rw [div_le_iff₀ hE]
    have : (1 - 1 / w ^ 3) * (E0.card : ℝ) = E0.card - 1 / w ^ 3 * E0.card := by ring
    linarith
  have hp0 : 0 ≤ ((E0.card : ℝ) - 3 * tcut (w ^ 3) E0.card) / E0.card :=
    le_trans (by positivity) (htcp _ le_rfl)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left hp1 hK0.le) _) (by positivity)

end Core

universe u v

set_option maxHeartbeats 3200000 in
open Classical in
/-- **Theorem 8.1 with explicit constants** (`β = 1/P`, `K = 16e^{2+g²C}`, `α = 1/D_α`). -/
theorem theorem_8_1_param (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) (M k : ℕ)
    (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
    (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
    (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ)
    (hgood : IsGood84 U k g F ν D E0 A0 Jf C ((Ppar g (Cpar C) : ℝ)⁻¹) b)
    (hn0 : n081 g k C ≤ (U k).card)
    (hNM : (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M) :
    (∀ θ, ν θ ≠ 0 → ∀ (L t : ℕ) (ω : Fin L → Fin (A0 θ).card.factorial),
      (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C ⊆ A0 θ ∧
      (∀ T ∈ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C,
        ∀ T' ∈ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C, T ≠ T' → (T ∩ T').card ≤ 1) ∧
      ∀ S ∈ (Icc 4 g).biUnion (Jf θ), ¬ S ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C) ∧
    ∑ θ, ν θ * (if (∀ τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹))) *
            (E0 θ).card / 3⌉₊, ∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
          pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹))) *
              (E0 θ).card / 3⌉₊ (A0 θ).card.factorial) (fun ω =>
            Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C)) ≤
          (K81 g C * (E0 θ).card / (A0 θ).card) ^ Ds.card *
            (K81 g C * ((((E0 θ).card : ℝ) - 3 * τ) / (E0 θ).card)) ^ Es.card +
          2 * h81 (Fintype.card V) (U k).card b ((Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹)
            ((Ppar g (Cpar C) : ℝ)⁻¹)) ∧
        (∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
          pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹))) *
              (E0 θ).card / 3⌉₊ (A0 θ).card.factorial) (fun ω =>
            Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) ⌈(1 - ((U k).card : ℝ) ^
              (-((Ppar g (Cpar C) : ℝ)⁻¹))) * (E0 θ).card / 3⌉₊ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) ⌈(1 - ((U k).card : ℝ) ^
              (-((Ppar g (Cpar C) : ℝ)⁻¹))) * (E0 θ).card / 3⌉₊ ω).C)) ≤
          (K81 g C * (E0 θ).card / (A0 θ).card) ^ Ds.card *
            (K81 g C * ((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹))) ^ Es.card +
          2 * h81 (Fintype.card V) (U k).card b ((Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹)
            ((Ppar g (Cpar C) : ℝ)⁻¹)) then 0 else 1) ≤
      h81 (Fintype.card V) (U k).card b ((Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹)
        ((Ppar g (Cpar C) : ℝ)⁻¹) := by
  have hn0W : ⌈Wreg g C (Ppar g (Cpar C)) ^ (3 * Ppar g (Cpar C))⌉₊ + 1 ≤ (U k).card :=
    le_trans (le_max_right _ _) hn0
  have hn0X : ⌈Xreg g k (Cpar C) ^ Ppar g (Cpar C)⌉₊ + 1 ≤ (U k).card :=
    le_trans (le_max_left _ _) hn0
  obtain ⟨-, hCn⟩ := Cpar_ge C
  obtain ⟨-, hBR, hRP, -, -⟩ := nat_facts hg hCn
  have hPnat : Ppar g (Cpar C) = 2 * Cpar C * Rpar g (Cpar C) := rfl
  have hR10 : 10 ≤ Rpar g (Cpar C) := by omega
  set Cn := Cpar C with hCndef
  set P := Ppar g Cn with hPdef
  set R := Rpar g Cn with hRdef
  set Q := 3 * Cn * R with hQdef
  have hQP : 2 * Q = 3 * P := by rw [hQdef, hPnat]; ring
  have hQ15 : 15 ≤ Q := by rw [hQdef]; nlinarith
  have hP0 : P ≠ 0 := by omega
  have h3P0 : 3 * P ≠ 0 := by omega
  have hP0' : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP0
  set Dα := Dalpha g P M with hDα
  have hDαP : 6 * P ≤ Dα := by
    rw [hDα]; unfold Dalpha
    have h1 : P ≤ 6 * g * P * (M + 1) := by
      have : 1 ≤ 6 * g * (M + 1) := Nat.succ_le_of_lt (by positivity)
      calc P = 1 * P := (one_mul P).symm
        _ ≤ 6 * g * (M + 1) * P := Nat.mul_le_mul_right _ this
        _ = 6 * g * P * (M + 1) := by ring
    nlinarith
  have hDα0 : (0 : ℝ) < Dα := by exact_mod_cast (show 0 < Dα by omega)
  -- `n` and `w = n^{1/(3P)}`
  set n : ℝ := ((U k).card : ℝ) with hndef
  have hn0' : n081 g k C ≤ (U k).card := hn0
  have hWr0 : 0 ≤ Wreg g C P := le_trans (by norm_num) (le_max_right _ _)
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (U k).card := le_trans (by unfold n081; omega) hn0'
    rw [hndef]; exact_mod_cast this
  have hn0r : (0 : ℝ) ≤ n := by linarith
  set w : ℝ := n ^ (((3 * P : ℕ) : ℝ)⁻¹) with hwdef
  have hnw : n = w ^ (3 * P) := (Real.rpow_inv_natCast_pow hn0r h3P0).symm
  have hw0 : 0 ≤ w := Real.rpow_nonneg hn0r _
  have hwW : Wreg g C P ≤ w := by
    have h1 : Wreg g C P ^ (3 * P) ≤ n := by
      have := Nat.le_ceil (Wreg g C P ^ (3 * P))
      have h2 : ((⌈Wreg g C P ^ (3 * P)⌉₊ : ℕ) : ℝ) ≤ n := by
        rw [hndef]; exact_mod_cast (show ⌈Wreg g C P ^ (3 * P)⌉₊ ≤ (U k).card by omega)
      linarith
    have := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 (Nat.cast_nonneg (3 * P)))
    rwa [Real.pow_rpow_inv_natCast hWr0 h3P0] at this
  have hw30 : 30 ≤ w := le_trans (le_max_right _ _) hwW
  have hwP : 108 * (P : ℝ) ≤ w := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hwW
  have hwK : 16 / (3 * rlow g C) ≤ w :=
    le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hwW
  have hwpos : 0 < w := by linarith
  -- the powers of `n`
  have hnx : n = (w ^ 3) ^ P := by rw [hnw, ← pow_mul]
  have hnP : n ^ ((P : ℝ)⁻¹) = w ^ 3 := by
    rw [hnx, Real.pow_rpow_inv_natCast (pow_nonneg hw0 3) hP0]
  have hδ : n ^ (-((P : ℝ)⁻¹)) = 1 / w ^ 3 := by
    rw [Real.rpow_neg hn0r, hnP, one_div]
  have hhalf : n ^ ((1 : ℝ) / 2) = w ^ Q := by
    have e1 : n = (w ^ Q) ^ 2 := by rw [hnw, ← pow_mul]; congr 1; omega
    rw [e1, show (1 : ℝ) / 2 = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (pow_nonneg hw0 _) (by norm_num)]
  have hn1β : n ^ (1 - (P : ℝ)⁻¹) = w ^ (3 * P - 3) := by
    rw [Real.rpow_sub (by linarith), Real.rpow_one, hnP, hnw]
    rw [div_eq_iff (pow_pos hwpos 3).ne', ← pow_add]; congr 1; omega
  have hn2β : n ^ (2 - (P : ℝ)⁻¹) = w ^ (6 * P - 3) := by
    rw [Real.rpow_sub (by linarith), hnP, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hnw, ← pow_mul]
    rw [div_eq_iff (pow_pos hwpos 3).ne', ← pow_add]; congr 1; omega
  have hn2 : n ^ 2 = w ^ (6 * P) := by rw [hnw, ← pow_mul]; congr 1; ring
  -- goodness
  have hgd := hgood
  obtain ⟨hU, hν, hν1, hF, hDw, hDtri, -, hE, hEd, hA, hJs, hJl, hdE, hdC, hAl, hEl, hJz,
    hanti⟩ := hgd
  have hb0 : 0 ≤ b := by
    have h := hDw ∅ (by simp)
    simp only [empty_subset, if_true, mul_one, card_empty, pow_zero, prod_empty, one_mul] at h
    linarith
  have hJ2 : ∀ θ, ν θ ≠ 0 → ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jf θ), 2 ≤ 𝓔.card := by
    intro θ hθ 𝓔 h𝓔
    obtain ⟨j, hj, hS⟩ := mem_biUnion.1 h𝓔
    rw [(hJs θ hθ j hj 𝓔 hS).2]
    have := (mem_Icc.1 hj).1; omega
  refine ⟨fun θ hθ L t ω => ?_, ?_⟩
  · have hinv := inv_run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) (hJ2 θ hθ) ω t
    refine ⟨run_C_subset _ _ ω t, fun T hT T' hT' hne => ?_, fun S hS hsub => hinv.2.2.2 S hS hsub⟩
    have := hinv.2.2.1 T hT T' hT' hne
    omega
  rw [hδ]
  unfold h81
  by_cases hbN : b ≤ (Fintype.card V : ℝ) ^ (-1 / (P : ℝ)⁻¹)
  · rw [if_pos hbN]
    set hb := Real.sqrt (b ^ (Dα : ℝ)⁻¹ + Real.exp (-n ^ (Dα : ℝ)⁻¹)) with hhb
    have h84 := theorem_8_4_param g hg C hC M k V Θ U F ν D E0 A0 Jf b hgood
      hn0X hNM hbN
    rw [← hndef, ← hPdef, ← hDα, hδ, hhalf] at h84
    -- `h` and its square
    have hin0 : 0 ≤ b ^ (Dα : ℝ)⁻¹ + Real.exp (-n ^ (Dα : ℝ)⁻¹) :=
      add_nonneg (Real.rpow_nonneg hb0 _) (Real.exp_pos _).le
    have hsq : hb ^ 2 = b ^ (Dα : ℝ)⁻¹ + Real.exp (-n ^ (Dα : ℝ)⁻¹) := Real.sq_sqrt hin0
    have hnα : n ^ (Dα : ℝ)⁻¹ ≤ w / 2 := by
      have hy0 : 0 ≤ n ^ (Dα : ℝ)⁻¹ := Real.rpow_nonneg hn0r _
      have hy2 : (n ^ (Dα : ℝ)⁻¹) ^ 2 ≤ w := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hn0r, hwdef]
        apply Real.rpow_le_rpow_of_exponent_le hn1
        have h6 : (6 * P : ℝ) ≤ Dα := by exact_mod_cast hDαP
        rw [show ((2 : ℕ) : ℝ) = 2 by norm_num]
        push_cast
        rw [inv_mul_eq_div, div_le_iff₀ hDα0]
        field_simp
        linarith
      nlinarith
    have hexp : Real.exp (-(w / 4)) ≤ hb := by
      have h1 : Real.exp (-(w / 4)) ≤ Real.exp (-(n ^ (Dα : ℝ)⁻¹) / 2) :=
        Real.exp_le_exp.2 (by linarith)
      have h2 : Real.exp (-(n ^ (Dα : ℝ)⁻¹) / 2) = Real.sqrt (Real.exp (-n ^ (Dα : ℝ)⁻¹)) := by
        rw [eq_comm, Real.sqrt_eq_iff_mul_self_eq (Real.exp_pos _).le (Real.exp_pos _).le,
          ← Real.exp_add]
        congr 1; ring
      rw [h2] at h1
      exact h1.trans (Real.sqrt_le_sqrt (by linarith [Real.rpow_nonneg hb0 (Dα : ℝ)⁻¹]))
    have hb0' : 0 < hb := lt_of_lt_of_le (Real.exp_pos _) hexp
    have hbR := half_pow_le (by linarith) hexp
    -- Markov over the initial data
    have hterm : ∀ θ, ν θ * (if (∀ τ ≤ ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊, ∀ Ds ⊆ A0 θ,
          ∀ Es ⊆ E0 θ,
          pProb (unifP ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ (A0 θ).card.factorial) (fun ω =>
            Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C)) ≤
          (K81 g C * (E0 θ).card / (A0 θ).card) ^ Ds.card *
            (K81 g C * ((((E0 θ).card : ℝ) - 3 * τ) / (E0 θ).card)) ^ Es.card + 2 * hb) ∧
        (∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
          pProb (unifP ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ (A0 θ).card.factorial) (fun ω =>
            Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ ω).C ∧
            Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ)
              ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ ω).C)) ≤
          (K81 g C * (E0 θ).card / (A0 θ).card) ^ Ds.card *
            (K81 g C * (1 / w ^ 3)) ^ Es.card + 2 * hb) then (0 : ℝ) else 1) ≤
        ν θ * pProb (unifP ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ (A0 θ).card.factorial)
          (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / w ^ 3) (w ^ Q) ω) / hb := by
      intro θ
      have hPθ0 := pProb_nonneg (isPMF_unifP (L := ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊)
        (Nat.factorial_pos (A0 θ).card))
        (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / w ^ 3) (w ^ Q) ω)
      by_cases hθ : ν θ = 0
      · rw [hθ]; simp
      by_cases hPθ : pProb (unifP ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ (A0 θ).card.factorial)
          (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / w ^ 3) (w ^ Q) ω) ≤ hb
      · have hc := core81 (Jf θ) (E0 θ) (A0 θ) g (C := C) (w := w) (hb := hb) (P := P) (Q := Q)
          hC.le hw30 hwP hwK hQP hQ15 (fun T hT => (hA θ hθ T hT).1) (fun T hT => (hA θ hθ T hT).2)
          (fun e he => (hE θ hθ e he).1) (hJ2 θ hθ) (hJz θ hθ)
          (by have h := hEl θ hθ; rw [← hndef, hn2β] at h; exact h)
          (by
            have h := card_E0_le (U := U) (k := k) (fun e he => (hE θ hθ e he).1)
              (fun e he => (hE θ hθ e he).2)
            have h' : ((E0 θ).card : ℝ) ≤ n ^ 2 := by rw [hndef]; exact_mod_cast h
            rwa [hn2] at h')
          (by have h := hAl θ hθ; rw [← hndef, hn1β] at h; exact h)
          hb0'.le hbR hPθ
        rw [if_pos ⟨hc.1, hc.2⟩, mul_zero]
        exact div_nonneg (mul_nonneg (hν θ) hPθ0) hb0'.le
      · push_neg at hPθ
        have h2 : 1 ≤ pProb (unifP ⌈(1 - 1 / w ^ 3) * (E0 θ).card / 3⌉₊ (A0 θ).card.factorial)
            (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (1 / w ^ 3) (w ^ Q) ω) / hb := by
          rw [le_div_iff₀ hb0']; linarith
        split_ifs
        · rw [mul_zero]; exact div_nonneg (mul_nonneg (hν θ) hPθ0) hb0'.le
        · rw [mul_one, mul_div_assoc]; exact le_mul_of_one_le_right (hν θ) h2
    refine (sum_le_sum fun θ _ => hterm θ).trans ?_
    rw [← sum_div, div_le_iff₀ hb0']
    calc _ ≤ b ^ (Dα : ℝ)⁻¹ + Real.exp (-n ^ (Dα : ℝ)⁻¹) := h84
      _ = hb * hb := by rw [← hsq]; ring
  · rw [if_neg hbN]
    calc _ ≤ ∑ θ, ν θ := sum_le_sum fun θ _ => by
          split_ifs <;> linarith [hν θ]
      _ = 1 := hν1

/-- `1_{¬p} ≤ 1_{¬q}` if `q → p`. -/
theorem ite_zero_one_mono {p q : Prop} [Decidable p] [Decidable q] (h : q → p) :
    (if p then (0 : ℝ) else 1) ≤ (if q then 0 else 1) := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
  exact absurd (h hq) hp

/-- The constants are positive. -/
theorem consts81_pos (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (M : ℕ) :
    (0 : ℝ) < (Ppar g (Cpar C) : ℝ)⁻¹ ∧ 0 < K81 g C ∧
      (0 : ℝ) < (Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹ := by
  obtain ⟨-, hCn⟩ := Cpar_ge C
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar C) := by unfold Rpar; positivity
  refine ⟨inv_pos.2 (by exact_mod_cast (show 0 < Ppar g (Cpar C) by omega)), by unfold K81; positivity,
    inv_pos.2 (by exact_mod_cast (show 0 < Dalpha g (Ppar g (Cpar C)) M by unfold Dalpha; positivity))⟩

set_option maxHeartbeats 800000 in
open Classical in
/-- **Theorem 8.1** (Kwan–Sah–Sawhney–Simkin, *High-girth Steiner triple systems*).
`𝓜 = 𝒞(τ_cut)` is the output of the process of Definition 8.3 run for
`τ_cut = ⌈(1 − n^{−β})|E|/3⌉` steps (`ω` uniform on `Fin τ_cut → Fin |𝒜|!`). -/
theorem theorem_8_1 (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) :
    ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ),
        IsGood84 U k g F ν D E0 A0 Jf C β b → n₀ ≤ (U k).card →
        (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        (∀ θ, ν θ ≠ 0 → ∀ (L t : ℕ) (ω : Fin L → Fin (A0 θ).card.factorial),
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C ⊆ A0 θ ∧
          (∀ T ∈ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C,
            ∀ T' ∈ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C, T ≠ T' → (T ∩ T').card ≤ 1) ∧
          ∀ S ∈ (Icc 4 g).biUnion (Jf θ), ¬ S ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω).C) ∧
        ∑ θ, ν θ * (if ∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
            pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊
                (A0 θ).card.factorial) (fun ω =>
              Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ)
                ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊ ω).C ∧
              Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ)
                ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊ ω).C)) ≤
            (K * (E0 θ).card / (A0 θ).card) ^ Ds.card * (K * ((U k).card : ℝ) ^ (-β)) ^ Es.card +
              2 * h81 (Fintype.card V) (U k).card b α β then 0 else 1) ≤
          h81 (Fintype.card V) (U k).card b α β := by
  obtain ⟨hβ, hK, -⟩ := consts81_pos g hg C 0
  refine ⟨_, hβ, K81 g C, hK, fun M => ⟨_, (consts81_pos g hg C M).2.2, fun k => ⟨n081 g k C,
    fun V _ _ Θ _ U F ν D E0 A0 Jf b hgood hn0 hNM => ?_⟩⟩⟩
  obtain ⟨h1, h2⟩ := theorem_8_1_param g hg C hC M k V Θ U F ν D E0 A0 Jf b hgood hn0 hNM
  refine ⟨h1, le_trans (sum_le_sum fun θ _ => ?_) h2⟩
  refine mul_le_mul_of_nonneg_left ?_ (hgood.prob_nonneg θ)
  exact ite_zero_one_mono fun h => h.2

set_option maxHeartbeats 800000 in
open Classical in
/-- **Theorem 8.1 for every `τ ≤ τ_cut`** (the extension used in §10: `𝓜 = 𝒞(τ)`, the factor
`O(n^{−β})` becomes `O(p(τ))`, `p(τ) = (|E| − 3τ)/|E|`). -/
theorem theorem_8_1_tau (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) :
    ∃ β : ℝ, 0 < β ∧ ∃ K : ℝ, 0 < K ∧ ∀ M : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ),
        IsGood84 U k g F ν D E0 A0 Jf C β b → n₀ ≤ (U k).card →
        (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        ∑ θ, ν θ * (if ∀ τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊,
            ∀ Ds ⊆ A0 θ, ∀ Es ⊆ E0 θ,
            pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊
                (A0 θ).card.factorial) (fun ω =>
              Ds ⊆ (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C ∧
              Disjoint Es (edgesOf (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) τ ω).C)) ≤
            (K * (E0 θ).card / (A0 θ).card) ^ Ds.card *
              (K * ((((E0 θ).card : ℝ) - 3 * τ) / (E0 θ).card)) ^ Es.card +
              2 * h81 (Fintype.card V) (U k).card b α β then 0 else 1) ≤
          h81 (Fintype.card V) (U k).card b α β := by
  obtain ⟨hβ, hK, -⟩ := consts81_pos g hg C 0
  refine ⟨_, hβ, K81 g C, hK, fun M => ⟨_, (consts81_pos g hg C M).2.2, fun k => ⟨n081 g k C,
    fun V _ _ Θ _ U F ν D E0 A0 Jf b hgood hn0 hNM => ?_⟩⟩⟩
  obtain ⟨-, h2⟩ := theorem_8_1_param g hg C hC M k V Θ U F ν D E0 A0 Jf b hgood hn0 hNM
  refine le_trans (sum_le_sum fun θ _ => ?_) h2
  refine mul_le_mul_of_nonneg_left ?_ (hgood.prob_nonneg θ)
  exact ite_zero_one_mono fun h => h.1

end KSSS.Regime
