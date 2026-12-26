/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10InitA
public import KSSS.Theorem81
public import KSSS.Prop810Ext2

/-!
# §10: the initial sparsification, IG1 (strong well-distributedness)

* `SizeOK`: the size hypotheses of Prop. 8.10 for the planted absorber;
* `ini_good`: goodness of the data of the initial sparsification (as in Prop. 8.10);
* **`init_wd`**: `(𝒞(τ), ∅)` is strongly `(p(τ), 6K, 2√(e^{−N^α}))`-well-distributed for the edges of `K_N ∖ H`
  (Theorem 8.1 for `τ ≤ τ_cut`).
-/

@[expose] public section

namespace KSSS.Sec10

open Finset Pseudorandom KSSS KSSS.P810 KSSS.Process KSSS.Sec9 KSSS.Regime KSSS.Traj KSSS.Crude

variable {V : Type} [Fintype V] [DecidableEq V] {𝓑 EH : Finset (Finset V)}

/-- The size hypotheses of Prop. 8.10. -/
structure SizeOK (g : ℕ) (𝓑 : Finset (Finset V)) (VH : Finset V) : Prop where
  B : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹
  H : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹

theorem Pnib_ge {g : ℕ} (hg : 4 ≤ g) : 4 ≤ Pnib g := by
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
  unfold Pnib; omega

/-- The facts on `N` used below. -/
theorem N_facts {g M N : ℕ} (hg : 4 ≤ g) (hn0 : n810 g M ≤ N) :
    (1 : ℝ) ≤ N ∧ (Y0 g : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      C6 g M ≤ (N : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹ ∧ ((2 * Pnib g : ℕ) : ℝ)⁻¹ ≤ 1 / 4 := by
  have hP4 := Pnib_ge hg
  have hY3 : 3 ≤ Y0 g := by unfold Y0; omega
  have hNnat : 1 ≤ N := by
    have h1 : Y0 g ^ 4 ≤ n810 g M := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 ≤ Y0 g ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  refine ⟨by exact_mod_cast hNnat, ?_, ?_, ?_⟩
  · have h1 : Y0 g ^ 4 ≤ N := ((le_max_right _ _).trans (le_max_right _ _)).trans hn0
    have h2 : ((Y0 g : ℝ) ^ 4) ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h3
    rwa [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  · have h1 : ⌈C6 g M⌉₊ ^ (2 * Pnib g) ≤ N :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn0
    have h2 : ((⌈C6 g M⌉₊ : ℝ) ^ (2 * Pnib g)) ≤ (N : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2
      (show (0 : ℝ) ≤ ((2 * Pnib g : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h3
    exact (Nat.le_ceil _).trans h3
  · rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ (Pnib g : ℝ) := by exact_mod_cast hP4
    push_cast
    norm_num
    linarith

/-- **Goodness of the initial data.** -/
theorem ini_good {g M : ℕ} (hg : 4 ≤ g) {X X₀ : Finset V} (h : Planted g M 𝓑 EH X X₀)
    (hs : SizeOK g 𝓑 (X ∪ X₀)) (hn0 : n810 g M ≤ Fintype.card V) :
    IsGood84 (fun _ : ℕ => (univ : Finset V)) 0 g (Jab g EH 𝓑) (fun _ : Unit => (1 : ℝ))
      (fun _ => ∅) (fun _ => Gab EH) (fun _ => Aab EH 𝓑) (fun _ => Jab g EH 𝓑) (Cg g)
      (((Ppar g (Cpar (Cg g)) : ℕ) : ℝ)⁻¹) 0 := by
  obtain ⟨-, hY, hZ, hb04⟩ := N_facts hg hn0
  have hP4 := Pnib_ge hg
  have hb0 : (0 : ℝ) < ((2 * Pnib g : ℕ) : ℝ)⁻¹ := by
    have : 0 < 2 * Pnib g := by omega
    positivity
  have hgood := good810 hg h.ab2 h.B_sub h.EH_sub hb0 hb04 hs.B hs.H hY hZ
  have h2b : 2 * ((2 * Pnib g : ℕ) : ℝ)⁻¹ = ((Ppar g (Cpar (Cg g)) : ℕ) : ℝ)⁻¹ := by
    have h1 : ((2 * Pnib g : ℕ) : ℝ)⁻¹ = (Pnib g : ℝ)⁻¹ / 2 := by push_cast; ring
    rw [h1]; unfold Pnib; ring
  rwa [h2b] at hgood

/-- The number of steps of the process of Prop. 8.10. -/
noncomputable def Lini (g : ℕ) (EH : Finset (Finset V)) : ℕ :=
  ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊

/-- The law of the process. -/
noncomputable def muI (g : ℕ) (EH 𝓑 : Finset (Finset V)) :
    (Fin (Lini g EH) → Fin (Aab EH 𝓑).card.factorial) → ℝ :=
  pw (unifP (Lini g EH) (Aab EH 𝓑).card.factorial)

/-- The exponent `α` of the failure probability `e^{−N^α}` of Prop. 8.10. -/
noncomputable def alI (g : ℕ) : ℝ := ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹

theorem alI_pos {g : ℕ} (hg : 4 ≤ g) : 0 < alI g := by
  have h1 := Pnib_ge hg
  have : 0 < Dalpha g (Pnib g) 1 := by unfold Dalpha; positivity
  unfold alI; positivity

open Classical in
theorem pProb_muI (g : ℕ) (S : (Fin (Lini g EH) → Fin (Aab EH 𝓑).card.factorial) → Prop) :
    ∑ ω, muI g EH 𝓑 ω * (if S ω then 1 else 0) =
      pProb (unifP (Lini g EH) (Aab EH 𝓑).card.factorial) S := by
  unfold pProb pE muI
  refine sum_congr rfl fun ω _ => ?_
  congr

theorem muI_nonneg (g : ℕ) (ω) : 0 ≤ muI g EH 𝓑 ω :=
  pw_nonneg (isPMF_unifP (Nat.factorial_pos _)) ω

theorem muI_sum (g : ℕ) : ∑ ω, muI g EH 𝓑 ω = 1 := sum_pw (isPMF_unifP (Nat.factorial_pos _))

/-- `|E|/|𝒜| ≤ 6/N`. -/
theorem ratio_le {g M : ℕ} (hg : 4 ≤ g) {X X₀ : Finset V} (h : Planted g M 𝓑 EH X X₀)
    (hs : SizeOK g 𝓑 (X ∪ X₀)) (hn0 : n810 g M ≤ Fintype.card V) :
    ((Gab EH).card : ℝ) / (Aab EH 𝓑).card ≤ 6 / (Fintype.card V : ℝ) := by
  obtain ⟨hN1, hY, hZ, hb04⟩ := N_facts hg hn0
  have hY3 : (3 : ℝ) ≤ Y0 g := by
    have : 3 ≤ Y0 g := by unfold Y0; omega
    exact_mod_cast this
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set y : ℝ := N ^ ((1 : ℝ) / 4) with hy
  have hy4 : y ^ 4 = N := by
    rw [hy, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; norm_num
  have hy3 : 3 ≤ y := hY3.trans hY
  have hVy : ((X ∪ X₀).card : ℝ) ≤ y := hs.H.trans (Real.rpow_le_rpow_of_exponent_le hN1 hb04)
  have hNy : 27 * y ≤ N := by
    rw [← hy4]
    have h1 : (27 : ℝ) ≤ y ^ 3 := by
      calc (27 : ℝ) = 3 ^ 3 := by norm_num
        _ ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) hy3 3
    calc 27 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = y ^ 4 := by ring
  have h3 := three_A_ge h.B_sub h.EH_sub
  have hE0 : (0 : ℝ) ≤ (Gab EH).card := Nat.cast_nonneg _
  have h4 : N / 2 * (Gab EH).card ≤ 3 * ((Aab EH 𝓑).card : ℝ) :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith) hE0) h3
  rcases (show (0 : ℝ) ≤ (Aab EH 𝓑).card from Nat.cast_nonneg _).eq_or_lt with hA | hA
  · rw [← hA, div_zero]; positivity
  · rw [div_le_div_iff₀ hA (by linarith)]
    linarith

set_option maxHeartbeats 1600000 in
open Classical in
/-- Theorem 8.1 for the initial data. -/
theorem init_prob {g M : ℕ} (hg : 4 ≤ g) {X X₀ : Finset V} (h : Planted g M 𝓑 EH X X₀)
    (hs : SizeOK g 𝓑 (X ∪ X₀)) (hn0 : n810 g M ≤ Fintype.card V)
    (hn1 : n081 g 0 (Cg g) ≤ Fintype.card V) {τ : ℕ} (hτ : τ ≤ Lini g EH)
    {Is Es : Finset (Finset V)} (hIs : Is ⊆ Aab EH 𝓑) (hEs : Es ⊆ Gab EH) :
    pProb (unifP (Lini g EH) (Aab EH 𝓑).card.factorial) (fun ω =>
        Is ⊆ (ini g EH 𝓑 τ ω).C ∧ Disjoint Es (edgesOf (ini g EH 𝓑 τ ω).C)) ≤
      (K81 g (Cg g) * (Gab EH).card / (Aab EH 𝓑).card) ^ Is.card *
        (K81 g (Cg g) * pt (Gab EH).card τ) ^ Es.card +
      2 * Real.sqrt (Real.exp (-((Fintype.card V : ℝ) ^ alI g))) := by
  obtain ⟨hN1, -, -, -⟩ := N_facts hg hn0
  have hCpos : 0 < Cg g := lt_of_lt_of_le (by norm_num) (Cg_ge g (by omega))
  have hgood := ini_good hg h hs hn0
  have key := (theorem_8_1_param g hg (Cg g) hCpos 1 0 V Unit (fun _ => (univ : Finset V))
    (Jab g EH 𝓑) (fun _ => (1 : ℝ)) (fun _ => ∅) (fun _ => Gab EH) (fun _ => Aab EH 𝓑)
    (fun _ => Jab g EH 𝓑) 0 hgood (by rw [card_univ]; exact hn1)
    (by rw [card_univ, pow_one])).2
  have hh : h81 (Fintype.card V) (univ : Finset V).card 0
      ((Dalpha g (Ppar g (Cpar (Cg g))) 1 : ℝ)⁻¹) ((Ppar g (Cpar (Cg g)) : ℝ)⁻¹) =
      Real.sqrt (Real.exp (-((Fintype.card V : ℝ) ^ alI g))) := by
    have ha : (0 : ℝ) < (Dalpha g (Ppar g (Cpar (Cg g))) 1 : ℝ)⁻¹ := alI_pos hg
    unfold h81
    rw [if_pos (Real.rpow_nonneg (Nat.cast_nonneg _) _), Real.zero_rpow ha.ne', zero_add, card_univ]
    rfl
  have hlt : Real.sqrt (Real.exp (-((Fintype.card V : ℝ) ^ alI g))) < 1 := by
    rw [Real.sqrt_lt' one_pos, one_pow, Real.exp_lt_one_iff]
    have : 0 < (Fintype.card V : ℝ) ^ alI g := Real.rpow_pos_of_pos (by linarith) _
    linarith
  simp only [Fintype.univ_unit, sum_singleton, one_mul] at key
  rw [hh] at key
  split_ifs at key with hc
  · have h1 := hc.1 τ (by rw [card_univ]; exact hτ) Is hIs Es hEs
    rw [card_univ] at h1
    exact h1
  · exact absurd key (not_le.2 hlt)

/-- The constant of IG1 for the initial data. -/
noncomputable def Cini (g : ℕ) : ℝ := 6 * K81 g (Cg g)

theorem Cini_one (g : ℕ) : 1 ≤ Cini g := by
  have hC : 0 ≤ Cg g := by unfold Cg; positivity
  have h1 : 1 ≤ Real.exp (2 + (g : ℝ) ^ 2 * Cg g) := Real.one_le_exp (by positivity)
  unfold Cini K81; linarith

/-- **IG1 for the initial data.** -/
theorem init_wd {g M : ℕ} (hg : 4 ≤ g) {X X₀ : Finset V} (h : Planted g M 𝓑 EH X X₀)
    (hs : SizeOK g 𝓑 (X ∪ X₀)) (hn0 : n810 g M ≤ Fintype.card V)
    (hn1 : n081 g 0 (Cg g) ≤ Fintype.card V) {τ : ℕ} (hτ : τ ≤ Lini g EH)
    (hp : 0 ≤ pt (Gab EH).card τ) (U : ℕ → Finset V) :
    StrongWD (Gab EH) U 0 (pt (Gab EH).card τ) (Cini g)
      (2 * Real.sqrt (Real.exp (-((Fintype.card V : ℝ) ^ alI g)))) (muI g EH 𝓑)
      (fun ω => (ini g EH 𝓑 τ ω).C) (fun _ => ∅) := by
  classical
  intro Is Ds Es hIs hDs hdis hEs hED
  set p := pt (Gab EH).card τ with hpdef
  set b := 2 * Real.sqrt (Real.exp (-((Fintype.card V : ℝ) ^ alI g))) with hb
  set K := K81 g (Cg g) with hK
  have hC1 := Cini_one g
  have hC0 : 0 ≤ Cini g := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; unfold K81; positivity
  have hKC : K ≤ Cini g := by show K ≤ 6 * K; linarith
  have hb0 : 0 ≤ b := by positivity
  have hprod : 0 ≤ ∏ T ∈ Ds, (p * lamU U 0 T) := prod_nonneg fun T _ =>
    mul_nonneg hp (lamU_nonneg T)
  have hR0 : 0 ≤ Cini g ^ (Is.card + Ds.card + Es.card) *
      (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U 0 T) + b) := by
    have : 0 ≤ p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ := by positivity
    positivity
  by_cases hD : Ds = ∅
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hR0
    rw [if_neg, mul_zero]
    rintro ⟨-, h2, -⟩
    exact hD (subset_empty.1 h2)
  by_cases hIA : Is ⊆ Aab EH 𝓑
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hR0
    rw [if_neg, mul_zero]
    rintro ⟨h1, -, -⟩
    exact hIA (h1.trans (ini_C_sub ω))
  subst hD
  have h1 := init_prob hg h hs hn0 hn1 hτ hIA (fun e he => (hEs e he).2)
  rw [← pProb_muI] at h1
  have h2 : ∑ ω, muI g EH 𝓑 ω * (if Is ⊆ (ini g EH 𝓑 τ ω).C ∧ (∅ : Finset (Finset V)) ⊆ ∅ ∧
        Disjoint Es (edgesOf (ini g EH 𝓑 τ ω).C) then (1 : ℝ) else 0) =
      ∑ ω, muI g EH 𝓑 ω * (if Is ⊆ (ini g EH 𝓑 τ ω).C ∧
        Disjoint Es (edgesOf (ini g EH 𝓑 τ ω).C) then 1 else 0) := by
    refine sum_congr rfl fun ω _ => ?_
    simp
  refine le_trans (le_of_eq h2) (le_trans (le_of_eq ?_) (h1.trans ?_))
  · exact sum_congr rfl fun ω _ => by congr
  rw [card_empty, add_zero, prod_empty, mul_one, mul_add]
  have hN0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have h3 : K * (Gab EH).card / (Aab EH 𝓑).card ≤ Cini g / Fintype.card V := by
    have h4 := mul_le_mul_of_nonneg_left (ratio_le hg h hs hn0) hK0
    calc K * (Gab EH).card / (Aab EH 𝓑).card = K * ((Gab EH).card / (Aab EH 𝓑).card) := by
          rw [mul_div_assoc]
      _ ≤ K * (6 / Fintype.card V) := h4
      _ = Cini g / Fintype.card V := by show _ = 6 * K / _; ring
  refine add_le_add ?_ (le_mul_of_one_le_left hb0 (one_le_pow₀ hC1))
  calc (K * (Gab EH).card / (Aab EH 𝓑).card) ^ Is.card * (K * p) ^ Es.card
      ≤ (Cini g / Fintype.card V) ^ Is.card * (Cini g * p) ^ Es.card := by
        refine mul_le_mul (pow_le_pow_left₀ (by positivity) h3 _)
          (pow_le_pow_left₀ (mul_nonneg hK0 hp) (mul_le_mul_of_nonneg_right hKC hp) _)
          (by positivity) (by positivity)
    _ = Cini g ^ (Is.card + Es.card) * (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹) := by
        rw [div_pow, mul_pow, pow_add, div_eq_mul_inv]; ring

end KSSS.Sec10
