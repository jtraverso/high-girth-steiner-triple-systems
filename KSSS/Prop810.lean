/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Good

/-!
# Prop. 8.10 (Kwan–Sah–Sawhney–Simkin): the initial sparsification, main part

The absorber `H` (Theorem 3.1) is embedded in `K_N`, `N = |V|`: `EH` is its edge set, `VH ⊇ V(𝓑)`
a vertex set containing every edge of `H`, `𝓑` the absorber triangles satisfying Ab2 (`AbHyp`,
with any `X₀`, in particular `X₀ = V(H) ∖ X`). With `G = K_N − E(H)` (`Gab`), `𝒜` (`Aab`) and
`𝔍_4, …, 𝔍_g` (`Jab`) as in Prop. 8.10:

* `concl84_mono`: the conclusion of Theorem 8.4 is monotone in the accuracy `δ`;
* **`prop_8_10_param`**: with `P = Pnib g`, `β = 1/(2P)`, `ν = 1/P`, `α = 1/D_α(g, P, 1)` and
  `N ≥ n810 g M`, if `(|𝓑| + 1)^{2g} ≤ N^β` and `|VH| ≤ N^β`, the process of Definition 8.3 with
  these data fails to run for `τ_cut = ⌈(1 − N^{−ν})|E|/3⌉` steps with the four claims of
  Theorem 8.4 (accuracy `N^{−β}`, `N^{1/2}`) at every `0 ≤ t ≤ τ_cut` with probability at most
  `exp(−N^α)` (in particular `N^{−ω(1)}`);
* **`prop_8_10_main`**: the same with existentially quantified constants (the main part of
  Prop. 8.10; the extension statistics (1), (2) are not covered here).
-/

@[expose] public section

namespace KSSS.P810

open Finset KSSS KSSS.Regime KSSS.Process Pseudorandom

theorem abs_le_mono_aux {x f δ δ' : ℝ} (hδ : 0 < δ) (hδδ : δ ≤ δ') (h : |x - f| ≤ δ * f) :
    |x - f| ≤ δ' * f := by
  have hf : 0 ≤ f := by
    by_contra hneg
    push Not at hneg
    have := mul_neg_of_pos_of_neg hδ hneg
    linarith [abs_nonneg (x - f)]
  exact h.trans (mul_le_mul_of_nonneg_right hδδ hf)

section Mono

variable {V : Type*} [DecidableEq V]

theorem conclAt_mono {Jf : ℕ → Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {g : ℕ}
    {δ δ' h : ℝ} (hδ : 0 < δ) (hδδ : δ ≤ δ') {t : ℕ} {S : PState V}
    (hc : ConclAt Jf E0 A0 g δ h t S) : ConclAt Jf E0 A0 g δ' h t S := by
  obtain ⟨h1, h2, h3, h4⟩ := hc
  exact ⟨fun e he => abs_le_mono_aux hδ hδδ (h1 e he),
    fun T hT => abs_le_mono_aux hδ hδδ (h2 T hT), h3, h4⟩

/-- The conclusion of Theorem 8.4 is monotone in the accuracy `δ`. -/
theorem concl84_mono {Jf : ℕ → Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {g : ℕ}
    {δ δ' h : ℝ} (hδ : 0 < δ) (hδδ : δ ≤ δ') {L M : ℕ} {ω : Fin L → Fin M}
    (hc : Concl84 Jf E0 A0 g δ h ω) : Concl84 Jf E0 A0 g δ' h ω :=
  ⟨hc.1, fun t ht => conclAt_mono hδ hδδ (hc.2 t ht)⟩

end Mono

/-- `P` of Theorem 8.4 for the goodness constant `Cg g`. -/
noncomputable def Pnib (g : ℕ) : ℕ := Ppar g (Cpar (Cg g))

/-- The threshold `n₀` of Prop. 8.10. -/
noncomputable def n810 (g M : ℕ) : ℕ :=
  max (⌈Xreg g 0 (Cpar (Cg g)) ^ Pnib g⌉₊ + 1) (max (⌈C6 g M⌉₊ ^ (2 * Pnib g)) (Y0 g ^ 4))

universe u

set_option maxHeartbeats 1600000 in
/-- **Prop. 8.10, main part, explicit constants.** -/
theorem prop_8_10_param (g : ℕ) (hg : 4 ≤ g) (M : ℕ) (V : Type u) [Fintype V] [DecidableEq V]
    (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀)
    (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹)
    (hn0 : n810 g M ≤ Fintype.card V) :
    pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹)) * (Gab EH).card / 3⌉₊
        (Aab EH 𝓑).card.factorial)
      (fun ω => ¬ Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g
        ((Fintype.card V : ℝ) ^ (-((2 * Pnib g : ℕ) : ℝ)⁻¹))
        ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 2)) ω) ≤
      Real.exp (-((Fintype.card V : ℝ) ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) := by
  have hCpos : 0 < Cg g := lt_of_lt_of_le (by norm_num) (Cg_ge g (by omega))
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
  have hP4 : 4 ≤ Pnib g := by unfold Pnib; omega
  have hY3 : 3 ≤ Y0 g := by unfold Y0; omega
  have hNnat : 1 ≤ Fintype.card V := by
    have h1 : Y0 g ^ 4 ≤ n810 g M := (le_max_right _ _).trans (le_max_right _ _)
    have h2 : 1 ≤ Y0 g ^ 4 := Nat.one_le_pow _ _ (by omega)
    omega
  have hN1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hNnat
  have hN0 : (0 : ℝ) < (Fintype.card V : ℝ) := by linarith
  have hP0 : (0 : ℝ) < (Pnib g : ℝ) := by exact_mod_cast (show 0 < Pnib g by omega)
  have hb0eq : ((2 * Pnib g : ℕ) : ℝ)⁻¹ = (Pnib g : ℝ)⁻¹ / 2 := by push_cast; ring
  have hb0 : (0 : ℝ) < ((2 * Pnib g : ℕ) : ℝ)⁻¹ := by rw [hb0eq]; positivity
  have hb04 : ((2 * Pnib g : ℕ) : ℝ)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (4 : ℝ) ≤ (Pnib g : ℝ) := by exact_mod_cast hP4
    push_cast
    norm_num
    linarith
  have hY : (Y0 g : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4) := by
    have h1 : Y0 g ^ 4 ≤ Fintype.card V := ((le_max_right _ _).trans (le_max_right _ _)).trans hn0
    have h2 : ((Y0 g : ℝ) ^ 4) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2 (show (0 : ℝ) ≤ ((4 : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by norm_num)] at h3
    rwa [show (1 : ℝ) / 4 = ((4 : ℕ) : ℝ)⁻¹ by norm_num]
  have hZ : C6 g M ≤ (Fintype.card V : ℝ) ^ ((2 * Pnib g : ℕ) : ℝ)⁻¹ := by
    have h1 : ⌈C6 g M⌉₊ ^ (2 * Pnib g) ≤ Fintype.card V :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hn0
    have h2 : ((⌈C6 g M⌉₊ : ℝ) ^ (2 * Pnib g)) ≤ (Fintype.card V : ℝ) := by exact_mod_cast h1
    have h3 := Real.rpow_le_rpow (by positivity) h2
      (show (0 : ℝ) ≤ ((2 * Pnib g : ℕ) : ℝ)⁻¹ by positivity)
    rw [Real.pow_rpow_inv_natCast (by positivity) (by omega)] at h3
    exact (Nat.le_ceil _).trans h3
  have hgood := good810 hg hAb hB hEH hb0 hb04 hsize hVH hY hZ
  have h2b : 2 * ((2 * Pnib g : ℕ) : ℝ)⁻¹ = ((Ppar g (Cpar (Cg g)) : ℕ) : ℝ)⁻¹ := by
    rw [hb0eq]; unfold Pnib; ring
  rw [h2b] at hgood
  have hmain := theorem_8_4_param g hg (Cg g) hCpos 1 0 V Unit (fun _ => (univ : Finset V))
    (Jab g EH 𝓑) (fun _ => (1 : ℝ)) (fun _ => ∅) (fun _ => Gab EH) (fun _ => Aab EH 𝓑)
    (fun _ => Jab g EH 𝓑) 0 hgood
    (by
      show _ ≤ (univ : Finset V).card
      rw [card_univ]
      exact (le_max_left _ _).trans hn0)
    (by show (Fintype.card V : ℝ) ≤ ((univ : Finset V).card : ℝ) ^ 1; rw [card_univ, pow_one])
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hDa : (0 : ℝ) < ((Dalpha g (Ppar g (Cpar (Cg g))) 1 : ℕ) : ℝ)⁻¹ := by
    have : 0 < Dalpha g (Ppar g (Cpar (Cg g))) 1 := by unfold Dalpha; positivity
    positivity
  simp only [Fintype.univ_unit, sum_singleton, one_mul, card_univ] at hmain
  rw [Real.zero_rpow hDa.ne', zero_add] at hmain
  have hδ : (0 : ℝ) < (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹) := Real.rpow_pos_of_pos hN0 _
  have hδδ : (Fintype.card V : ℝ) ^ (-((Pnib g : ℕ) : ℝ)⁻¹) ≤
      (Fintype.card V : ℝ) ^ (-((2 * Pnib g : ℕ) : ℝ)⁻¹) := by
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    rw [hb0eq, neg_le_neg_iff]
    have : (0 : ℝ) ≤ (Pnib g : ℝ)⁻¹ := by positivity
    linarith
  refine le_trans (pProb_mono (isPMF_unifP (Nat.factorial_pos _))
    (fun ω hω hc => hω (concl84_mono hδ hδδ hc))) ?_
  exact hmain

/-- **Prop. 8.10** (Kwan–Sah–Sawhney–Simkin), main part: for the initial sparsification after
planting the absorber, with probability `1 − exp(−N^α)` the generalized high-girth triple process
runs for `⌈(1 − N^{−ν})|E|/3⌉` steps with the four claims of Theorem 8.4 (accuracy `N^{−β}`). -/
theorem prop_8_10_main (g : ℕ) (hg : 4 ≤ g) (M : ℕ) :
    ∃ β : ℝ, 0 < β ∧ ∃ ν : ℝ, 0 < ν ∧ ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (𝓑 EH : Finset (Finset V)) (VH X₀ : Finset V),
        (∀ 𝓡 : Finset (Finset V), IsTriSys 𝓡 → 𝓡.card ≤ g →
          ∃ 𝓛 : Finset (Finset V), 𝓛.card ≤ M ∧
            ∀ j' ≤ g, ∀ 𝓔 : Finset (Finset V), IsErdos j' 𝓔 → 𝓡 ⊆ 𝓔 →
              (∀ T ∈ 𝓔, T ∈ 𝓑 → T ∈ 𝓛) ∨ ∃ T ∈ 𝓔, T ∉ 𝓡 ∧ T ∉ 𝓑 ∧ ∃ u ∈ X₀, u ∈ T) →
        (∀ K ∈ 𝓑, K ⊆ VH) → (∀ f ∈ EH, f ⊆ VH) →
        ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ β →
        (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ β → n₀ ≤ Fintype.card V →
        pProb (unifP ⌈(1 - (Fintype.card V : ℝ) ^ (-ν)) * (Gab EH).card / 3⌉₊
            (Aab EH 𝓑).card.factorial)
          (fun ω => ¬ Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g ((Fintype.card V : ℝ) ^ (-β))
            ((Fintype.card V : ℝ) ^ ((1 : ℝ) / 2)) ω) ≤
          Real.exp (-((Fintype.card V : ℝ) ^ α)) := by
  obtain ⟨-, hCn⟩ := Cpar_ge (Cg g)
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hR : 0 < Rpar g (Cpar (Cg g)) := by unfold Rpar; positivity
  have hP : 0 < Pnib g := by unfold Pnib; omega
  have hDa : 0 < Dalpha g (Pnib g) 1 := by unfold Dalpha; positivity
  refine ⟨((2 * Pnib g : ℕ) : ℝ)⁻¹, by positivity, ((Pnib g : ℕ) : ℝ)⁻¹, by positivity,
    ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹, by positivity, n810 g M,
    fun V _ _ 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0 => ?_⟩
  exact prop_8_10_param g hg M V 𝓑 EH VH X₀ hAb hB hEH hsize hVH hn0

end KSSS.P810
