/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Regime84

/-!
# §8: the `n^β` regime of Theorem 8.4, choice of the constants and `DriftParams`

The constants of the regime (all natural numbers, depending on `g` and `C_n = max ⌈C⌉ 2` only):

* `Bpar g C_n = 2g + ⌈26 K_thr + 6(g+9) + 2 + Σ_{j,c} |B_cfg(j,c)|⌉` (condition (A), issue 30);
* `Gam g = 128 g²` (`γ = x^Γ`), `Qe g = Γ + 2 + 10g` (all thresholds of Lemma 8.6 are `O(x^Q)`);
* `Rpar = 16 g² (B + Q + g + 10)`, `Ppar = 2 C_n R`; then `β = 1/P`, `x = n^β`,
  `ε = n^{1−1/(2C_n)} = x^{P−R}`.

`nat_facts` collects the linear relations between them; **`driftParams_regime`** discharges
`DriftParams` (issue 31) for every outcome with `x^{2P−1} ≤ |E| ≤ x^{2P}`,
`x^{P−1}|E| ≤ |𝒜| ≤ x^{P+1}|E|`, `|𝔍_j| ≤ C_n|𝒜|^{j−2}/|E|^{j−3}`, once `x` dominates five explicit
constants.
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

/-- `C_n = max ⌈C⌉ 2`. -/
noncomputable def Cpar (C : ℝ) : ℕ := max ⌈C⌉₊ 2

/-- The sum defining `B`. -/
noncomputable def Bsum (g Cn : ℕ) : ℝ :=
  26 * Kthr g Cn + 6 * ((g : ℝ) + 9) + 2 +
    ∑ j ∈ Icc 4 g, ∑ c ∈ range g, |Bcfg g Cn ((g : ℝ) + 7) j c|

/-- The constant `B` of the error thresholds. -/
noncomputable def Bpar (g Cn : ℕ) : ℕ := 2 * g + ⌈Bsum g Cn⌉₊

/-- `Γ` (`γ = x^Γ`). -/
def Gam (g : ℕ) : ℕ := 128 * g ^ 2

/-- `Q`: the thresholds of Lemma 8.6 are `O(x^Q)` (times powers of `n`). -/
def Qe (g : ℕ) : ℕ := Gam g + 2 + 10 * g

/-- `R`: `ε = x^{P−R}`. -/
noncomputable def Rpar (g Cn : ℕ) : ℕ := 16 * g ^ 2 * (Bpar g Cn + Qe g + g + 10)

/-- `P = 2 C_n R`: `β = 1/P`. -/
noncomputable def Ppar (g Cn : ℕ) : ℕ := 2 * Cn * Rpar g Cn

theorem Cpar_ge (C : ℝ) : C ≤ Cpar C ∧ 2 ≤ Cpar C := by
  unfold Cpar
  refine ⟨?_, le_max_right _ _⟩
  calc C ≤ ⌈C⌉₊ := Nat.le_ceil C
    _ ≤ ((max ⌈C⌉₊ 2 : ℕ) : ℝ) := by exact_mod_cast le_max_left _ _

/-- The linear relations between the constants. -/
theorem nat_facts {g Cn : ℕ} (hg : 4 ≤ g) (hCn : 2 ≤ Cn) :
    2 * g ≤ Bpar g Cn ∧ Bpar g Cn + Qe g + g + 10 ≤ Rpar g Cn ∧ 4 * Rpar g Cn ≤ Ppar g Cn ∧
      16 * g ^ 2 ∣ Ppar g Cn ∧ 2 * g + 3 ≤ Gam g := by
  have hg2 : 1 ≤ 16 * g ^ 2 := by have : 1 ≤ g ^ 2 := Nat.one_le_pow _ _ (by omega); omega
  refine ⟨by unfold Bpar; omega, ?_, ?_, ?_, ?_⟩
  · unfold Rpar; exact Nat.le_mul_of_pos_left _ (by omega)
  · unfold Ppar; nlinarith
  · unfold Ppar Rpar
    exact Dvd.intro_left (2 * Cn * (Bpar g Cn + Qe g + g + 10)) (by ring)
  · unfold Gam; nlinarith

theorem Bpar_facts {g Cn : ℕ} (hg : 4 ≤ g) :
    26 * (Kthr g Cn - 1) + 6 * (((g : ℝ) + 7) + 2) + 2 ≤ Bpar g Cn ∧
      ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
        Bcfg g Cn ((g : ℝ) + 7) j c ≤ ((Bpar g Cn - 2 * (j - 4 - c) : ℕ) : ℝ) := by
  have hS0 : 0 ≤ ∑ j ∈ Icc 4 g, ∑ c ∈ range g, |Bcfg g Cn ((g : ℝ) + 7) j c| :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ Kthr g Cn := by
    have := Kthr_ge (g := g) (C := (Cn : ℝ)) (Nat.cast_nonneg _); linarith
  have hceil : Bsum g Cn ≤ (⌈Bsum g Cn⌉₊ : ℝ) := Nat.le_ceil _
  refine ⟨?_, fun j hj c hc => ?_⟩
  · have : (Bpar g Cn : ℝ) = 2 * g + ⌈Bsum g Cn⌉₊ := by unfold Bpar; push_cast; ring
    rw [this]
    have hB : 26 * Kthr g Cn + 6 * ((g : ℝ) + 9) + 2 ≤ Bsum g Cn := by unfold Bsum; linarith
    have : (0 : ℝ) ≤ 2 * g := by positivity
    linarith
  · have hjg := (mem_Icc.1 hj).2
    have hnat : ⌈Bsum g Cn⌉₊ ≤ Bpar g Cn - 2 * (j - 4 - c) := by unfold Bpar; omega
    have h1 : (⌈Bsum g Cn⌉₊ : ℝ) ≤ ((Bpar g Cn - 2 * (j - 4 - c) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h2 : |Bcfg g Cn ((g : ℝ) + 7) j c| ≤
        ∑ j ∈ Icc 4 g, ∑ c ∈ range g, |Bcfg g Cn ((g : ℝ) + 7) j c| := by
      have hc' : c ∈ range g := mem_range.2 (by omega)
      calc |Bcfg g Cn ((g : ℝ) + 7) j c| ≤ ∑ c ∈ range g, |Bcfg g Cn ((g : ℝ) + 7) j c| :=
            single_le_sum (f := fun c => |Bcfg g Cn ((g : ℝ) + 7) j c|)
              (fun _ _ => abs_nonneg _) hc'
        _ ≤ _ := single_le_sum (f := fun j => ∑ c ∈ range g, |Bcfg g Cn ((g : ℝ) + 7) j c|)
              (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hj
    have h3 : Bcfg g Cn ((g : ℝ) + 7) j c ≤ Bsum g Cn := by
      unfold Bsum
      have := le_abs_self (Bcfg g Cn ((g : ℝ) + 7) j c)
      have : (0 : ℝ) ≤ 6 * ((g : ℝ) + 9) + 2 := by positivity
      linarith
    linarith

/-- The constants `x` must dominate for `DriftParams`. -/
noncomputable def KDrift (g k Cn : ℕ) : List ℝ :=
  [2 ^ (Bpar g Cn + 3) / (3 * rlow g Cn), 3 * Kedge g Cn,
    2 * (12 * (1 + Kthr g Cn + ((g : ℝ) + 7) / 2)), 6 + 18 * Kthr g Cn,
    (g : ℝ) + (g : ℝ) ^ 2 * (12 + 6 * Kt2 g k + Kt3 g k)]

/-- From a domination hypothesis over a list. -/
theorem le_of_mem_abs_sum {L : List ℝ} {K x : ℝ} (hK : K ∈ L) (hx : (L.map abs).sum ≤ x) :
    K ≤ x := by
  have h1 : |K| ≤ (L.map abs).sum :=
    List.single_le_sum (fun y hy => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z) _ (List.mem_map_of_mem hK)
  linarith [le_abs_self K]

/-- **`DriftParams` in the regime** (issue 31). -/
theorem driftParams_regime {g k Cn : ℕ} (hg : 4 ≤ g) (hCn : 2 ≤ Cn) {x E0 A0 : ℝ}
    {J : ℕ → ℝ} (hx1 : 1 ≤ x) (hx : ((KDrift g k Cn).map abs).sum ≤ x) (hE : 0 < E0)
    (hEl : x ^ (2 * Ppar g Cn - 1) ≤ E0) (hAl : x ^ (Ppar g Cn - 1) * E0 ≤ A0)
    (hAh : A0 ≤ x ^ (Ppar g Cn + 1) * E0) (hJ0 : ∀ j ∈ Icc 4 g, 0 ≤ J j)
    (hJ : ∀ j ∈ Icc 4 g, J j ≤ (Cn : ℝ) * A0 ^ (j - 2) / E0 ^ (j - 3)) :
    DriftParams g (Bpar g Cn) E0 A0 Cn (x ^ (Ppar g Cn - Rpar g Cn)) (1 / (2 * x))
      ((g : ℝ) ^ 2 * (12 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) + th3 g k x (x ^ 5) (x ^ Gam g)))
      J := by
  obtain ⟨hB2g, hBR, hRP, -, -⟩ := nat_facts hg hCn
  obtain ⟨hBe, hBc⟩ := Bpar_facts (Cn := Cn) hg
  have hx0 : 0 < x := by linarith
  have hrl : 0 < rlow g Cn := Real.exp_pos _
  have hKthr : 3 ≤ Kthr g Cn := Kthr_ge (Nat.cast_nonneg _)
  have hKe : 18 ≤ Kedge g Cn := Kedge_ge (Nat.cast_nonneg _)
  have hA : 0 < A0 := lt_of_lt_of_le (by positivity) hAl
  have mem : ∀ K ∈ KDrift g k Cn, K ≤ x := fun K hK => le_of_mem_abs_sum hK hx
  have hth2 := th2_eq g k (Gam g) x
  have hth3 := th3_eq g k (Gam g) x
  have hWn0 : 0 ≤ (g : ℝ) ^ 2 * (12 + 6 * th2 g k x (x ^ 5) (x ^ Gam g) +
      th3 g k x (x ^ 5) (x ^ Gam g)) := by
    rw [hth2, hth3]; have := Kt2_nonneg g k; have := Kt3_nonneg g k; positivity
  refine ⟨hE, hA, Nat.cast_nonneg _, hJ0, hJ, by positivity, one_le_pow₀ hx1, ?_, ?_, ?_, ?_,
    hWn0, ?_, hB2g, hBe, hBc⟩
  · exact reg_hef hx1 hrl (by omega) (by omega) hE hAl (mem _ (by simp [KDrift]))
  · exact reg_hAE hx1 (by omega) hE hEl hAh (by linarith) (mem _ (by simp [KDrift]))
  · exact reg_hD hx1 (by omega) hEl (mem _ (by simp [KDrift]))
  · have := reg_hEeps (P := Ppar g Cn) (R := Rpar g Cn) hx1 (by omega) hE hEl hAh
      (K := 18 * Kthr g Cn) (by positivity) (mem _ (by simp [KDrift]))
    linarith
  · -- `g + W_n ≤ ε`
    rw [hth2, hth3]
    have hQ1 : x ^ (Gam g + 1 + 5 * g) ≤ x ^ Qe g := pow_le_pow_right₀ hx1 (by unfold Qe; omega)
    have hQ0 : 1 ≤ x ^ Qe g := one_le_pow₀ hx1
    have h2 := Kt2_nonneg g k
    have h3 := Kt3_nonneg g k
    have hsm := reg_small (Q := Qe g) (P := Ppar g Cn) (R := Rpar g Cn)
      (K := (g : ℝ) + (g : ℝ) ^ 2 * (12 + 6 * Kt2 g k + Kt3 g k)) hx1 (by omega)
      (mem _ (by simp [KDrift]))
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hg2 : (0 : ℝ) ≤ (g : ℝ) ^ 2 := by positivity
    calc (g : ℝ) + (g : ℝ) ^ 2 * (12 + 6 * (Kt2 g k * x ^ (Gam g + 1 + 5 * g)) +
          Kt3 g k * x ^ (Gam g + 2 + 10 * g))
        ≤ (g : ℝ) * x ^ Qe g + (g : ℝ) ^ 2 * (12 * x ^ Qe g + 6 * (Kt2 g k * x ^ Qe g) +
          Kt3 g k * x ^ Qe g) := by
          have e : Gam g + 2 + 10 * g = Qe g := rfl
          rw [e]
          gcongr
          · nlinarith
          · nlinarith
      _ = ((g : ℝ) + (g : ℝ) ^ 2 * (12 + 6 * Kt2 g k + Kt3 g k)) * x ^ Qe g := by ring
      _ ≤ x ^ (Ppar g Cn - Rpar g Cn) := hsm

end KSSS.Regime
