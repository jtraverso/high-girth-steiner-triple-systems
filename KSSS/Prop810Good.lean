/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Data
public import KSSS.Theorem84

/-!
# Prop. 8.10 (a): goodness of the data of the initial sparsification

* `Cg g = 2^{C(g,3)} 4^g` (the goodness constant `C = O_g(1)`), `C6 g M` (the constant of
  Lemma 6.2 with `k = 0`), `Y0 g = 2 · 2^{C(g,3)} 4^g + 3`;
* polynomial inequalities `ar_a`, `ar_e`, `ar_E`, `ar_cfg`, `ar_size` (plain variables);
* `card_Gab_ge`: `C(N,2) ≤ |E(G)| + |VH|²`;
* `IsWellSpread.mono`: well-spreadness is monotone in the family and the constants;
* **`good810`**: for `N^{1/4} ≥ Y0 g`, `N^{b₀} ≥ C6 g M` (`0 < b₀ ≤ 1/4`), `(|𝓑|+1)^{2g} ≤ N^{b₀}` and
  `|VH| ≤ N^{b₀}`, the data `𝒟 = ∅`, `k = 0`, `U₀ = V`, `b = 0`, `𝔉_j^{sup} = 𝔍_j`, `G`, `𝒜`, `𝔍_j`
  (deterministic: `Θ = Unit`) are `(Cg g, 2b₀, 0)`-good (Definition 8.2).
-/

@[expose] public section

namespace KSSS.P810

open Finset KSSS KSSS.Regime KSSS.Crude

/-- The goodness constant `C = 2^{C(g,3)} 4^g`. -/
noncomputable def Cg (g : ℕ) : ℝ := 2 ^ (g.choose 3) * 4 ^ g

/-- The constant of Lemma 6.2 for `k = 0`. -/
noncomputable def C6 (g M : ℕ) : ℝ := 3 * 2 ^ (g.choose 3) * (((0 : ℕ) : ℝ) + 1) ^ g * (2 ^ M + 2)

/-- The threshold for `N^{1/4}`. -/
def Y0 (g : ℕ) : ℕ := 2 * 2 ^ (g.choose 3) * 4 ^ g + 3

theorem Cg_ge (g : ℕ) (hg : 1 ≤ g) : 4 ≤ Cg g := by
  unfold Cg
  have h1 : (1 : ℝ) ≤ 2 ^ (g.choose 3) := one_le_pow₀ (by norm_num)
  have h2 : (4 : ℝ) ≤ 4 ^ g := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ g := pow_le_pow_right₀ (by norm_num) hg
  nlinarith

theorem C6_ge (g M : ℕ) : 4 ≤ C6 g M := by
  unfold C6
  have h1 : (1 : ℝ) ≤ 2 ^ (g.choose 3) := one_le_pow₀ (by norm_num)
  have h2 : (1 : ℝ) ≤ 2 ^ M := one_le_pow₀ (by norm_num)
  simp only [Nat.cast_zero, zero_add, one_pow, mul_one]
  nlinarith

/-! ### Polynomial inequalities -/

theorem ar_a {y : ℝ} (hy : 3 ≤ y) : y ^ 4 / 4 ≤ (y ^ 4 - 2 - y) / 3 := by
  have h2 : 9 ≤ y ^ 2 := by nlinarith
  have h4 : 9 * y ^ 2 ≤ y ^ 4 := by nlinarith
  have h3 : 3 * y ≤ y ^ 2 := by nlinarith
  linarith

theorem ar_e {y : ℝ} (hy : 3 ≤ y) : y ≤ y⁻¹ * (y ^ 4 - 2 - y) := by
  have hy0 : 0 < y := by linarith
  rw [← div_eq_inv_mul, le_div_iff₀ hy0]
  have h2 : 9 ≤ y ^ 2 := by nlinarith
  have h4 : 9 * y ^ 2 ≤ y ^ 4 := by nlinarith
  have h3 : 3 * y ≤ y ^ 2 := by nlinarith
  have hyy : y * y = y ^ 2 := by ring
  linarith

theorem ar_E {y : ℝ} (hy : 3 ≤ y) : (y ^ 4) ^ 2 / 4 ≤ y ^ 4 * (y ^ 4 - 1) / 2 - y ^ 2 := by
  have h2 : 9 ≤ y ^ 2 := by nlinarith
  have h4 : 9 * y ^ 2 ≤ y ^ 4 := by nlinarith
  have h81 : 81 ≤ y ^ 4 := by nlinarith
  have h8 : 81 * y ^ 4 ≤ (y ^ 4) ^ 2 := by nlinarith
  have hm : y ^ 4 * (y ^ 4 - 1) = (y ^ 4) ^ 2 - y ^ 4 := by ring
  rw [hm]
  linarith

theorem ar_cfg {y K a : ℝ} (m : ℕ) (hy : 1 ≤ y) (hK : 0 ≤ K) (ha : y ^ 4 / 4 ≤ a)
    (hyK : 2 * K * 4 ^ (m + 1) ≤ y ^ 2) :
    2 * y * K * (y ^ 4) ^ m ≤ y⁻¹ * a ^ (m + 1) := by
  have hy0 : 0 < y := by linarith
  have hy0' : y ≠ 0 := hy0.ne'
  have h1 : (y ^ 4 / 4) ^ (m + 1) ≤ a ^ (m + 1) := pow_le_pow_left₀ (by positivity) ha _
  have h2 : (y ^ 4 / 4) ^ (m + 1) = (y ^ 4) ^ m * y ^ 4 / 4 ^ (m + 1) := by
    rw [div_pow, pow_succ]
  have h4 : (0 : ℝ) < 4 ^ (m + 1) := by positivity
  have hNm : 0 < (y ^ 4) ^ m := by positivity
  have hrw : y⁻¹ * ((y ^ 4) ^ m * y ^ 4 / 4 ^ (m + 1)) =
      (y ^ 4) ^ m * (y ^ 3 / 4 ^ (m + 1)) := by
    field_simp
  have key : 2 * y * K * (y ^ 4) ^ m ≤ y⁻¹ * ((y ^ 4) ^ m * y ^ 4 / 4 ^ (m + 1)) := by
    rw [hrw, mul_comm (2 * y * K)]
    refine mul_le_mul_of_nonneg_left ?_ hNm.le
    rw [le_div_iff₀ h4]
    have := mul_le_mul_of_nonneg_left hyK hy0.le
    have e1 : y * y ^ 2 = y ^ 3 := by ring
    nlinarith
  calc _ ≤ _ := key
    _ ≤ y⁻¹ * a ^ (m + 1) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hy0.le)

theorem ar_size {J A E K Nn : ℝ} (g m : ℕ) (hA : 0 < A) (hE : 0 < E) (hK : 0 ≤ K) (hNn : 0 ≤ Nn)
    (ha : Nn / 4 ≤ A / E) (h4 : (4 : ℝ) ^ (m + 1) ≤ 4 ^ g) (hJ : J ≤ A * K * Nn ^ (m + 1)) :
    J ≤ K * 4 ^ g * A ^ (m + 2) / E ^ (m + 1) := by
  have hrw : K * 4 ^ g * A ^ (m + 2) / E ^ (m + 1) = K * 4 ^ g * A * (A / E) ^ (m + 1) := by
    rw [div_pow]; field_simp; ring
  rw [hrw]
  have h1 : (Nn / 4) ^ (m + 1) ≤ (A / E) ^ (m + 1) := pow_le_pow_left₀ (by positivity) ha _
  have h2 : (Nn / 4) ^ (m + 1) = Nn ^ (m + 1) / 4 ^ (m + 1) := div_pow _ _ _
  have h40 : (0 : ℝ) < 4 ^ (m + 1) := by positivity
  have h3 : K * A * Nn ^ (m + 1) ≤ K * 4 ^ g * A * (Nn ^ (m + 1) / 4 ^ (m + 1)) := by
    rw [show K * 4 ^ g * A * (Nn ^ (m + 1) / 4 ^ (m + 1)) =
      (K * A * Nn ^ (m + 1)) * (4 ^ g / 4 ^ (m + 1)) by ring]
    refine le_mul_of_one_le_right (by positivity) ?_
    rw [le_div_iff₀ h40, one_mul]; exact h4
  calc J ≤ A * K * Nn ^ (m + 1) := hJ
    _ = K * A * Nn ^ (m + 1) := by ring
    _ ≤ K * 4 ^ g * A * (Nn ^ (m + 1) / 4 ^ (m + 1)) := h3
    _ ≤ K * 4 ^ g * A * (A / E) ^ (m + 1) := by
        rw [← h2]; exact mul_le_mul_of_nonneg_left h1 (by positivity)

/-! ### Edge count, monotonicity of well-spreadness, averages -/

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem card_Gab_ge {EH : Finset (Finset V)} {VH : Finset V} (hEH : ∀ f ∈ EH, f ⊆ VH) :
    (Fintype.card V).choose 2 ≤ (Gab EH).card + VH.card ^ 2 := by
  have h1 := card_sdiff_add_card_inter ((univ : Finset V).powersetCard 2) EH
  rw [card_powersetCard, card_univ] at h1
  have h2 : (univ : Finset V).powersetCard 2 ∩ EH ⊆ VH.powersetCard 2 := by
    intro f hf
    obtain ⟨hf1, hf2⟩ := mem_inter.1 hf
    exact mem_powersetCard.2 ⟨hEH f hf2, (mem_powersetCard.1 hf1).2⟩
  have h3 := card_le_card h2
  rw [card_powersetCard] at h3
  have h4 := Nat.choose_le_pow VH.card 2
  unfold Gab
  omega

theorem IsWellSpread.mono {U : ℕ → Finset V} {k j : ℕ} {y z y' z' : ℝ}
    {𝔉 𝔉' : Finset (Finset (Finset V))} (h : IsWellSpread U k j y z 𝔉) (hsub : 𝔉' ⊆ 𝔉)
    (hy : y ≤ y') (hz : z ≤ z') : IsWellSpread U k j y' z' 𝔉' := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := h
  have hP : ∀ t : ℕ → ℕ, 0 ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    fun t => prod_nonneg fun i _ => by positivity
  refine ⟨fun S hS => h0 S (hsub hS), fun R hR t => ?_, fun T T' t => ?_,
    fun hj T e he hne => ?_, fun T t => ?_⟩
  · refine le_trans ?_ ((h1 R hR t).trans ?_)
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (filter_subset_filter _ hsub)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) (hP t)
  · refine le_trans ?_ ((h2 T T' t).trans ?_)
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast (card_le_card
        (filter_subset_filter _ (product_subset_product hsub hsub)))) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hz (by positivity)) (hP t)
  · refine le_trans ?_ ((h3 hj T e he hne).trans hz)
    exact_mod_cast card_le_card (filter_subset_filter _ hsub)
  · refine le_trans ?_ ((h4 T t).trans ?_)
    · exact mul_le_mul_of_nonneg_right
        (by exact_mod_cast card_le_card (filter_subset_filter _ hsub)) (by positivity)
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hy (by positivity)) (hP t)

/-- Average of values in `[c − r₂, c + r₁]`. -/
theorem avg_mem {ι : Type*} (A : Finset ι) (hA : A.Nonempty) (d : ι → ℝ) (c r1 r2 : ℝ)
    (hd : ∀ T ∈ A, c - r2 ≤ d T ∧ d T ≤ c + r1) :
    c - r2 ≤ (∑ T ∈ A, d T) / A.card ∧ (∑ T ∈ A, d T) / A.card ≤ c + r1 := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 hA
  have hs1 : ∑ T' ∈ A, d T' ≤ A.card * (c + r1) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun T' h => (hd T' h).2
  have hs2 : (A.card : ℝ) * (c - r2) ≤ ∑ T' ∈ A, d T' := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun T' h => (hd T' h).1
  exact ⟨by rw [le_div_iff₀ hpos]; linarith, by rw [div_le_iff₀ hpos]; linarith⟩

/-! ### Goodness -/

set_option maxHeartbeats 1600000 in
/-- **Prop. 8.10, goodness of the absorber data.** -/
theorem good810 {g M : ℕ} (hg : 4 ≤ g) {𝓑 EH : Finset (Finset V)} {VH X₀ : Finset V}
    (hAb : AbHyp g M 𝓑 X₀) (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    {b0 : ℝ} (hb0 : 0 < b0) (hb04 : b0 ≤ 1 / 4)
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ b0)
    (hVH : (VH.card : ℝ) ≤ (Fintype.card V : ℝ) ^ b0)
    (hY : (Y0 g : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 : ℝ) / 4))
    (hZ : C6 g M ≤ (Fintype.card V : ℝ) ^ b0) :
    IsGood84 (fun _ : ℕ => (univ : Finset V)) 0 g (Jab g EH 𝓑) (fun _ : Unit => (1 : ℝ))
      (fun _ => ∅) (fun _ => Gab EH) (fun _ => Aab EH 𝓑) (fun _ => Jab g EH 𝓑) (Cg g) (2 * b0) 0 := by
  -- the scales
  set Nr : ℝ := (Fintype.card V : ℝ) with hNr
  set y : ℝ := Nr ^ ((1 : ℝ) / 4) with hydef
  set z : ℝ := Nr ^ b0 with hzdef
  set K0 : ℝ := 2 ^ (g.choose 3) with hK0
  have hK01 : (1 : ℝ) ≤ K0 := one_le_pow₀ (by norm_num)
  have h4g : (4 : ℝ) ≤ 4 ^ g := by
    calc (4 : ℝ) = 4 ^ 1 := by norm_num
      _ ≤ 4 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
  have hY0 : (Y0 g : ℝ) = 2 * K0 * 4 ^ g + 3 := by unfold Y0; push_cast; ring
  have hy3 : 3 ≤ y := by rw [hY0] at hY; nlinarith
  have hy1 : 1 ≤ y := by linarith
  have hN0 : 0 < Nr := by
    rcases (show (0 : ℝ) ≤ Nr from Nat.cast_nonneg _).lt_or_eq with h | h
    · exact h
    · exfalso
      have : y = 0 := by rw [hydef, ← h, Real.zero_rpow (by norm_num)]
      linarith
  have hy4 : y ^ 4 = Nr := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num
  have hN1 : 1 ≤ Nr := by have := one_le_pow₀ (n := 4) hy1; linarith
  have hNbig : 4 * y + 8 ≤ Nr := by have := ar_a hy3; rw [hy4] at this; linarith
  have hNnat : 1 ≤ Fintype.card V := by have h := hN1; rw [hNr] at h; exact_mod_cast h
  have hzy : z ≤ y := Real.rpow_le_rpow_of_exponent_le hN1 hb04
  have hz4 : 4 ≤ z := (C6_ge g M).trans hZ
  have hz2 : Nr ^ (2 * b0) = z ^ 2 := by
    rw [hzdef, mul_comm, Real.rpow_mul hN0.le, Real.rpow_two]
  have hVHy : (VH.card : ℝ) ≤ y := hVH.trans hzy
  have hBy : ((𝓑.card : ℝ) + 1) ^ g ≤ y := by
    have h1 : (1 : ℝ) ≤ (𝓑.card : ℝ) + 1 := by have := Nat.cast_nonneg (α := ℝ) 𝓑.card; linarith
    exact ((pow_le_pow_right₀ h1 (by omega)).trans hsize).trans hzy
  have hyK : 2 * K0 * 4 ^ g ≤ y ^ 2 := by rw [hY0] at hY; nlinarith
  have hinvC : y⁻¹ ≤ Nr ^ (-1 / Cg g) := by
    rw [hydef, ← Real.rpow_neg hN0.le]
    refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
    have hC := Cg_ge g (by omega)
    have : 1 / Cg g ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hC
    rw [neg_div]; linarith
  -- edges
  set E := Gab EH with hEdef
  set A := Aab EH 𝓑 with hAdef
  have hE2 : ∀ e ∈ E, e.card = 2 := fun e he => (mem_Gab.1 he).1
  have hAt : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ E := fun T hT => ⟨(mem_Aab.1 hT).1, (mem_Aab.1 hT).2.1⟩
  have hEcard : Nr ^ 2 / 4 ≤ (E.card : ℝ) := by
    have h1 := card_Gab_ge (EH := EH) hEH
    have h2 : (((Fintype.card V).choose 2 : ℕ) : ℝ) ≤ (E.card : ℝ) + (VH.card : ℝ) ^ 2 := by
      exact_mod_cast h1
    rw [Nat.cast_choose_two] at h2
    have h3 : (VH.card : ℝ) ^ 2 ≤ y ^ 2 := pow_le_pow_left₀ (by positivity) hVHy 2
    have h4 := ar_E hy3
    rw [hy4] at h4
    linarith
  have hEpos : 0 < (E.card : ℝ) := lt_of_lt_of_le (by positivity) hEcard
  have hEne : E.Nonempty := card_pos.1 (by exact_mod_cast hEpos)
  -- edge degrees
  set D : Finset V → ℝ := fun e => ((A.filter (fun T => e ⊆ T)).card : ℝ) with hDdef
  have hD : ∀ e ∈ E, (Nr - 2) - (VH.card : ℝ) ≤ D e ∧ D e ≤ (Nr - 2) + 0 := by
    intro e he
    have h1 := deg_edge_lower (𝓑 := 𝓑) hB hEH he
    have h2 := deg_edge_upper (𝓑 := 𝓑) he
    have h1' : (Fintype.card V : ℝ) ≤ D e + 2 + VH.card := by
      simp only [hDdef]; exact_mod_cast h1
    have h2' : D e + 2 ≤ (Fintype.card V : ℝ) := by simp only [hDdef]; exact_mod_cast h2
    constructor <;> linarith
  have hsumD : ∑ e ∈ E, D e = 3 * (A.card : ℝ) := by
    simp only [hDdef]
    rw [← Nat.cast_sum, sum_deg_edge E A hE2 hAt]; push_cast; ring
  obtain ⟨havg1, havg2⟩ := avg_mem E hEne D (Nr - 2) 0 (VH.card : ℝ) hD
  rw [hsumD] at havg1 havg2
  have hava : y ^ 4 / 4 ≤ (A.card : ℝ) / E.card := by
    have := ar_a hy3
    have h3 : (A.card : ℝ) / E.card = 3 * (A.card : ℝ) / E.card / 3 := by ring
    rw [h3, hy4]
    rw [hy4] at this
    linarith
  have hApos : 0 < (A.card : ℝ) := by
    have h1 : 0 < (A.card : ℝ) / E.card := lt_of_lt_of_le (by positivity) hava
    exact (div_pos_iff_of_pos_right hEpos).1 h1
  have hAne : A.Nonempty := card_pos.1 (by exact_mod_cast hApos)
  have hUc : ((univ : Finset V).card : ℝ) = Nr := by rw [card_univ]
  refine
    { vortex := ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
      prob_nonneg := fun _ => zero_le_one
      prob_sum := by simp
      wellSpread := ?_
      wellDistributed := ?_
      D_tri := fun _ _ T hT => absurd hT (notMem_empty T)
      D_disj := fun _ _ T hT => absurd hT (notMem_empty T)
      E_edges := fun _ _ e he => ⟨hE2 e he, subset_univ _⟩
      E_disj := fun _ _ => by simp [edgesOf]
      A_tri := fun _ _ T hT => hAt T hT
      J_sub := fun _ _ j _ S hS => Jab_sub hS |>.imp_right (fun h => by omega)
      J_lift := fun _ _ j hj S hS => ⟨j, hj, S, hS, subset_rfl, by simp⟩
      deg_edge := ?_
      deg_cfg := ?_
      A_large := ?_
      E_large := ?_
      J_size := ?_
      antichain := ?_ }
  · -- well-spreadness, from Lemma 6.2
    intro j hj hjg
    have h62 := lemma_6_2 (U := fun _ : ℕ => (univ : Finset V)) (k := 0)
      ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ (by rw [card_univ]; exact hNnat) g M 𝓑 X₀ hAb
      (fun h => absurd h (lt_irrefl 0)) b0 hb0.le (by linarith) hsize j hj
    beta_reduce
    rw [hUc]
    beta_reduce at h62
    rw [hUc] at h62
    refine IsWellSpread.mono h62 (fun S hS => ?_) ?_ ?_
    · have hS' := Jab_sub hS
      have hJp := (mem_Jpr.1 (mem_Jab.1 hS).1).1
      exact (@mem_filter _ (IsAbsConfig g j 𝓑) (Classical.decPred _) univ S).2 ⟨mem_univ _, hJp⟩
    · rw [hz2]
      have := (C6_ge g M)
      unfold C6 at hZ
      nlinarith
    · rw [hz2]
      unfold C6 at hZ
      have := (C6_ge g M)
      unfold C6 at this
      nlinarith
  · -- 𝒟 = ∅ is well-distributed
    intro Ds _
    simp only [Fintype.univ_unit, sum_singleton, one_mul, add_zero]
    by_cases h : Ds ⊆ ∅
    · rw [if_pos h, subset_empty.1 h]; simp
    · rw [if_neg h]
      exact mul_nonneg (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _) _)
        (prod_nonneg fun T _ => lamU_nonneg T)
  · -- edge degrees
    intro _ _ e he
    beta_reduce
    rw [hUc]
    have h1 := (hD e he)
    have hdev : |D e - 3 * (A.card : ℝ) / E.card| ≤ (VH.card : ℝ) := by
      rw [abs_le]; constructor <;> linarith
    have h2 : y ≤ y⁻¹ * (Nr - 2 - y) := by have := ar_e hy3; rwa [hy4] at this
    have h3 : y⁻¹ * (Nr - 2 - y) ≤ Nr ^ (-1 / Cg g) * (3 * (A.card : ℝ) / E.card) := by
      refine mul_le_mul hinvC (by linarith) (by linarith) (Real.rpow_nonneg hN0.le _)
    exact hdev.trans (hVHy.trans (h2.trans h3))
  · -- configuration degrees
    intro _ _ T hT j hj
    beta_reduce
    rw [hUc]
    obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
    set dT : Finset V → ℝ := fun T' => (((Jab g EH 𝓑 (m + 4)).filter (fun S => T' ∈ S)).card : ℝ)
      with hdT
    set c : ℝ := ((erdosContaining (m + 4) {T}).card : ℝ) with hc
    set r1 : ℝ := ((𝓑.card : ℝ) + 1) ^ g * (K0 * Nr ^ m) with hr1
    set r2 : ℝ := (VH.card : ℝ) * (K0 * Nr ^ m) with hr2
    have hT3 := (mem_Aab.1 hT).1
    have hbd : ∀ T' ∈ A, c - r2 ≤ dT T' ∧ dT T' ≤ c + r1 := by
      intro T' hT'
      have hT'3 := (mem_Aab.1 hT').1
      have hsym := card_erdosContaining_single_eq (m + 4) (T := T') (T' := T) (by rw [hT3, hT'3])
      have hl := deg_lower hB hEH hjg hT'
      have hu := deg_upper (g := g) (by omega) hT'
      rw [hsym, show m + 4 - 4 = m by omega] at hl hu
      have hl' : c ≤ dT T' + r2 := by
        simp only [hdT, hc, hr2, hK0, hNr]; exact_mod_cast hl
      have hu' : dT T' ≤ c + r1 := by
        simp only [hdT, hc, hr1, hK0, hNr]; exact_mod_cast hu
      constructor <;> linarith
    have hdev := abs_sub_avg_le A dT c r1 r2 hbd hT
    have hsum : ∑ T' ∈ A, dT T' = (((m + 4 : ℕ) : ℝ) - 2) * ((Jab g EH 𝓑 (m + 4)).card : ℝ) := by
      simp only [hdT]
      rw [← Nat.cast_sum, sum_deg_cfg A (Jab g EH 𝓑 (m + 4)) (m + 2)
        (fun S hS => ⟨(Jab_sub hS).1, by have := (Jab_sub hS).2; omega⟩)]
      push_cast; ring
    rw [hsum] at hdev
    have hr12 : r1 + r2 ≤ 2 * y * K0 * (y ^ 4) ^ m := by
      have hNm : 0 ≤ K0 * Nr ^ m := by positivity
      have e1 : r1 ≤ y * (K0 * Nr ^ m) := mul_le_mul_of_nonneg_right hBy hNm
      have e2 : r2 ≤ y * (K0 * Nr ^ m) := mul_le_mul_of_nonneg_right hVHy hNm
      rw [hy4]; nlinarith
    have hm4 : (4 : ℝ) ^ (m + 1) ≤ 4 ^ g := pow_le_pow_right₀ (by norm_num) (by omega)
    have hcfg := ar_cfg m hy1 (by positivity) hava
      ((mul_le_mul_of_nonneg_left hm4 (by positivity)).trans hyK)
    rw [show m + 4 - 3 = m + 1 by omega]
    calc _ ≤ r1 + r2 := hdev
      _ ≤ 2 * y * K0 * (y ^ 4) ^ m := hr12
      _ ≤ y⁻¹ * ((A.card : ℝ) / E.card) ^ (m + 1) := hcfg
      _ ≤ Nr ^ (-1 / Cg g) * ((A.card : ℝ) / E.card) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right hinvC (by positivity)
      _ = _ := by rw [div_pow]; ring
  · -- |𝒜| ≥ n^{1−β}|E|
    intro _ _
    beta_reduce
    rw [hUc, Real.rpow_sub hN0, Real.rpow_one, hz2]
    have h1 : Nr / z ^ 2 ≤ Nr / 4 := by
      refine div_le_div_of_nonneg_left hN0.le (by norm_num) (by nlinarith)
    have h2 : Nr / 4 * E.card ≤ (A.card : ℝ) := by
      have := hava
      rw [hy4, le_div_iff₀ hEpos] at this
      linarith
    calc Nr / z ^ 2 * E.card ≤ Nr / 4 * E.card := mul_le_mul_of_nonneg_right h1 hEpos.le
      _ ≤ _ := h2
  · -- |E| ≥ n^{2−β}
    intro _ _
    beta_reduce
    rw [hUc, Real.rpow_sub hN0, hz2, Real.rpow_two]
    have h1 : Nr ^ 2 / z ^ 2 ≤ Nr ^ 2 / 4 :=
      div_le_div_of_nonneg_left (by positivity) (by norm_num) (by nlinarith)
    linarith
  · -- |𝔍_j| ≤ C|𝒜|^{j−2}/|E|^{j−3}
    intro _ _ j hj
    obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 4 := ⟨j - 4, by omega⟩
    obtain ⟨T, hT⟩ := hAne
    have hT3 := (mem_Aab.1 hT).1
    have hsumN := sum_deg_cfg A (Jab g EH 𝓑 (m + 4)) (m + 2)
      (fun S hS => ⟨(Jab_sub hS).1, by have := (Jab_sub hS).2; omega⟩)
    -- every degree is at most `c + r1 ≤ 2 K0 N^{m+1}`
    have hc : ((erdosContaining (m + 4) {T}).card : ℝ) ≤ K0 * Nr ^ (m + 1) := by
      have h1 := card_erdosContaining_le (m + 4) (singleton_nonempty T)
      have hvj : vj (m + 4) ({T} : Finset (Finset V)) = 3 := by unfold vj; simp
      rw [hvj, show m + 4 - 3 = m + 1 by omega] at h1
      have h2 : (2 : ℕ) ^ ((m + 4).choose 3) ≤ 2 ^ (g.choose 3) :=
        Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 3 hjg)
      have h3 : (erdosContaining (m + 4) {T}).card ≤ 2 ^ (g.choose 3) * Fintype.card V ^ (m + 1) :=
        h1.trans (Nat.mul_le_mul_right _ h2)
      simp only [hK0, hNr]; exact_mod_cast h3
    have hdeg : ∀ T' ∈ A, ((((Jab g EH 𝓑 (m + 4)).filter (fun S => T' ∈ S)).card : ℕ) : ℝ) ≤
        2 * K0 * Nr ^ (m + 1) := by
      intro T' hT'
      have hT'3 := (mem_Aab.1 hT').1
      have hsym := card_erdosContaining_single_eq (m + 4) (T := T') (T' := T) (by rw [hT3, hT'3])
      have hu := deg_upper (g := g) (by omega) hT'
      rw [hsym, show m + 4 - 4 = m by omega] at hu
      have hu' : ((((Jab g EH 𝓑 (m + 4)).filter (fun S => T' ∈ S)).card : ℕ) : ℝ) ≤
          ((erdosContaining (m + 4) {T}).card : ℝ) + ((𝓑.card : ℝ) + 1) ^ g * (K0 * Nr ^ m) := by
        simp only [hK0, hNr]; exact_mod_cast hu
      have hyN : y ≤ Nr := by linarith
      have hNm : 0 ≤ K0 * Nr ^ m := by positivity
      have e1 : ((𝓑.card : ℝ) + 1) ^ g * (K0 * Nr ^ m) ≤ Nr * (K0 * Nr ^ m) :=
        mul_le_mul_of_nonneg_right (hBy.trans hyN) hNm
      have e2 : Nr * (K0 * Nr ^ m) = K0 * Nr ^ (m + 1) := by ring
      linarith
    have hJ : ((m : ℝ) + 2) * ((Jab g EH 𝓑 (m + 4)).card : ℝ) ≤
        (A.card : ℝ) * (2 * K0 * Nr ^ (m + 1)) := by
      have h1 : (((m + 2) * (Jab g EH 𝓑 (m + 4)).card : ℕ) : ℝ) =
          ∑ T' ∈ A, ((((Jab g EH 𝓑 (m + 4)).filter (fun S => T' ∈ S)).card : ℕ) : ℝ) := by
        rw [← hsumN]; push_cast; rfl
      push_cast at h1
      rw [h1, ← nsmul_eq_mul, ← sum_const]
      exact sum_le_sum hdeg
    have hJ' : ((Jab g EH 𝓑 (m + 4)).card : ℝ) ≤ (A.card : ℝ) * K0 * Nr ^ (m + 1) := by
      have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hJ0 : (0 : ℝ) ≤ ((Jab g EH 𝓑 (m + 4)).card : ℝ) := Nat.cast_nonneg _
      nlinarith
    rw [show m + 4 - 2 = m + 2 by omega, show m + 4 - 3 = m + 1 by omega]
    have := ar_size (J := ((Jab g EH 𝓑 (m + 4)).card : ℝ)) g m hApos hEpos (by positivity)
      hN0.le (by rw [← hy4]; exact hava) (pow_le_pow_right₀ (by norm_num) (by omega)) hJ'
    unfold Cg
    simpa only [hK0] using this
  · -- antichain
    intro _ _ S hS S' hS' hsub
    obtain ⟨a, ha, hSa⟩ := mem_biUnion.1 hS
    obtain ⟨b, hb, hSb⟩ := mem_biUnion.1 hS'
    exact Jab_antichain hSa hSb (mem_Icc.1 hb).1 hsub

end KSSS.P810
