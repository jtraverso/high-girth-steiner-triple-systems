/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.MomentsCor

/-!
# Corollary 2.6 with the support of the weight system in place of the ground set

`tail_shift_le` (Corollary 2.6, quantitative) needs `ε (|𝒲| + 1)^d ≤ 1` for the whole ground type
`𝒲`. In §8 the ground type is `Finset V` (all vertex subsets, `2^N` of them), while the paper's
`𝒲` is the set of triangles of `K_N`. The proof only uses the subsets `𝒰` of the support of the
weight system, so any finset `𝒲_s` containing every configuration of positive multiplicity can
replace `𝒲`:

* `psi_shift_le_supp`, `kappa_shift_le_supp`, **`tail_shift_le_supp`**: as in `MomentsCor`, with
  `ε (|𝒲_s| + 1)^d ≤ 1`.
-/

@[expose] public section

namespace KSSS.Weight

open Finset

variable {W : Type*} [Fintype W] [DecidableEq W]
variable {x : Finset W → ℕ} {π : W → ℝ} {d : ℕ}

/-- The shifted weight system. -/
theorem psi_shift_le_supp {Ws : Finset W} (hsupp : ∀ S, x S ≠ 0 → S ⊆ Ws) (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (H : Finset W) :
    psi x (fun T => π T + ε) H ≤
      psi x π H + ε * (((Ws.card + 1 : ℕ) : ℝ) ^ d * kappa x π) := by
  -- expand the products
  have hexp : ∀ S : Finset W, H ⊆ S → ∏ T ∈ S \ H, (π T + ε) ≤
      ∏ T ∈ S \ H, π T + ε * ∑ U ∈ S.powerset.filter (fun U => H ⊆ U), ∏ T ∈ S \ U, π T := by
    intro S hHS
    have h1 : ∏ T ∈ S \ H, (π T + ε) =
        ∑ t ∈ (S \ H).powerset, (∏ _i ∈ t, ε) * ∏ i ∈ (S \ H) \ t, π i := by
      rw [← prod_add]; exact prod_congr rfl fun T _ => add_comm _ _
    rw [h1, ← sum_erase_add _ _ (empty_mem_powerset (S \ H))]
    simp only [prod_empty, one_mul, sdiff_empty]
    rw [add_comm]
    refine add_le_add le_rfl ?_
    calc ∑ t ∈ (S \ H).powerset.erase ∅, (∏ _i ∈ t, ε) * ∏ i ∈ (S \ H) \ t, π i
        ≤ ∑ t ∈ (S \ H).powerset, ε * ∏ i ∈ (S \ H) \ t, π i := by
          refine (sum_le_sum fun t ht => ?_).trans
            (sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun t _ _ =>
              mul_nonneg hε0 (prod_nonneg fun i _ => hπ i))
          refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun i _ => hπ i)
          rw [prod_const]
          have : t ≠ ∅ := (mem_erase.1 ht).1
          have hc : 1 ≤ t.card := card_pos.2 (nonempty_iff_ne_empty.2 this)
          calc ε ^ t.card ≤ ε ^ 1 := pow_le_pow_of_le_one hε0 hε1 hc
            _ = ε := pow_one ε
      _ = ε * ∑ U ∈ S.powerset.filter (fun U => H ⊆ U), ∏ T ∈ S \ U, π T := by
          rw [← mul_sum]
          congr 1
          refine sum_nbij' (fun t => H ∪ t) (fun U => U \ H) ?_ ?_ ?_ ?_ ?_
          · intro t ht
            simp only [mem_coe, mem_powerset] at ht
            simp only [mem_coe, mem_filter, mem_powerset]
            exact ⟨union_subset hHS (ht.trans sdiff_subset), subset_union_left⟩
          · intro U hU
            simp only [mem_coe, mem_filter, mem_powerset] at hU
            simp only [mem_coe, mem_powerset]
            exact sdiff_subset_sdiff hU.1 le_rfl
          · intro t ht
            simp only [mem_coe, mem_powerset] at ht
            ext a; simp only [mem_sdiff, mem_union]
            constructor
            · rintro ⟨h | h, hn⟩
              · exact absurd h hn
              · exact h
            · intro h; exact ⟨Or.inr h, (mem_sdiff.1 (ht h)).2⟩
          · intro U hU
            simp only [mem_coe, mem_filter, mem_powerset] at hU
            exact union_sdiff_of_subset hU.2
          · intro t _
            congr 1
            ext a; simp only [mem_sdiff, mem_union]; tauto
  have hκ0 : 0 ≤ kappa x π := (psi_nonneg hπ ∅).trans (psi_le_kappa x π ∅)
  have hswap : ∑ S ∈ univ.filter (fun S => H ⊆ S), ∑ U ∈ S.powerset.filter (fun U => H ⊆ U),
      (x S : ℝ) * ∏ T ∈ S \ U, π T = ∑ U ∈ univ.filter (fun U => H ⊆ U), psi x π U := by
    unfold psi
    refine sum_comm' fun S U => ?_
    simp only [mem_filter, mem_univ, true_and, mem_powerset]
    constructor
    · rintro ⟨-, h1, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨h2.trans h1, h1, h2⟩
  have hsmall : ∑ U ∈ univ.filter (fun U => H ⊆ U), psi x π U ≤
      ((Ws.card + 1 : ℕ) : ℝ) ^ d * kappa x π := by
    have hz : ∀ U : Finset W, psi x π U ≠ 0 → U ∈ Ws.powerset.filter (fun U => U.card ≤ d) := by
      intro U hU
      refine mem_filter.2 ⟨mem_powerset.2 ?_, ?_⟩
      · by_contra hc
        refine hU (sum_eq_zero fun S hS => ?_)
        have hxS : x S = 0 := by
          by_contra h0
          exact hc ((mem_filter.1 hS).2.trans (hsupp S h0))
        simp [hxS]
      · by_contra hc
        exact hU (psi_eq_zero hx (by omega))
    calc ∑ U ∈ univ.filter (fun U => H ⊆ U), psi x π U
        ≤ ∑ U ∈ univ.filter (fun U => H ⊆ U), (if U ∈ Ws.powerset.filter (fun U => U.card ≤ d)
            then psi x π U else 0) := by
          refine sum_le_sum fun U _ => ?_
          by_cases h : psi x π U = 0
          · rw [h]; split_ifs <;> exact le_rfl
          · rw [if_pos (hz U h)]
      _ ≤ ∑ U, (if U ∈ Ws.powerset.filter (fun U => U.card ≤ d) then psi x π U else 0) :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun U _ _ => by
            split_ifs
            · exact psi_nonneg hπ U
            · exact le_rfl
      _ = ∑ U ∈ Ws.powerset.filter (fun U => U.card ≤ d), psi x π U := by
          rw [sum_ite_mem, univ_inter]
      _ ≤ ∑ _U ∈ Ws.powerset.filter (fun U => U.card ≤ d), kappa x π :=
          sum_le_sum fun U _ => psi_le_kappa x π U
      _ = ((Ws.powerset.filter (fun U => U.card ≤ d)).card : ℝ) * kappa x π := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ((Ws.card + 1 : ℕ) : ℝ) ^ d * kappa x π := by
          refine mul_le_mul_of_nonneg_right ?_ hκ0
          exact_mod_cast card_small_subsets Ws d
  calc psi x (fun T => π T + ε) H
      = ∑ S ∈ univ.filter (fun S => H ⊆ S), (x S : ℝ) * ∏ T ∈ S \ H, (π T + ε) := rfl
    _ ≤ ∑ S ∈ univ.filter (fun S => H ⊆ S), (x S : ℝ) * (∏ T ∈ S \ H, π T +
          ε * ∑ U ∈ S.powerset.filter (fun U => H ⊆ U), ∏ T ∈ S \ U, π T) :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (hexp S (mem_filter.1 hS).2)
          (Nat.cast_nonneg _)
    _ = psi x π H + ε * ∑ S ∈ univ.filter (fun S => H ⊆ S),
          ∑ U ∈ S.powerset.filter (fun U => H ⊆ U), (x S : ℝ) * ∏ T ∈ S \ U, π T := by
        rw [psi, mul_sum, ← sum_add_distrib]
        refine sum_congr rfl fun S _ => ?_
        rw [mul_add, mul_sum, mul_sum, mul_sum]
        congr 1
        refine sum_congr rfl fun U _ => by ring
    _ ≤ psi x π H + ε * (((Ws.card + 1 : ℕ) : ℝ) ^ d * kappa x π) := by
        rw [hswap]
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsmall hε0)


theorem kappa_shift_le_supp {Ws : Finset W} (hsupp : ∀ S, x S ≠ 0 → S ⊆ Ws)
    (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T) {ε : ℝ}
    (hε0 : 0 ≤ ε) (hε : ε * ((Ws.card + 1 : ℕ) : ℝ) ^ d ≤ 1) :
    kappa x (fun T => π T + ε) ≤ 2 * kappa x π := by
  have hκ0 : 0 ≤ kappa x π := (psi_nonneg hπ ∅).trans (psi_le_kappa x π ∅)
  have hpow : 1 ≤ ((Ws.card + 1 : ℕ) : ℝ) ^ d := one_le_pow₀ (by simp)
  have hε1 : ε ≤ 1 := by nlinarith
  refine sup'_le _ _ fun H _ => (psi_shift_le_supp hsupp hx hπ hε0 hε1 H).trans ?_
  have h1 := psi_le_kappa x π H
  have h2 : ε * (((Ws.card + 1 : ℕ) : ℝ) ^ d * kappa x π) ≤ kappa x π := by
    rw [← mul_assoc]; nlinarith
  linarith

/-- **Corollary 2.6** (quantitative form, support version). -/
theorem tail_shift_le_supp {P : Finset W → ℝ} (hP : ∀ R, 0 ≤ P R) {C : ℝ} (hC : 0 < C) {s : ℕ}
    {Ws : Finset W} (hsupp : ∀ S, x S ≠ 0 → S ⊆ Ws)
    (hd : 1 ≤ d) (hx : ∀ S, d < S.card → x S = 0) (hπ : ∀ T, 0 ≤ π T) (hne : ∃ S, x S ≠ 0)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε * ((Ws.card + 1 : ℕ) : ℝ) ^ d ≤ 1)
    (hpr : ∀ U : Finset W, U.card ≤ d * s → prSub P U ≤ C * ∏ T ∈ U, (π T + ε))
    {γ : ℝ} (hγ : 0 < γ) :
    ∑ R ∈ univ.filter (fun R => 2 * γ * kappa x π ≤ Xc x R), P R ≤
      C * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s := by
  have hπ' : ∀ T, 0 ≤ π T + ε := fun T => add_nonneg (hπ T) hε0
  have ht := tail_le (π := fun T => π T + ε) hP hC hd hx hπ' hne hpr hγ
  have hk := kappa_shift_le_supp hsupp hx hπ hε0 hε
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun R _ _ => hP R) ht
  intro R hR
  simp only [mem_filter, mem_univ, true_and] at hR ⊢
  nlinarith

end KSSS.Weight
