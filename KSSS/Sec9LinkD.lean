/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9LinkC

/-!
# §9.3: the deletion set `D₁` (edges in several sparsified link graphs)

* `pivot_alt_le`: for independent coins, `Pr[∀ b, ω(z₀ b) ∧ ∃ z ∈ Z_b, ω z] ≤ ∏_b π(z₀ b) Σ_{z ∈ Z_b} π z`
  when the pivots `z₀ b` are distinct, the alternative sets `Z_b` are pairwise disjoint and avoid
  all pivots (union over choice functions + cylinder probabilities).
* `D1nb`: for `v` and `a ∈ W_v`, the `b ∈ W_v` such that `ab ∈ S_v` and `ab ∈ S_{v'}` for some
  other `v' ∈ U_k ∖ U_{k+1}` (the `D₁`-neighbours of `a` in `S_v`).
* **`d1_whp`**: if every coin probability is `≤ π̄` and every pair `ab` lies in at most `Λ` link
  graphs `L_{v'}[W_{v'}]` (A4: `Λ = n^{1−2θ+o(1)}`), then
  `Pr[|D1nb v a| ≥ 2γ' max(π̄²Λ|W_v|, 1)] ≤ s^s/γ'^s` (Corollary 2.7 via `tail_rand`).
  In the paper `π̄²Λ|W_v| = n^{−Ω(1)}`, so the `D₁`-degree is `≤ 2γ' = n^{o(1)} = o(n^γ)`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Pivot-and-alternative bound** for independent coins. -/
theorem pivot_alt_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (z0 : β → ι) (Z : β → Finset ι)
    (hz0 : Function.Injective z0) (hZd : ∀ b b', b ≠ b' → Disjoint (Z b) (Z b'))
    (hz0Z : ∀ b b', z0 b ∉ Z b') :
    pProb (bernLaw π) (fun ω => ∀ b, ω (z0 b) = true ∧ ∃ z ∈ Z b, ω z = true) ≤
      ∏ b, (π (z0 b) * ∑ z ∈ Z b, π z) := by
  classical
  have hP := isPMF_bernLaw hπ
  have h1 : pProb (bernLaw π) (fun ω => ∀ b, ω (z0 b) = true ∧ ∃ z ∈ Z b, ω z = true) ≤
      pProb (bernLaw π) (fun ω => ∃ f ∈ Fintype.piFinset Z,
        ∀ i ∈ univ.image z0 ∪ univ.image f, ω i = (fun _ : ι => true) i) := by
    refine pProb_mono hP fun ω h => ?_
    choose f hf hft using fun b => (h b).2
    refine ⟨f, Fintype.mem_piFinset.2 hf, fun i hi => ?_⟩
    rcases mem_union.1 hi with hi | hi
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hi
      exact (h b).1
    · obtain ⟨b, -, rfl⟩ := mem_image.1 hi
      exact hft b
  refine h1.trans ((pProb_exists_le hP _ _).trans (le_of_eq ?_))
  simp_rw [mul_sum]
  rw [prod_univ_sum]
  refine sum_congr rfl fun f hf => ?_
  beta_reduce
  rw [pProb_cylinder hP]
  have hfZ := Fintype.mem_piFinset.1 hf
  have hfi : Function.Injective f := fun b b' h => by
    by_contra hne
    exact disjoint_left.1 (hZd b b' hne) (hfZ b) (h ▸ hfZ b')
  have hdis : Disjoint (univ.image z0) (univ.image f) := by
    rw [disjoint_left]
    intro i hi hi'
    obtain ⟨b, -, rfl⟩ := mem_image.1 hi
    obtain ⟨b', -, hb'⟩ := mem_image.1 hi'
    exact hz0Z b b' (hb' ▸ hfZ b')
  rw [prod_union hdis, prod_image (fun x _ y _ h => hz0 h), prod_image (fun x _ y _ h => hfi h),
    ← prod_mul_distrib]
  simp [bernLaw]

open Classical in
/-- The `D₁`-neighbours of `a` in `S_v`: the `b ∈ W_v` with `ab ∈ S_v` and `ab ∈ S_{v'}` for some
other `v' ∈ Vs`. -/
noncomputable def D1nb (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V)
    (ω : V × Sym2 V → Bool) (v a : V) : Finset ↥(Wf v) :=
  univ.filter (fun b => b.1 ≠ a ∧ ω (v, s(a, b.1)) = true ∧
    ∃ v' ∈ Vs.filter (fun v' => v' ≠ v ∧ IsLinkEdge A v' (Wf v') s(a, b.1)),
      ω (v', s(a, b.1)) = true)

open Classical in
/-- **The `D₁`-degrees are small** (Corollary 2.7 over the sparsification coins). -/
theorem d1_whp (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) {c γ πm Λ γt : ℝ}
    {s : ℕ} (hπ : ∀ x, 0 ≤ spPi A Wf Vs c γ x ∧ spPi A Wf Vs c γ x ≤ 1)
    (hπm : ∀ x, spPi A Wf Vs c γ x ≤ πm) (hΛ0 : 0 ≤ Λ) {v a : V} (hne : (Wf v).Nonempty)
    (hΛ : ∀ b ∈ Wf v, (((Vs.filter (fun v' => v' ≠ v ∧ IsLinkEdge A v' (Wf v') s(a, b))).card :
      ℕ) : ℝ) ≤ Λ) (hγt : 0 < γt) :
    pProb (bernLaw (spPi A Wf Vs c γ)) (fun ω =>
      2 * γt * max (πm * (πm * Λ) * (Fintype.card ↥(Wf v))) 1 ≤ (D1nb A Wf Vs ω v a).card) ≤
      (s : ℝ) ^ s / γt ^ s := by
  classical
  have hP := isPMF_bernLaw hπ
  haveI : Nonempty ↥(Wf v) := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  have hπm0 : 0 ≤ πm := (hπ (v, s(a, a))).1.trans (hπm _)
  have hpr : ∀ U : Finset ↥(Wf v), 1 ≤ U.card → U.card ≤ s →
      ∑ ω, pw (bernLaw (spPi A Wf Vs c γ)) ω *
        (if U ⊆ D1nb A Wf Vs ω v a then 1 else 0) ≤ (πm * (πm * Λ)) ^ U.card + 0 := by
    intro U _ _
    rw [add_zero]
    set Zb : ↥U → Finset (V × Sym2 V) := fun b =>
      (Vs.filter (fun v' => v' ≠ v ∧ IsLinkEdge A v' (Wf v') s(a, b.1.1))).image
        (fun v' => (v', s(a, b.1.1))) with hZb
    have hz0 : Function.Injective (fun b : ↥U => ((v, s(a, b.1.1)) : V × Sym2 V)) := by
      intro b b' h
      have := Sym2.congr_right.1 (congrArg Prod.snd h)
      exact Subtype.ext (Subtype.ext this)
    have hZd : ∀ b b' : ↥U, b ≠ b' → Disjoint (Zb b) (Zb b') := by
      intro b b' hbb
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨v1, -, rfl⟩ := mem_image.1 hx
      obtain ⟨v2, -, h2⟩ := mem_image.1 hx'
      have := Sym2.congr_right.1 (congrArg Prod.snd h2)
      exact hbb (Subtype.ext (Subtype.ext this.symm))
    have hz0Z : ∀ b b' : ↥U, ((v, s(a, b.1.1)) : V × Sym2 V) ∉ Zb b' := by
      intro b b' hx
      obtain ⟨v1, hv1, h1⟩ := mem_image.1 hx
      exact (mem_filter.1 hv1).2.1 (congrArg Prod.fst h1)
    have hpiv := pivot_alt_le hπ (fun b : ↥U => ((v, s(a, b.1.1)) : V × Sym2 V)) Zb hz0 hZd hz0Z
    have hev : ∀ ω : V × Sym2 V → Bool, U ⊆ D1nb A Wf Vs ω v a →
        ∀ b : ↥U, ω (v, s(a, b.1.1)) = true ∧ ∃ z ∈ Zb b, ω z = true := by
      intro ω hU b
      obtain ⟨-, -, h2, v', hv', h3⟩ := mem_filter.1 (hU b.2)
      exact ⟨h2, ⟨(v', s(a, b.1.1)), mem_image.2 ⟨v', hv', rfl⟩, h3⟩⟩
    have hmono := pProb_mono hP (S := fun ω => U ⊆ D1nb A Wf Vs ω v a) hev
    have hfac : ∀ b : ↥U, spPi A Wf Vs c γ (v, s(a, b.1.1)) *
        ∑ z ∈ Zb b, spPi A Wf Vs c γ z ≤ πm * (πm * Λ) := by
      intro b
      have hsum : ∑ z ∈ Zb b, spPi A Wf Vs c γ z ≤ πm * Λ := by
        refine (sum_le_sum fun z _ => hπm z).trans ?_
        rw [sum_const, nsmul_eq_mul]
        have hc : ((Zb b).card : ℝ) ≤ Λ := (Nat.cast_le.2 card_image_le).trans (hΛ b.1.1 b.1.2)
        nlinarith only [hc, hπm0]
      exact mul_le_mul (hπm _) hsum (sum_nonneg fun z _ => (hπ z).1) hπm0
    have hprod : ∏ b : ↥U, (spPi A Wf Vs c γ (v, s(a, b.1.1)) *
        ∑ z ∈ Zb b, spPi A Wf Vs c γ z) ≤ (πm * (πm * Λ)) ^ U.card := by
      rw [show U.card = (univ : Finset ↥U).card by simp, ← prod_const]
      exact prod_le_prod₀ (fun b _ => mul_nonneg (hπ _).1 (sum_nonneg fun z _ => (hπ z).1))
        fun b _ => hfac b
    have hconv : ∑ ω, pw (bernLaw (spPi A Wf Vs c γ)) ω *
        (if U ⊆ D1nb A Wf Vs ω v a then (1 : ℝ) else 0) =
        pProb (bernLaw (spPi A Wf Vs c γ)) (fun ω => U ⊆ D1nb A Wf Vs ω v a) := by
      unfold pProb pE
      refine sum_congr rfl fun ω _ => ?_
      by_cases h : U ⊆ D1nb A Wf Vs ω v a <;> simp [h]
    rw [hconv]
    exact (hmono.trans hpiv).trans hprod
  have ht := tail_rand (pw (bernLaw (spPi A Wf Vs c γ))) (pw_nonneg hP) (sum_pw hP)
    (fun ω => D1nb A Wf Vs ω v a) (mul_nonneg hπm0 (mul_nonneg hπm0 hΛ0)) le_rfl zero_le_one
    (by simp) (by positivity) hγt hpr
  refine le_trans (le_of_eq ?_) ht
  unfold pProb pE
  refine sum_congr rfl fun ω _ => ?_
  by_cases h : 2 * γt * max (πm * (πm * Λ) * (Fintype.card ↥(Wf v))) 1 ≤
    ((D1nb A Wf Vs ω v a).card : ℝ) <;> simp [h]

end KSSS.Sec9
