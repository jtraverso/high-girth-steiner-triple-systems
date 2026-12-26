/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CondW
public import KSSS.Sec9OutD
public import KSSS.Sec9OutA

/-!
# §9.4: conditioning the input and the output

The proof of Prop. 9.6 is run on the input conditioned on `S = IG2 ∧ IG3 ∧ IG4` (`Pr[S] ≥ 1 − ξ`). Here
the result is transferred to the original input. The extended space is a finite `Z` with a map
`π : Z → Θ` and a kernel `κ` (`Σ_{π z = θ} κ z = 1`), with weights `ν(π z) κ z` (`extW`); off `S` nothing is
done (`𝓜 = ∅`).

* `extW_marg`: the marginal of `extW ν` on `Θ` is `ν`;
* `extW_split`: `E_{ν ⊗ κ}[f; S] ≤ E_{ν|S ⊗ κ}[f]`;
* `CovOut`: every edge of `G` not inside `U_{k+1}` is covered by `𝓜`;
* **`iter_transfer`**: from strong well-distributedness of `(𝓘, 𝓓 ∪ 𝓜)` and a bound for the failure of
  `CovOut ∧ IG2 ∧ IG3 ∧ IG4` on the conditioned space, `Pr[¬CovOut] ≤ ξ + δ` and the updated data are
  iteration-good for stage `k + 1` when conditioned on `CovOut` (issue 63).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude KSSS.Process KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

section Ext

variable {Θ Z : Type*} [Fintype Θ] [Fintype Z] [DecidableEq Θ]

/-- The weights of the extended space. -/
def extW (ν : Θ → ℝ) (π : Z → Θ) (κ : Z → ℝ) (z : Z) : ℝ := ν (π z) * κ z

theorem extW_nonneg {ν : Θ → ℝ} (hν : ∀ θ, 0 ≤ ν θ) {π : Z → Θ} {κ : Z → ℝ} (hκ : ∀ z, 0 ≤ κ z)
    (z : Z) : 0 ≤ extW ν π κ z := mul_nonneg (hν _) (hκ z)

theorem extW_marg (ν : Θ → ℝ) {π : Z → Θ} {κ : Z → ℝ}
    (hκ1 : ∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), κ z = 1) (θ : Θ) :
    ∑ z ∈ univ.filter (fun z => π z = θ), extW ν π κ z = ν θ := by
  rw [sum_congr rfl fun z hz => (show extW ν π κ z = ν θ * κ z by
    unfold extW; rw [(mem_filter.1 hz).2]), ← mul_sum, hκ1, mul_one]

theorem extW_base (ν : Θ → ℝ) {π : Z → Θ} {κ : Z → ℝ}
    (hκ1 : ∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), κ z = 1) (f : Θ → ℝ) :
    ∑ z, extW ν π κ z * f (π z) = ∑ θ, ν θ * f θ := by
  rw [← sum_fiberwise univ π]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_congr rfl fun z hz => (show extW ν π κ z * f (π z) = extW ν π κ z * f θ by
    rw [(mem_filter.1 hz).2]), ← sum_mul, extW_marg ν hκ1]

open Classical in
/-- Restricting to `S` costs nothing compared with conditioning on `S`. -/
theorem extW_split {ν : Θ → ℝ} (hν : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) {π : Z → Θ} {κ : Z → ℝ}
    (hκ : ∀ z, 0 ≤ κ z) (S : Θ → Prop) (hZ : massW ν S ≠ 0) (f : Z → ℝ) (hf : ∀ z, 0 ≤ f z) :
    ∑ z, extW ν π κ z * (if S (π z) then f z else 0) ≤ ∑ z, extW (condW ν S) π κ z * f z := by
  have hm0 := massW_nonneg hν S
  have hm1 : massW ν S ≤ 1 := by
    rw [← hν1]; unfold massW
    exact sum_le_sum fun θ _ => mul_le_of_le_one_right (hν θ) (by split_ifs <;> norm_num)
  refine sum_le_sum fun z _ => ?_
  by_cases hS : S (π z)
  · rw [if_pos hS]
    unfold extW condW
    rw [if_pos hS]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ (hκ z)) (hf z)
    rw [le_div_iff₀ (lt_of_le_of_ne hm0 (Ne.symm hZ))]
    exact mul_le_of_le_one_right (hν _) hm1
  · rw [if_neg hS, mul_zero]
    exact mul_nonneg (extW_nonneg (condW_nonneg hν S) hκ z) (hf z)

end Ext

/-- Every edge of `G` not inside `U'` is covered by `𝓜`. -/
def CovOut (U' : Finset V) (G M : Finset (Finset V)) : Prop := ∀ e ∈ G, ¬ e ⊆ U' → e ∈ edgesOf M

open Classical in
/-- IG2 ∧ IG3 ∧ IG4 for stage `k`. -/
def IG234 (U : ℕ → Finset V) (ℓ g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (k : ℕ) (p q ξ : ℝ)
    (G A I D : Finset (Finset V)) : Prop :=
  IG2 g F I D ∧ IterTyp U k ℓ G A p q ξ 4 ∧ IG4 g F G A I D

/-- `IterTyp` is monotone in the error. -/
theorem IterTyp.mono {U : ℕ → Finset V} {k ℓ h : ℕ} {G A : Finset (Finset V)} {p q ξ ξ' : ℝ}
    (hT : IterTyp U k ℓ G A p q ξ h) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q) (hξ : ξ ≤ ξ') :
    IterTyp U k ℓ G A p q ξ' h := by
  refine ⟨fun i hi hil v hv => ⟨(hT.1 i hi hil v hv).1.trans ?_,
    (hT.1 i hi hil v hv).2.trans ?_⟩, fun i hi hil i' hi' Q hQ hV =>
      (hT.2 i hi hil i' hi' Q hQ hV).trans ?_⟩ <;>
  exact mul_le_mul_of_nonneg_right hξ (by positivity)

open Classical in
/-- **Transfer from the conditioned input to the input.** -/
theorem iter_transfer {Θ Z : Type*} [Fintype Θ] [Fintype Z] [DecidableEq Θ]
    {EG : Finset (Finset V)} {U : ℕ → Finset V} {ℓ g k : ℕ} {F : ℕ → Finset (Finset (Finset V))} {p q ξ ξ₁ δ C C₁ b b₁ : ℝ} {ν : Θ → ℝ}
    {G A I D : Θ → Finset (Finset V)} (hU : IsVortex U (k + 1)) (hm : 0 < (U (k + 1)).card)
    (hp0 : 0 ≤ p) (hC : 0 ≤ C) (hC₁ : 0 ≤ C₁) (hb : 0 ≤ b) (hb₁ : 0 ≤ b₁)
    (hin : IterGood EG U ℓ g F k p q ξ C b ν G A I D)
    {π : Z → Θ} {κ : Z → ℝ} (hκ : ∀ z, 0 ≤ κ z)
    (hκ1 : ∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), κ z = 1) (M : Z → Finset (Finset V))
    (hMA : ∀ z, ν (π z) ≠ 0 → IG234 U ℓ g F k p q ξ (G (π z)) (A (π z)) (I (π z)) (D (π z)) →
      M z ⊆ A (π z) ∧ ∀ T ∈ M z, ∀ T' ∈ M z, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hwd : StrongWD EG U (k + 1) p C₁ b₁
      (extW (condW ν (fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ))) π κ)
      (fun z => I (π z)) (fun z => D (π z) ∪ M z))
    (hfail : ∑ z, extW (condW ν (fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ))) π κ z *
      (if CovOut (U (k + 1)) (G (π z)) (M z) ∧ IG234 U ℓ g F (k + 1) p q ξ₁
        (updG (U (k + 1)) (G (π z)) (M z))
        (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
        (I (π z)) (D (π z) ∪ M z) then 0 else 1) ≤ δ)
    (hξδ : 2 * (ξ + δ) ≤ 1) (hξ₁ : 2 * (ξ + δ) ≤ ξ₁) :
    ∃ M' : Z → Finset (Finset V), (∀ z, ν (π z) ≠ 0 → M' z ⊆ A (π z)) ∧
      ∑ z, extW ν π κ z * (if CovOut (U (k + 1)) (G (π z)) (M' z) then 0 else 1) ≤ ξ + δ ∧
      IterGood EG U ℓ g F (k + 1) p q ξ₁ (2 * (C₁ + C)) (b₁ + b)
        (condW (extW ν π κ) (fun z => CovOut (U (k + 1)) (G (π z)) (M' z)))
        (fun z => updG (U (k + 1)) (G (π z)) (M' z))
        (fun z => updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M' z)))
        (fun z => I (π z)) (fun z => D (π z) ∪ M' z) := by
  obtain ⟨hν0, hν1, hamb, hEven, hWD, hIG⟩ := hin
  set S : Θ → Prop := fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ) with hS
  -- the mass of `S`
  have hSf : ∑ θ, ν θ * (if S θ then 0 else 1) ≤ ξ := by
    refine le_trans (le_of_eq (sum_congr rfl fun θ _ => ?_)) hIG
    exact congrArg (ν θ * ·) (if_congr Iff.rfl rfl rfl)
  have hmass: 1 - ξ ≤ massW ν S := by
    have h1 : massW ν S + ∑ θ, ν θ * (if S θ then 0 else 1) = 1 := by
      unfold massW
      rw [← sum_add_distrib]
      refine Eq.trans ?_ hν1
      refine sum_congr rfl fun θ _ => ?_
      split_ifs <;> ring
    linarith
  have hδ0 : 0 ≤ δ := le_trans (sum_nonneg fun z _ => mul_nonneg
    (extW_nonneg (condW_nonneg hν0 S) hκ z) (by split_ifs <;> norm_num)) hfail
  have hξ0 : 0 ≤ ξ := le_trans (sum_nonneg fun θ _ => mul_nonneg (hν0 θ)
    (by split_ifs <;> norm_num)) hSf
  have hZ : massW ν S ≠ 0 := by
    intro h0; rw [h0] at hmass; linarith
  set M' : Z → Finset (Finset V) := fun z => if S (π z) then M z else ∅ with hM'
  have hM'pos : ∀ z, S (π z) → M' z = M z := fun z h => if_pos h
  have hM'neg : ∀ z, ¬ S (π z) → M' z = ∅ := fun z h => if_neg h
  have hν'0 := extW_nonneg (π := π) hν0 hκ
  have hν'1 : ∑ z, extW ν π κ z = 1 := by
    have := extW_base ν hκ1 (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, hν1]
  have hne : ∀ z, extW ν π κ z ≠ 0 → ν (π z) ≠ 0 := fun z h h0 => h (by
    unfold extW; rw [h0, zero_mul])
  have hsubA : ∀ z, ν (π z) ≠ 0 → M' z ⊆ A (π z) := by
    intro z hz
    by_cases h : S (π z)
    · rw [hM'pos z h]; exact (hMA z hz h).1
    · rw [hM'neg z h]; exact empty_subset _
  have hdisj : ∀ z, ν (π z) ≠ 0 → ∀ T ∈ M' z, ∀ T' ∈ M' z, T ≠ T' →
      Disjoint (tEdges T) (tEdges T') := by
    intro z hz
    by_cases h : S (π z)
    · rw [hM'pos z h]; exact (hMA z hz h).2
    · rw [hM'neg z h]; exact fun T hT => absurd hT (notMem_empty T)
  -- transfer of a failure bound
  have htrans : ∀ P : Z → Prop, (∀ z, S (π z) → P z → ¬ (CovOut (U (k + 1)) (G (π z)) (M z) ∧
        IG234 U ℓ g F (k + 1) p q ξ₁ (updG (U (k + 1)) (G (π z)) (M z))
        (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
        (I (π z)) (D (π z) ∪ M z))) →
      ∑ z, extW ν π κ z * (if P z then 1 else 0) ≤ ξ + δ := by
    intro P hP
    have h1 := extW_split (π := π) (κ := κ) hν0 hν1 hκ S hZ
      (fun z => if CovOut (U (k + 1)) (G (π z)) (M z) ∧ IG234 U ℓ g F (k + 1) p q ξ₁
        (updG (U (k + 1)) (G (π z)) (M z))
        (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
        (I (π z)) (D (π z) ∪ M z) then 0 else 1) (fun z => by split_ifs <;> norm_num)
    have h2 := extW_base ν hκ1 (fun θ => if S θ then (0 : ℝ) else 1)
    calc ∑ z, extW ν π κ z * (if P z then 1 else 0)
        ≤ ∑ z, (extW ν π κ z * (if S (π z) then (0 : ℝ) else 1) +
          extW ν π κ z * (if S (π z) then (if CovOut (U (k + 1)) (G (π z)) (M z) ∧
            IG234 U ℓ g F (k + 1) p q ξ₁ (updG (U (k + 1)) (G (π z)) (M z))
            (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
            (I (π z)) (D (π z) ∪ M z) then 0 else 1) else 0)) := by
          refine sum_le_sum fun z _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hν'0 z)
          by_cases hSz : S (π z)
          · rw [if_pos hSz, if_pos hSz, zero_add]
            by_cases hPz : P z
            · rw [if_pos hPz, if_neg (hP z hSz hPz)]
            · rw [if_neg hPz]; split_ifs <;> norm_num
          · rw [if_neg hSz, if_neg hSz, add_zero]; split_ifs <;> norm_num
      _ ≤ ξ + δ := by
          rw [sum_add_distrib, h2]
          exact add_le_add hSf (h1.trans hfail)
  refine ⟨M', hsubA, ?_, ?_⟩
  · refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (htrans
      (fun z => ¬ CovOut (U (k + 1)) (G (π z)) (M' z)) fun z hz hP hc => hP (by
        rw [hM'pos z hz]; exact hc.1))
    congr 1
    by_cases hc : CovOut (U (k + 1)) (G (π z)) (M' z)
    · rw [if_pos hc, if_neg (not_not.2 hc)]
    · rw [if_neg hc, if_pos hc]
  -- the mass of the success event
  have hcov : ∑ z, extW ν π κ z * (if CovOut (U (k + 1)) (G (π z)) (M' z) then 0 else 1) ≤
      ξ + δ := by
    refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) (htrans
      (fun z => ¬ CovOut (U (k + 1)) (G (π z)) (M' z)) fun z hz hP hc => hP (by
        rw [hM'pos z hz]; exact hc.1))
    congr 1
    by_cases hc : CovOut (U (k + 1)) (G (π z)) (M' z)
    · rw [if_pos hc, if_neg (not_not.2 hc)]
    · rw [if_neg hc, if_pos hc]
  have hZ' : 1 / 2 ≤ massW (extW ν π κ) (fun z => CovOut (U (k + 1)) (G (π z)) (M' z)) := by
    have h1 : massW (extW ν π κ) (fun z => CovOut (U (k + 1)) (G (π z)) (M' z)) +
        ∑ z, extW ν π κ z * (if CovOut (U (k + 1)) (G (π z)) (M' z) then 0 else 1) = 1 := by
      unfold massW
      rw [← sum_add_distrib]
      refine Eq.trans ?_ hν'1
      refine sum_congr rfl fun z _ => ?_
      split_ifs <;> ring
    linarith
  -- strong well-distributedness on the extended space
  have hWD' : StrongWD EG U (k + 1) p (C₁ + C) (b₁ + b) (extW ν π κ) (fun z => I (π z))
      (fun z => D (π z) ∪ M' z) := by
    intro Is Ds Es hI hD hID hE hED
    set t := Is.card + Ds.card + Es.card with ht
    by_cases ht0 : t = 0
    · have hIs : Is = ∅ := card_eq_zero.1 (by omega)
      have hDs : Ds = ∅ := card_eq_zero.1 (by omega)
      have hEs : Es = ∅ := card_eq_zero.1 (by omega)
      subst hIs hDs hEs
      simp only [empty_subset, disjoint_empty_left, and_self, if_true, mul_one, card_empty,
        pow_zero, prod_empty, inv_one]
      rw [hν'1, ht0, pow_zero]
      linarith
    have h1 := hwd Is Ds Es hI hD hID hE hED
    have h2 := hWD.2 Is Ds Es hI hD hID hE hED
    set X₁ := p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U (k + 1) T)
      with hX₁
    set X₀ := p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T)
      with hX₀
    have hX : X₀ ≤ X₁ := by
      refine mul_le_mul_of_nonneg_left (prod_le_prod₀ (fun T _ => mul_nonneg hp0 (lamU_nonneg T))
        fun T _ => mul_le_mul_of_nonneg_left (lam_le_lamU hU hm T) hp0) (by positivity)
    have hX0 : 0 ≤ X₀ := by
      have : 0 ≤ ∏ T ∈ Ds, (p * lamU U k T) := prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
      positivity
    have hs1 := extW_split (π := π) (κ := κ) hν0 hν1 hκ S hZ
      (fun z => if Is ⊆ I (π z) ∧ Ds ⊆ D (π z) ∪ M z ∧ Disjoint Es (edgesOf (I (π z))) then 1 else 0)
      (fun z => by split_ifs <;> norm_num)
    have hs2 := extW_base ν hκ1
      (fun θ => if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then (1 : ℝ) else 0)
    calc ∑ z, extW ν π κ z * (if Is ⊆ I (π z) ∧ Ds ⊆ D (π z) ∪ M' z ∧
          Disjoint Es (edgesOf (I (π z))) then 1 else 0)
        ≤ ∑ z, (extW ν π κ z * (if S (π z) then (if Is ⊆ I (π z) ∧ Ds ⊆ D (π z) ∪ M z ∧
            Disjoint Es (edgesOf (I (π z))) then 1 else 0) else 0) +
          extW ν π κ z * (if Is ⊆ I (π z) ∧ Ds ⊆ D (π z) ∧ Disjoint Es (edgesOf (I (π z)))
            then (1 : ℝ) else 0)) := by
          refine sum_le_sum fun z _ => ?_
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hν'0 z)
          by_cases hSz : S (π z)
          · rw [if_pos hSz, hM'pos z hSz]
            refine le_add_of_nonneg_right ?_
            split_ifs <;> norm_num
          · rw [if_neg hSz, hM'neg z hSz, union_empty, zero_add]
      _ ≤ C₁ ^ t * (X₁ + b₁) + C ^ t * (X₀ + b) := by
          rw [sum_add_distrib, hs2]
          exact add_le_add (hs1.trans h1) h2
      _ ≤ C₁ ^ t * (X₁ + (b₁ + b)) + C ^ t * (X₁ + (b₁ + b)) :=
          add_le_add (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hC₁ _))
            (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hC _))
      _ = (C₁ ^ t + C ^ t) * (X₁ + (b₁ + b)) := by ring
      _ ≤ (C₁ + C) ^ t * (X₁ + (b₁ + b)) :=
          mul_le_mul_of_nonneg_right (pow_add_pow_le hC₁ hC ht0) (by linarith)
  refine iterGood_cond hν'0 hZ' (fun z hc hz => ?_)
    ⟨fun z hz => (sdiff_subset.trans (filter_subset _ _)).trans (hWD.1 _ (hne z hz)), hWD'⟩
    (by linarith) ?_
  · obtain ⟨hG1, hA1, hID3⟩ := hamb (π z) (hne z hz)
    have hM3 : ∀ T ∈ M' z, T.card = 3 ∧ tEdges T ⊆ G (π z) := fun T hT =>
      hA1 T (hsubA z (hne z hz) hT)
    exact ⟨amb_upd (fun e he => (hG1 e he).1) (fun T hT => (hA1 T hT).1) hID3
        (fun T hT => (hM3 T hT).1),
      evenDeg_upd (fun e he => (hG1 e he).1) (hEven _ (hne z hz)) hM3 (hdisj z (hne z hz)) hc⟩
  · refine le_trans (le_of_eq (sum_congr rfl fun z _ => ?_)) ((htrans
      (fun z => ¬ IG234 U ℓ g F (k + 1) p q ξ₁ (updG (U (k + 1)) (G (π z)) (M' z))
        (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M' z)))
        (I (π z)) (D (π z) ∪ M' z)) fun z hz hP hc => hP (by
          rw [hM'pos z hz]; exact hc.2)).trans (by linarith))
    congr 1
    by_cases hc : IG234 U ℓ g F (k + 1) p q ξ₁ (updG (U (k + 1)) (G (π z)) (M' z))
        (updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M' z)))
        (I (π z)) (D (π z) ∪ M' z)
    · rw [if_neg (not_not.2 hc)]; exact if_pos hc
    · rw [if_pos hc]; exact if_neg hc

end KSSS.Sec9
