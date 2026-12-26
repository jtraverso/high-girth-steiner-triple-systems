/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchD
public import KSSS.Sec9B2X

/-!
# §9.3: `mcond_d2` for the concrete `𝓜* = MsOf`, `𝓜† = MdOf`

* `mdOf_extra`: every `T ∈ 𝓜†` has its edges in `G`, and its two crossing edges in `R` (B1);
* **`suppM_inst`**: the support facts `SuppM` of §9.3 for the concrete objects;
* `suppX_inst`: no edge of a triangle of `𝓜*` lies inside `U_{k+1}`;
* `a3_joint_inst`: the joint bound of A3 on the good event (the hypothesis `hG` of `d2_whp`);
* `mdOf_B4`: B4 for `MdOf`;
* **`mcond_conc`**: `mcond_d2` on the nested space of `b2_whp`, with `𝓜* = MsOf`, `𝓜† = MdOf`,
  `gd = Good ∧ ¬A3fail`; the remaining hypotheses are those of `b2_whp` and the numerical ones.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **B1 for `𝓜†`**: edges in `G`, crossing edges in `R`. -/
theorem mdOf_extra {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D Ms : Finset (Finset V)} (ω : Finset V → Bool) (c m : ℕ)
    (ωg : Fin m → Fin (Fintype.card V).factorial)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) :
    ∀ T ∈ MdOf U k g F G A (resR U k G ω) I D Ms c m ωg,
      tEdges T ⊆ G ∧ (tEdges T).erase (T \ U (k + 1)) ⊆ resR U k G ω := by
  classical
  intro T hT
  unfold MdOf MdS at hT
  by_cases hamb : GrAmb U k A (resR U k G ω) (leftE U k G Ms)
  · rw [if_pos hamb] at hT
    obtain ⟨hB1, -⟩ := mdag_B1 (g := g) (F := F) (B := I ∪ D ∪ Ms) hamb c m ωg
    obtain ⟨hTA, i, hi, hfT, hRT⟩ := hB1 T hT
    have hfL := fL_mem hi
    obtain ⟨hfL1, -⟩ := mem_sdiff.1 hfL
    obtain ⟨hfG, hfU⟩ := mem_filter.1 hfL1
    have hdiff := tri_diff_eq (hG _ hfG).1 hfU hfT hamb.2.1 hRT
    exact ⟨(hA T hTA).2, by rw [hdiff]; exact hRT⟩
  · rw [if_neg hamb] at hT; exact absurd hT (notMem_empty T)

/-- **The support facts of §9.3** for the concrete objects. -/
theorem suppM_inst {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D : Finset (Finset V)} {p q : ℝ} (ω : Finset V → Bool)
    {J : Finset (Finset (Finset V))} (hJ : ∀ 𝓔 ∈ J, 2 ≤ 𝓔.card) {L M : ℕ}
    (ωp : Fin L → Fin M) (τ c m : ℕ) (ωg : Fin m → Fin (Fintype.card V).factorial)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (h3 : ∀ T ∈ I ∪ D, T.card = 3) (hID : Disjoint I D)
    (hGID : Disjoint G (edgesOf (I ∪ D))) :
    SuppM U k G (resR U k G ω) (run J (AsOf U k G A p q ω) τ ωp).C
      (MdOf U k g F G A (resR U k G ω) I D (run J (AsOf U k G A p q ω) τ ωp).C c m ωg) := by
  obtain ⟨-, -, -, hMsAs, hMs, hMsd, hMd, hMdd⟩ :=
    supp_inst (EG := G) (g := g) (F := F) (p := p) (q := q) ω hJ ωp τ c m ωg hG hA h3 hID hGID
      subset_rfl
  have hx := mdOf_extra (g := g) (F := F) (I := I) (D := D)
    (Ms := (run J (AsOf U k G A p q ω) τ ωp).C) ω c m ωg hG hA
  refine ⟨fun T hT => ⟨(hMs T hT).1.1, ?_, (hMs T hT).2.2.2⟩, hMsd, fun T hT =>
    ⟨(hMd T hT).1, (hMd T hT).2.1, (hx T hT).1, (hMd T hT).2.2.2.1, (hMd T hT).2.2.2.2,
      (hx T hT).2⟩, hMdd⟩
  intro f hf
  have hTA := mem_filter.1 (regA_subset _ _ _ _ (hMsAs hT))
  exact (mem_Gstar.1 (hTA.2 hf)).1

/-- No edge of a triangle of `𝓜*` lies inside `U_{k+1}`. -/
theorem suppX_inst {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)} {p q : ℝ}
    (ω : Finset V → Bool) (J : Finset (Finset (Finset V))) {L M : ℕ} (ωp : Fin L → Fin M)
    (τ : ℕ) : ∀ T ∈ (run J (AsOf U k G A p q ω) τ ωp).C, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1) :=
  fun T hT f hf =>
    (mem_Gstar.1 ((mem_filter.1 (regA_subset _ _ _ _ (run_C_subset J _ ωp τ hT))).2 hf)).2.2

open Classical in
/-- **B4 for `𝓜† = MdOf`.** -/
theorem mdOf_B4 {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A R I D Ms : Finset (Finset V)} {c : ℕ} (hc : 0 < c) (m : ℕ) (S : Finset (Finset V)) :
    ∑ ω : Fin m → Fin (Fintype.card V).factorial, pw (unifP m (Fintype.card V).factorial) ω *
        (if S ⊆ MdOf U k g F G A R I D Ms c m ω then 1 else 0) ≤ (1 / (c : ℝ)) ^ S.card :=
  mdS_B4 hc m S

open Classical in
/-- **The joint bound of A3 on the good event** (the hypothesis `hG` of `d2_whp`). -/
theorem a3_joint_inst {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g T : ℕ}
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (G A : Θ → Finset (Finset V))
    (Jf : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → ℕ →
      Finset (Finset (Finset V)))
    (Good : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop)
    {p q r β β8 K8 α8 b a1 a2 η : ℝ}
    (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hGood : ∀ e x, ν x.1 ≠ 0 → Good e x →
      K8 * (GsOf U k (G x.1) x.2).card / (AsOf U k (G x.1) (A x.1) p q x.2).card ≤ a1 ∧
      0 ≤ K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ∧
      K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ≤ a2)
    (hfail : ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
        (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x) then 0 else 1) ≤ η)
    (hK8 : 0 ≤ K8) :
    ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ AsOf U k (G x.1) (A x.1) p q x.2, ∀ Es ⊆ Gstar U k (G x.1) (resR U k (G x.1) x.2),
        ∑ ω, pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
          (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω *
        (if Ds ⊆ MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ∧
          Disjoint Es (edgesOf (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2)
            (AsOf U k (G x.1) (A x.1) p q x.2) ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + 2 * h81 (Fintype.card V) (U k).card b α8 β8)
        then 0 else 1) ≤ η := by
  set E0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => GsOf U k (G x.1) x.2
  set A0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => AsOf U k (G x.1) (A x.1) p q x.2
  have hth : ∀ x, 0 ≤ resPi U k r x ∧ resPi U k r x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ pw (bernLaw (resPi U k r)) ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  refine le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun x _ => ?_) (PeB_nonneg hn hβ1 e)) hfail
  by_cases hx : ν x.1 = 0
  · rw [hx, zero_mul, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν0 x.1) (hP0 x.2))
  by_cases hg : Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (E0 x) (A0 x) (Jf e x)
  · rw [if_pos hg, if_pos]
    intro Ds hDs Es hEs
    obtain ⟨h1, h2, h3⟩ := hGood e x hx hg.1
    have hA3 := hg.2
    unfold A3fail at hA3
    rw [not_not] at hA3
    have hb := hA3 (Lp U k β8 (E0 x)) le_rfl Ds hDs Es hEs
    have hb1 : 0 ≤ K8 * ((E0 x).card : ℝ) / (A0 x).card := by positivity
    have hpp := pow_pair_le hb1 h1 h2 h3 Ds.card Es.card
    refine le_trans (le_of_eq ?_) (hb.trans (by linarith))
    unfold pProb pE MsOf
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    exact ite_congr' Iff.rfl
  · rw [if_neg hg]; split_ifs <;> norm_num

end KSSS.Sec9
