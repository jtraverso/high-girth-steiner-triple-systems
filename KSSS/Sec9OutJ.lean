/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutI

/-!
# §9: the iteration step from the numerical hypotheses

**`step_num`**: for an iteration-good input and parameters satisfying `RegN`, if property A3 holds with
failure probability `η` on the input conditioned on IG2–IG4 (stages A–C), then the iteration step exists on an
extension of the probability space (`b2_whp`, `typ_whp`, `mcond_conc`, `step_abs`, `iter_transfer`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

universe u v

open Classical in
theorem massW_ge {Θ : Type*} [Fintype Θ] {ν : Θ → ℝ} (hν1 : ∑ θ, ν θ = 1) {S : Θ → Prop} {ξ : ℝ}
    (h : ∑ θ, ν θ * (if S θ then 0 else 1) ≤ ξ) : 1 - ξ ≤ massW ν S := by
  have h1 : massW ν S + ∑ θ, ν θ * (if S θ then 0 else 1) = 1 := by
    unfold massW
    rw [← sum_add_distrib]
    refine Eq.trans ?_ hν1
    refine sum_congr rfl fun θ _ => ?_
    split_ifs <;> ring
  linarith

open Classical in
set_option maxHeartbeats 3200000 in
/-- **The iteration step from the numerical hypotheses.** -/
theorem step_num {V : Type u} [Fintype V] [DecidableEq V] {Θ : Type v} [Fintype Θ]
    {EG : Finset (Finset V)} {U : ℕ → Finset V} {k ℓ g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} (ν : Θ → ℝ) (G A I D : Θ → Finset (Finset V))
    {p q ξ ξ' ξ₁ δ r β β8 K8 α8 C b η y γs γ ξ5 ε s0 t pb ag Q Wm a1 a2 K εe C84 : ℝ}
    {c w0 s n5 : ℕ}
    (hU : IsVortex U ℓ) (hk : k < ℓ) (hUpos : 1 ≤ (U ℓ).card) (hC : 0 ≤ C)
    (hws : ∀ i ≤ ℓ, ∀ j ∈ Icc 4 g, IsWellSpread U i j y (((U i).card : ℝ) ^ β) (F j))
    (hin : IterGood EG U ℓ g F k p q ξ C b ν G A I D)
    (hR : RegN U k ℓ g p q ξ ξ' ξ₁ δ r β β8 K8 (2 * C) b
      (2 * h81 (Fintype.card V) (U k).card b α8 β8) η y γs γ ξ5 ε s0 t pb ag Q Wm a1 a2 c w0 s n5)
    (hsl : SlackB g K β εe C84 ((U k).card : ℝ) p q)
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n5 ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ5 →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ5 * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hA3 : ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      condW ν (fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ)) x.1 *
        pw (bernLaw (resPi U k r)) x.2 *
      (if GoodAB U k ℓ g F p q ξ K εe β (g - 3) (G x.1) (A x.1) (I x.1) (D x.1) x.2 e ∧
        ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2)
          (JfC U k g F G A I D p q e x) then 0 else 1) ≤ η) :
    ∃ (Z : Type (max u v)) (_ : Fintype Z) (ν' : Z → ℝ) (π : Z → Θ) (M : Z → Finset (Finset V)),
      (∀ z, 0 ≤ ν' z) ∧ (∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), ν' z = ν θ) ∧
      (∀ z, ν (π z) ≠ 0 → M z ⊆ A (π z)) ∧
      ∑ z, ν' z * (if CovOut (U (k + 1)) (G (π z)) (M z) then 0 else 1) ≤ ξ₁ ∧
      IterGood EG U ℓ g F (k + 1) p q ξ₁ (2 * (Co (2 * C) Q + C))
        ((b + 2 * h81 (Fintype.card V) (U k).card b α8 β8 +
          b * (2 * h81 (Fintype.card V) (U k).card b α8 β8) + η) + b)
        (condW ν' (fun z => CovOut (U (k + 1)) (G (π z)) (M z)))
        (fun z => updG (U (k + 1)) (G (π z)) (M z))
        (fun z => updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
        (fun z => I (π z)) (fun z => D (π z) ∪ M z) := by
  obtain ⟨hν0, hν1, hamb, hEven, hWD, hIG⟩ := id hin
  set S : Θ → Prop := fun θ => IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ) with hS
  set νc : Θ → ℝ := condW ν S with hνc
  set h9 : ℝ := 2 * h81 (Fintype.card V) (U k).card b α8 β8 with hh9
  have hSf : ∑ θ, ν θ * (if S θ then 0 else 1) ≤ ξ := by
    refine le_trans (le_of_eq (sum_congr rfl fun θ _ => ?_)) hIG
    exact congrArg (ν θ * ·) (if_congr Iff.rfl rfl rfl)
  have hmass: 1 / 2 ≤ massW ν S := by linarith [massW_ge hν1 hSf, hR.hξ8]
  have hZ0 : massW ν S ≠ 0 := by intro h0; rw [h0] at hmass; norm_num at hmass
  have hνc0 := condW_nonneg hν0 S
  have hνc1 : ∑ θ, νc θ = 1 := condW_sum S hZ0
  have hνcne : ∀ θ, νc θ ≠ 0 → S θ ∧ ν θ ≠ 0 := fun θ h => condW_ne h
  have hWDc : GWD EG U k p (2 * C) b νc G I D := GWD.cond hWD hν0 hmass hR.hb
  have hUk1 : IsVortex U (k + 1) := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hUsub : U (k + 1) ⊆ U k := hU.2 k hk
  have hpos : ∀ i ≤ ℓ, 1 ≤ (U i).card := fun i hi => hUpos.trans (card_le_card (hU.anti hi le_rfl))
  have hn1 : 1 ≤ (U k).card := hpos k hk.le
  have hN1 : 1 ≤ Fintype.card V := hn1.trans (card_le_univ _)
  have hr0 := hR.hr.le
  have hp0 := hR.hp.le
  have hq0 := hR.hq.le
  have hpq0 : 0 < p * q := mul_pos hR.hp hR.hq
  have hF : ∀ j ∈ Icc 4 g, ∀ S ∈ F j, S.card + 2 = j := fun j hj S hS =>
    ((hws k hk.le j hj).1 S hS).1
  -- the ambient facts at the good outcomes
  have hab : ∀ θ, S θ → ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ T ∈ A θ, T.card = 3 ∧ tEdges T ⊆ G θ) ∧ (∀ T ∈ I θ ∪ D θ, T.card = 3) ∧
      Disjoint (I θ) (D θ) ∧ Disjoint (G θ) (edgesOf (I θ ∪ D θ)) := fun θ hSθ hθ =>
    ⟨(hamb θ hθ).1, (hamb θ hθ).2.1, (hamb θ hθ).2.2, hSθ.1.1, hSθ.2.2.1⟩
  have hambc : ∀ θ, νc θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ T ∈ A θ, T.card = 3 ∧ tEdges T ⊆ G θ) ∧ (∀ T ∈ I θ ∪ D θ, T.card = 3) ∧
      Disjoint (I θ) (D θ) ∧ Disjoint (G θ) (edgesOf (I θ ∪ D θ)) := fun θ h =>
    hab θ (hνcne θ h).1 (hνcne θ h).2
  have hIG4c : ∀ θ, νc θ ≠ 0 → ∀ t ∈ A θ, AvoidsF g F (insert t (I θ ∪ D θ)) := fun θ h =>
    (hνcne θ h).1.2.2.2
  -- the concrete objects
  set mg : ℕ := Fintype.card (Finset V) with hmg
  set Good : (Fin (g - 3) → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop :=
    fun e x => GoodAB U k ℓ g F p q ξ K εe β (g - 3) (G x.1) (A x.1) (I x.1) (D x.1) x.2 e with hGood
  set Jf := JfC U k g F G A I D p q with hJf
  have hJ2 : ∀ e x, ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jf e x), 2 ≤ 𝓔.card := fun e x =>
    Jout_two_le g F _ _ e
  have hGd : ∀ e x, νc x.1 ≠ 0 → Good e x →
      K8 * (GsOf U k (G x.1) x.2).card / (AsOf U k (G x.1) (A x.1) p q x.2).card ≤ a1 ∧
      0 ≤ K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ∧
      K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ≤ a2 := by
    intro e x hx hg
    obtain ⟨hG1, hA1, -⟩ := hambc x.1 hx
    obtain ⟨h1, h2, h3⟩ := good_A3_bounds x.2 e hk hUsub hG1 hA1 hR.hξ0 hR.hξ8 hR.hU1 hR.hq hR.hβ1
      hsl hR.hK8 hR.h12 hg
    exact ⟨h1.trans hR.ha1, h2, h3.trans hR.ha2⟩
  -- the derived numerical facts
  have hKc1 : 1 ≤ Kc (2 * C) Q := by
    have h1 : 1 ≤ max (2 * C) 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
    have h2 := hR.hQ
    unfold Kc; nlinarith only [h1, h2]
  have hKCo : Kc (2 * C) Q ≤ Co (2 * C) Q := by
    have h1 : Kc (2 * C) Q ≤ Kc (2 * C) Q ^ 3 := le_self_pow₀ hKc1 (by norm_num)
    have h2 := hR.hQ
    unfold Co; nlinarith only [h1, h2, hKc1]
  have hβ9 : 0 ≤ b + h9 + b * h9 + η := by
    have := hR.hb; have := hR.hh90; have := hR.hη; positivity
  have hbK : ∀ m ≤ 6 * g * s, (2 * (4 * max (2 * C) 1 ^ 3 * Q)) ^ m * (b + h9 + b * h9 + η) ≤
      ε ^ m := by
    intro m hm
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ?_ ?_ m) hβ9).trans (hR.hbε m hm)
    · have : 0 ≤ Kc (2 * C) Q := by linarith
      unfold Kc at this; linarith
    · have h1 : 4 * max (2 * C) 1 ^ 3 * Q ≤ Co (2 * C) Q := hKCo
      linarith only [h1]
  have hεgen : ∀ (X a : ℕ), X ≤ 4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 → a ≤ 6 * g →
      ε * (X : ℝ) ^ a ≤ 1 := by
    intro X a hX ha
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hR.hε0) hR.hεW
    calc (X : ℝ) ^ a ≤ ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ a :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hX) _
      _ ≤ _ := pow_le_pow_right₀ (by exact_mod_cast (by omega :
          1 ≤ 4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1)) ha
  have hεN : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1 := by
    have h1 : Fintype.card V ≤ Fintype.card V ^ 2 := by nlinarith
    have := hεgen (Fintype.card V + 1) 1 (by omega) (by have := hR.hg; omega)
    simpa using this
  have hjg : ∀ j ∈ Icc 4 g, 4 ≤ j ∧ j ≤ g := fun j hj => mem_Icc.1 hj
  have hwsk : ∀ j ∈ Icc 4 g, IsWellSpread U k j y (((U k).card : ℝ) ^ β) (F j) := hws k hk.le
  have hzk : 0 ≤ ((U k).card : ℝ) ^ β := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hy0 : 0 ≤ y := by linarith [hR.hy]
  have hthA : 0 ≤ thA U k γs r a2 := by
    have := hR.hγs
    have h1 : (0 : ℝ) ≤ max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 :=
      zero_le_one.trans (le_max_right _ _)
    unfold thA; positivity
  -- B2
  have hB2 := b2_whp (U := U) (k := k) (g := g) (F := F) νc hνc0 hνc1 G A I D Jf Good (p := p) (q := q)
    (r := r) (β := β) (β8 := β8) (K8 := K8) (α8 := α8) (Cw := 2 * C) (b := b) (a1 := a1) (a2 := a2)
    (η := η) (Q := Q) (y := y) (z := ((U k).card : ℝ) ^ β) (ε := ε) (γ := γs) (s0 := s0)
    (c0 := r ^ 2 * s0 / 2) (c := c) (s := s) mg hUk1 hn1 hR.hβ1 hr0 hR.hr1 hambc hIG4c
    (fun e x ω hx => avoidsF_MsOf x.2 e hF (hνcne x.1 hx).1.1.2.2 (hIG4c x.1 hx) ω)
    (fun θ _ => card_le_univ _)
    (fun θ hθ f hf hfU => by
      have hT := (hνcne θ hθ).1.2.1
      have hf2 := ((hambc θ hθ).1 f hf).1
      have hv : vset ({f} : Finset (Finset V)) = f := by unfold vset; rw [singleton_biUnion]; rfl
      have h := hT.2 k le_rfl hk (k + 1) (by simp) {f} (by
        intro e he; rw [mem_singleton.1 he]
        refine mem_filter.2 ⟨hf, hfU.trans sdiff_subset, fun hc => ?_⟩
        obtain ⟨x, hx⟩ := card_pos.1 (show 0 < f.card by omega)
        exact (mem_sdiff.1 (hfU hx)).2 (hc hx)) (by rw [hv, hf2]; norm_num)
      rw [hv, hf2, card_singleton, pow_one, abs_le] at h
      have := hR.hs0
      linarith [h.1])
    hWDc hJ2 hGd hA3 hR.hη hR.hK8 hR.hc hp0 hR.hp1 hR.hCw hR.hb hR.ha10 hR.ha11 hR.ha20 hR.ha21
    hR.hQ hR.hqa hR.hqb hy0 hzk hwsk hR.hyz hR.hε0 hR.hε1
    (fun j hj => hεgen _ j (by omega) (by have := hjg j hj; omega)) hεN hR.hh
    (fun j hj m' hm' => hbK m' (hm'.trans (Nat.mul_le_mul_right _ (by have := hjg j hj; omega))))
    hR.hγs le_rfl hR.hcc
  -- the typicality event
  have hTy := typ_whp (U := U) (k := k) (g := g) νc hνc0 hνc1 G A Jf Good (p := p) (q := q)
    (r := r) (β := β) (β8 := β8) (K8 := K8) (b := b) (α8 := α8) (a2 := a2) (η := η) (ε := ε)
    (γ := γs) (t := t) (s := s) mg (U k \ U (k + 1)) subset_rfl hn1 hR.hβ1 hr0 hR.hr1 hR.ht
    (fun θ hθ => ⟨(hambc θ hθ).1, fun T hT => ((hambc θ hθ).2.1 T hT).2⟩)
    (fun e x hx hg => (hGd e x hx hg).2) hA3 hR.ha20 hR.ha21 hR.hε0 hR.hε1 hεN hR.hh hR.hγs
  -- the matching conditions
  have hMC := mcond_conc (U := U) (k := k) (ℓ := ℓ) (h := 4) (g := g) (F := F) νc hνc0 hνc1 G A I D
    Jf Good h54 hR.hγ0 hR.hγ1 hR.hξ5 (p := p) (q := q) (r := r) (ξ := ξ) (t := t)
    (thrU := thU U k γs a2) (thrA := thA U k γs r a2) (γt := γs) (β := β) (β8 := β8) (K8 := K8)
    (α8 := α8) (Cw := 2 * C) (b := b) (a1 := a1) (a2 := a2) (η := η) (Q := Q) (pb := pb) (ag := ag)
    (y := y) (z := ((U k).card : ℝ) ^ β) (ε := ε) (r' := r) (Wm := Wm) (c := c) (w0 := w0) (s := s)
    mg hn1 hR.hβ1 hambc (fun θ hθ => hEven θ (hνcne θ hθ).2) hIG4c hJ2 hGd hA3 hR.hK8 hR.hc
    (fun e x _ hg => hg.1.2.1) hk (by norm_num) hWDc hp0 hR.hp1 hq0 hR.hq1 hr0 hR.hr1 hR.hξ0 hpq0
    hthA hR.hγs hR.hw0n hR.hw0w hR.hw01 hR.hpq hR.he hR.hWm hR.hd hR.hsp1 hR.hCw hR.hb hR.ha10
    hR.ha11 hR.ha20 hR.ha21 le_rfl hR.ha2r hR.hQ hR.hqa hR.hqb hR.hpb hR.hpb1 hR.hpbM hUk1 hUsub
    (hpos (k + 1) hk) hR.hr hR.hr1 hR.hp hR.hag hR.hy hzk hwsk hR.hzw hR.hra hR.hpa hR.hε0
    (fun j hj => hεgen _ (6 * j) le_rfl (by have := hjg j hj; omega))
    (fun j hj m' hm' => hbK m' (hm'.trans (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (hjg j hj).2))))
  have hMC' := le_trans hMC (add_le_add (add_le_add (add_le_add (add_le_add hTy hB2) le_rfl) le_rfl)
    le_rfl)
  -- the output on the extended space
  have hpmfp : ∀ x : Θ × (Finset V → Bool), IsPMF (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
      (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) :=
    fun x => isPMF_unifP (Nat.factorial_pos _)
  have hpmfg : IsPMF (unifP mg (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hc0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hc1 : 1 / (c : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hR.hc)]; exact_mod_cast hR.hc
  have hsupp : ∀ (e : Fin (g - 3) → Finset (Finset V) → Bool) (x : Θ × (Finset V → Bool))
      (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
        Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial)
      (ω' : Fin mg → Fin (Fintype.card V).factorial), S x.1 → ν x.1 ≠ 0 →
      SuppM U k (G x.1) (resR U k (G x.1) x.2)
        (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
        (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c mg ω') ∧
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2)
        (Gstar U k (G x.1) (resR U k (G x.1) x.2)) (AsOf U k (G x.1) (A x.1) p q x.2)
        (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
        (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c mg ω') ∧
      MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ⊆ A x.1 ∧
      MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c mg ω' ⊆ A x.1 ∧
      AvoidsF g F (I x.1 ∪ D x.1 ∪
        MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ∪
        MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c mg ω') := by
    intro e x ω ω' hSx hx
    obtain ⟨hG1, hA1, h31, hID, hGID⟩ := hab x.1 hSx hx
    refine ⟨suppM_inst x.2 (hJ2 e x) ω _ c mg ω' hG1 hA1 h31 hID hGID,
      supp_inst x.2 (hJ2 e x) ω _ c mg ω' hG1 hA1 h31 hID hGID (hWD.1 x.1 hx), fun T hT => ?_,
      mdOf_subA c mg ω', mdOf_avoids c mg ω'
        (avoidsF_MsOf x.2 e hF hSx.1.2.2 hSx.2.2.2 ω)⟩
    exact (mem_filter.1 (regA_subset _ _ _ _ (run_C_subset _ _ ω _ hT))).1
  have hstep := step_abs (Ωp := fun x => Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
      Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial)
    (PeB U k β (T := g - 3)) (PeB_nonneg hn1 hR.hβ1) (sum_PeB hn1 hR.hβ1 (g - 3)) νc hνc0 hνc1
    (fun x ω => pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
      (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
    (fun x ω => pw_nonneg (hpmfp x) ω) (fun x => sum_pw (hpmfp x))
    (pw (unifP mg (Fintype.card V).factorial)) (pw_nonneg hpmfg) (sum_pw hpmfg)
    (U := U) (k := k) (ℓ := ℓ) (g := g) G A I D (fun x => AsOf U k (G x.1) (A x.1) p q x.2)
    (fun e x ω => MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
    (fun e x ω ω' => MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
      (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω) c mg ω')
    (fun e x => Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
      (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x)) F
    (p := p) (q := q) (r := r) (r' := r) (ξ := ξ) (ξ' := ξ') (t := t) (thrU := thU U k γs a2)
    (thrA := thA U k γs r a2) (Cw := 2 * C) (b := b) (a1 := a1) (a2 := a2) (c' := 1 / (c : ℝ))
    (h9 := h9) (η := η) (Q := Q) (pb := pb) (y := y) (ε := ε) (γ := γ) (γs := γs)
    (d := dDel U k g γs r a2 p q γ (2 * C) Q y Wm w0) (zz := fun i => ((U i).card : ℝ) ^ β)
    (w0 := w0) (s := s) hU hk hUpos
    (fun θ hθ => ⟨(hambc θ hθ).1, (hambc θ hθ).2.1, (hνcne θ hθ).1⟩)
    (fun e x ω ω' hx => hsupp e x ω ω' (hνcne x.1 hx).1 (hνcne x.1 hx).2)
    (fun e x ω _ => suppX_inst x.2 _ ω _) hWDc
    (a3_joint_inst νc hνc0 G A Jf Good hn1 hR.hβ1 hr0 hR.hr1 hGd hA3 hR.hK8)
    (fun e x ω S => mdOf_B4 hR.hc mg S)
    hp0 hR.hp1 hq0 hR.hq1 hr0 hR.hr1 hpq0 hthA hR.hγ1 hR.hγs hR.hw01 hR.hCw hR.hb hR.hh90
    hR.ha10 hR.ha11 hR.ha20 hR.ha21 hc0 hc1 le_rfl hR.ha2r hR.hQ hR.hqa hR.hqb hR.hpb hR.hpb1 hR.hqc
    hR.hy (fun i => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (fun i _ hil j hj => hws i hil.le j hj) hR.hyz2 hR.hε0
    (fun j hj => hεgen _ (4 + j) (by omega) (by have := hjg j hj; omega))
    (fun j hj m' hm' => hR.hbε m' (hm'.trans (Nat.mul_le_mul_right _
      (by have := hjg j hj; omega)))) hR.hξ' hR.hthr1 hR.hthr2 hTy hB2 hMC'
  obtain ⟨hWDo, hfail⟩ := hstep
  -- the total failure probability
  have hT0 : ∀ j : ℕ, 0 ≤ 2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γs ^ s := fun j => by
    have := hR.hγs; positivity
  have hsumle : ∀ f : ℕ → ℕ, (∀ j ∈ Icc 4 g, 1 ≤ f j ∧ f j ≤ 6 * j) →
      ∑ j ∈ Icc 4 g, 2 * ((f j * s : ℕ) : ℝ) ^ (f j * s) / γs ^ s ≤ tailS g s γs := by
    intro f hf
    refine sum_le_sum fun j hj => ?_
    have := tail_term_le hR.hs1 hR.hγs (hf j hj).2 (hf j hj).1
    rw [mul_div_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hS1 : (s : ℝ) ^ s / γs ^ s ≤ tailS g s γs := by
    have h4 : (4 : ℕ) ∈ Icc 4 g := mem_Icc.2 ⟨le_rfl, hR.hg⟩
    have h1 := tail_term_le (a := 1) (b := 6 * 4) hR.hs1 hR.hγs (by norm_num) le_rfl
    rw [one_mul] at h1
    have h2 := single_le_sum (f := fun j => 2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γs ^ s)
      (fun j _ => hT0 j) h4
    have h3 : ((6 * 4 * s : ℕ) : ℝ) ^ (6 * 4 * s) / γs ^ s ≤
        2 * ((6 * 4 * s : ℕ) : ℝ) ^ (6 * 4 * s) / γs ^ s := by
      have := hR.hγs
      rw [mul_div_assoc]
      have : 0 ≤ ((6 * 4 * s : ℕ) : ℝ) ^ (6 * 4 * s) / γs ^ s := by positivity
      linarith
    exact h1.trans (h3.trans h2)
  have hNr : (1 : ℝ) ≤ Fintype.card V := by exact_mod_cast hN1
  have hδf := total_fail (N := Fintype.card V) (nk := (U k \ U (k + 1)).card)
    (m := (U (k + 1)).card) (pr := (PairsIn U k).card) (qs := (Qset V).card) (η := η)
    (E1 := Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))))
    (E2 := Real.exp (-(r ^ 3 * s0 / 20))) (E3 := Real.exp (-((w0 : ℝ) ^ γ / 240)))
    (T := tailS g s γs) (S := (s : ℝ) ^ s / γs ^ s)
    (T1 := ∑ j ∈ Icc 4 g, 2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γs ^ s)
    (T2 := ∑ j ∈ Icc 4 g, delD2 s γs j)
    (T3 := ∑ j ∈ Icc 4 g, 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γs ^ s) (L := (ℓ : ℝ)) hNr
    (Nat.cast_nonneg _) (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)
    (by exact_mod_cast card_le_univ _) (Nat.cast_nonneg _)
    (by exact_mod_cast card_PairsIn_le U k) (Nat.cast_nonneg _)
    (by exact_mod_cast card_Qset (V := V) hN1) (Real.exp_pos _).le (Real.exp_pos _).le
    (Real.exp_pos _).le (by have := hR.hγs; positivity) hS1
    (sum_nonneg fun j _ => by have := hR.hγs; positivity)
    (hsumle (fun j => j) fun j hj => by have := hjg j hj; omega)
    (sum_nonneg fun j _ => hT0 j) le_rfl
    (sum_nonneg fun j _ => by have := hR.hγs; positivity)
    (hsumle (fun j => 4 + j) fun j hj => by have := hjg j hj; omega) (Nat.cast_nonneg _)
  -- transfer to the input
  set μs := fun (e : Fin (g - 3) → Finset (Finset V) → Bool) (x : Θ × (Finset V → Bool))
      (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
        Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial)
      (ω' : Fin mg → Fin (Fintype.card V).factorial) =>
    muS (TyB2 U k (G x.1) (A x.1)
      (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
      (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
        (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
        c mg ω') x.2
      (Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
        (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x))
      r t (thU U k γs a2) (thA U k γs r a2)) (A x.1) (fun v => Wv U k (G x.1)
        (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ∪
        MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c mg ω') v)
      (U k \ U (k + 1)) (p * q) γ with hμs
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    have := hR.hr1
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hκ0 := kap5_nonneg (Θ := Θ) (PeB_nonneg (U := U) (k := k) hn1 hR.hβ1 (T := g - 3))
    (fun x => pw_nonneg (isPMF_bernLaw hπ) x)
    (fun (x : Θ × (Finset V → Bool)) ω => pw_nonneg (hpmfp x) ω) (pw_nonneg hpmfg)
    (μs := μs) (fun e x ω ω' ω'' => muS_nonneg _ _ _ _ _ _ ω'')
  have hκ1 := kap5_sum (Θ := Θ) (sum_PeB (U := U) (k := k) hn1 hR.hβ1 (g - 3))
    (sum_pw (isPMF_bernLaw hπ)) (fun (x : Θ × (Finset V → Bool)) => sum_pw (hpmfp x)) (sum_pw hpmfg)
    (μs := μs) (fun e x ω ω' => muS_sum _ _ _ _ _ _)
  have hCo0 : 0 ≤ Co (2 * C) Q := by linarith
  have htr := iter_transfer (ξ₁ := ξ₁) (δ := δ) (C₁ := Co (2 * C) Q)
    (b₁ := b + h9 + b * h9 + η) hUk1 (hpos (k + 1) hk) hp0 hC hCo0 hR.hb hβ9 hin hκ0 hκ1
    (fun z => mOut U k g F (G (piT z)) (A (piT z)) (I (piT z)) (D (piT z))
      (MsOf g U k β8 (Jf z.1 z.2.1) (GsOf U k (G z.2.1.1) z.2.1.2)
        (AsOf U k (G z.2.1.1) (A z.2.1.1) p q z.2.1.2) z.2.2.1)
      (MdOf U k g F (G z.2.1.1) (A z.2.1.1) (resR U k (G z.2.1.1) z.2.1.2) (I z.2.1.1) (D z.2.1.1)
        (MsOf g U k β8 (Jf z.1 z.2.1) (GsOf U k (G z.2.1.1) z.2.1.2)
          (AsOf U k (G z.2.1.1) (A z.2.1.1) p q z.2.1.2) z.2.2.1) c mg z.2.2.2.1) w0
      (dDel U k g γs r a2 p q γ (2 * C) Q y Wm w0) z.2.2.2.2)
    (fun z hz hSz => by
      obtain ⟨hs1, -, hs3, hs4, -⟩ := hsupp z.1 z.2.1 z.2.2.1 z.2.2.2.1 hSz hz
      exact mOut_facts (hamb _ hz).2.1 hSz.2.2.1 hs1 (suppX_inst z.2.1.2 _ z.2.2.1 _) hs3 hs4)
    hWDo ((sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (ite_zero_one_mono fun h =>
      ⟨h.1, h.2.1, h.2.2.1.mono hp0 hq0 hR.hδ3, h.2.2.2⟩) (extW_nonneg hνc0 hκ0 z)).trans
        (hfail.trans (hδf.trans hR.hfin)))
    hR.hδ1 hR.hδ2
  obtain ⟨M', hM1, hM2, hM3⟩ := htr
  refine ⟨_, inferInstance, extW ν piT _, piT, M', extW_nonneg hν0 hκ0, extW_marg ν hκ1, hM1, ?_, hM3⟩
  have h0 : 0 ≤ ξ + δ := by
    have h1 : 0 ≤ δ := le_trans ?_ (hδf.trans hR.hfin)
    · linarith [hR.hξ0]
    · refine le_trans ?_ hfail
      exact sum_nonneg fun z _ => mul_nonneg (extW_nonneg hνc0 hκ0 z) (by split_ifs <;> norm_num)
  linarith [hR.hδ2]

end KSSS.Sec9
