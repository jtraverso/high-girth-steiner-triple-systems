/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutG

/-!
# §9.4: the probabilistic assembly of the output

**`step_abs`**: on the five-layer space over an input for which IG2, IG3, IG4 hold at every outcome of
positive weight, with `𝓜 = 𝓜* ∪ 𝓜† ∪ 𝓜‡` (`mOut`):

* `(𝓘, 𝓓 ∪ 𝓜)` is strongly well-distributed for `U₀ ⊇ ⋯ ⊇ U_{k+1}` (`wd_out`);
* `Pr[¬(CovOut ∧ IG2 ∧ IG3 ∧ IG4)] ≤ Pr[¬TypEv] + Pr[¬B2] + Pr[¬MCond] +
  2ℓN s^s/γ^s + 2ℓ·7N¹² Σ_j 2((4+j)s)^{(4+j)s}/γ^s` (`out_det`, `dDeg_tail`, `lost_tail`).

The hypotheses `hthr1`, `hthr2` compare the thresholds of the tails with the errors `ξ'` of
iteration-typicality.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

variable {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
  {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]

/-- A sum of indicators over a finite set is at least one if one of them is. -/
theorem one_le_sum_of {ι : Type*} (s : Finset ι) (f : ι → ℝ) (hf : ∀ i ∈ s, 0 ≤ f i) {i : ι}
    (hi : i ∈ s) (h : 1 ≤ f i) : 1 ≤ ∑ j ∈ s, f j := h.trans (single_le_sum hf hi)

open Classical in
set_option maxHeartbeats 1600000 in
/-- **The output on the extended space.** -/
theorem step_abs (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    {U : ℕ → Finset V} {k ℓ g : ℕ} (G A I D : Θ → Finset (Finset V))
    (A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    (gd : E → Θ × (Finset V → Bool) → Prop) (F : ℕ → Finset (Finset (Finset V)))
    {p q r r' ξ ξ' t thrU thrA Cw b a1 a2 c' h9 η Q pb y ε γ γs d δ1 δ2 δ3 : ℝ} {zz : ℕ → ℝ}
    {w0 s : ℕ}
    (hU : IsVortex U ℓ) (hk : k < ℓ) (hUpos : 1 ≤ (U ℓ).card)
    (hbase : ∀ θ, ν θ ≠ 0 → (∀ f ∈ G θ, f.card = 2 ∧ f ⊆ U k) ∧
      (∀ T ∈ A θ, T.card = 3 ∧ tEdges T ⊆ G θ) ∧ IG234 U ℓ g F k p q ξ (G θ) (A θ) (I θ) (D θ))
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      SuppM U k (G x.1) (resR U k (G x.1) x.2) (Ms e x ω) (Md e x ω ω') ∧
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2)
        (Gstar U k (G x.1) (resR U k (G x.1) x.2)) (A0 x) (Ms e x ω) (Md e x ω ω') ∧
      Ms e x ω ⊆ A x.1 ∧ Md e x ω ω' ⊆ A x.1 ∧
      AvoidsF g F (I x.1 ∪ D x.1 ∪ Ms e x ω ∪ Md e x ω ω'))
    (hsuppX : ∀ e x ω, ν x.1 ≠ 0 → ∀ T ∈ Ms e x ω, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
    (hwd : GWD EG U k p Cw b ν G I D)
    (hG : ∑ e, Pe e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ Gstar U k (G x.1) (resR U k (G x.1) x.2), ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h9) then 0 else 1) ≤ η)
    (hB4 : ∀ e x ω (S : Finset (Finset V)),
      ∑ ω', μg ω' * (if S ⊆ Md e x ω ω' then 1 else 0) ≤ c' ^ S.card)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hpq0 : 0 < p * q) (hthrA : 0 ≤ thrA) (hγ1 : γ ≤ 1) (hγs : 0 < γs) (hw01 : 1 ≤ w0)
    (hCw : 0 ≤ Cw) (hb : 0 ≤ b) (hh9 : 0 ≤ h9)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (hrr : r ≤ r') (har : a2 ≤ r')
    (hQ : 1 ≤ Q) (hq1' : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2' : a2 * c' ≤ Q * (p / (U k).card))
    (hpb : spP (p * q) γ w0 ≤ pb) (hpb1 : pb ≤ 1)
    (hq3 : pb * (p ^ 3 * r' ^ 2) ≤ Q * (p / (U k).card))
    (hy : 1 ≤ y) (hz : ∀ i, 0 ≤ zz i)
    (hws : ∀ i, k + 1 ≤ i → i < ℓ → ∀ j ∈ Icc 4 g, IsWellSpread U i j y (zz i) (F j))
    (hyz : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      zz i ≤ y * p ^ (4 + 1) * (U i').card)
    (hε0 : 0 ≤ ε)
    (hεW : ∀ j ∈ Icc 4 g,
      ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (4 + j) ≤ 1)
    (hbε : ∀ j ∈ Icc 4 g, ∀ m ≤ (4 + j) * s,
      (2 * (2 * ((4 * max Cw 1 ^ 3 * Q) ^ 3 * Q))) ^ m * (b + h9 + b * h9 + η) ≤ ε ^ m)
    (hξ' : 0 ≤ ξ')
    (hthr1 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      2 * γs * max (pb * thrA * (U i').card) 1 ≤ ξ' / 8 * (p ^ 4 * q ^ 6 * (U i').card))
    (hthr2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ), ∀ Qs : Finset (Finset V),
      (vset Qs).card ≤ 4 → Qs.card ≤ 6 →
      ∑ j ∈ Icc 4 g, thrR U i i' (2 * ((4 * max Cw 1 ^ 3 * Q) ^ 3 * Q)) y p γs Qs j ≤
        ξ' / 2 * (p ^ (vset Qs).card * q ^ Qs.card * (U i').card))
    (hP1 : nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω _ => if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x)
        (U k \ U (k + 1)) r t thrU thrA then 0 else 1) ≤ δ1)
    (hP2 : nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω ω' => if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1) ≤ δ2)
    (hP3 : nest5 Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
        r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
        (U k \ U (k + 1)) (p * q) γ)
      (fun e x ω ω' ω'' => if ∀ v ∈ U k \ U (k + 1), MCond (A x.1)
        (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v) (U k \ U (k + 1)) w0 ω'' g F
        (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
        (fun _ => d) v then 0 else 1) ≤ δ3) :
    StrongWD EG U (k + 1) p (2 * ((4 * max Cw 1 ^ 3 * Q) ^ 3 * Q)) (b + h9 + b * h9 + η)
      (extW ν piT (kap5 Pe (pw (bernLaw (resPi U k r))) μp μg
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
          (U k \ U (k + 1)) (p * q) γ)))
      (fun z => I (piT z)) (fun z => D (piT z) ∪ mOut U k g F (G (piT z)) (A (piT z)) (I (piT z))
        (D (piT z)) (Ms z.1 z.2.1 z.2.2.1) (Md z.1 z.2.1 z.2.2.1 z.2.2.2.1) w0 d z.2.2.2.2) ∧
    ∑ z, extW ν piT (kap5 Pe (pw (bernLaw (resPi U k r))) μp μg
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
          (U k \ U (k + 1)) (p * q) γ)) z *
      (if CovOut (U (k + 1)) (G (piT z)) (mOut U k g F (G (piT z)) (A (piT z)) (I (piT z))
          (D (piT z)) (Ms z.1 z.2.1 z.2.2.1) (Md z.1 z.2.1 z.2.2.1 z.2.2.2.1) w0 d z.2.2.2.2) ∧
        IG234 U ℓ g F (k + 1) p q (ξ + ξ') (updG (U (k + 1)) (G (piT z))
          (mOut U k g F (G (piT z)) (A (piT z)) (I (piT z))
            (D (piT z)) (Ms z.1 z.2.1 z.2.2.1) (Md z.1 z.2.1 z.2.2.1 z.2.2.2.1) w0 d z.2.2.2.2))
          (updA (U (k + 1)) g F (G (piT z)) (A (piT z)) (I (piT z) ∪ (D (piT z) ∪
            mOut U k g F (G (piT z)) (A (piT z)) (I (piT z))
              (D (piT z)) (Ms z.1 z.2.1 z.2.2.1) (Md z.1 z.2.1 z.2.2.1 z.2.2.2.1) w0 d z.2.2.2.2)))
          (I (piT z)) (D (piT z) ∪ mOut U k g F (G (piT z)) (A (piT z)) (I (piT z))
            (D (piT z)) (Ms z.1 z.2.1 z.2.2.1) (Md z.1 z.2.1 z.2.2.1 z.2.2.2.1) w0 d z.2.2.2.2)
        then 0 else 1) ≤
      δ1 + δ2 + δ3 + (ℓ : ℝ) * (2 * (Fintype.card V * ((s : ℝ) ^ s / γs ^ s))) +
        (ℓ : ℝ) * (2 * ((Qset V).card *
          ∑ j ∈ Icc 4 g, 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γs ^ s)) := by
  set C₁ : ℝ := 2 * ((4 * max Cw 1 ^ 3 * Q) ^ 3 * Q) with hC₁
  set β9 : ℝ := b + h9 + b * h9 + η with hβ9
  set μ : Θ × (Finset V → Bool) → ℝ := fun x => ν x.1 * pw (bernLaw (resPi U k r)) x.2 with hμd
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hμR0 : ∀ x, 0 ≤ pw (bernLaw (resPi U k r)) x := fun x => pw_nonneg (isPMF_bernLaw hπ) x
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (hν0 x.1) (hμR0 x.2)
  have hμ1 : ∑ x, μ x = 1 := sum_mu_one (Θ := Θ) hν1 hπ
  have hνx : ∀ x, μ x ≠ 0 → ν x.1 ≠ 0 := fun x hx h0 => hx (by simp only [hμd, h0, zero_mul])
  set Ty : E → ∀ x, Ωp x → Ωg → Prop := fun e x ω ω' =>
    TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x) r t thrU thrA with hTy
  set Wf : E → ∀ x, Ωp x → Ωg → V → Finset V := fun e x ω ω' v =>
    Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v with hWf
  set μs : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → ℝ := fun e x ω ω' =>
    muS (Ty e x ω ω') (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) (p * q) γ with hμs
  have hμs0 : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'' := fun e x ω ω' ω'' => muS_nonneg _ _ _ _ _ _ ω''
  have hμs1 : ∀ e x ω ω', ∑ ω'', μs e x ω ω' ω'' = 1 := fun e x ω ω' => muS_sum _ _ _ _ _ _
  set MM : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → Finset (Finset V) := fun e x ω ω' ω'' =>
    mOut U k g F (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 d ω'' with hMM
  have hpb0 : 0 ≤ pb := le_trans (by unfold spP; positivity) hpb
  have hη : 0 ≤ η := le_trans (sum_nonneg fun e _ => mul_nonneg (hPe0 e)
    (sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num))) hG
  have hβ0 : 0 ≤ β9 := by positivity
  have hK1 : 1 ≤ 4 * max Cw 1 ^ 3 * Q := by
    have : 1 ≤ max Cw 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
    nlinarith only [this, hQ]
  have hC1 : 1 ≤ C₁ := by
    have h3 : 1 ≤ (4 * max Cw 1 ^ 3 * Q) ^ 3 := one_le_pow₀ hK1
    rw [hC₁]; nlinarith only [h3, hQ]
  have hC0 : 0 ≤ C₁ := by linarith
  have hUk1 : IsVortex U (k + 1) := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hUsub : U (k + 1) ⊆ U k := hU.2 k hk
  have hpos : ∀ i ≤ ℓ, 1 ≤ (U i).card := fun i hi => hUpos.trans (card_le_card (hU.anti hi le_rfl))
  -- the marked bound of `wd_out`
  have hWDn : ∀ Is Ds Es : Finset (Finset V), (∀ e ∈ Es, e.card = 2 ∧ e ∈ EG) → Disjoint Es (edgesOf Ds) →
      nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => if Is ⊆ I x.1 ∧ Ds ⊆ D x.1 ∪ MM e x ω ω' ω'' ∧
        Disjoint Es (edgesOf (I x.1)) then 1 else 0) ≤
      C₁ ^ (Is.card + Ds.card + Es.card) * (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ *
        ∏ T ∈ Ds, (p * lam U k T) + β9) := by
    intro Is Ds Es hE2 hED
    have h := wd_out (U := U) (k := k) Pe hPe0 hPe1 ν hν0 hr0 hr1 μp hμp0 hμp1 μg hμg0 hμg1 μs hμs0
      I D G (fun x => Gstar U k (G x.1) (resR U k (G x.1) x.2)) A0 Ms Md
      (fun e x ω ω' ω'' => mddC U k g F (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 d
        ω'') hwd.2 (fun e x ω ω' hx => (hsupp e x ω ω' hx).2.1)
      (fun e x ω ω' ω'' hx => by
        obtain ⟨hG1, hA1, hIG⟩ := hbase x.1 hx
        obtain ⟨hS, -, -, -, -⟩ := hsupp e x ω ω' hx
        exact suppDD_inst hUsub hA1 (hwd.1 x.1 hx) hIG.2.2.1 (fun T hT => (mem_union.1 hT).elim
          (hsuppX e x ω hx T) (md_not_in hS T)) w0 ω'' g F _ _)
      (fun e x ω ω' S => mdd_coin_le (U := U) (k := k) (Ty e x ω ω') (A x.1) (Wf e x ω ω') hpq0 hγ1
        hw01 hpb0 hpb (fun v hv => (wv_sub v hv).2) g F
        (fun ω'' => BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
        (fun _ => d) S)
      hG hB4 hp0 hp1 hCw hb hh9 ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1' hq2' hpb0 hpb1 hq3 Is Ds
      Es hE2 hED
    refine le_trans (le_of_eq ?_) h
    unfold nest5
    refine sum_congr rfl fun e _ => congrArg _ (sum_congr rfl fun x _ => congrArg _
      (sum_congr rfl fun ω _ => congrArg _ (sum_congr rfl fun ω' _ => congrArg _
        (sum_congr rfl fun ω'' _ => congrArg _ (ite_one_zero_congr ?_)))))
    have e1 : D x.1 ∪ MM e x ω ω' ω'' = D x.1 ∪ Ms e x ω ∪ Md e x ω ω' ∪
        mddC U k g F (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 d ω'' := by
      simp only [hMM, mOut, union_assoc]
    rw [e1]
  constructor
  · -- IG1 of the output
    intro Is Ds Es _ _ _ hE2 hED
    have h := hWDn Is Ds Es hE2 hED
    rw [← extW_nest5 ν Pe (pw (bernLaw (resPi U k r))) μp μg μs] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (pow_nonneg hC0 _))
    exact mul_le_mul_of_nonneg_left (prod_le_prod₀
      (fun T _ => mul_nonneg hp0 (by unfold lam; positivity)) fun T _ => mul_le_mul_of_nonneg_left
        (lam_le_lamU hUk1 (hpos (k + 1) hk) T) hp0) (by positivity)
  -- the failure bound
  set GG : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → Prop := fun e x ω ω' ω'' =>
    CovOut (U (k + 1)) (G x.1) (MM e x ω ω' ω'') ∧
      IG234 U ℓ g F (k + 1) p q (ξ + ξ') (updG (U (k + 1)) (G x.1) (MM e x ω ω' ω''))
        (updA (U (k + 1)) g F (G x.1) (A x.1) (I x.1 ∪ (D x.1 ∪ MM e x ω ω' ω''))) (I x.1)
        (D x.1 ∪ MM e x ω ω' ω'') with hGG
  have hgoal := extW_nest5 ν Pe (pw (bernLaw (resPi U k r))) μp μg μs
    (fun e x ω ω' ω'' => if GG e x ω ω' ω'' then 0 else 1)
  refine le_trans (le_of_eq hgoal) ?_
  set Lv : Finset (ℕ × ℕ) := (Ico (k + 1) ℓ).biUnion (fun i => {(i, i), (i, i + 1)}) with hLv
  have hLvm : ∀ i i', (i, i') ∈ Lv ↔ (k + 1 ≤ i ∧ i < ℓ) ∧ i' ∈ ({i, i + 1} : Finset ℕ) := by
    intro i i'
    simp only [hLv, mem_biUnion, mem_Ico, mem_insert, mem_singleton, Prod.mk.injEq]
    constructor
    · rintro ⟨a, ha, h' | h'⟩
      · obtain ⟨rfl, rfl⟩ := h'; exact ⟨ha, Or.inl rfl⟩
      · obtain ⟨rfl, rfl⟩ := h'; exact ⟨ha, Or.inr rfl⟩
    · rintro ⟨ha, h' | h'⟩
      · exact ⟨i, ha, Or.inl ⟨rfl, h'⟩⟩
      · exact ⟨i, ha, Or.inr ⟨rfl, h'⟩⟩
  have hLvc : (Lv.card : ℝ) ≤ ℓ * 2 := by
    have h1 : Lv.card ≤ ∑ i ∈ Ico (k + 1) ℓ, 2 := card_biUnion_le.trans
      (sum_le_sum fun i _ => card_le_two)
    rw [sum_const, Nat.card_Ico, smul_eq_mul] at h1
    have h2 : (ℓ - (k + 1)) * 2 ≤ ℓ * 2 := Nat.mul_le_mul_right _ (by omega)
    exact_mod_cast h1.trans h2
  set EvD : (ℕ × ℕ) → V → E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → ℝ :=
    fun l v e x ω ω' ω'' => if v ∈ U (k + 1) ∧ 2 * γs * max (pb * thrA * (U l.2).card) 1 ≤
      ((dDeg (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0 ω'' v (U l.2)).card : ℝ) then 1 else 0
    with hEvD
  set EvL : (ℕ × ℕ) → Finset (Finset V) → ℕ → E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → ℝ :=
    fun l Qs j e x ω ω' ω'' => if ((∀ e ∈ Qs, e.card = 2 ∧ e ⊆ U l.1) ∧ (vset Qs).card ≤ 4) ∧
      thrR U l.1 l.2 C₁ y p γs Qs j < Xc (Rcfg U l.2 (F j) Qs) (rOut EG (I x.1) (D x.1 ∪ MM e x ω ω' ω''))
      then 1 else 0 with hEvL
  have hEvD0 : ∀ l v e x ω ω' ω'', 0 ≤ EvD l v e x ω ω' ω'' := fun _ _ _ _ _ _ _ => by
    rw [hEvD]; exact ind_nonneg'
  have hEvL0 : ∀ l Qs j e x ω ω' ω'', 0 ≤ EvL l Qs j e x ω ω' ω'' := fun _ _ _ _ _ _ _ _ => by
    rw [hEvL]; exact ind_nonneg'
  -- step 1: the pointwise union bound
  have hpt : ∀ e x ω ω' ω'', μ x ≠ 0 → (if GG e x ω ω' ω'' then (0 : ℝ) else 1) ≤
      ((if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x) (U k \ U (k + 1)) r t thrU thrA
          then 0 else 1) +
        (if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1)) +
      (if ∀ v ∈ U k \ U (k + 1), MCond (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0 ω'' g F
        (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
        (fun _ => d) v then 0 else 1) +
      ∑ l ∈ Lv, ∑ v : V, EvD l v e x ω ω' ω'' +
      ∑ l ∈ Lv, ∑ Qs ∈ Qset V, ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'' := by
    intro e x ω ω' ω'' hx
    have hν := hνx x hx
    have hs1 : 0 ≤ ∑ l ∈ Lv, ∑ v : V, EvD l v e x ω ω' ω'' :=
      sum_nonneg fun l _ => sum_nonneg fun v _ => hEvD0 l v e x ω ω' ω''
    have hs2 : 0 ≤ ∑ l ∈ Lv, ∑ Qs ∈ Qset V, ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'' :=
      sum_nonneg fun l _ => sum_nonneg fun Qs _ => sum_nonneg fun j _ => hEvL0 l Qs j e x ω ω' ω''
    have n1 : (0 : ℝ) ≤ if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x) (U k \ U (k + 1)) r t
      thrU thrA then 0 else 1 := by split_ifs <;> norm_num
    have n2 : (0 : ℝ) ≤ if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1 := by
      split_ifs <;> norm_num
    have n3 : (0 : ℝ) ≤ if ∀ v ∈ U k \ U (k + 1), MCond (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0
        ω'' g F (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
        (fun _ => d) v then 0 else 1 := by split_ifs <;> norm_num
    by_cases hg : GG e x ω ω' ω''
    · rw [if_pos hg]; linarith
    rw [if_neg hg]
    by_cases hB : leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω')
    swap
    · rw [if_neg hB]; linarith
    by_cases hM : ∀ v ∈ U k \ U (k + 1), MCond (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0 ω'' g F
        (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'') (fun _ => d) v
    swap
    · rw [if_neg hM]; linarith
    by_cases hD : ∃ l ∈ Lv, ∃ v : V, 1 ≤ EvD l v e x ω ω' ω''
    · obtain ⟨l, hl, v, hv⟩ := hD
      have h1 := one_le_sum_of Lv (fun l => ∑ v : V, EvD l v e x ω ω' ω'')
        (fun l _ => sum_nonneg fun v _ => hEvD0 l v e x ω ω' ω'') hl
        (one_le_sum_of univ (fun v => EvD l v e x ω ω' ω'') (fun v _ => hEvD0 l v e x ω ω' ω'')
          (mem_univ v) hv)
      linarith
    by_cases hL : ∃ l ∈ Lv, ∃ Qs ∈ Qset V, ∃ j ∈ Icc 4 g, 1 ≤ EvL l Qs j e x ω ω' ω''
    · obtain ⟨l, hl, Qs, hQs, j, hj, hv⟩ := hL
      have h1 := one_le_sum_of Lv (fun l => ∑ Qs ∈ Qset V, ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'')
        (fun l _ => sum_nonneg fun Qs _ => sum_nonneg fun j _ => hEvL0 l Qs j e x ω ω' ω'') hl
        (one_le_sum_of (Qset V) (fun Qs => ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'')
          (fun Qs _ => sum_nonneg fun j _ => hEvL0 l Qs j e x ω ω' ω'') hQs
          (one_le_sum_of (Icc 4 g) (fun j => EvL l Qs j e x ω ω' ω'')
            (fun j _ => hEvL0 l Qs j e x ω ω' ω'') hj hv))
      linarith
    push_neg at hD hL
    exfalso
    obtain ⟨hG1, hA1, hIG⟩ := hbase x.1 hν
    obtain ⟨hS, -, hMsA, hMdA, hav⟩ := hsupp e x ω ω' hν
    refine hg (out_det hU hk hG1 hA1 hIG hS (hsuppX e x ω hν) hMsA hMdA hav hB hM hp0 hp1 hq0 hq1
      hξ' (fun i hi hil i' hi' v hv => ?_) (fun i hi hil i' hi' Qs hQs hVQ _ => ?_))
    · have h1 := hD (i, i') ((hLvm i i').2 ⟨⟨hi, hil⟩, hi'⟩) v
      have h2 : ¬ (2 * γs * max (pb * thrA * (U i').card) 1 ≤
          ((dDeg (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0 ω'' v (U i')).card : ℝ)) := by
        intro hc
        simp only [hEvD] at h1
        rw [if_pos ⟨hU.anti hi hil.le hv, hc⟩] at h1
        exact lt_irrefl _ h1
      exact (not_le.1 h2).le.trans (hthr1 i hi hil i' hi')
    · have hQ2 : ∀ e ∈ Qs, e.card = 2 := fun e he => (hQs e he).1
      have h1 : ∀ j ∈ Icc 4 g, Xc (Rcfg U i' (F j) Qs) (rOut EG (I x.1) (D x.1 ∪ MM e x ω ω' ω'')) ≤
          thrR U i i' C₁ y p γs Qs j := by
        intro j hj
        by_contra hc
        have h2 := hL (i, i') ((hLvm i i').2 ⟨⟨hi, hil⟩, hi'⟩) Qs (mem_Qset hQ2 hVQ) j hj
        simp only [hEvL] at h2
        rw [if_pos ⟨⟨hQs, hVQ⟩, not_le.1 hc⟩] at h2
        exact lt_irrefl _ h2
      refine (card_lostU_le (D := D x.1) (fun T hT => (hA1 T hT).1)
        (fun T hT => (hA1 T hT).2.trans (hwd.1 x.1 hν)) hQ2 hIG.2.2.2).trans ?_
      exact (sum_le_sum h1).trans (hthr2 i hi hil i' hi' Qs hVQ (card_edges_le_six hQ2 hVQ))
  refine (nest5_mono hPe0 hμ0 hμp0 hμg0 hμs0 hpt).trans ?_
  rw [nest5_add, nest5_add, nest5_add, nest5_dep4 Pe μ μp μg μs (fun e x ω ω' _ => hμs1 e x ω ω')
    (fun e x ω ω' => (if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x) (U k \ U (k + 1)) r t thrU
      thrA then (0 : ℝ) else 1) +
      (if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1)), nest_add]
  -- the degrees of `G‡`
  have hDd : nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => ∑ l ∈ Lv, ∑ v : V, EvD l v e x ω ω' ω'') ≤
      (ℓ : ℝ) * (2 * (Fintype.card V * ((s : ℝ) ^ s / γs ^ s))) := by
    rw [nest5_sum]
    have hB0 : 0 ≤ (s : ℝ) ^ s / γs ^ s := by positivity
    have hone : ∀ l ∈ Lv, nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => ∑ v : V, EvD l v e x ω ω' ω'') ≤
        Fintype.card V * ((s : ℝ) ^ s / γs ^ s) := by
      intro l hl
      rw [nest5_sum]
      refine le_trans (sum_le_sum (g := fun _ => (s : ℝ) ^ s / γs ^ s) fun v _ => ?_)
        (le_of_eq (by rw [sum_const, card_univ, nsmul_eq_mul]))
      refine nest5_fifth_le hPe0 hPe1 hμ0 hμ1 hμp0 hμp1 hμg0 hμg1 μs (EvD l v) fun e x ω ω' _ => ?_
      by_cases hv : v ∈ U (k + 1)
      swap
      · refine le_trans (le_of_eq (sum_eq_zero fun ω'' _ => ?_)) hB0
        simp only [hEvD]; rw [if_neg (fun h => hv h.1), mul_zero]
      have hl2 : U l.2 ⊆ U (k + 1) := by
        obtain ⟨⟨h1, h2⟩, h3⟩ := (hLvm l.1 l.2).1 hl
        simp only [mem_insert, mem_singleton] at h3
        exact hU.anti (by omega) (by omega)
      refine le_trans (le_of_eq (sum_congr rfl fun ω'' _ => ?_))
        (dDeg_tail (Ty e x ω ω') (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) (c := p * q) (γ := γ)
          (pb := pb) (Λ := thrA) (γt := γs) (w0 := w0) (s := s) hpq0 hγ1 hw01 hpb0 hpb hthrA hγs v
          (U l.2) fun hT u hu => lam_linkOv hthrA hT.1 hv (hl2 hu))
      simp only [hEvD, hv, true_and]
      rfl
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc (Lv.card : ℝ) * (Fintype.card V * ((s : ℝ) ^ s / γs ^ s))
        ≤ ℓ * 2 * (Fintype.card V * ((s : ℝ) ^ s / γs ^ s)) :=
          mul_le_mul_of_nonneg_right hLvc (by positivity)
      _ = (ℓ : ℝ) * (2 * (Fintype.card V * ((s : ℝ) ^ s / γs ^ s))) := by ring
  -- the forbidden configurations
  have hLd : nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
      ∑ l ∈ Lv, ∑ Qs ∈ Qset V, ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'') ≤
      (ℓ : ℝ) * (2 * ((Qset V).card *
          ∑ j ∈ Icc 4 g, 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γs ^ s)) := by
    rw [nest5_sum]
    set B5 : ℝ := ∑ j ∈ Icc 4 g, 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γs ^ s with hB5
    have hB50 : 0 ≤ B5 := sum_nonneg fun j _ => by positivity
    have hone : ∀ l ∈ Lv, nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
        ∑ Qs ∈ Qset V, ∑ j ∈ Icc 4 g, EvL l Qs j e x ω ω' ω'') ≤ (Qset V).card * B5 := by
      intro l hl
      obtain ⟨⟨hl1, hl2⟩, hl3⟩ := (hLvm l.1 l.2).1 hl
      have hl3' := hl3
      simp only [mem_insert, mem_singleton] at hl3'
      rw [nest5_sum]
      refine le_trans (sum_le_sum (g := fun _ => B5) fun Qs _ => ?_)
        (le_of_eq (by rw [sum_const, nsmul_eq_mul]))
      rw [nest5_sum]
      refine sum_le_sum fun j hj => ?_
      have hB1 : 0 ≤ 2 * (((4 + j) * s : ℕ) : ℝ) ^ ((4 + j) * s) / γs ^ s := by positivity
      by_cases hQs : (∀ e ∈ Qs, e.card = 2 ∧ e ⊆ U l.1) ∧ (vset Qs).card ≤ 4
      swap
      · refine le_trans (le_of_eq ?_) hB1
        unfold nest5
        refine sum_eq_zero fun e _ => ?_
        rw [sum_eq_zero fun x _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω' _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω'' _ => ?_, mul_zero]
        simp only [hEvL]; rw [if_neg (fun h => hQs h.1), mul_zero]
      have hW0 : ∀ z, 0 ≤ extW ν piT (kap5 Pe (pw (bernLaw (resPi U k r))) μp μg μs) z :=
        extW_nonneg hν0 (kap5_nonneg hPe0 hμR0 hμp0 hμg0 hμs0)
      have hjoint := joint_rOut hW0 (I := fun z => I (piT z)) (D' := fun z => D (piT z) ∪
        MM z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (U := U) (k := k) (i := l.1) (ℓ := ℓ) (p := p)
        (C := C₁) (β := β9) hU (by omega) hl2.le (hpos l.1 hl2.le) hp0 hC0 hβ0 (fun Is Ds Es hE2 hED => by
          refine le_trans (le_of_eq ?_) (hWDn Is Ds Es hE2 hED)
          exact extW_nest5 ν Pe (pw (bernLaw (resPi U k r))) μp μg μs
            (fun e x ω ω' ω'' => if Is ⊆ I x.1 ∧ Ds ⊆ D x.1 ∪ MM e x ω ω' ω'' ∧
              Disjoint Es (edgesOf (I x.1)) then 1 else 0))
      have hUl : IsVortex U (l.1 + 1) := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
      have hlost := lost_tail hW0 (I := fun z => I (piT z)) (D' := fun z => D (piT z) ∪
        MM z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2) (U := U) (i := l.1) (i' := l.2) (j := j) (𝔉 := F j)
        (Q := Qs) (s := s) hUl (hpos l.1 hl2.le) (by omega) (by omega) hp0 hp1 (by linarith) (hz l.1)
        (hws l.1 hl1 hl2 j hj) (mem_Icc.1 hj).1 hQs.1 hQs.2 (hyz l.1 hl1 hl2 l.2 hl3) (by linarith)
        hβ0 hε0 (hεW j hj) (hbε j hj) hγs hjoint
      refine le_trans (le_of_eq ?_) hlost
      rw [← extW_nest5 ν Pe (pw (bernLaw (resPi U k r))) μp μg μs]
      refine sum_congr rfl fun z _ => ?_
      simp only [hEvL]
      exact congrArg (extW ν piT (kap5 Pe (pw (bernLaw (resPi U k r))) μp μg μs) z * ·)
        (if_congr (and_iff_right hQs) rfl rfl)
    refine (sum_le_sum hone).trans ?_
    rw [sum_const, nsmul_eq_mul]
    calc (Lv.card : ℝ) * ((Qset V).card * B5) ≤ ℓ * 2 * ((Qset V).card * B5) :=
          mul_le_mul_of_nonneg_right hLvc (by positivity)
      _ = (ℓ : ℝ) * (2 * ((Qset V).card * B5)) := by ring
  have hP3' : nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
      if ∀ v ∈ U k \ U (k + 1), MCond (A x.1) (Wf e x ω ω') (U k \ U (k + 1)) w0 ω'' g F
        (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
        (fun _ => d) v then 0 else 1) ≤ δ3 := hP3
  linarith

end KSSS.Sec9
