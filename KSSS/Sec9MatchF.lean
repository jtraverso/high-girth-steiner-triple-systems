/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchE

/-!
# §9.3: the matching condition for the concrete process outputs

**`mcond_conc`**: on the nested space of `b2_whp` (coupling coins `e`, `(θ, R)`, the process
`ω`, the greedy cover `ω'`, the sparsification `ω''` of law `muS`), with `𝓜* = MsOf`,
`𝓜† = MdOf` and `gd = Good ∧ ¬A3fail`,
`Pr[∃ v ∈ U_k ∖ U_{k+1}, ¬MCond v] ≤ Pr[¬TypEv] + Pr[¬B2] + |U_k ∖ U_{k+1}| e^{−w₀^γ/240} +
|U_k ∖ U_{k+1}||U_{k+1}| s^s/γ_t^s + |U_k ∖ U_{k+1}||U_{k+1}| Σ_j 2(6js)^{6js}/γ_t^s`.
The support facts are `suppM_inst`/`supp_inst`/`suppX_inst`, the A3 joint bound `a3_joint_inst`,
B4 `mdOf_B4`; IG0 and IG4 at every outcome of positive weight are hypotheses (as in `b2_whp`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

open Classical in
/-- **The matching condition at every vertex, for the concrete `𝓜*`, `𝓜†`** (§9.3, C2). -/
theorem mcond_conc {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k ℓ h g T : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (G A I D : Θ → Finset (Finset V))
    (Jf : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → ℕ →
      Finset (Finset (Finset V)))
    (Good : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop)
    {ξ5 γ : ℝ} {n₀ : ℕ}
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n₀ ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ5 →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ5 * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ5 : 0 ≤ ξ5)
    {p q r ξ t thrU thrA γt β β8 K8 α8 Cw b a1 a2 η Q pb ag y z ε r' Wm : ℝ} {c w0 s : ℕ} (m : ℕ)
    (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ) ∧ (∀ t ∈ I θ ∪ D θ, t.card = 3) ∧
      Disjoint (I θ) (D θ) ∧ Disjoint (G θ) (edgesOf (I θ ∪ D θ)))
    (hEven : ∀ θ, ν θ ≠ 0 → EvenDeg (G θ))
    (hIG4 : ∀ θ, ν θ ≠ 0 → ∀ t ∈ A θ, AvoidsF g F (insert t (I θ ∪ D θ)))
    (hJ2 : ∀ e x, ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jf e x), 2 ≤ 𝓔.card)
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
    (hK8 : 0 ≤ K8) (hc : 0 < c)
    (hgd : ∀ e x, ν x.1 ≠ 0 → Good e x → IterTyp U k ℓ (G x.1) (A x.1) p q ξ h)
    (hk : k < ℓ) (hh : 3 ≤ h) (hwd : GWD EG U k p Cw b ν G I D)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hξ0 : 0 ≤ ξ) (hpq0 : 0 < p * q) (hthrA : 0 ≤ thrA) (hγt : 0 < γt)
    (hw0n : (n₀ : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw0w : (w0 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw01 : 1 ≤ w0) (hpq : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q)
    (he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * (2 * thrU) ≤
      ξ5 * (p * q) ^ 2 * w0)
    (hWm : r * ((1 + ξ) * p * (U (k + 1)).card) + t + 2 * thrU ≤ Wm)
    (hd : 2 * γt * max (spP (p * q) γ w0 * (spP (p * q) γ w0 * thrA) * Wm) 1 +
      ∑ j ∈ Icc 4 g, thrD2 k Cw Q y γt j ≤ ξ5 * (w0 : ℝ) ^ γ)
    (hsp1 : spP (p * q) γ w0 ≤ 1)
    (hCw : 0 ≤ Cw) (hb : 0 ≤ b)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1)
    (hrr : r ≤ r') (har : a2 ≤ r')
    (hQ : 1 ≤ Q) (hq1' : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2' : a2 * (1 / (c : ℝ)) ≤ Q * (p / (U k).card))
    (hpb : spP (p * q) γ w0 ≤ pb) (hpb1 : pb ≤ 1)
    (hpbM : pb ≤ ag / (r' * p ^ 2 * (U (k + 1)).card))
    (hU : IsVortex U (k + 1)) (hUk : U (k + 1) ⊆ U k)
    (hm : 0 < (U (k + 1)).card) (hr' : 0 < r') (hr'1 : r' ≤ 1) (hp : 0 < p) (ha : 1 ≤ ag)
    (hy : 1 ≤ y) (hz : 0 ≤ z) (hws : ∀ j ∈ Icc 4 g, IsWellSpread U k j y z (F j))
    (hzw : z * (ag * (U k).card / (r' * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r' * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1) (hε0 : 0 ≤ ε)
    (hεW : ∀ j ∈ Icc 4 g,
      ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * j) ≤ 1)
    (hbε : ∀ j ∈ Icc 4 g, ∀ m ≤ 6 * j * s,
      (2 * (4 * max Cw 1 ^ 3 * Q)) ^ m * (b + 2 * h81 (Fintype.card V) (U k).card b α8 β8 +
        b * (2 * h81 (Fintype.card V) (U k).card b α8 β8) + η) ≤ ε ^ m) :
    nest5 (PeB U k β) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
        (fun x (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
          Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) =>
          pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
            (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
        (pw (unifP m (Fintype.card V).factorial))
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
            c m ω') x.2
          (Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
            (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x))
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ∪
            MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
              (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
              c m ω') v)
          (U k \ U (k + 1)) (p * q) γ)
        (fun e x ω ω' ω'' => if ∀ v ∈ U k \ U (k + 1), MCond (A x.1)
          (fun v => Wv U k (G x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω ∪
            MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
              (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
              c m ω') v) (U k \ U (k + 1)) w0 ω'' g F
          (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
            (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
              (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
              c m ω') w0 ω'')
          (fun _ => 2 * γt * max (spP (p * q) γ w0 *
            (spP (p * q) γ w0 * thrA) * Wm) 1 + ∑ j ∈ Icc 4 g, thrD2 k Cw Q y γt j) v
          then 0 else 1) ≤
      nest (PeB U k β) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
          (fun x (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
            Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) =>
            pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
              (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
          (pw (unifP m (Fintype.card V).factorial))
          (fun e x ω _ => if TypEv U k (G x.1) (A x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
            x.2 (Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
              (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x))
          (U k \ U (k + 1)) r t thrU thrA then 0 else 1) +
        nest (PeB U k β) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
          (fun x (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
            Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) =>
            pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
              (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
          (pw (unifP m (Fintype.card V).factorial))
          (fun e x ω ω' => if leftE U k (G x.1)
            (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω) ⊆
            edgesOf (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
              (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
              c m ω') then 0 else 1) +
        (U k \ U (k + 1)).card * Real.exp (-((w0 : ℝ) ^ γ / 240)) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ((s : ℝ) ^ s / γt ^ s) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ∑ j ∈ Icc 4 g, delD2 s γt j := by
  have hpmfp : ∀ x : Θ × (Finset V → Bool), IsPMF (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
      (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) :=
    fun x => isPMF_unifP (Nat.factorial_pos _)
  have hpmfg : IsPMF (unifP m (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hc0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hc1 : 1 / (c : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hc)]; exact_mod_cast hc
  have hh9 : 0 ≤ 2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
    have := h81_nonneg (Fintype.card V) (U k).card b α8 β8; linarith
  exact mcond_d2 (Ωp := fun x => Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
      Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial)
    (PeB U k β) (PeB_nonneg hn hβ1) (sum_PeB hn hβ1 T) ν hν0 hν1
    (fun x ω => pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
      (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
    (fun x ω => pw_nonneg (hpmfp x) ω) (fun x => sum_pw (hpmfp x))
    (pw (unifP m (Fintype.card V).factorial)) (pw_nonneg hpmfg) (sum_pw hpmfg)
    h54 hγ0 hγ1 hξ5 G A I D (fun x => AsOf U k (G x.1) (A x.1) p q x.2)
    (fun e x ω => MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
    (fun e x ω ω' => MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
      (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω) c m ω')
    (fun e x => Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
      (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x)) F
    (fun e x ω ω' hx => by
      obtain ⟨hG1, hA1, h31, hID, hGID⟩ := hamb x.1 hx
      exact ⟨hG1, hA1, hEven x.1 hx,
        suppM_inst x.2 (hJ2 e x) ω _ c m ω' hG1 hA1 h31 hID hGID,
        supp_inst x.2 (hJ2 e x) ω _ c m ω' hG1 hA1 h31 hID hGID (hwd.1 x.1 hx)⟩)
    (fun e x ω _ => suppX_inst x.2 _ ω _)
    (fun θ hθ => ⟨(hamb θ hθ).2.2.2.2,
      fun T hT j hj 𝒮 h𝒮 => hIG4 θ hθ T hT j hj 𝒮 h𝒮⟩)
    (fun e x hx hg => hgd e x hx hg.1) hk hh hwd
    (a3_joint_inst ν hν0 G A Jf Good hn hβ1 hr0 hr1 hGood hfail hK8)
    (fun e x ω S => mdOf_B4 hc m S)
    hp0 hp1 hq0 hq1 hr0 hr1 hξ0 hpq0 hthrA hγt hw0n hw0w hw01 hpq he hWm hd hsp1 hCw hb hh9
    ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1' hq2' hpb hpb1 hpbM hU hUk hn hm hr' hr'1 hp ha
    hy hz hws hzw hra hpa hε0 hεW hbε

end KSSS.Sec9
