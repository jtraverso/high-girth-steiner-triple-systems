/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchC

/-!
# §9.3: the `D₂` tail of `mcond_inst` discharged by `d2_whp`

On the nested space of `b2_whp` (`μ = ν ⊗ bernLaw(resPi)` on `(θ, R)`), with the sparsification
coins of law `muS` (`muS_sp` gives the coin hypothesis of `d2_whp`) and the blocking family
`𝓑 = 𝓘 ∪ (𝓓 ∪ 𝓜* ∪ 𝓜†) ∪ ⋃_v S_v` (`BsD2`), the hypothesis `hd2` of `mcond_inst` is `d2_whp`
at every `v ∈ U_k ∖ U_{k+1}`, `w ∈ U_{k+1}` and `j ∈ [4, g]`, with threshold `thrD2 j` and
failure probability `delD2 j = 2(6js)^{6js}/γ_t^s`.

* **`mcond_d2`**: `Pr[∃ v ∈ U_k ∖ U_{k+1}, ¬MCond v] ≤ Pr[¬TypEv] + Pr[¬B2] +
  |U_k ∖ U_{k+1}| e^{−w₀^γ/240} + |U_k ∖ U_{k+1}||U_{k+1}| s^s/γ_t^s +
  |U_k ∖ U_{k+1}||U_{k+1}| Σ_j 2(6js)^{6js}/γ_t^s`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- The `D₂` threshold of `d2_whp` at `j`. -/
noncomputable def thrD2 (k : ℕ) (Cw Q y γt : ℝ) (j : ℕ) : ℝ :=
  2 * γt * ((2 * (4 * max Cw 1 ^ 3 * Q)) ^ (6 * j) *
    (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y))

/-- The `D₂` failure probability of `d2_whp` at `j`. -/
noncomputable def delD2 (s : ℕ) (γt : ℝ) (j : ℕ) : ℝ :=
  2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γt ^ s

/-- The blocking family `𝓘 ∪ (𝓓 ∪ 𝓜* ∪ 𝓜†) ∪ ⋃_v S_v` of `D₂`. -/
noncomputable def BsD2 (U : ℕ → Finset V) (k : ℕ) (G A I D Ms Md : Finset (Finset V)) (w0 : ℕ)
    (ωs : V × Sym2 V → Bool) : Finset (Finset V) :=
  I ∪ (D ∪ Ms ∪ Md) ∪ SpAll A (fun v => Wv U k G (Ms ∪ Md) v) w0 ωs (U k \ U (k + 1))

theorem Wv_subset {U : ℕ → Finset V} {k : ℕ} {G M : Finset (Finset V)} (v : V) :
    Wv U k G M v ⊆ U (k + 1) := fun _ hu => (mem_Wv.1 hu).1

section Inst

variable {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
  {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]

open Classical in
/-- **`mcond_inst` with the `D₂` tail discharged by `d2_whp`** (§9.3, C2). -/
theorem mcond_d2 (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    {ξ5 γ : ℝ} {n₀ : ℕ}
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n₀ ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ5 →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ5 * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ5 : 0 ≤ ξ5)
    {U : ℕ → Finset V} {k ℓ h g : ℕ} (G A I D : Θ → Finset (Finset V))
    (A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    (gd : E → Θ × (Finset V → Bool) → Prop) (F : ℕ → Finset (Finset (Finset V)))
    {p q r ξ t thrU thrA γt Cw b a1 a2 c' h9 η Q pb ag y z ε r' Wm : ℝ} {w0 s : ℕ}
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 → (∀ f ∈ G x.1, f.card = 2 ∧ f ⊆ U k) ∧
      (∀ T ∈ A x.1, T.card = 3 ∧ tEdges T ⊆ G x.1) ∧ EvenDeg (G x.1) ∧
      SuppM U k (G x.1) (resR U k (G x.1) x.2) (Ms e x ω) (Md e x ω ω') ∧
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2)
        (Gstar U k (G x.1) (resR U k (G x.1) x.2)) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (hsuppX : ∀ e x ω, ν x.1 ≠ 0 → ∀ T ∈ Ms e x ω, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
    (hdet : ∀ θ, ν θ ≠ 0 → Disjoint (G θ) (edgesOf (I θ ∪ D θ)) ∧
      ∀ T ∈ A θ, ∀ j ∈ Icc 4 g, ∀ 𝒮 ∈ F j, ¬ 𝒮 ⊆ insert T (I θ ∪ D θ))
    (hgd : ∀ e x, ν x.1 ≠ 0 → gd e x → IterTyp U k ℓ (G x.1) (A x.1) p q ξ h)
    (hk : k < ℓ) (hh : 3 ≤ h)
    (hwd : GWD EG U k p Cw b ν G I D)
    (hG : ∑ e, Pe e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ Gstar U k (G x.1) (resR U k (G x.1) x.2), ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h9) then 0 else 1) ≤ η)
    (hB4 : ∀ e x ω (S : Finset (Finset V)),
      ∑ ω', μg ω' * (if S ⊆ Md e x ω ω' then 1 else 0) ≤ c' ^ S.card)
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
    (hCw : 0 ≤ Cw) (hb : 0 ≤ b) (hh9 : 0 ≤ h9)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (hrr : r ≤ r') (har : a2 ≤ r')
    (hQ : 1 ≤ Q) (hq1' : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2' : a2 * c' ≤ Q * (p / (U k).card))
    (hpb : spP (p * q) γ w0 ≤ pb) (hpb1 : pb ≤ 1)
    (hpbM : pb ≤ ag / (r' * p ^ 2 * (U (k + 1)).card))
    (hU : IsVortex U (k + 1)) (hUk : U (k + 1) ⊆ U k) (hn : 1 ≤ (U k).card)
    (hm : 0 < (U (k + 1)).card) (hr' : 0 < r') (hr'1 : r' ≤ 1) (hp : 0 < p) (ha : 1 ≤ ag)
    (hy : 1 ≤ y) (hz : 0 ≤ z) (hws : ∀ j ∈ Icc 4 g, IsWellSpread U k j y z (F j))
    (hzw : z * (ag * (U k).card / (r' * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r' * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1) (hε0 : 0 ≤ ε)
    (hεW : ∀ j ∈ Icc 4 g,
      ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * j) ≤ 1)
    (hbε : ∀ j ∈ Icc 4 g, ∀ m ≤ 6 * j * s,
      (2 * (4 * max Cw 1 ^ 3 * Q)) ^ m * (b + h9 + b * h9 + η) ≤ ε ^ m) :
    nest5 Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
          (U k \ U (k + 1)) (p * q) γ)
        (fun e x ω ω' ω'' => if ∀ v ∈ U k \ U (k + 1), MCond (A x.1)
          (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v) (U k \ U (k + 1)) w0 ω'' g F
          (BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
          (fun _ => 2 * γt * max (spP (p * q) γ w0 *
            (spP (p * q) γ w0 * thrA) * Wm) 1 + ∑ j ∈ Icc 4 g, thrD2 k Cw Q y γt j) v
          then 0 else 1) ≤
      nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
          (fun e x ω _ => if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x)
          (U k \ U (k + 1)) r t thrU thrA then 0 else 1) +
        nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
          (fun e x ω ω' =>
          if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1) +
        (U k \ U (k + 1)).card * Real.exp (-((w0 : ℝ) ^ γ / 240)) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ((s : ℝ) ^ s / γt ^ s) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ∑ j ∈ Icc 4 g, delD2 s γt j := by
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hμ0 : ∀ x : Θ × (Finset V → Bool), 0 ≤ ν x.1 * pw (bernLaw (resPi U k r)) x.2 :=
    fun x => mul_nonneg (hν0 x.1) (pw_nonneg (isPMF_bernLaw hπ) x.2)
  have hμ1 := sum_mu_one (Θ := Θ) hν1 hπ
  have hνx : ∀ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 ≠ 0 →
      ν x.1 ≠ 0 := fun x hx h0 => hx (by rw [h0, zero_mul])
  have hpb0 : 0 ≤ pb := le_trans (by unfold spP; positivity) hpb
  refine mcond_inst Pe hPe0 hPe1
    (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) hμ0 hμ1 μp hμp0 hμp1 μg hμg0 hμg1 h54 hγ0 hγ1 hξ5 G A Ms Md gd F
    (fun e x ω ω' ω'' => BsD2 U k (G x.1) (A x.1) (I x.1) (D x.1) (Ms e x ω) (Md e x ω ω') w0 ω'')
    (s := s) (thrD2 k Cw Q y γt) (delD2 s γt)
    (fun e x ω ω' hx => (hsupp e x ω ω' (hνx x hx)).elim fun h1 h2 =>
      ⟨h1, h2.1, h2.2.1, h2.2.2.1⟩)
    (fun e x hx => hgd e x (hνx x hx)) hk hh ?_ hp0 hp1 hq0 hq1 hr0 hξ0 hpq0 hthrA hγt hw0n hw0w
    hw01 hpq he hWm hd hsp1
  intro v hv w hw j hj
  obtain ⟨hj4, hjg⟩ := mem_Icc.1 hj
  simp only [thrD2, delD2, BsD2]
  exact d2_whp Pe hPe0 hPe1 ν hν0 hr0 hr1 μp hμp0 hμp1 μg hμg0 hμg1
    (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
      r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
      (U k \ U (k + 1)) (p * q) γ)
    (fun e x ω ω' ω'' => muS_nonneg _ _ _ _ _ _ ω'') I D G A A0 Ms Md
    (fun e x ω ω' v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v) w0 hwd
    (fun e x ω ω' hx => (hsupp e x ω ω' hx).2.2.2.2) hsuppX hG hB4
    (fun e x ω ω' _ S => muS_sp (U := U) (k := k) _ (A x.1) _ hpq0 hγ1 hw01 hpb0 hpb
      (fun v _ => Wv_subset v) S)
    (fun e x ω ω' hx => by
      obtain ⟨-, hA, -, -, hS⟩ := hsupp e x ω ω' hx
      obtain ⟨hGI, hF⟩ := hdet x.1 hx
      refine ⟨hGI, fun v' _ => ⟨Wv_subset v', fun a ha => ⟨(mem_Wv.1 ha).2.1,
        fun hm => (mem_Wv.1 ha).2.2 (edgesOf_mono subset_union_left hm)⟩⟩,
        fun T hT => (hA T hT).2, fun T hT 𝒮 h𝒮 => hF T hT j hj 𝒮 h𝒮, fun T hT => ?_⟩
      rcases mem_union.1 hT with hT | hT
      · exact (hS.2.2.2.2.1 T hT).2.1
      · exact (hS.2.2.2.2.2.2.1 T hT).2.1)
    hp0 hp1 hCw hb hh9 ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1' hq2' hpb0 hpb1 hpbM hU hUk hn
    hm hr' hr'1 hp ha hy hz (hws j hj) hj4 hjg hv hw hzw hra hpa hε0 (hεW j hj) (hbε j hj) hγt

end Inst

end KSSS.Sec9
