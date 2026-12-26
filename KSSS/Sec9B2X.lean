/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9B2W

/-!
# §9.2: property B2 with high probability

**`b2_whp`**: on the nested space (coupling coins `e`, `(θ, R)`, process coins, greedy coins),
the probability that some leftover internal edge is not covered by `𝓜†` is at most

`η + |P|e^{−r³s₀/20} + N s^s/γ^s + |P| Σ_{4 ≤ j ≤ g} 2(js)^{js}/γ^s`,

`P` the internal pairs of `U_k ∖ U_{k+1}` (`PairsIn`): the four failure sources of `b2_split`
(A3/good event, basic candidates by `basic_lower`, leftover degrees by `degL_tail`, forbidden
candidates by Lemma 7.7 + Cor. 2.7 (`tail_nest`) with the joint bound (9.1) (`consist_inst`)).
The avoidance `AvoidsF (𝓘 ∪ 𝓓 ∪ 𝓜*)` is the hypothesis `hA2` (discharged by `avoidsF_MsOf`
when `Jf` is `Jout`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- The internal pairs of `U_k ∖ U_{k+1}`. -/
noncomputable def PairsIn (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V) :=
  univ.filter (fun f => f.card = 2 ∧ f ⊆ U k \ U (k + 1))

/-- The threshold for `X(𝔏_{f,j})(ℛ)` (Lemma 7.7 + Corollary 2.7). -/
noncomputable def thrL (U : ℕ → Finset V) (k : ℕ) (C' y r p γ : ℝ) (j : ℕ) : ℝ :=
  2 * γ * ((2 * C') ^ j * (((k : ℝ) + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 *
    (U (k + 1)).card))

open Classical in
/-- **B2 with high probability.** -/
theorem b2_whp {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g T : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (G A I D : Θ → Finset (Finset V))
    (Jf : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → ℕ →
      Finset (Finset (Finset V)))
    (Good : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop)
    {p q r β β8 K8 α8 Cw b a1 a2 η Q y z ε γ s0 c0 : ℝ} {c s : ℕ} (m : ℕ)
    (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ) ∧ (∀ t ∈ I θ ∪ D θ, t.card = 3) ∧
      Disjoint (I θ) (D θ) ∧ Disjoint (G θ) (edgesOf (I θ ∪ D θ)))
    (hIG4 : ∀ θ, ν θ ≠ 0 → ∀ t ∈ A θ, AvoidsF g F (insert t (I θ ∪ D θ)))
    (hA2 : ∀ e x ω, ν x.1 ≠ 0 → AvoidsF g F (I x.1 ∪ D x.1 ∪
      MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω))
    (hm : ∀ θ, ν θ ≠ 0 → (G θ).card ≤ m)
    (hs0 : ∀ θ, ν θ ≠ 0 → ∀ f ∈ G θ, f ⊆ U k \ U (k + 1) →
      s0 ≤ ((extIn (A θ) {f} (U (k + 1))).card : ℝ))
    (hwd : GWD EG U k p Cw b ν G I D)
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
    (hη : 0 ≤ η) (hK8 : 0 ≤ K8) (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCw : 0 ≤ Cw)
    (hb : 0 ≤ b) (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hQ : 1 ≤ Q)
    (hq1 : p ^ 3 * a1 ≤ Q * (p / (U k).card)) (hq2 : a2 * (1 / (c : ℝ)) ≤ Q * (p / (U k).card))
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hws : ∀ j ∈ Icc 4 g, IsWellSpread U k j y z (F j))
    (hyz : z ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεW : ∀ j ∈ Icc 4 g,
      ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ j ≤ 1)
    (hεN : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α8 β8 ≤ ε ^ s)
    (hbε : ∀ j ∈ Icc 4 g, ∀ m' ≤ j * s, (2 * (4 * max Cw 1 ^ 3 * Q)) ^ m' *
      (b + 2 * h81 (Fintype.card V) (U k).card b α8 β8 +
        b * (2 * h81 (Fintype.card V) (U k).card b α8 β8) + η) ≤ ε ^ m')
    (hγ : 0 < γ) (hc0 : c0 ≤ r ^ 2 * s0 / 2)
    (hcc : (c : ℝ) ≤ c0 - ∑ j ∈ Icc 4 g, thrL U k (4 * max Cw 1 ^ 3 * Q) y r p γ j -
      2 * (2 * γ * max (a2 * (U k).card) 1)) :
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
          c m ω') then 0 else 1) ≤
      η + (PairsIn U k).card * Real.exp (-(r ^ 3 * s0 / 20)) +
        Fintype.card V * ((s : ℝ) ^ s / γ ^ s) +
        (PairsIn U k).card * ∑ j ∈ Icc 4 g, 2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γ ^ s := by
  set E0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => GsOf U k (G x.1) x.2 with hE0d
  set A0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => AsOf U k (G x.1) (A x.1) p q x.2
    with hA0d
  set C' : ℝ := 4 * max Cw 1 ^ 3 * Q with hC'd
  set h8 : ℝ := 2 * h81 (Fintype.card V) (U k).card b α8 β8 with hh8
  set gd : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop :=
    fun e x => Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (E0 x) (A0 x) (Jf e x) with hgdd
  set Ms : (e : Fin T → Finset (Finset V) → Bool) → (x : Θ × (Finset V → Bool)) →
      (Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) → Finset (Finset V) :=
    fun e x ω => MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω with hMsd
  have hth : ∀ x, 0 ≤ resPi U k r x ∧ resPi U k r x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ pw (bernLaw (resPi U k r)) ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hμ : ∀ x : Θ × (Finset V → Bool), 0 ≤ ν x.1 * pw (bernLaw (resPi U k r)) x.2 :=
    fun x => mul_nonneg (hν0 x.1) (hP0 x.2)
  have hμ1 := sum_mu_one (Θ := Θ) hν1 hth
  have hpmfp : ∀ x : Θ × (Finset V → Bool), IsPMF (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) :=
    fun x => isPMF_unifP (Nat.factorial_pos _)
  have hpmfg : IsPMF (unifP m (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hPe0 := PeB_nonneg (U := U) (k := k) hn hβ1 (T := T)
  have hPe1 := sum_PeB (U := U) (k := k) hn hβ1 T
  have hνx : ∀ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 ≠ 0 →
      ν x.1 ≠ 0 := fun x hx h => hx (by rw [h, zero_mul])
  -- step 1: the pointwise split
  refine le_trans (nest_mono hPe0 hμ (fun x ω => pw_nonneg (hpmfp x) ω) (pw_nonneg hpmfg)
    (g := fun e x ω ω' =>
      ((if gd e x then 0 else 1) +
      ∑ f ∈ PairsIn U k, (if f ∈ G x.1 ∧
        ((basicG (A x.1) (resR U k (G x.1) x.2) f).card : ℝ) < c0 then 1 else 0)) +
      ∑ v : V, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((degL (leftE U k (G x.1) (Ms e x ω)) v).card : ℝ) then 1 else 0) +
      ∑ f ∈ PairsIn U k, ∑ j ∈ Icc 4 g, (if thrL U k C' y r p γ j < Xc (Lcfg U k (F j) f)
        (rSet (I x.1) (D x.1) (resR U k (G x.1) x.2) (Ms e x ω)
          (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1) (Ms e x ω) c m ω'))
        then 1 else 0)) ?_) ?_
  · intro e x ω ω' hx
    have hθ := hνx x hx
    obtain ⟨hG1, hA1, -, -, hGID⟩ := hamb x.1 hθ
    exact b2_split x.2 hc ω' hG1 hA1 hGID (hIG4 x.1 hθ) (hA2 e x ω hθ) (hm x.1 hθ) (PairsIn U k)
      (fun f hf hfU => mem_filter.2 ⟨mem_univ _, (hG1 f hf).1, hfU⟩) (gd e x)
      (thrL U k C' y r p γ) hcc
  rw [nest_add, nest_add, nest_add]
  -- the four terms
  have t1 : nest (PeB U k β (T := T)) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x _ _ => if gd e x then (0 : ℝ) else 1) ≤ η := by
    rw [nest_dep1 _ _ (fun x => sum_pw (hpmfp x)) (sum_pw hpmfg)]
    exact hfail
  have t2 : nest (PeB U k β (T := T)) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x _ _ => ∑ f ∈ PairsIn U k, (if f ∈ G x.1 ∧
        ((basicG (A x.1) (resR U k (G x.1) x.2) f).card : ℝ) < c0 then (1 : ℝ) else 0)) ≤
      (PairsIn U k).card * Real.exp (-(r ^ 3 * s0 / 20)) := by
    rw [nest_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨-, hf2, hfU⟩ := mem_filter.1 hf
    rw [nest_dep1 _ _ (fun x => sum_pw (hpmfp x)) (sum_pw hpmfg)]
    have hb1 := basic_term hν0 hν1 G A hr0 hr1 (fun θ hθ => (hamb θ hθ).2.1) hs0 hc0 hf2 hfU
    calc ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
          (if f ∈ G x.1 ∧ ((basicG (A x.1) (resR U k (G x.1) x.2) f).card : ℝ) < c0
            then (1 : ℝ) else 0)
        ≤ ∑ e : Fin T → Finset (Finset V) → Bool, PeB U k β e * Real.exp (-(r ^ 3 * s0 / 20)) :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left hb1 (hPe0 e)
      _ = Real.exp (-(r ^ 3 * s0 / 20)) := by rw [← sum_mul, hPe1, one_mul]
  have t3 : nest (PeB U k β (T := T)) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω _ => ∑ v : V, (if gd e x ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((degL (leftE U k (G x.1) (Ms e x ω)) v).card : ℝ) then (1 : ℝ) else 0)) ≤
      Fintype.card V * ((s : ℝ) ^ s / γ ^ s) := by
    rw [nest_sum]
    refine le_trans (sum_le_sum (g := fun _ => (s : ℝ) ^ s / γ ^ s) fun v _ => ?_) (le_of_eq ?_)
    swap
    · rw [sum_const, card_univ, nsmul_eq_mul]
    rw [nest_dep2 _ _ _ (sum_pw hpmfg)]
    refine sum2_le hPe0 hPe1 hμ hμ1 _ fun e x hx => ?_
    have hθ := hνx x hx
    have hG2 : ∀ e ∈ G x.1, e.card = 2 := fun e he => ((hamb x.1 hθ).1 e he).1
    exact deg_term (Jf := Jf e x) (gd e x) (fun h => ⟨h.2, (hGood e x hθ h.1).2⟩) v hG2
      (internal_mem_Gs x.2 hG2)
      (fun f hf => ((hamb x.1 hθ).1 f (mem_Gstar.1 hf).1).2) hε0 hε1 hεN hh hγ
  have t4 : nest (PeB U k β (T := T)) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial) =>
        pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω ω' => ∑ f ∈ PairsIn U k, ∑ j ∈ Icc 4 g, (if thrL U k C' y r p γ j <
        Xc (Lcfg U k (F j) f) (rSet (I x.1) (D x.1) (resR U k (G x.1) x.2) (Ms e x ω)
          (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1) (Ms e x ω) c m ω'))
        then (1 : ℝ) else 0)) ≤
      (PairsIn U k).card * ∑ j ∈ Icc 4 g, 2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γ ^ s := by
    rw [nest_sum, ← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun f hf => ?_
    obtain ⟨-, hf2, hfU⟩ := mem_filter.1 hf
    rw [nest_sum]
    refine sum_le_sum fun j hj => ?_
    have hC : 1 ≤ 2 * C' := by
      have h1 : 1 ≤ max Cw 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
      rw [hC'd]; nlinarith
    have hb' : 0 ≤ b + h8 + b * h8 + η := by
      have := h81_nonneg (Fintype.card V) (U k).card b α8 β8
      have : 0 ≤ h8 := by rw [hh8]; linarith
      positivity
    exact tail_nest hPe0 hμ (fun x ω => pw_nonneg (hpmfp x) ω) (pw_nonneg hpmfg)
      (fun e x ω ω' => rSet (I x.1) (D x.1) (resR U k (G x.1) x.2) (Ms e x ω)
        (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1) (Ms e x ω) c m ω'))
      hU hn hr0 hr1 hp0 hp1 hy hz (hws j hj) (mem_Icc.1 hj).1 hf2 hfU hyz hC hb' hε0 (hεW j hj)
      (hbε j hj) hγ fun 𝒰 _ =>
        consist_inst ν hν0 G A I D Jf Good m hn hβ1 hr0 hr1 hamb hwd hJ2 hGood hfail hK8 hc hp0 hp1
          hCw hb ha10 ha11 ha20 ha21 hQ hq1 hq2 𝒰
  linarith

end KSSS.Sec9
