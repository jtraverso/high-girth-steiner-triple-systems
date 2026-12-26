/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypD
public import KSSS.Sec9MatchW

/-!
# §9.3: `mcond_whp` instantiated

`W_v = Wv U k G (𝓜* ∪ 𝓜†) v`, `Vs = U_k ∖ U_{k+1}`, the link graphs of `𝒜` (the triangles of the
outcome `θ`), sparsification coins of law `muS` (the guarded law of issue 61(b): `bernLaw(spPi)`
when `TyB2` holds and the coin probabilities lie in `[0, 1]`, all coins `false` otherwise).

* `SuppM`: the support facts of `𝓜*` and `𝓜†` used here;
* `TyB2`: `TypEv` (`typ_whp`) together with B2 (`b2_whp`);
* `vertex_facts`: `typ_vertex` at every `v ∈ U_k ∖ U_{k+1}` under `TyB2` (with IG3 from the good
  event, IG0, B2 and the support facts);
* `lam_facts`: the `Λ`-bound of `mcond_whp` with `Λ = thr_A` (A4);
* `pw_zero_law`, `muS_sp`: the coin bound of `d2_whp` for the guarded law;
* **`mcond_inst`**: `Pr[∃ v ∈ U_k ∖ U_{k+1}, ¬MCond v] ≤ Pr[¬TypEv] + Pr[¬B2] +
  |U_k ∖ U_{k+1}| e^{−w₀^γ/240} + |U_k ∖ U_{k+1}||U_{k+1}| s^s/γ_t^s +
  |U_k ∖ U_{k+1}||U_{k+1}| Σ_j δ₂(j)`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The support facts of `𝓜*` and `𝓜†` used in §9.3 (`R` the reserve). -/
def SuppM (U : ℕ → Finset V) (k : ℕ) (G R Ms Md : Finset (Finset V)) : Prop :=
  (∀ T ∈ Ms, T.card = 3 ∧ tEdges T ⊆ G ∧ Disjoint (tEdges T) R) ∧
  (∀ T ∈ Ms, ∀ T' ∈ Ms, T ≠ T' → Disjoint (tEdges T) (tEdges T')) ∧
  (∀ T ∈ Md, T.card = 3 ∧ T ⊆ U k ∧ tEdges T ⊆ G ∧ T \ U (k + 1) ∈ tEdges T ∧
    T \ U (k + 1) ∉ edgesOf Ms ∧ (tEdges T).erase (T \ U (k + 1)) ⊆ R) ∧
  (∀ T ∈ Md, ∀ T' ∈ Md, T ≠ T' → Disjoint (tEdges T) (tEdges T'))

/-- `TypEv` at `Vs = U_k ∖ U_{k+1}` together with B2. -/
def TyB2 (U : ℕ → Finset V) (k : ℕ) (G A Ms Md : Finset (Finset V)) (R : Finset V → Bool)
    (gd : Prop) (r t thrU thrA : ℝ) : Prop :=
  TypEv U k G A Ms R gd (U k \ U (k + 1)) r t thrU thrA ∧ leftE U k G Ms ⊆ edgesOf Md

/-- **`typ_vertex` at every vertex of `U_k ∖ U_{k+1}`** under `TyB2`. -/
theorem vertex_facts {ξ5 γ : ℝ} {n₀ : ℕ}
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n₀ ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ5 →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ5 * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ5 : 0 ≤ ξ5)
    {U : ℕ → Finset V} {k ℓ h : ℕ} {G A Ms Md : Finset (Finset V)} {ω : Finset V → Bool}
    {p q r ξ t thrU thrA d : ℝ} {w0 : ℕ} {gd : Prop}
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hEven : EvenDeg G) (hIT : IterTyp U k ℓ G A p q ξ h) (hk : k < ℓ) (hh : 3 ≤ h)
    (hS : SuppM U k G (resR U k G ω) Ms Md) (hT : TyB2 U k G A Ms Md ω gd r t thrU thrA)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hξ0 : 0 ≤ ξ)
    (hw0n : (n₀ : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw0w : (w0 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw01 : 1 ≤ w0) (hpq : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q)
    (he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * (2 * thrU) ≤
      ξ5 * (p * q) ^ 2 * w0)
    (hd : d ≤ ξ5 * (w0 : ℝ) ^ γ) (hsp1 : spP (p * q) γ w0 ≤ 1) :
    ∀ v ∈ U k \ U (k + 1), w0 ≤ (Wv U k G (Ms ∪ Md) v).card ∧
      ((Wv U k G (Ms ∪ Md) v).card : ℝ) ≤
        r * ((1 + ξ) * p * (U (k + 1)).card) + t + 2 * thrU ∧
      Wv U k G (Ms ∪ Md) v ⊆ U (k + 1) ∧
      pProb (bernLaw (fun _ : ↥(linkG A v (Wv U k G (Ms ∪ Md) v)).edgeFinset =>
          spP (p * q) γ (Wv U k G (Ms ∪ Md) v).card))
        (fun ζ => ¬ RobustPM (rsub (linkG A v (Wv U k G (Ms ∪ Md) v)) ζ) d) ≤
        Real.exp (-((w0 : ℝ) ^ γ / 240)) := by
  intro v hv
  obtain ⟨hMs, hMsd, hMd, hMdd⟩ := hS
  obtain ⟨⟨-, hRC, hUD, -⟩, hB2⟩ := hT
  have hvU1 : v ∉ U (k + 1) := (mem_sdiff.1 hv).2
  have hig := ig3_at hIT hk hh (fun e he => (hG e he).2) hv
  have hne : ∀ a ∈ Wv U k G (Ms ∪ Md) v, v ≠ a := fun a ha h' => hvU1 (h' ▸ (mem_Wv.1 ha).1)
  have hMsR : Disjoint (edgesOf Ms) (resR U k G ω) := by
    refine disjoint_left.2 fun e he heR => ?_
    obtain ⟨he2, T, hT, heT⟩ := mem_edgesOf.1 he
    exact disjoint_left.1 (hMs T hT).2.2 (mem_tEdges.2 ⟨heT, he2⟩) heR
  have hMd' : ∀ T ∈ Md, T.card = 3 ∧ T ⊆ U k ∧ T \ U (k + 1) ∈ tEdges T ∧
      T \ U (k + 1) ∈ G ∧ T \ U (k + 1) ∉ edgesOf Ms := fun T hT =>
    ⟨(hMd T hT).1, (hMd T hT).2.1, (hMd T hT).2.2.2.1,
      (hMd T hT).2.2.1 (hMd T hT).2.2.2.1, (hMd T hT).2.2.2.2.1⟩
  have hD : ((uncX U k (Gstar U k G (resR U k G ω)) Ms v).card : ℝ) +
      (degL (leftE U k G Ms) v).card ≤ 2 * thrU := by
    have h1 := hUD v hv
    unfold GsOf at h1
    linarith [h1.1, h1.2]
  have hev := wv_even_at (v := v) hG hEven hMs hMsd (fun T hT => ⟨(hMd T hT).1,
    (hMd T hT).2.2.1, (hMd T hT).2.2.2.2.1, (hMd T hT).2.2.2.2.2⟩) hMdd hB2 hv
  exact typ_vertex h54 hγ0 hγ1 hξ5 hv (fun T hT => (hA T hT).1) hp0 hp1 hq0 hq1 hr0 hξ0 hig.1
    (fun a ha => hig.2.1 a (mem_Wv.1 ha).2.1 (hne a ha))
    (fun a ha b hb hab => hig.2.2 a b (mem_Wv.1 ha).2.1 (mem_Wv.1 hb).2.1 (hne a ha) (hne b hb)
      hab)
    (hRC v hv) hMsR hMd' hMdd hD hev hw0n hw0w hw01 hpq he hd hsp1

open Classical in
/-- **The `Λ`-bound** under `TypEv` (A4). -/
theorem lam_facts {U : ℕ → Finset V} {k : ℕ} {G A Ms Md : Finset (Finset V)} {ω : Finset V → Bool}
    {gd : Prop} {r t thrU thrA : ℝ} (hthrA : 0 ≤ thrA)
    (hT : TypEv U k G A Ms ω gd (U k \ U (k + 1)) r t thrU thrA) (v : V) :
    ∀ a ∈ Wv U k G (Ms ∪ Md) v, ∀ b ∈ Wv U k G (Ms ∪ Md) v,
      ((((U k \ U (k + 1)).filter (fun v' => v' ≠ v ∧
        IsLinkEdge A v' (Wv U k G (Ms ∪ Md) v') s(a, b))).card : ℕ) : ℝ) ≤ thrA := by
  intro a ha b hb
  by_cases hab : a = b
  · subst hab
    rw [lam_self, Nat.cast_zero]
    exact hthrA
  refine le_trans (Nat.cast_le.2 (lam_le_linkOv subset_rfl v a b)) ?_
  exact (hT.2.2.2 a (mem_Wv.1 ha).1 b (mem_Wv.1 hb).1 hab).le

/-- The point mass at the all-`false` coins. -/
theorem pw_zero_law {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    ∑ ω, pw (bernLaw (fun _ : ι => (0 : ℝ))) ω * f ω = f (fun _ => false) := by
  rw [sum_eq_single (fun _ => false)]
  · have : pw (bernLaw (fun _ : ι => (0 : ℝ))) (fun _ => false) = 1 := by
      unfold pw; exact prod_eq_one fun i _ => by simp [bernLaw]
    rw [this, one_mul]
  · intro ω _ hω
    obtain ⟨i, hi⟩ : ∃ i, ω i = true := by
      by_contra hc
      push_neg at hc
      exact hω (funext fun i => by simpa using hc i)
    have : pw (bernLaw (fun _ : ι => (0 : ℝ))) ω = 0 := by
      unfold pw; exact prod_eq_zero (mem_univ i) (by simp [bernLaw, hi])
    rw [this, zero_mul]
  · intro h; exact absurd (mem_univ _) h

open Classical in
/-- The guarded law of the sparsification coins (issue 61(b)). -/
noncomputable def muS (Ty : Prop) (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V)
    (c γ : ℝ) : (V × Sym2 V → Bool) → ℝ :=
  if Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1 then
    pw (bernLaw (spPi A Wf Vs c γ)) else pw (bernLaw (fun _ : V × Sym2 V => (0 : ℝ)))

theorem muS_pos {Ty : Prop} {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {c γ : ℝ}
    (h : Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1) :
    muS Ty A Wf Vs c γ = pw (bernLaw (spPi A Wf Vs c γ)) := by
  unfold muS; exact if_pos h

theorem muS_neg {Ty : Prop} {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {c γ : ℝ}
    (h : ¬ (Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1)) :
    muS Ty A Wf Vs c γ = pw (bernLaw (fun _ : V × Sym2 V => (0 : ℝ))) := by
  unfold muS; exact if_neg h

theorem zero_pmf : IsPMF (bernLaw (fun _ : V × Sym2 V => (0 : ℝ))) :=
  isPMF_bernLaw fun _ => ⟨le_rfl, zero_le_one⟩

theorem muS_nonneg (Ty : Prop) (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V)
    (c γ : ℝ) (ω : V × Sym2 V → Bool) : 0 ≤ muS Ty A Wf Vs c γ ω := by
  by_cases h : Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1
  · rw [muS_pos h]; exact pw_nonneg (isPMF_bernLaw h.2) ω
  · rw [muS_neg h]; exact pw_nonneg zero_pmf ω

theorem muS_sum (Ty : Prop) (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V)
    (c γ : ℝ) : ∑ ω, muS Ty A Wf Vs c γ ω = 1 := by
  by_cases h : Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1
  · rw [muS_pos h]; exact sum_pw (isPMF_bernLaw h.2)
  · rw [muS_neg h]; exact sum_pw zero_pmf

theorem spAll_false (A : Finset (Finset V)) (Wf : V → Finset V) (w0 : ℕ) (Vs : Finset V) :
    SpAll A Wf w0 (fun _ => false) Vs = ∅ := by
  refine eq_empty_of_forall_notMem fun T hT => ?_
  obtain ⟨v, -, hTv⟩ := mem_SpAll.1 hT
  obtain ⟨-, -, a, -, b, -, -, -, hω⟩ := mem_SpT.1 hTv
  exact Bool.false_ne_true hω

open Classical in
/-- **The coin bound of `d2_whp`** for the guarded law. -/
theorem muS_sp {U : ℕ → Finset V} {k : ℕ} (Ty : Prop) (A : Finset (Finset V)) (Wf : V → Finset V)
    {c γ : ℝ} (hc : 0 < c) (hγ1 : γ ≤ 1) {w0 : ℕ} (hw01 : 1 ≤ w0) {pb : ℝ} (hpb0 : 0 ≤ pb)
    (hpb : spP c γ w0 ≤ pb) (hW : ∀ v ∈ U k \ U (k + 1), Wf v ⊆ U (k + 1))
    (S : Finset (Finset V)) :
    ∑ ω, muS Ty A Wf (U k \ U (k + 1)) c γ ω *
      (if S ⊆ SpAll A Wf w0 ω (U k \ U (k + 1)) then 1 else 0) ≤ pb ^ S.card := by
  by_cases h : Ty ∧ ∀ i, 0 ≤ spPi A Wf (U k \ U (k + 1)) c γ i ∧
      spPi A Wf (U k \ U (k + 1)) c γ i ≤ 1
  · rw [muS_pos h]
    exact sp_coin_le h.2 (fun v hv => ⟨(mem_sdiff.1 hv).2, hW v hv⟩) hpb0
      (fun v _ hw => (spP_anti hc hγ1 hw01 hw).trans hpb) S
  · rw [muS_neg h, pw_zero_law (fun ω =>
      if S ⊆ SpAll A Wf w0 ω (U k \ U (k + 1)) then (1 : ℝ) else 0), spAll_false]
    by_cases hS : S ⊆ ∅
    · rw [if_pos hS, subset_empty.1 hS, card_empty, pow_zero]
    · rw [if_neg hS]; exact pow_nonneg hpb0 _

section Inst

variable {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
  {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]

open Classical in
/-- **`mcond_whp` instantiated** (§9.3, C2). -/
theorem mcond_inst (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (μ : Θ × (Finset V → Bool) → ℝ) (hμ0 : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1)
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
    {U : ℕ → Finset V} {k ℓ h g : ℕ} (G A : Θ → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    (gd : E → Θ × (Finset V → Bool) → Prop) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → Finset (Finset V))
    {p q r ξ t thrU thrA γt Wm : ℝ} {w0 s : ℕ} (thr2 δ2 : ℕ → ℝ)
    (hsupp : ∀ e x ω ω', μ x ≠ 0 → (∀ f ∈ G x.1, f.card = 2 ∧ f ⊆ U k) ∧
      (∀ T ∈ A x.1, T.card = 3 ∧ tEdges T ⊆ G x.1) ∧ EvenDeg (G x.1) ∧
      SuppM U k (G x.1) (resR U k (G x.1) x.2) (Ms e x ω) (Md e x ω ω'))
    (hgd : ∀ e x, μ x ≠ 0 → gd e x → IterTyp U k ℓ (G x.1) (A x.1) p q ξ h)
    (hk : k < ℓ) (hh : 3 ≤ h)
    (hd2 : ∀ v ∈ U k \ U (k + 1), ∀ w ∈ U (k + 1), ∀ j ∈ Icc 4 g, nest5 Pe μ μp μg
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
          (U k \ U (k + 1)) (p * q) γ)
        (fun e x ω ω' ω'' => if thr2 j < ((d2nb (A x.1)
          (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v) w0 ω'' (F j) (Bs e x ω ω' ω'')
          v w).card : ℝ) then 1 else 0) ≤ δ2 j)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hξ0 : 0 ≤ ξ)
    (hpq0 : 0 < p * q) (hthrA : 0 ≤ thrA) (hγt : 0 < γt)
    (hw0n : (n₀ : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw0w : (w0 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thrU)
    (hw01 : 1 ≤ w0) (hpq : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q)
    (he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * (2 * thrU) ≤
      ξ5 * (p * q) ^ 2 * w0)
    (hWm : r * ((1 + ξ) * p * (U (k + 1)).card) + t + 2 * thrU ≤ Wm)
    (hd : 2 * γt * max (spP (p * q) γ w0 * (spP (p * q) γ w0 * thrA) * Wm) 1 +
      ∑ j ∈ Icc 4 g, thr2 j ≤ ξ5 * (w0 : ℝ) ^ γ)
    (hsp1 : spP (p * q) γ w0 ≤ 1) :
    nest5 Pe μ μp μg
        (fun e x ω ω' => muS (TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x)
          r t thrU thrA) (A x.1) (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v)
          (U k \ U (k + 1)) (p * q) γ)
        (fun e x ω ω' ω'' => if ∀ v ∈ U k \ U (k + 1), MCond (A x.1)
          (fun v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v) (U k \ U (k + 1)) w0 ω'' g F
          (Bs e x ω ω' ω'') (fun _ => 2 * γt * max (spP (p * q) γ w0 *
            (spP (p * q) γ w0 * thrA) * Wm) 1 + ∑ j ∈ Icc 4 g, thr2 j) v
          then 0 else 1) ≤
      nest Pe μ μp μg (fun e x ω _ => if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x)
          (U k \ U (k + 1)) r t thrU thrA then 0 else 1) +
        nest Pe μ μp μg (fun e x ω ω' =>
          if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1) +
        (U k \ U (k + 1)).card * Real.exp (-((w0 : ℝ) ^ γ / 240)) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ((s : ℝ) ^ s / γt ^ s) +
        (U k \ U (k + 1)).card * (U (k + 1)).card * ∑ j ∈ Icc 4 g, δ2 j := by
  set Vs := U k \ U (k + 1) with hVs
  set Wf : E → ∀ x, Ωp x → Ωg → V → Finset V :=
    fun e x ω ω' v => Wv U k (G x.1) (Ms e x ω ∪ Md e x ω ω') v with hWf
  set Ty : E → ∀ x, Ωp x → Ωg → Prop := fun e x ω ω' =>
    TyB2 U k (G x.1) (A x.1) (Ms e x ω) (Md e x ω ω') x.2 (gd e x) r t thrU thrA with hTy
  set Gu : E → ∀ x, Ωp x → Ωg → Prop := fun e x ω ω' => Ty e x ω ω' ∧
    ∀ i, 0 ≤ spPi (A x.1) (Wf e x ω ω') Vs (p * q) γ i ∧
      spPi (A x.1) (Wf e x ω ω') Vs (p * q) γ i ≤ 1 with hGu
  set πm := spP (p * q) γ w0 with hπm
  set dd := 2 * γt * max (πm * (πm * thrA) * Wm) 1 + ∑ j ∈ Icc 4 g, thr2 j
    with hdd
  -- the per-vertex facts
  have hvf : ∀ e x ω ω', μ x ≠ 0 → Ty e x ω ω' → ∀ v ∈ Vs,
      w0 ≤ (Wf e x ω ω' v).card ∧ ((Wf e x ω ω' v).card : ℝ) ≤ Wm ∧
      Wf e x ω ω' v ⊆ U (k + 1) ∧
      pProb (bernLaw (fun _ : ↥(linkG (A x.1) v (Wf e x ω ω' v)).edgeFinset =>
          spP (p * q) γ (Wf e x ω ω' v).card))
        (fun ζ => ¬ RobustPM (rsub (linkG (A x.1) v (Wf e x ω ω' v)) ζ) dd) ≤
        Real.exp (-((w0 : ℝ) ^ γ / 240)) := by
    intro e x ω ω' hx hT
    obtain ⟨hG, hA, hEv, hS⟩ := hsupp e x ω ω' hx
    intro v hv
    obtain ⟨h1, h2, h3⟩ := vertex_facts h54 hγ0 hγ1 hξ5 hG hA hEv (hgd e x hx hT.1.1) hk hh hS hT
      hp0 hp1 hq0 hq1 hr0 hξ0 hw0n hw0w hw01 hpq he hd hsp1 v hv
    exact ⟨h1, h2.trans hWm, h3⟩
  have hπb : ∀ e x ω ω', μ x ≠ 0 → Ty e x ω ω' → ∀ i,
      0 ≤ spPi (A x.1) (Wf e x ω ω') Vs (p * q) γ i ∧
        spPi (A x.1) (Wf e x ω ω') Vs (p * q) γ i ≤ πm := fun e x ω ω' hx hT =>
    spPi_bounds (A x.1) (Wf e x ω ω') Vs hpq0 hγ1 hw01 fun v hv => (hvf e x ω ω' hx hT v hv).1
  have hmain := mcond_whp Pe hPe0 hPe1 μ hμ0 hμ1 μp hμp0 hμp1 μg hμg0 hμg1
    (fun e x ω ω' => muS (Ty e x ω ω') (A x.1) (Wf e x ω ω') Vs (p * q) γ)
    (fun e x ω ω' ω'' => muS_nonneg _ _ _ _ _ _ ω'')
    (fun e x ω ω' _ => muS_sum _ _ _ _ _ _)
    (fun e x ω ω' => A x.1) Wf Vs (U (k + 1)) w0 g F Bs Gu (c := p * q) (γ := γ) (πm := πm)
    (Λ := thrA) (γt := γt) (Wm := Wm) (ε := Real.exp (-((w0 : ℝ) ^ γ / 240)))
    (s := s) thr2 δ2 ?_ hd2 hw01 (Real.exp_pos _).le hγt
  swap
  · intro e x ω ω' hx hG
    refine ⟨muS_pos hG, hG.2, fun i => (hπb e x ω ω' hx hG.1 i).2, fun v hv => ?_⟩
    obtain ⟨h1, h2, h3, h4⟩ := hvf e x ω ω' hx hG.1 v hv
    exact ⟨h1, h2, h3, lam_facts hthrA hG.1.1 v, h4⟩
  refine hmain.trans ?_
  have hGu' : nest Pe μ μp μg (fun e x ω ω' =>
      @ite ℝ (Gu e x ω ω') (Classical.propDecidable _) 0 1) ≤
      nest Pe μ μp μg (fun e x ω _ => if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x)
          Vs r t thrU thrA then 0 else 1) +
        nest Pe μ μp μg (fun e x ω ω' =>
          if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1) := by
    rw [← nest_add]
    refine nest_mono hPe0 hμ0 hμp0 hμg0 fun e x ω ω' hx => ?_
    by_cases hT : TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x) Vs r t thrU thrA
    · by_cases hB : leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω')
      · have hTy : Ty e x ω ω' := ⟨hT, hB⟩
        have hg : Gu e x ω ω' := ⟨hTy, fun i => ⟨(hπb e x ω ω' hx hTy i).1,
          (hπb e x ω ω' hx hTy i).2.trans hsp1⟩⟩
        rw [if_pos hg, if_pos hT, if_pos hB]; norm_num
      · rw [if_neg hB]
        have : (0 : ℝ) ≤ if TypEv U k (G x.1) (A x.1) (Ms e x ω) x.2 (gd e x) Vs r t thrU thrA
            then 0 else 1 := by split_ifs <;> norm_num
        have : @ite ℝ (Gu e x ω ω') (Classical.propDecidable _) 0 1 ≤ 1 := by
          split_ifs <;> norm_num
        linarith
    · rw [if_neg hT]
      have : (0 : ℝ) ≤ if leftE U k (G x.1) (Ms e x ω) ⊆ edgesOf (Md e x ω ω') then 0 else 1 := by
        split_ifs <;> norm_num
      have : @ite ℝ (Gu e x ω ω') (Classical.propDecidable _) 0 1 ≤ 1 := by
        split_ifs <;> norm_num
      linarith
  linarith

end Inst

end KSSS.Sec9
