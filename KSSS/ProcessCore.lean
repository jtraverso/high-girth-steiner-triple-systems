/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessGoodB

/-!
# §8: the core of Theorem 8.4 (trajectories hold w.h.p. as long as the crude bounds hold)

The probabilistic part of the proof of Theorem 8.4, with Lemma 8.6 (the crude bounds) and the
`n^β` parameter regime left as explicit inputs:

* the tracked statistics: edges `e ∈ E(0)` with a sign (`edgeIdx`), configurations
  `(T, j, c)`, `T ∈ 𝒜(0)`, `4 ≤ j ≤ g`, `c ≤ j − 4`, with a sign (`cfgIdx`);
* `CrudeC`: the crude one-step bounds (condition (C)) `|Δ|𝒳_e|| ≤ W_e`, `|Δ|𝔛_{T,j,c}|| ≤ W_{j,c}`;
* `OtherS t S`: the crude bounds `CrudeA`, `CrudeC`, the invariant of the process, `𝒜 ⊆ 𝒜(0)`,
  `|E(t)| = |E(0)| − 3t` and `t < L` (`= τ_cut`); `GoodS = OnTraj ∧ OtherS` (`t < τ_stop`);
* **`traj_whp`**: the probability that the crude bounds hold at every time `t < L` at which all
  statistics have been on their trajectories (the conclusion of Lemma 8.6), but some statistic is
  off its trajectory at some time `t ≤ L`, is at most
  `(L + 1)(2|E(0)| b_edge + Σ_{T,j,c,±} b_{j,c})` with the Freedman bounds
  `b = exp(−λ²/(4(W + Δ)(λ + 2L(s + Δ))))` (`s = sxEdge`, `sxCfg` from condition (B)).

The remaining inputs are explicit: the trajectory increments `|Δf| + |Δε| ≤ Δ` and the initial
conditions `|X(0) − f(0)| ≤ ε(0) − λ` (both deterministic statements about the initial data).
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- The crude one-step bounds (condition (C)). -/
def CrudeC (Jf : ℕ → Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (g : ℕ) (We : ℝ)
    (Wc : ℕ → ℕ → ℝ) (S : PState V) : Prop :=
  (∀ e ∈ uncov E0 S, ∀ Ts ∈ S.A \ Xe S e,
    ((Xe S e).card : ℝ) - (Xe (stepT ((Icc 4 g).biUnion Jf) S Ts) e).card ≤ We) ∧
  (∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j → ∀ Ts ∈ keepT ((Icc 4 g).biUnion Jf) S T,
    |((XT (Jf j) (stepT ((Icc 4 g).biUnion Jf) S Ts) T c).card : ℝ) - (XT (Jf j) S T c).card| ≤
      Wc j c)

/-- The non-trajectory part of the good event. -/
def OtherS (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    (E0r A0r C eps Wn We : ℝ) (Wc : ℕ → ℕ → ℝ) (L t : ℕ) (S : PState V) : Prop :=
  CrudeA Jf g E0r A0r C eps Wn S ∧ CrudeC Jf E0 g We Wc S ∧ Inv ((Icc 4 g).biUnion Jf) S ∧
    S.A ⊆ A0 ∧ ((uncov E0 S).card : ℝ) = E0r - 3 * t ∧ t < L

/-- The good event `t < τ_stop`. -/
def GoodS (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g B : ℕ)
    (E0r A0r C eps Wn We : ℝ) (J : ℕ → ℝ) (Wc : ℕ → ℕ → ℝ) (L t : ℕ) (S : PState V) : Prop :=
  OnTraj Jf E0 g B E0r A0r eps J t S ∧ OtherS Jf E0 A0 g E0r A0r C eps Wn We Wc L t S

/-- The pairs `(j, c)` with `4 ≤ j ≤ g`, `c + 4 ≤ j`. -/
def jcSet (g : ℕ) : Finset (ℕ × ℕ) := ((Icc 4 g) ×ˢ range g).filter (fun x => x.2 + 4 ≤ x.1)

theorem mem_jcSet {g j c : ℕ} : (j, c) ∈ jcSet g ↔ j ∈ Icc 4 g ∧ c + 4 ≤ j := by
  unfold jcSet
  rw [mem_filter, mem_product, mem_range]
  constructor
  · rintro ⟨⟨hj, _⟩, h⟩; exact ⟨hj, h⟩
  · rintro ⟨hj, h⟩; exact ⟨⟨hj, by have := (mem_Icc.1 hj).2; omega⟩, h⟩

/-- The sign `±1`. -/
noncomputable def sgn (b : Bool) : ℝ := if b then 1 else -1

theorem sgn_cases (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by cases b <;> simp [sgn]

/-- The edge statistics (with sign). -/
def edgeIdx (E0 : Finset (Finset V)) : Finset (Finset V × Bool) := E0 ×ˢ univ

/-- The configuration statistics (with sign). -/
def cfgIdx (A0 : Finset (Finset V)) (g : ℕ) : Finset ((Finset V × (ℕ × ℕ)) × Bool) :=
  (A0 ×ˢ jcSet g) ×ˢ univ

/-- The index type of all tracked statistics. -/
abbrev StatIdx (V : Type*) := (Finset V × Bool) ⊕ ((Finset V × (ℕ × ℕ)) × Bool)

/-- Activity of a statistic. -/
def actK (E0 : Finset (Finset V)) : StatIdx V → ℕ → PState V → Prop
  | Sum.inl (e, _), _, S => e ∈ uncov E0 S
  | Sum.inr ((T, _), _), _, S => T ∈ S.A

/-- The value of a statistic. -/
noncomputable def statK (Jf : ℕ → Finset (Finset (Finset V))) (g B : ℕ) (E0r A0r eps : ℝ)
    (J : ℕ → ℝ) : StatIdx V → ℕ → PState V → ℝ
  | Sum.inl (e, b), t, S => statE (fun i : ℕ => fedge g E0r A0r J i)
      (fun i : ℕ => eedge B eps E0r i) (sgn b) e t S
  | Sum.inr ((T, (j, c)), b), t, S => statC (Jf j) (fun i : ℕ => fjc g E0r A0r J j c i)
      (fun i : ℕ => ejc B eps E0r A0r j c i) (sgn b) T c t S

/-- Both signs nonpositive means on the trajectory. -/
theorem abs_le_of_sgn {x f ep : ℝ} (h1 : 1 * (x - f) - ep ≤ 0) (h2 : -1 * (x - f) - ep ≤ 0) :
    |x - f| ≤ ep := by
  rw [abs_le]; constructor <;> linarith

theorem onTraj_of_stats (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V))
    {g B : ℕ} {E0r A0r eps : ℝ} {J : ℕ → ℝ} {t : ℕ} {S : PState V} (hA : S.A ⊆ A0)
    (h : ∀ k ∈ (edgeIdx E0).image Sum.inl ∪ (cfgIdx A0 g).image Sum.inr,
      actK E0 k t S → statK Jf g B E0r A0r eps J k t S ≤ 0) :
    OnTraj Jf E0 g B E0r A0r eps J t S := by
  constructor
  · intro e he
    have hE : e ∈ E0 := (mem_sdiff.1 he).1
    have m : ∀ b : Bool, (Sum.inl (e, b) : StatIdx V) ∈
        (edgeIdx E0).image Sum.inl ∪ (cfgIdx A0 g).image Sum.inr := fun b =>
      mem_union_left _ (mem_image_of_mem _ (mem_product.2 ⟨hE, mem_univ _⟩))
    have h1 := h _ (m true) he
    have h2 := h _ (m false) he
    simp only [statK, statE, sgn] at h1 h2
    exact abs_le_of_sgn (by simpa using h1) (by simpa using h2)
  · intro T hT j hj c hc
    have m : ∀ b : Bool, (Sum.inr ((T, (j, c)), b) : StatIdx V) ∈
        (edgeIdx E0).image Sum.inl ∪ (cfgIdx A0 g).image Sum.inr := fun b =>
      mem_union_right _ (mem_image_of_mem _
        (mem_product.2 ⟨mem_product.2 ⟨hA hT, mem_jcSet.2 ⟨hj, hc⟩⟩, mem_univ _⟩))
    have h1 := h _ (m true) hT
    have h2 := h _ (m false) hT
    simp only [statK, statC, sgn] at h1 h2
    exact abs_le_of_sgn (by simpa using h1) (by simpa using h2)

/-- **Union bound** with a bound depending on the statistic. -/
theorem exit_union' {κ : Type*} {L M : ℕ} (hM : 0 < M) (stats : Finset κ)
    (Bad : κ → ℕ → (Fin L → Fin M) → Prop) (b : κ → ℝ)
    (h : ∀ k ∈ stats, ∀ τ ≤ L, pProb (unifP L M) (Bad k τ) ≤ b k) :
    pProb (unifP L M) (fun ω => ∃ τ ∈ range (L + 1), ∃ k ∈ stats, Bad k τ ω) ≤
      ((L : ℝ) + 1) * ∑ k ∈ stats, b k := by
  have hP := isPMF_unifP (L := L) hM
  refine (pProb_exists_le hP (range (L + 1)) _).trans ?_
  calc ∑ τ ∈ range (L + 1), pProb (unifP L M) (fun ω => ∃ k ∈ stats, Bad k τ ω)
      ≤ ∑ τ ∈ range (L + 1), ∑ k ∈ stats, pProb (unifP L M) (Bad k τ) :=
        sum_le_sum fun τ _ => pProb_exists_le hP stats _
    _ ≤ ∑ _τ ∈ range (L + 1), ∑ k ∈ stats, b k :=
        sum_le_sum fun τ hτ => sum_le_sum fun k hk =>
          h k hk τ (by have := mem_range.1 hτ; omega)
    _ = ((L : ℝ) + 1) * ∑ k ∈ stats, b k := by
        rw [sum_const, card_range, nsmul_eq_mul]; push_cast; ring

/-- `2 e_edge ≤ f_edge` before `τ_cut`. -/
theorem two_eedge_le {g B : ℕ} {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ}
    (hp : DriftParams g B E0r A0r C eps Pmin Wn J) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) : 2 * eedge B eps E0r t ≤ fedge g E0r A0r J t := by
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  rw [show eedge B eps E0r t = eps / pt E0r t ^ B from rfl, fedge_eq]
  exact ratio_ef (div_pos hp.hA hp.hE) hp.hPm hPP
    (exp_neg_rho_ge hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3.le) (Real.exp_pos _) hp.hef

/-- On the trajectory, an uncovered edge lies in an available triangle. -/
theorem card_A_pos_of_onTraj (Jf : ℕ → Finset (Finset (Finset V))) (E0 : Finset (Finset V))
    {g B : ℕ} {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ}
    (hp : DriftParams g B E0r A0r C eps Pmin Wn J) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) {S : PState V} (htr : OnTraj Jf E0 g B E0r A0r eps J t S)
    {e : Finset V} (he : e ∈ uncov E0 S) : 0 < S.A.card := by
  have h2 := two_eedge_le hp htE hPP
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 (by linarith) (by linarith [hp.heps])
  have h1 := (abs_le.1 (htr.1 e he)).1
  have hX : (0 : ℝ) < (Xe S e).card := by linarith [hp.heps]
  have : 0 < (Xe S e).card := by exact_mod_cast hX
  exact lt_of_lt_of_le this (card_le_card (filter_subset _ _))

/-- **The core of Theorem 8.4.** -/
theorem traj_whp (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V))
    {g B L : ℕ} {E0r A0r C eps Pmin Wn We DtE lamE : ℝ} {J : ℕ → ℝ}
    (Wc DtC lamC : ℕ → ℕ → ℝ)
    (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (hE0 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3)
    (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0) (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    (hE0r : E0r = E0.card) (hL : 0 < L)
    (hLt : ∀ t < L, 3 * ((t : ℝ) + 1) < E0r ∧ Pmin ≤ pt E0r t)
    (hWe : 0 ≤ We) (hWc : ∀ j c, 0 ≤ Wc j c) (hDtE : 0 < DtE) (hDtC : ∀ j c, 0 < DtC j c)
    (hlamE : 0 < lamE) (hlamC : ∀ j c, 0 < lamC j c)
    (htrE : ∀ i < L, |fedge g E0r A0r J ((i + 1 : ℕ) : ℝ) - fedge g E0r A0r J (i : ℝ)| +
      |eedge B eps E0r ((i + 1 : ℕ) : ℝ) - eedge B eps E0r (i : ℝ)| ≤ DtE)
    (htrC : ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j → ∀ i < L,
      |fjc g E0r A0r J j c ((i + 1 : ℕ) : ℝ) - fjc g E0r A0r J j c (i : ℝ)| +
      |ejc B eps E0r A0r j c ((i + 1 : ℕ) : ℝ) - ejc B eps E0r A0r j c (i : ℝ)| ≤ DtC j c)
    (hinitE : ∀ e ∈ E0, |((Xe ⟨∅, A0⟩ e).card : ℝ) - fedge g E0r A0r J 0| ≤
      eedge B eps E0r 0 - lamE)
    (hinitC : ∀ T ∈ A0, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
      |((XT (Jf j) ⟨∅, A0⟩ T c).card : ℝ) - fjc g E0r A0r J j c 0| ≤
        ejc B eps E0r A0r j c 0 - lamC j c) :
    pProb (unifP L A0.card.factorial)
        (fun ω => (∀ t < L, (∀ i ≤ t, OnTraj Jf E0 g B E0r A0r eps J i (run ((Icc 4 g).biUnion Jf) A0 i ω)) →
            CrudeA Jf g E0r A0r C eps Wn (run ((Icc 4 g).biUnion Jf) A0 t ω) ∧
            CrudeC Jf E0 g We Wc (run ((Icc 4 g).biUnion Jf) A0 t ω)) ∧
          ∃ t ≤ L, ¬ OnTraj Jf E0 g B E0r A0r eps J t (run ((Icc 4 g).biUnion Jf) A0 t ω)) ≤
      ((L : ℝ) + 1) * (∑ _k ∈ edgeIdx E0,
          Real.exp (-(lamE ^ 2 / (2 * (2 * (We + DtE)) *
            (lamE + 2 * ((L : ℝ) * (sxEdge g C E0r A0r + DtE)))))) +
        ∑ k ∈ cfgIdx A0 g,
          Real.exp (-(lamC k.1.2.1 k.1.2.2 ^ 2 / (2 * (2 * (Wc k.1.2.1 k.1.2.2 + DtC k.1.2.1 k.1.2.2)) *
            (lamC k.1.2.1 k.1.2.2 + 2 * ((L : ℝ) *
              (sxCfg g C E0r A0r Pmin k.1.2.1 k.1.2.2 + DtC k.1.2.1 k.1.2.2))))))) := by
  classical
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set M := A0.card.factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hM
  have hJ2 : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card := by
    intro 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    rw [hsize j hj 𝓔 hE]; have := (mem_Icc.1 hj).1; omega
  set G := GoodS Jf E0 A0 g B E0r A0r C eps Wn We J Wc L with hG
  set stats : Finset (StatIdx V) := (edgeIdx E0).image Sum.inl ∪ (cfgIdx A0 g).image Sum.inr
  set act := actK (V := V) E0
  set stat := statK Jf g B E0r A0r eps J
  -- the structural facts at a good state
  have hstr : ∀ t (S : PState V), G t S →
      Inv 𝔍 S ∧ (∀ T ∈ S.A, T.card = 3) ∧ (∀ T ∈ S.A, tEdges T ⊆ E0) ∧
      (∀ T ∈ S.A, 2 ≤ T.card) ∧ 3 * ((t : ℝ) + 1) < E0r ∧ Pmin ≤ pt E0r t := by
    intro t S hS
    obtain ⟨_, _, _, hI, hA, _, htL⟩ := hS
    refine ⟨hI, fun T hT => hA03 T (hA hT), fun T hT => hA0E T (hA hT),
      fun T hT => by rw [hA03 T (hA hT)]; omega, (hLt t htL).1, (hLt t htL).2⟩
  -- per-statistic exit bounds
  set Bad : StatIdx V → ℕ → (Fin L → Fin M) → Prop := fun k τ ω =>
    (∀ i < τ, G i (run 𝔍 A0 i ω)) ∧ act k τ (run 𝔍 A0 τ ω) ∧
      0 < stat k τ (run 𝔍 A0 τ ω) with hBad
  have hedge : ∀ x ∈ edgeIdx E0, ∀ τ ≤ L, pProb (unifP L M) (Bad (Sum.inl x) τ) ≤
      Real.exp (-(lamE ^ 2 / (2 * (2 * (We + DtE)) *
        (lamE + 2 * ((L : ℝ) * (sxEdge g C E0r A0r + DtE)))))) := by
    rintro ⟨e, b⟩ hx τ hτ
    have heE : e ∈ E0 := (mem_product.1 hx).1
    have he2 := hE0 e heE
    set Ge : ℕ → PState V → Prop := fun i S => G i S ∧ e ∈ uncov E0 S
    have h := edge_exit 𝔍 A0 E0 hL Ge he2 (sx := sxEdge g C E0r A0r) (fun i : ℕ => fedge g E0r A0r J i)
      (fun i : ℕ => eedge B eps E0r i) (sgn_cases b) hWe
      (by
        have hK3 := Kthr_ge (g := g) hp.hC
        have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
        have : 0 ≤ Kthr g C + ((g : ℝ) + 7) / 2 := by linarith
        exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) this)
          (div_pos hp.hA hp.hE).le) hp.hE.le)
      hDtE hlamE
      (fun i S h => by
        obtain ⟨_, _, _, h2, h3, h4⟩ := hstr i S h.1
        exact ⟨card_A_pos_of_onTraj Jf E0 hp h3 h4 h.1.1 h.2, h.2, h2⟩)
      (fun i S h => by
        obtain ⟨hI, h3, hAE, _, h5, h6⟩ := hstr i S h.1
        exact edge_good_drift Jf hp E0 hE0 hsize hI h3 hAE h5 h6 h.1.2.2.2.2.2.1 h.1.1
          h.1.2.1 h.2 (sgn_cases b))
      (fun i S h => h.1.2.2.1.1 e h.2)
      (fun i S h => by
        obtain ⟨hI, h3, hAE, _, h5, h6⟩ := hstr i S h.1
        exact edge_exp_good Jf hp E0 hE0 hsize hI h3 hAE h5 h6 h.1.2.2.2.2.2.1 h.1.1
          h.1.2.1 h.2)
      (fun i hi => htrE i hi)
      (by
        have h0 := hinitE e heE
        simp only [statE, Nat.cast_zero]
        rcases sgn_cases b with hb | hb <;> rw [hb] <;> rw [abs_le] at h0 <;> linarith)
      hτ
    refine le_trans (pProb_mono hP fun ω hω => ?_) h
    obtain ⟨hgood, hact, hpos⟩ := hω
    exact ⟨fun i hi => ⟨hgood i hi, uncov_anti 𝔍 A0 E0 ω hi.le hact⟩, hact, hpos⟩
  have hcfg : ∀ x ∈ cfgIdx A0 g, ∀ τ ≤ L, pProb (unifP L M) (Bad (Sum.inr x) τ) ≤
      Real.exp (-(lamC x.1.2.1 x.1.2.2 ^ 2 / (2 * (2 * (Wc x.1.2.1 x.1.2.2 + DtC x.1.2.1 x.1.2.2)) *
        (lamC x.1.2.1 x.1.2.2 + 2 * ((L : ℝ) *
          (sxCfg g C E0r A0r Pmin x.1.2.1 x.1.2.2 + DtC x.1.2.1 x.1.2.2)))))) := by
    rintro ⟨⟨T, ⟨j, c⟩⟩, b⟩ hx τ hτ
    obtain ⟨hx1, _⟩ := mem_product.1 hx
    obtain ⟨hTA0, hjc⟩ := mem_product.1 hx1
    obtain ⟨hj, hcj⟩ := mem_jcSet.1 hjc
    set GT : ℕ → PState V → Prop := fun i S => G i S ∧ T ∈ S.A
    have hsx : 0 ≤ sxCfg g C E0r A0r Pmin j c := by
      unfold sxCfg Kone rlow Kthr
      have := Kthr_ge (g := g) hp.hC; have := hp.hA; have := hp.hE; have := hp.hPm
      have := hp.hC
      positivity
    have h := cfg_exit 𝔍 (Jf j) A0 hL GT (c := c) (fun i : ℕ => fjc g E0r A0r J j c i)
      (fun i : ℕ => ejc B eps E0r A0r j c i) (sgn_cases b) (hWc j c) hsx (hDtC j c) (hlamC j c)
      (fun i S h => by
        obtain ⟨hI, _, _, h2, _, _⟩ := hstr i S h.1
        exact ⟨card_pos.2 ⟨T, h.2⟩, h.2, cADisj_of_inv hI h2, h2⟩)
      (fun i S h => by
        obtain ⟨hI, h3, hAE, _, h5, h6⟩ := hstr i S h.1
        exact cfg_good_drift Jf hp E0 hE0 hsize hI h3 hAE h5 h6 h.1.2.2.2.2.2.1 h.1.1
          h.1.2.1 h.2 hj hcj (sgn_cases b))
      (fun i S h => h.1.2.2.1.2 T h.2 j hj c hcj)
      (fun i S h => by
        obtain ⟨hI, h3, hAE, _, h5, h6⟩ := hstr i S h.1
        exact cfg_exp_good Jf hp E0 hE0 hsize hI h3 hAE h5 h6 h.1.2.2.2.2.2.1 h.1.1
          h.1.2.1 h.2 hj hcj)
      (fun i hi => htrC j hj c hcj i hi)
      (by
        have h0 := hinitC T hTA0 j hj c hcj
        simp only [statC, Nat.cast_zero]
        rcases sgn_cases b with hb | hb <;> rw [hb] <;> rw [abs_le] at h0 <;> linarith)
      hτ
    refine le_trans (pProb_mono hP fun ω hω => ?_) h
    obtain ⟨hgood, hact, hpos⟩ := hω
    exact ⟨fun i hi => ⟨hgood i hi, run_A_anti 𝔍 A0 ω hi.le hact⟩, hact, hpos⟩
  -- the event is contained in the exit event
  have hsub : ∀ ω : Fin L → Fin M,
      ((∀ t < L, (∀ i ≤ t, OnTraj Jf E0 g B E0r A0r eps J i (run 𝔍 A0 i ω)) →
        CrudeA Jf g E0r A0r C eps Wn (run 𝔍 A0 t ω) ∧ CrudeC Jf E0 g We Wc (run 𝔍 A0 t ω)) ∧
        ∃ t ≤ L, ¬ OnTraj Jf E0 g B E0r A0r eps J t (run 𝔍 A0 t ω)) →
      (∃ τ ∈ range (L + 1), ∃ x ∈ edgeIdx E0, Bad (Sum.inl x) τ ω) ∨
      (∃ τ ∈ range (L + 1), ∃ x ∈ cfgIdx A0 g, Bad (Sum.inr x) τ ω) := by
    intro ω ⟨hcr, t0, ht0, hbad⟩
    by_contra hno
    have hno' : ¬ ∃ τ ∈ range (L + 1), ∃ k ∈ stats,
        (∀ i < τ, G i (run 𝔍 A0 i ω)) ∧ act k τ (run 𝔍 A0 τ ω) ∧
          0 < stat k τ (run 𝔍 A0 τ ω) := by
      rintro ⟨τ, hτ, k, hk, hb⟩
      rcases mem_union.1 hk with hk | hk
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
        exact hno (Or.inl ⟨τ, hτ, x, hx, hb⟩)
      · obtain ⟨x, hx, rfl⟩ := mem_image.1 hk
        exact hno (Or.inr ⟨τ, hτ, x, hx, hb⟩)
    have key := traj_of_no_exit (fun i => run 𝔍 A0 i ω) stats act stat
      (fun t S => OtherS Jf E0 A0 g E0r A0r C eps Wn We Wc L t S) G L
      (fun i htr hoth => ⟨onTraj_of_stats Jf E0 A0 hoth.2.2.2.1 htr, hoth⟩) hno'
      (fun t ht hprev htr => by
        have hon : ∀ i ≤ t, OnTraj Jf E0 g B E0r A0r eps J i (run 𝔍 A0 i ω) :=
          fun i hi => onTraj_of_stats Jf E0 A0 (run_A_subset 𝔍 A0 ω i) (htr i hi)
        obtain ⟨hca, hcc⟩ := hcr t ht hon
        refine ⟨hca, hcc, inv_run 𝔍 A0 hJ2 ω t, run_A_subset 𝔍 A0 ω t, ?_, ht⟩
        have halive : AliveTo 𝔍 A0 ω t := ⟨ht.le, fun s hs => by
          have hGs := hprev s hs
          obtain ⟨_, _, _, _, h5, h6⟩ := hstr s _ hGs
          have hU := hGs.2.2.2.2.2.1
          have hpos : 0 < (uncov E0 (run 𝔍 A0 s ω)).card := by
            have : (0 : ℝ) < (uncov E0 (run 𝔍 A0 s ω)).card := by rw [hU]; linarith
            exact_mod_cast this
          obtain ⟨e, he⟩ := card_pos.1 hpos
          exact card_A_pos_of_onTraj Jf E0 hp h5 h6 hGs.1 he⟩
        have hc := card_uncov_run 𝔍 A0 E0 hA03 hA0E hJ2 ω t halive
        rw [hE0r]
        have : (((uncov E0 (run 𝔍 A0 t ω)).card + 3 * t : ℕ) : ℝ) = (E0.card : ℝ) := by
          rw [hc]
        push_cast at this
        linarith)
    exact hbad (onTraj_of_stats Jf E0 A0 (run_A_subset 𝔍 A0 ω t0) (key t0 ht0).1)
  refine (pProb_mono hP hsub).trans ((pProb_or_le hP _ _).trans ?_)
  rw [mul_add]
  exact add_le_add
    (exit_union' hM (edgeIdx E0) (fun x τ ω => Bad (Sum.inl x) τ ω) _ hedge)
    (exit_union' hM (cfgIdx A0 g) (fun x τ ω => Bad (Sum.inr x) τ ω) _ hcfg)

end KSSS.Process
