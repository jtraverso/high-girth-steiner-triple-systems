/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Equipartition
public import KSSS.Marginal
public import PseudorandomLib.Asymptotics

/-!
# Lemma 5.4: random subgraphs of typical graphs are robustly matchable

**Lemma 5.4.** With `ξ = 10⁻⁴`: for `γ ∈ (0, 1/2)` and `n` even and large enough, if `G` is an
`n`-vertex `(p, ξ)`-typical graph with `p ∈ [n^{−1/3}, 1]` and `R` keeps each edge of `G`
independently with probability `n^γ/(pn)`, then with probability at least `1 − e^{−n^γ/240}`, for
every graph `F` of maximum degree `≤ ξ n^γ` the graph `R ∖ F` has a perfect matching
(`lemma_5_4`).

Proof (as in the paper): fix a degree-balanced equipartition `X ∪ Y` (`exists_balanced`); by
Lemma 5.2 the bipartite graph `G[X, Y]` satisfies `e(S, Y ∖ S') ≥ pn|S|/10` for
`|S'| < |S| ≤ ⌈n/4⌉` (`expand_side`); then `sparse_matching` with `D = pn/10`, transferred to the
random subgraph of all of `G` by marginalisation (`pProb_embed`).
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The random subgraph `R` of `G` given by the coin flips `ω` on the edges of `G`. -/
def rsub (ω : G.edgeFinset → Bool) (u v : V) : Prop :=
  ∃ h : s(u, v) ∈ G.edgeFinset, ω ⟨s(u, v), h⟩ = true

/-- `R` is robustly matchable at level `d`: for every graph `F` of maximum degree `≤ d`, `R ∖ F`
has a perfect matching (a fixed-point-free involution along edges of `R ∖ F`). -/
def RobustPM (R : V → V → Prop) (d : ℝ) : Prop :=
  ∀ F : SimpleGraph V, (∀ v, ((F.neighborSet v).ncard : ℝ) ≤ d) →
    ∃ σ : V → V, ∀ v, σ (σ v) = v ∧ σ v ≠ v ∧ R v (σ v) ∧ ¬ F.Adj v (σ v)

/-! ### Edge counts -/

theorem eRel_eq_sum (S B : Finset V) :
    eRel (fun a b => G.Adj a b) S B = ∑ s ∈ S, degIn G B s := by
  unfold eRel degIn
  rw [card_filter, sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [card_filter]

theorem eRel_flip_eq_sum (S B : Finset V) :
    eRel (fun b a => G.Adj a b) S B = ∑ s ∈ S, degIn G B s := by
  unfold eRel degIn
  rw [card_filter, sum_product]
  refine sum_congr rfl fun s _ => ?_
  rw [card_filter]
  refine sum_congr rfl fun b _ => ?_
  simp only [G.adj_comm]

theorem degIn_le_sdiff (Z S' : Finset V) (v : V) :
    degIn G Z v ≤ degIn G (Z \ S') v + degIn G S' v := by
  unfold degIn
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  obtain ⟨h1, h2⟩ := mem_filter.1 hu
  by_cases hS : u ∈ S'
  · exact mem_union_right _ (mem_filter.2 ⟨hS, h2⟩)
  · exact mem_union_left _ (mem_filter.2 ⟨mem_sdiff.2 ⟨h1, hS⟩, h2⟩)

theorem degree_le_degIn_compl (X : Finset V) (v : V) :
    G.degree v ≤ degIn G X v + degIn G Xᶜ v := by
  rw [degree_eq_card_filter]
  unfold degIn
  refine (card_le_card ?_).trans (card_union_le _ _)
  intro u hu
  obtain ⟨-, h2⟩ := mem_filter.1 hu
  by_cases hX : u ∈ X
  · exact mem_union_left _ (mem_filter.2 ⟨hX, h2⟩)
  · exact mem_union_right _ (mem_filter.2 ⟨mem_compl.2 hX, h2⟩)

theorem sqrt_xi : Real.sqrt (1 / 10000 : ℝ) = 1 / 100 := by
  rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]; norm_num

/-- **The expansion of one side.** If every vertex has at least `deg(v)/2 − pn/50` neighbours in
`Z`, `G` is `(p, 10⁻⁴)`-typical and `pn ≥ 400`, then `e(S, Z ∖ S') ≥ pn|S|/10` whenever
`|S'| < |S| ≤ n/4 + 1/2`. -/
theorem expand_side {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hG : IsTypical G p (1 / 10000))
    (hpn : 400 ≤ p * Fintype.card V) (Z : Finset V)
    (hZ : ∀ v, (G.degree v : ℝ) / 2 - p * Fintype.card V / 50 ≤ degIn G Z v)
    (S S' : Finset V) (hlt : S'.card < S.card)
    (hle : (S.card : ℝ) ≤ Fintype.card V / 4 + 1 / 2) :
    p * Fintype.card V / 10 * S.card ≤ ∑ s ∈ S, (degIn G (Z \ S') s : ℝ) := by
  set n : ℝ := (Fintype.card V : ℝ) with hn
  set s : ℝ := (S.card : ℝ) with hs
  set s' : ℝ := (S'.card : ℝ) with hs'
  have hs0 : 0 ≤ s' := Nat.cast_nonneg _
  have hss : s' + 1 ≤ s := by rw [hs, hs']; exact_mod_cast hlt
  -- lower bound for the sum of the degrees into `Z`
  have hsum1 : ∑ v ∈ S, (degIn G Z v : ℝ) ≥ s * ((1 - 1 / 10000) * p * n / 2 - p * n / 50) := by
    calc ∑ v ∈ S, (degIn G Z v : ℝ) ≥ ∑ _v ∈ S, ((1 - 1 / 10000) * p * n / 2 - p * n / 50) :=
          sum_le_sum fun v _ => by
            have := (hG.1 v).1
            have := hZ v
            linarith
      _ = s * ((1 - 1 / 10000) * p * n / 2 - p * n / 50) := by rw [sum_const, nsmul_eq_mul]
  -- the edges into `S'`
  have hdisc := discrepancy hp0 hp1 (by norm_num) (by norm_num) hG S S'
  rw [sqrt_xi] at hdisc
  have hst : Real.sqrt (s * s') ≤ s := by
    calc Real.sqrt (s * s') ≤ Real.sqrt (s * s) :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by linarith))
      _ = s := Real.sqrt_mul_self (by linarith)
  have hsqrt : 20 ≤ Real.sqrt (p * n) := by
    rw [show (20 : ℝ) = Real.sqrt 400 by
      rw [show (400 : ℝ) = 20 * 20 by norm_num, Real.sqrt_mul_self (by norm_num)]]
    exact Real.sqrt_le_sqrt hpn
  have hsq : Real.sqrt (p * n) * Real.sqrt (p * n) = p * n := Real.mul_self_sqrt (by positivity)
  have heST : (eST G S S' : ℝ) ≤ p * s * s' + 2 * (1 / 100 * p * n + Real.sqrt (p * n)) * s := by
    have h1 := (abs_le.1 hdisc).2
    have h2 : 2 * (1 / 100 * p * n + Real.sqrt (p * n)) * Real.sqrt (s * s') ≤
        2 * (1 / 100 * p * n + Real.sqrt (p * n)) * s :=
      mul_le_mul_of_nonneg_left hst (by positivity)
    linarith
  have hpss : p * s * s' ≤ p * s * (n / 4 - 1 / 2) := by
    have : s' ≤ n / 4 - 1 / 2 := by linarith
    exact mul_le_mul_of_nonneg_left this (by positivity)
  have hroot : 2 * Real.sqrt (p * n) * 20 ≤ 2 * (p * n) := by
    nlinarith [hsqrt, hsq, Real.sqrt_nonneg (p * n)]
  have hsplit : ∑ v ∈ S, (degIn G Z v : ℝ) ≤ ∑ v ∈ S, (degIn G (Z \ S') v : ℝ) + eST G S S' := by
    unfold eST
    push_cast
    rw [← sum_add_distrib]
    exact sum_le_sum fun v _ => by exact_mod_cast degIn_le_sdiff G Z S' v
  have hs1 : 0 ≤ s := by linarith
  have key : s * ((1 - 1 / 10000) * p * n / 2 - p * n / 50) -
      (p * s * (n / 4 - 1 / 2) + 2 * (1 / 100 * p * n + Real.sqrt (p * n)) * s) ≥
      p * n / 10 * s := by
    have h3 : s * (2 * Real.sqrt (p * n)) ≤ s * (p * n / 10) := by
      apply mul_le_mul_of_nonneg_left _ hs1
      nlinarith [hroot]
    nlinarith [h3, mul_nonneg hs1 hp0.le]
  linarith

/-! ### The bipartite embedding -/

section Embed

variable (X : Finset V)

/-- The bipartite graph `G[X, Xᶜ]` as a relation. -/
def bipRel (a b : V) : Prop := G.Adj a b

instance : ∀ a b, Decidable (bipRel G a b) := fun a b => by unfold bipRel; infer_instance

/-- The edges of `G[X, Xᶜ]` embed into the edges of `G`. -/
def bipEmb : bedges X Xᶜ (bipRel G) ↪ G.edgeFinset where
  toFun i := ⟨s(i.1.1, i.1.2), by
    have := (mem_filter.1 i.2).2
    exact SimpleGraph.mem_edgeFinset.2 this⟩
  inj' := by
    intro i j h
    have h' : s(i.1.1, i.1.2) = s(j.1.1, j.1.2) := congrArg Subtype.val h
    have hi := mem_product.1 (mem_filter.1 i.2).1
    have hj := mem_product.1 (mem_filter.1 j.2).1
    rcases Sym2.eq_iff.1 h' with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Subtype.ext (Prod.ext h1 h2)
    · exfalso
      have := hj.2
      rw [← h1] at this
      exact (mem_compl.1 this) hi.1

theorem rsub_of_kept (ω : G.edgeFinset → Bool) (a b : V)
    (h : kept X Xᶜ (bipRel G) (fun i => ω (bipEmb G X i)) a b) : rsub G ω a b := by
  obtain ⟨hab, hω⟩ := h
  exact ⟨_, hω⟩

theorem rsub_symm {ω : G.edgeFinset → Bool} {a b : V} (h : rsub G ω a b) : rsub G ω b a := by
  obtain ⟨hab, hω⟩ := h
  have he : s(b, a) = s(a, b) := Sym2.eq_swap
  refine ⟨he ▸ hab, ?_⟩
  convert hω using 2
  exact Subtype.ext he

/-- A perfect matching of the bipartite graph gives a fixed-point-free involution. -/
theorem involution_of_bij {R F : V → V → Prop} (hR : ∀ a b, R a b → R b a)
    (hF : ∀ a b, F a b → F b a) (f : X → (Xᶜ : Finset V)) (hf : Function.Bijective f)
    (hfR : ∀ x : X, R x (f x) ∧ ¬ F x (f x)) :
    ∃ σ : V → V, ∀ v, σ (σ v) = v ∧ σ v ≠ v ∧ R v (σ v) ∧ ¬ F v (σ v) := by
  classical
  set e := Equiv.ofBijective f hf
  let σ : V → V := fun v => if hv : v ∈ X then (e ⟨v, hv⟩ : V)
    else (e.symm ⟨v, mem_compl.2 hv⟩ : V)
  have hY : ∀ y : (Xᶜ : Finset V), (y : V) ∉ X := fun y => mem_compl.1 y.2
  have hσX : ∀ v (hv : v ∈ X), σ v = (e ⟨v, hv⟩ : V) := fun v hv => by simp [σ, hv]
  have hσY : ∀ v (hv : v ∉ X), σ v = (e.symm ⟨v, mem_compl.2 hv⟩ : V) := fun v hv => by
    simp [σ, hv]
  refine ⟨σ, fun v => ?_⟩
  by_cases hv : v ∈ X
  · have h1 : σ v = (e ⟨v, hv⟩ : V) := hσX v hv
    have h2 : σ v ∉ X := h1 ▸ hY _
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hσY _ h2]
      have : (⟨σ v, mem_compl.2 h2⟩ : (Xᶜ : Finset V)) = e ⟨v, hv⟩ := Subtype.ext h1
      rw [this, e.symm_apply_apply]
    · intro h; exact h2 (by rw [h]; exact hv)
    · rw [h1]; exact (hfR ⟨v, hv⟩).1
    · rw [h1]; exact (hfR ⟨v, hv⟩).2
  · have h1 : σ v = (e.symm ⟨v, mem_compl.2 hv⟩ : V) := hσY v hv
    have h2 : σ v ∈ X := h1 ▸ (e.symm _).2
    have h3 : e ⟨σ v, h2⟩ = ⟨v, mem_compl.2 hv⟩ := by
      have : (⟨σ v, h2⟩ : X) = e.symm ⟨v, mem_compl.2 hv⟩ := Subtype.ext h1
      rw [this, e.apply_symm_apply]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [hσX _ h2, h3]
    · intro h; rw [h] at h2; exact hv h2
    · have := (hfR ⟨σ v, h2⟩).1
      have h4 : (f ⟨σ v, h2⟩ : V) = v := congrArg Subtype.val h3
      rw [h4] at this
      exact hR _ _ this
    · intro hc
      have := (hfR ⟨σ v, h2⟩).2
      have h4 : (f ⟨σ v, h2⟩ : V) = v := congrArg Subtype.val h3
      rw [h4] at this
      exact this (hF _ _ hc)

end Embed

end KSSS
