/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma86a

/-!
# §8: Lemma 8.6 (the crude bounds hold with high probability)

**`lemma_8_6`** (Kwan–Sah–Sawhney–Simkin, Lemma 8.6, explicit form). The initial data are an
outcome `θ` of a finite probability space `(Θ, ν)`: the already chosen triangles `𝒟(θ)`, the edges
`E(0)`, the available triangles `𝒜(0)`, the forbidden configurations `𝔍_j(θ)` induced from the
fixed well-spread families `𝔉_j` (lifts `jl`, `Sl`), the cut-off `L(θ)` and the parameters of the
trajectories. If `𝒟` is `(w, b)`-well-distributed (Definition 8.1, weights `λ_T = 1/|U_{lev T}|`),
`L n ≤ w p_min³ e^{−g²C}|𝒜(0)|/2` and the thresholds `ε, W_n, W_e, W_{j,c}` dominate `2γ` times the
weight bounds of Lemma 7.2 (`th1, …, th4`, with weight `2w`), then, over all randomness,

`Pr[∃ t < L : all statistics on their trajectories up to t, but CrudeA or CrudeC fails at t]
  ≤ (|I₁| + |I₂| + |I₃| + |I₄|) · 2 (2gs)^{2gs}/γ^s`,

where `I₁, …, I₄` are the index sets of the four multisets (`idx1`, …, `idx4`: pairs of triangles
of `K_N[U_k]` with `(j, c)`, edges × triangles, pairs of triangles, triangles with `(j, c)`;
`|I_i| = O_g(n^6)`).

Proof: on the event, the process is good (`Good86`) up to `t`, so `𝒞(t) ⊆ 𝒞(τ)`, `τ` the first bad
time; if every count `X(𝔎)(𝒟 ∪ 𝒞(τ))` is below its threshold then `crudeA_of_X`, `threats_le_Thr`
and `crudeC_of_X` give `CrudeA ∧ CrudeC` at `t`; the excess events are bounded by `joint_union`
(Lemma 2.5 for `𝒟 ∪ 𝒞(τ)`, `joint_tail`) with the `κ`-bounds of Lemma 7.2.
-/

@[expose] public section

namespace KSSS.Crude

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The triangles of `K_N[U_k]`. -/
def triU (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V) := (U k).powersetCard 3

/-- The edges of `K_N[U_k]`. -/
def edgU (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V) := (U k).powersetCard 2

/-- Indices of `𝔎^{(1)}_{T,T',j,c}`. -/
def idx1 (U : ℕ → Finset V) (k g : ℕ) : Finset ((Finset V × Finset V) × (ℕ × ℕ)) :=
  ((triU U k ×ˢ triU U k).filter (fun p => p.1 ≠ p.2)) ×ˢ
    ((Icc 4 g ×ˢ range g).filter (fun q => q.2 + 5 ≤ q.1))

/-- Indices of `𝔎^{(2)}_{e,T}`. -/
def idx2 (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V × Finset V) :=
  (edgU U k ×ˢ triU U k).filter (fun p => ¬ p.1 ⊆ p.2)

/-- Indices of `𝔎^{(3)}_{T,T'}`. -/
def idx3 (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V × Finset V) := triU U k ×ˢ triU U k

/-- Indices of `𝔎^{(4)}_{T,j,c}`. -/
def idx4 (U : ℕ → Finset V) (k g : ℕ) : Finset (Finset V × (ℕ × ℕ)) :=
  triU U k ×ˢ ((Icc 4 g ×ˢ range g).filter (fun q => 1 ≤ q.2 ∧ q.2 + 4 ≤ q.1))

open Classical in
/-- **Lemma 8.6** (Kwan–Sah–Sawhney–Simkin), explicit form. -/
theorem lemma_8_6 {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {y z : ℝ}
    (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hg : 4 ≤ g) (hz : 1 ≤ z)
    (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    (D : Θ → Finset (Finset V)) (E0 A0 : Θ → Finset (Finset V))
    (Jf : Θ → ℕ → Finset (Finset (Finset V))) (jl : Θ → Finset (Finset V) → ℕ)
    (Sl : Θ → Finset (Finset V) → Finset (Finset V)) (L : Θ → ℕ) (J : Θ → ℕ → ℝ)
    (Pmin : Θ → ℝ)
    (hind : ∀ θ, Induced U k g F (D θ) (A0 θ) ((Icc 4 g).biUnion (Jf θ)) (jl θ) (Sl θ))
    (hanti : ∀ θ, ∀ E ∈ (Icc 4 g).biUnion (Jf θ), ∀ E' ∈ (Icc 4 g).biUnion (Jf θ),
      E' ⊆ E → E' = E)
    (hsize : ∀ θ, ∀ j ∈ Icc 4 g, ∀ E ∈ Jf θ j, E.card = j - 2)
    (hE0 : ∀ θ, ∀ e ∈ E0 θ, e.card = 2) (hE0U : ∀ θ, ∀ e ∈ E0 θ, e ⊆ U k)
    (hA0E : ∀ θ, ∀ T ∈ A0 θ, tEdges T ⊆ E0 θ)
    {B : ℕ} {C eps Wn We : ℝ} {Wc : ℕ → ℕ → ℝ}
    (hp : ∀ θ, DriftParams g B (E0 θ).card (A0 θ).card C eps (Pmin θ) Wn (J θ))
    (hLt : ∀ θ, ∀ t < L θ, 3 * ((t : ℝ) + 1) < (E0 θ).card ∧ Pmin θ ≤ pt (E0 θ).card t)
    {w b ε γ : ℝ} {s : ℕ} (hw : 1 ≤ 2 * w) (hw0 : 0 ≤ w) (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hγ : 0 < γ)
    (hwL : ∀ θ, (L θ : ℝ) * (U k).card ≤
      w * (((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2))
    (hD : ∀ U' : Finset (Finset V), ∑ θ, ν θ * (if U' ⊆ D θ then 1 else 0) ≤
      w ^ U'.card * (∏ T ∈ U', lamU U k T + b))
    (hε : ε * (((allTri V).card + 1 : ℕ) : ℝ) ^ (2 * g) ≤ 1)
    (hbε : ∀ m ≤ 2 * g * s, (2 * w) ^ m * b ≤ ε ^ m)
    (h3eps : th3 g k z w γ ≤ eps)
    (hWn : (g : ℝ) ^ 2 * (12 + 6 * th2 g k z w γ + th3 g k z w γ) ≤ Wn)
    (hbad : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
      2 * ((g : ℝ) * th4 g k z w γ (U k).card (j - c)) ≤
        3 * rlow g C * eps * (((A0 θ).card : ℝ) / (E0 θ).card) ^ (j - 3 - c))
    (hWe : 3 + th2 g k z w γ ≤ We)
    (hWc : ∀ θ, ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j →
      (g : ℝ) * th1 g k z w γ (U k).card (j - c + 1) +
        (if c + 5 ≤ j then
          (1 + 3 * (Kthr g C + ((g : ℝ) + 7) / 2) * (((A0 θ).card : ℝ) / (E0 θ).card)) *
            ((g : ℝ) * th1 g k z w γ (U k).card (j - c))
        else 9 + 6 * th2 g k z w γ + 2 * th3 g k z w γ) ≤ Wc j c) :
    ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t < L θ,
        (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
        ¬ (CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn
            (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω) ∧
          CrudeC (Jf θ) (E0 θ) g We Wc (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω))) ≤
      (((idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card : ℕ) : ℝ) *
        (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) := by
  set 𝔍 : Θ → Finset (Finset (Finset V)) := fun θ => (Icc 4 g).biUnion (Jf θ) with h𝔍
  set Good : Θ → ℕ → PState V → Prop := fun θ =>
    Good86 (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) (L θ) with hGood
  set a : Θ → ℝ := fun θ => ((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2 with ha_def
  set n : ℝ := ((U k).card : ℝ) with hn_def
  set Bnd := 2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s with hBnd
  have hz0 : 0 ≤ z := by linarith
  have hn0 : (0 : ℝ) < n := by rw [hn_def]; exact_mod_cast hn
  have hrl : 0 < rlow g C := Real.exp_pos _
  have ha : ∀ θ, 0 < a θ := fun θ => by
    have := (hp θ).hA; have := (hp θ).hPm
    show 0 < ((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2
    positivity
  have hP : ∀ θ, IsPMF (unifP (L θ) (A0 θ).card.factorial) :=
    fun θ => isPMF_unifP (Nat.factorial_pos _)
  have hA03 : ∀ θ, ∀ T ∈ A0 θ, T.card = 3 := fun θ T hT => ((hind θ).htri T hT).1
  have hJ2 : ∀ θ, ∀ 𝓔 ∈ 𝔍 θ, 2 ≤ 𝓔.card := by
    intro θ 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    rw [hsize θ j hj 𝓔 hE]; have := (mem_Icc.1 hj).1; omega
  have hFall := wellSpread_tri hF
  have hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j := fun j hj 𝓢 h𝓢 =>
    ((hF j (mem_Icc.1 hj).1 (mem_Icc.1 hj).2).1 𝓢 h𝓢).1
  -- the inputs of `joint_union`
  have hgood : ∀ θ (t : ℕ) (ω : Fin (L θ) → Fin (A0 θ).card.factorial),
      Good θ t (run (𝔍 θ) (A0 θ) t ω) → a θ ≤ (run (𝔍 θ) (A0 θ) t ω).A.card := by
    intro θ t ω hG
    obtain ⟨htr, htL, hU'⟩ := hG
    have hI := inv_run (𝔍 θ) (A0 θ) (hJ2 θ) ω t
    have hsub := run_A_subset (𝔍 θ) (A0 θ) ω t
    exact card_A_ge (hp θ) (hE0 θ) hI (fun T hT => hA03 θ T (hsub hT))
      (fun T hT => hA0E θ T (hsub hT)) (hLt θ t htL).1 (hLt θ t htL).2 htr hU'
  have hLa : ∀ θ, ∀ T ∈ A0 θ, (L θ : ℝ) / a θ ≤ w * lamU U k T := by
    intro θ T hT
    rw [lamU_of_sub ((hind θ).htri T hT).2, div_le_iff₀ (ha θ), mul_one_div,
      div_mul_eq_mul_div, le_div_iff₀ (by exact_mod_cast hn)]
    exact hwL θ
  have hd : 1 ≤ 2 * g := by omega
  have hth1 : ∀ m, 0 ≤ th1 g k z w γ n m := fun m => by unfold th1; positivity
  have hth2 : 0 ≤ th2 g k z w γ := by unfold th2; positivity
  have hth3 : 0 ≤ th3 g k z w γ := by unfold th3; positivity
  have hth4 : ∀ m, 0 ≤ th4 g k z w γ n m := fun m => by unfold th4; positivity
  -- the four excess events
  have hsub : ∀ θ (ω : Fin (L θ) → Fin (A0 θ).card.factorial),
      (∃ t < L θ, (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run (𝔍 θ) (A0 θ) i ω)) ∧
        ¬ (CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn (run (𝔍 θ) (A0 θ) t ω) ∧
          CrudeC (Jf θ) (E0 θ) g We Wc (run (𝔍 θ) (A0 θ) t ω))) →
      (∃ i ∈ idx1 U k g, th1 g k z w γ n (i.2.1 - i.2.2) <
          Xc (K1 U k (F i.2.1) i.1.1 i.1.2 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ∨
      ((∃ i ∈ idx2 U k, th2 g k z w γ <
          Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ∨
      ((∃ i ∈ idx3 U k, th3 g k z w γ <
          Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ∨
      (∃ i ∈ idx4 U k g, th4 g k z w γ n (i.2.1 - i.2.2) <
          Xc (K4 U k g F i.1 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)))) := by
    intro θ ω ⟨t, ht, hon, hnot⟩
    by_contra hno
    simp only [not_or, not_exists, not_and, not_lt] at hno
    obtain ⟨n1, n2, n3, n4⟩ := hno
    apply hnot
    have hG := good86_of_traj (E0 θ) (A0 θ) (hp θ) rfl (hA03 θ) (hA0E θ) (hsize θ) (hLt θ) ω ht
      hon
    set S := run (𝔍 θ) (A0 θ) t ω with hS
    set R := D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω with hR
    have hCR : S.C ⊆ R := (C_subset_cStop (𝔍 θ) (A0 θ) (Good θ) ω ht.le
      (fun i hi => hG i hi.le)).trans subset_union_right
    have hDR : D θ ⊆ R := subset_union_left
    have hI : Inv (𝔍 θ) S := inv_run (𝔍 θ) (A0 θ) (hJ2 θ) ω t
    have hAA : S.A ⊆ A0 θ := run_A_subset (𝔍 θ) (A0 θ) ω t
    have htri : ∀ T ∈ S.A, T ∈ triU U k := fun T hT =>
      mem_powersetCard.2 ⟨((hind θ).htri T (hAA hT)).2, ((hind θ).htri T (hAA hT)).1⟩
    have hX1 : ∀ T ∈ S.A, ∀ T' ∈ S.A, T ≠ T' → ∀ j ∈ Icc 4 g, ∀ c, c + 5 ≤ j →
        Xc (K1 U k (F j) T T' j c) R ≤ th1 g k z w γ n (j - c) := by
      intro T hT T' hT' hne j hj c hc
      have hcg : c < g := by have := (mem_Icc.1 hj).2; omega
      exact n1 ((T, T'), (j, c)) (mem_product.2 ⟨mem_filter.2 ⟨mem_product.2 ⟨htri T hT,
        htri T' hT'⟩, hne⟩, mem_filter.2 ⟨mem_product.2 ⟨hj, mem_range.2 hcg⟩, hc⟩⟩)
    have hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
        Xc (K2 U k g F e T) R ≤ th2 g k z w γ := by
      intro e he heU T hT heT
      exact n2 (e, T) (mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨heU, he⟩, htri T hT⟩,
        heT⟩)
    have hX3 : ∀ T ∈ S.A, ∀ T' ∈ S.A, Xc (K3 U k g F T T') R ≤ th3 g k z w γ := by
      intro T hT T' hT'
      exact n3 (T, T') (mem_product.2 ⟨htri T hT, htri T' hT'⟩)
    have hX4 : ∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
        Xc (K4 U k g F T j c) R ≤ th4 g k z w γ n (j - c) := by
      intro T hT j hj c hc1 hc
      have hcg : c < g := by have := (mem_Icc.1 hj).2; omega
      exact n4 (T, (j, c)) (mem_product.2 ⟨htri T hT, mem_filter.2 ⟨mem_product.2 ⟨hj,
        mem_range.2 hcg⟩, hc1, hc⟩⟩)
    have hCA := crudeA_of_X (hind θ) hcard (hanti θ) (hsize θ) hI hAA hDR hCR hX2 hX3 hX4
      hth2 hth3 hth4 h3eps hWn (hbad θ)
    have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => hA03 θ T (hAA hT)
    have hAE : ∀ T ∈ S.A, tEdges T ⊆ E0 θ := fun T hT => hA0E θ T (hAA hT)
    have hThr0 : 0 ≤ 3 * (Kthr g C + ((g : ℝ) + 7) / 2) * (((A0 θ).card : ℝ) / (E0 θ).card) := by
      have := Kthr_ge (g := g) (hp θ).hC
      have := (hp θ).hA; have := (hp θ).hE
      positivity
    have hThr := fun T (hT : T ∈ S.A) => threats_le_Thr (hp θ) (hsize θ) hI hA3 hAE
      (hLt θ t ht).1 (hLt θ t ht).2 (hon t le_rfl) hCA hT
    exact ⟨hCA, crudeC_of_X (hind θ) hcard (hsize θ) (hE0 θ) (hE0U θ) hI hAA hDR hCR
      (θ1 := th1 g k z w γ n) hX1 hX2 hX3 hth1 hth2 hth3 hThr0 hThr hWe (hWc θ)⟩
  -- the probability of the event
  have hstep : ∀ θ, pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t < L θ,
        (∀ i ≤ t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run (𝔍 θ) (A0 θ) i ω)) ∧
        ¬ (CrudeA (Jf θ) g (E0 θ).card (A0 θ).card C eps Wn (run (𝔍 θ) (A0 θ) t ω) ∧
          CrudeC (Jf θ) (E0 θ) g We Wc (run (𝔍 θ) (A0 θ) t ω))) ≤
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx1 U k g,
          th1 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K1 U k (F i.2.1) i.1.1 i.1.2 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k, th2 g k z w γ <
          Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k, th3 g k z w γ <
          Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx4 U k g,
          th4 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K4 U k g F i.1 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)))) := by
    intro θ
    refine (pProb_mono (hP θ) (hsub θ)).trans ?_
    refine (pProb_or_le (hP θ) _ _).trans (add_le_add le_rfl ?_)
    refine (pProb_or_le (hP θ) _ _).trans (add_le_add le_rfl ?_)
    exact pProb_or_le (hP θ) _ _
  -- the four union bounds
  have u1 := joint_union ν hν D 𝔍 A0 L Good a ha hgood (lamU U k) hw0 hb hε0 lamU_nonneg
    lamU_le_one hLa hD (idx1 U k g) (fun i => K1 U k (F i.2.1) i.1.1 i.1.2 i.2.1 i.2.2)
    (fun i => th1 g k z w γ n (i.2.1 - i.2.2)) (d := 2 * g) (s := s) (Ws := allTri V)
    (fun i hi S hS => (K1_supp (hFall i.2.1 (mem_product.1 (mem_filter.1 (mem_product.1 hi).2).1).1)
      hS).1) hd
    (fun i hi S hS => by
      by_contra hne
      have := (K1_supp (hFall i.2.1 (mem_product.1 (mem_filter.1 (mem_product.1 hi).2).1).1)
        hne).2
      omega) hε hbε hγ (fun i _ => hth1 _)
    (fun i hi => by
      obtain ⟨h1, h2⟩ := mem_product.1 hi
      obtain ⟨_, hne⟩ := mem_filter.1 h1
      obtain ⟨h3, hc⟩ := mem_filter.1 h2
      exact kappa_K1_le hU hn hw hγ hz0 hF hne (mem_product.1 h3).1 hc)
  have u2 := joint_union ν hν D 𝔍 A0 L Good a ha hgood (lamU U k) hw0 hb hε0 lamU_nonneg
    lamU_le_one hLa hD (idx2 U k) (fun i => K2 U k g F i.1 i.2) (fun _ => th2 g k z w γ)
    (d := 2 * g) (s := s) (Ws := allTri V) (fun i _ S hS => (K2_supp hFall hS).1) hd
    (fun i _ S hS => by
      by_contra hne
      have := (K2_supp hFall hne).2
      omega) hε hbε hγ (fun _ _ => hth2)
    (fun i hi => by
      obtain ⟨h1, heT⟩ := mem_filter.1 hi
      exact kappa_K2_le hU hn hw hγ hz0 hF (mem_powersetCard.1 (mem_product.1 h1).1).2 heT)
  have u3 := joint_union ν hν D 𝔍 A0 L Good a ha hgood (lamU U k) hw0 hb hε0 lamU_nonneg
    lamU_le_one hLa hD (idx3 U k) (fun i => K3 U k g F i.1 i.2) (fun _ => th3 g k z w γ)
    (d := 2 * g) (s := s) (Ws := allTri V) (fun i _ S hS => (K3_supp hFall hS).1) hd
    (fun i _ S hS => by
      by_contra hne
      have := (K3_supp hFall hne).2
      omega) hε hbε hγ (fun _ _ => hth3)
    (fun i _ => kappa_K3_le hU hn hw hγ hz hF i.1 i.2)
  have u4 := joint_union ν hν D 𝔍 A0 L Good a ha hgood (lamU U k) hw0 hb hε0 lamU_nonneg
    lamU_le_one hLa hD (idx4 U k g) (fun i => K4 U k g F i.1 i.2.1 i.2.2)
    (fun i => th4 g k z w γ n (i.2.1 - i.2.2)) (d := 2 * g) (s := s) (Ws := allTri V)
    (fun i hi S hS => (K4_supp hFall (mem_product.1 (mem_filter.1 (mem_product.1 hi).2).1).1
      hS).1) hd
    (fun i hi S hS => by
      by_contra hne
      have := (K4_supp hFall (mem_product.1 (mem_filter.1 (mem_product.1 hi).2).1).1 hne).2
      omega) hε hbε hγ (fun i _ => hth4 _)
    (fun i hi => by
      obtain ⟨_, h2⟩ := mem_product.1 hi
      obtain ⟨h3, _, hc⟩ := mem_filter.1 h2
      exact kappa_K4_le hU hn hw hγ hz hF i.1 (mem_product.1 h3).1 hc)
  calc _ ≤ ∑ θ, ν θ * (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx1 U k g,
          th1 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K1 U k (F i.2.1) i.1.1 i.1.2 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k, th2 g k z w γ <
          Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k, th3 g k z w γ <
          Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx4 U k g,
          th4 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K4 U k g F i.1 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω))))) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hstep θ) (hν θ)
    _ = ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx1 U k g,
          th1 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K1 U k (F i.2.1) i.1.1 i.1.2 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
        (∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k,
          th2 g k z w γ < Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
        (∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k,
          th3 g k z w γ < Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
        ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx4 U k g,
          th4 g k z w γ n (i.2.1 - i.2.2) <
            Xc (K4 U k g F i.1 i.2.1 i.2.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)))) := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ (idx1 U k g).card * Bnd + ((idx2 U k).card * Bnd + ((idx3 U k).card * Bnd +
          (idx4 U k g).card * Bnd)) :=
        add_le_add u1 (add_le_add u2 (add_le_add u3 u4))
    _ = _ := by push_cast; ring

end KSSS.Crude
