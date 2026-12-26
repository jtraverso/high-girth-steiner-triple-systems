/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Theorem84Core

/-!
# §8: the last two claims of Theorem 8.4 (common threats)

Theorem 8.4 also asserts `|𝒯_T(t) ∩ 𝒯_{T'}(t)| ≤ n^{1/2}` for edge-disjoint `T, T' ∈ 𝒜(t)` and
`|𝒯_T(t) ∩ 𝒳_e(t)| ≤ n^{1/2}` for `e ∈ E(t)`, `e ⊄ T`, for every `0 ≤ t ≤ τ_cut` (the paper's (8.3)).
Here:

* `Crude34`: these two statistics and the collision term of (8.4) below thresholds at a state;
* `card_Xe_inter_threats_le`: `|𝒳_e ∩ 𝒯_T| ≤ 3 + X(𝔎^{(2)}_{e,T})(ℛ)` (the triangles through `e` that
  `T` threatens are exactly those lost when `T` is chosen, `Xe_drop_le`);
* `crude34_of_X`: `Crude34` from thresholds `θ₂, θ₃` on the counts of `𝔎^{(2)}, 𝔎^{(3)}`
  (`card_threats_inter_le`, `collide_le`);
* **`crude34_whp`**: over all randomness, `Pr[∃ t ≤ L : on trajectory before t, ¬Crude34 at t] ≤
  (|I₂| + |I₃|) · 2(2gs)^{2gs}/γ^s` (as in `lemma_8_6`, also at `t = L` since `𝒞(L) ⊆ 𝒞(τ)`).
-/

@[expose] public section

namespace KSSS.Crude

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The common threats of edge-disjoint triangles, the threats through an edge, and the collision
term of (8.4), below thresholds. -/
def Crude34 (𝔍 : Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (Wtt Wte Wcol : ℝ)
    (S : PState V) : Prop :=
  (∀ T ∈ S.A, ∀ T' ∈ S.A, (T ∩ T').card ≤ 1 →
    ((threats 𝔍 S T ∩ threats 𝔍 S T').card : ℝ) ≤ Wtt) ∧
  (∀ e ∈ uncov E0 S, ∀ T ∈ S.A, ¬ e ⊆ T → ((Xe S e ∩ threats 𝔍 S T).card : ℝ) ≤ Wte) ∧
  (∀ T ∈ S.A, (collide 𝔍 S T : ℝ) ≤ Wcol)

omit [Fintype V] in
/-- The triangles through `e` threatened by `T` are lost when `T` is chosen. -/
theorem Xe_inter_threats_subset (𝔍 : Finset (Finset (Finset V))) (S : PState V)
    (e T : Finset V) : Xe S e ∩ threats 𝔍 S T ⊆ Xe S e \ Xe (stepT 𝔍 S T) e := by
  intro T' h
  obtain ⟨h1, h2⟩ := mem_inter.1 h
  refine mem_sdiff.2 ⟨h1, fun h3 => ?_⟩
  unfold threats at h2
  rw [mem_filter] at h2
  obtain ⟨_, _, hthr⟩ := h2
  unfold Xe stepT at h3
  simp only [mem_filter] at h3
  obtain ⟨⟨_, hlt, hno⟩, _⟩ := h3
  rcases hthr with h4 | ⟨E, hE, hsub⟩
  · omega
  · exact hno E hE (by rw [insert_comm]; exact hsub)

section Induced

variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {𝔍 : Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

/-- **`|𝒳_e ∩ 𝒯_T| ≤ 3 + X(𝔎^{(2)}_{e,T})(ℛ)`** for `T ∈ 𝒜`, `e ⊄ T`. -/
theorem card_Xe_inter_threats_le (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V}
    (hI : Inv 𝔍 S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R)
    {e T : Finset V} (he : e.card = 2) (hT : T ∈ S.A) (heT : ¬ e ⊆ T) :
    ((Xe S e ∩ threats 𝔍 S T).card : ℝ) ≤ 3 + Xc (K2 U k g F e T) R := by
  have hTs : T ∈ S.A \ Xe S e := mem_sdiff.2 ⟨hT, fun h' => heT (mem_filter.1 h').2⟩
  have hdrop := Xe_drop_le h hI hAA hDR hCR he hTs
  have hsub : Xe (stepT 𝔍 S T) e ⊆ Xe S e := by
    intro T' h'
    unfold Xe at h' ⊢
    unfold stepT at h'
    simp only [mem_filter] at h' ⊢
    exact ⟨h'.1.1, h'.2⟩
  have h1 : (Xe S e ∩ threats 𝔍 S T).card ≤ (Xe S e \ Xe (stepT 𝔍 S T) e).card :=
    card_le_card (Xe_inter_threats_subset 𝔍 S e T)
  rw [card_sdiff_of_subset hsub] at h1
  have h2 : ((Xe S e ∩ threats 𝔍 S T).card : ℝ) ≤
      ((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S T) e).card := by
    have := card_le_card hsub
    rw [← Nat.cast_sub this]
    exact_mod_cast h1
  linarith

/-- **`Crude34` from the counts** of `𝔎^{(2)}` and `𝔎^{(3)}`. -/
theorem crude34_of_X (h : Induced U k g F D A0 𝔍 jl Sl) (E0 : Finset (Finset V))
    (hE0 : ∀ e ∈ E0, e.card = 2) (hE0U : ∀ e ∈ E0, e ⊆ U k) {S : PState V} (hI : Inv 𝔍 S)
    (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {θ2 θ3 : ℝ}
    (hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
      Xc (K2 U k g F e T) R ≤ θ2)
    (hX3 : ∀ T ∈ S.A, ∀ T' ∈ S.A, Xc (K3 U k g F T T') R ≤ θ3) :
    Crude34 𝔍 E0 (9 + 6 * θ2 + θ3) (3 + θ2) θ3 S := by
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => (h.htri T (hAA hT)).1
  have hCA : CADisj S := cADisj_of_inv hI fun T hT => by rw [hA3 T hT]; omega
  -- the edge sums
  have hsum : ∀ T ∈ S.A, ∀ T' ∈ S.A, (T ∩ T').card ≤ 1 →
      ∑ e ∈ tEdges T, Xc (K2 U k g F e T') R ≤ 3 * θ2 := by
    intro T hT T' hT' hTT
    calc ∑ e ∈ tEdges T, Xc (K2 U k g F e T') R ≤ ∑ _e ∈ tEdges T, θ2 := by
          refine sum_le_sum fun e he => ?_
          obtain ⟨heT, hec⟩ := mem_powersetCard.1 he
          refine hX2 e hec (heT.trans (h.htri T (hAA hT)).2) T' hT' fun heT' => ?_
          have : e ⊆ T ∩ T' := subset_inter heT heT'
          have := card_le_card this
          omega
      _ = 3 * θ2 := by rw [sum_const, card_tEdges_three (hA3 T hT), nsmul_eq_mul]; norm_num
  refine ⟨fun T hT T' hT' hTT => ?_, fun e he T hT heT => ?_, fun T hT => ?_⟩
  · have hne : T ≠ T' := by
      rintro rfl
      rw [inter_self, hA3 T hT] at hTT
      omega
    have hb := card_threats_inter_le h hI hCA hAA hDR hCR hT hT' hne hTT
    have h1 := hsum T hT T' hT' hTT
    have h2 := hsum T' hT' T hT (by rw [inter_comm]; exact hTT)
    have h3 := hX3 T hT T' hT'
    linarith
  · have heE := (mem_sdiff.1 he).1
    have := card_Xe_inter_threats_le h hI hAA hDR hCR (hE0 e heE) hT heT
    have := hX2 e (hE0 e heE) (hE0U e heE) T hT heT
    linarith
  · exact (collide_le h hAA hDR hCR hT).trans (hX3 T hT T hT)

end Induced

open Classical in
/-- **The last two claims of Theorem 8.4 hold with high probability** (explicit form): over all
randomness, the probability that the process is on its trajectories before some `t ≤ L` but
`Crude34` fails at `t` is at most `(|I₂| + |I₃|) · 2(2gs)^{2gs}/γ^s`. -/
theorem crude34_whp {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {y z : ℝ}
    (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hg : 4 ≤ g) (hz : 1 ≤ z)
    (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    (D : Θ → Finset (Finset V)) (E0 A0 : Θ → Finset (Finset V))
    (Jf : Θ → ℕ → Finset (Finset (Finset V))) (jl : Θ → Finset (Finset V) → ℕ)
    (Sl : Θ → Finset (Finset V) → Finset (Finset V)) (L : Θ → ℕ) (J : Θ → ℕ → ℝ)
    (Pmin : Θ → ℝ)
    (hind : ∀ θ, Induced U k g F (D θ) (A0 θ) ((Icc 4 g).biUnion (Jf θ)) (jl θ) (Sl θ))
    (hsize : ∀ θ, ∀ j ∈ Icc 4 g, ∀ E ∈ Jf θ j, E.card = j - 2)
    (hE0 : ∀ θ, ∀ e ∈ E0 θ, e.card = 2) (hE0U : ∀ θ, ∀ e ∈ E0 θ, e ⊆ U k)
    (hA0E : ∀ θ, ∀ T ∈ A0 θ, tEdges T ⊆ E0 θ)
    {B : ℕ} {C eps Wn : ℝ}
    (hp : ∀ θ, DriftParams g B (E0 θ).card (A0 θ).card C eps (Pmin θ) Wn (J θ))
    (hLt : ∀ θ, ∀ t < L θ, 3 * ((t : ℝ) + 1) < (E0 θ).card ∧ Pmin θ ≤ pt (E0 θ).card t)
    {w b ε γ : ℝ} {s : ℕ} (hw : 1 ≤ 2 * w) (hw0 : 0 ≤ w) (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hγ : 0 < γ)
    (hwL : ∀ θ, (L θ : ℝ) * (U k).card ≤
      w * (((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2))
    (hD : ∀ U' : Finset (Finset V), ∑ θ, ν θ * (if U' ⊆ D θ then 1 else 0) ≤
      w ^ U'.card * (∏ T ∈ U', lamU U k T + b))
    (hε : ε * (((allTri V).card + 1 : ℕ) : ℝ) ^ (2 * g) ≤ 1)
    (hbε : ∀ m ≤ 2 * g * s, (2 * w) ^ m * b ≤ ε ^ m) :
    ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t ≤ L θ,
        (∀ i < t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) i ω)) ∧
        ¬ Crude34 ((Icc 4 g).biUnion (Jf θ)) (E0 θ) (9 + 6 * th2 g k z w γ + th3 g k z w γ)
          (3 + th2 g k z w γ) (th3 g k z w γ) (run ((Icc 4 g).biUnion (Jf θ)) (A0 θ) t ω)) ≤
      (((idx2 U k).card + (idx3 U k).card : ℕ) : ℝ) *
        (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) := by
  set 𝔍 : Θ → Finset (Finset (Finset V)) := fun θ => (Icc 4 g).biUnion (Jf θ) with h𝔍
  set Good : Θ → ℕ → PState V → Prop := fun θ =>
    Good86 (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) (L θ) with hGood
  set a : Θ → ℝ := fun θ => ((A0 θ).card : ℝ) * Pmin θ ^ 3 * rlow g C / 2 with ha_def
  set Bnd := 2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s with hBnd
  have hz0 : 0 ≤ z := by linarith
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
  have hth2 : 0 ≤ th2 g k z w γ := by unfold th2; positivity
  have hth3 : 0 ≤ th3 g k z w γ := by unfold th3; positivity
  -- the excess events
  have hsub : ∀ θ (ω : Fin (L θ) → Fin (A0 θ).card.factorial),
      (∃ t ≤ L θ, (∀ i < t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run (𝔍 θ) (A0 θ) i ω)) ∧
        ¬ Crude34 (𝔍 θ) (E0 θ) (9 + 6 * th2 g k z w γ + th3 g k z w γ)
          (3 + th2 g k z w γ) (th3 g k z w γ) (run (𝔍 θ) (A0 θ) t ω)) →
      ((∃ i ∈ idx2 U k, th2 g k z w γ <
          Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ∨
      (∃ i ∈ idx3 U k, th3 g k z w γ <
          Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω))) := by
    intro θ ω ⟨t, ht, hon, hnot⟩
    by_contra hno
    simp only [not_or, not_exists, not_and, not_lt] at hno
    obtain ⟨n2, n3⟩ := hno
    apply hnot
    -- goodness before `t`
    have hG : ∀ i < t, Good θ i (run (𝔍 θ) (A0 θ) i ω) := by
      intro i hi
      have ht1 : t - 1 < L θ := by omega
      exact good86_of_traj (E0 θ) (A0 θ) (hp θ) rfl (hA03 θ) (hA0E θ) (hsize θ) (hLt θ) ω ht1
        (fun i' hi' => hon i' (by omega)) i (by omega)
    set S := run (𝔍 θ) (A0 θ) t ω with hS
    set R := D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω with hR
    have hCR : S.C ⊆ R := (C_subset_cStop (𝔍 θ) (A0 θ) (Good θ) ω ht hG).trans
      subset_union_right
    have hDR : D θ ⊆ R := subset_union_left
    have hI : Inv (𝔍 θ) S := inv_run (𝔍 θ) (A0 θ) (hJ2 θ) ω t
    have hAA : S.A ⊆ A0 θ := run_A_subset (𝔍 θ) (A0 θ) ω t
    have htri : ∀ T ∈ S.A, T ∈ triU U k := fun T hT =>
      mem_powersetCard.2 ⟨((hind θ).htri T (hAA hT)).2, ((hind θ).htri T (hAA hT)).1⟩
    have hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
        Xc (K2 U k g F e T) R ≤ th2 g k z w γ := by
      intro e he heU T hT heT
      exact n2 (e, T) (mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨heU, he⟩, htri T hT⟩,
        heT⟩)
    have hX3 : ∀ T ∈ S.A, ∀ T' ∈ S.A, Xc (K3 U k g F T T') R ≤ th3 g k z w γ := by
      intro T hT T' hT'
      exact n3 (T, T') (mem_product.2 ⟨htri T hT, htri T' hT'⟩)
    exact crude34_of_X (hind θ) (E0 θ) (hE0 θ) (hE0U θ) hI hAA hDR hCR hX2 hX3
  have hstep : ∀ θ, pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ t ≤ L θ,
        (∀ i < t, OnTraj (Jf θ) (E0 θ) g B (E0 θ).card (A0 θ).card eps (J θ) i
          (run (𝔍 θ) (A0 θ) i ω)) ∧
        ¬ Crude34 (𝔍 θ) (E0 θ) (9 + 6 * th2 g k z w γ + th3 g k z w γ)
          (3 + th2 g k z w γ) (th3 g k z w γ) (run (𝔍 θ) (A0 θ) t ω)) ≤
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k, th2 g k z w γ <
          Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k, th3 g k z w γ <
          Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) := by
    intro θ
    exact (pProb_mono (hP θ) (hsub θ)).trans (pProb_or_le (hP θ) _ _)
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
  calc _ ≤ ∑ θ, ν θ * (pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k,
          th2 g k z w γ < Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
      pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k,
          th3 g k z w γ < Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω))) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (hstep θ) (hν θ)
    _ = ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx2 U k,
          th2 g k z w γ < Xc (K2 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) +
        ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => ∃ i ∈ idx3 U k,
          th3 g k z w γ < Xc (K3 U k g F i.1 i.2) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) := by
        simp only [mul_add, sum_add_distrib]
    _ ≤ (idx2 U k).card * Bnd + (idx3 U k).card * Bnd := add_le_add u2 u3
    _ = _ := by push_cast; ring

end KSSS.Crude
