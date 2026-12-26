/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutA

/-!
# §9.4: support of `𝓜‡`, and the edges `G‡` inside `U_{k+1}`

* **`suppDD_inst`**: `SuppDD` for `𝓜‡ = Mdd` with `W_v = Wv U k G (𝓜* ∪ 𝓜†) v`;
* `dDeg`: the `u ∈ W` such that `uv` is an edge of some sparsified link graph `S_x` (an upper bound for
  the `G‡`-neighbours of `v` in `W`, `mdd_edge_dDeg`);
* `alt_le`: independent coins, `Pr[∀ b, ∃ z ∈ Z_b, ω z] ≤ ∏_b Σ_{Z_b} π`;
* **`dDeg_tail`**: for the guarded law `muS`, if every pair of `U_{k+1}` is a link edge of at most `Λ`
  vertices on the typical event (A4), then `|dDeg v W| < 2γ' max(π̄Λ|W|, 1)` with probability
  `≥ 1 − s^s/γ'^s`. The paper: "`G‡` is stochastically dominated by a random subgraph in which every
  edge is present with probability `n^{−θ+2ν+γ+ρ+o(1)}` independently", and a Chernoff bound.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- **The support facts of `𝓜‡`.** -/
theorem suppDD_inst {U : ℕ → Finset V} {k : ℕ} (hUk : U (k + 1) ⊆ U k)
    {G A I D Ms Md : Finset (Finset V)} {ωR : Finset V → Bool}
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) (hGE : G ⊆ EG)
    (hGID : Disjoint G (edgesOf (I ∪ D)))
    (hMin : ∀ T ∈ Ms ∪ Md, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1)) (w0 : ℕ) (ω : V × Sym2 V → Bool) (g : ℕ)
    (F : ℕ → Finset (Finset (Finset V))) (Bs : Finset (Finset V)) (d : V → ℝ) :
    SuppDD EG U k I D (resR U k G ωR) (GsOf U k G ωR) Ms
      (Mdd A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω g F Bs d) := by
  classical
  have hVs : ∀ v ∈ U k \ U (k + 1), v ∉ U (k + 1) ∧ Wv U k G (Ms ∪ Md) v ⊆ U (k + 1) :=
    fun v hv => ⟨(mem_sdiff.1 hv).2, fun a ha => (mem_Wv.1 ha).1⟩
  refine ⟨fun T hT => ?_, fun T hT T' hT' hne => Mdd_disj hVs hT hT' hne⟩
  have hdis := Mdd_disj_old (G := G) (I := I) (D := D) (Mc := Ms ∪ Md) hVs
    (fun v _ u hu => (mem_Wv.1 hu).2) (fun T hT => (hA T hT).2) hGID hMin hT
  obtain ⟨v, hv, a, b, hab, hTeq, -, hTA, -, -⟩ := Mdd_spec hT
  have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
  obtain ⟨h1, -, h3⟩ := link_tri_shape hUk hv ((hVs v hv).2 a.2) ((hVs v hv).2 b.2) hab'
  rw [← hTeq] at h1 h3
  refine ⟨(hA T hTA).1, h1, ?_, fun f hf => ?_⟩
  · have : (tEdges T).filter (fun f => f ⊆ U (k + 1)) = (T ∩ U (k + 1)).powersetCard 2 := by
      ext f
      simp only [mem_filter, mem_tEdges, mem_powersetCard, subset_inter_iff]
      tauto
    rw [this, card_powersetCard, h3]; rfl
  · have hfn : f ∉ edgesOf (I ∪ D ∪ (Ms ∪ Md)) := disjoint_left.1 hdis hf
    refine ⟨⟨hGE ((hA T hTA).2 hf), fun h => hfn (edgesOf_mono subset_union_left h)⟩,
      fun h => hfn (edgesOf_mono (subset_union_left.trans subset_union_right) h), ?_⟩
    have hgood := tri_edge_good (U := U) (k := k) (G := G) (I := I) (D := D) (R := resR U k G ωR)
      (Ms := Ms) (Md := Md) (A := A) (Wf := fun v => Wv U k G (Ms ∪ Md) v) hGE hGID
      (fun v' hv' => ⟨(hVs v' hv').2, fun a ha => ⟨(mem_Wv.1 ha).2.1,
        fun h => (mem_Wv.1 ha).2.2 (edgesOf_mono subset_union_left h)⟩⟩)
      (fun T hT => (hA T hT).2) hv a.2 b.2 (hTeq ▸ hTA) (hTeq ▸ hf)
    rcases (mem_filter.1 hgood).2 with h | h | h
    · rcases h.2.2.2 with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr ⟨h'.1, h'.2.1⟩)
    · exact absurd h.1 (by simp)
    · exact absurd h.1 (by simp)

open Classical in
/-- The `u ∈ W` such that `vu` is an edge of some sparsified link graph. -/
noncomputable def dDeg (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (w0 : ℕ)
    (ω : V × Sym2 V → Bool) (v : V) (W : Finset V) : Finset V :=
  W.filter (fun u => ∃ x ∈ Vs, (IsLinkEdge A x (Wf x) s(v, u) ∧ w0 ≤ (Wf x).card) ∧
    ω (x, s(v, u)) = true)

/-- The edges of `𝓜‡` inside `U_{k+1}` are counted by `dDeg`. -/
theorem mdd_edge_dDeg {U : ℕ → Finset V} {k : ℕ} {A : Finset (Finset V)} {Wf : V → Finset V}
    {Vs : Finset V} (hVs : ∀ v ∈ Vs, v ∉ U (k + 1)) {w0 : ℕ} {ω : V × Sym2 V → Bool} {g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {Bs : Finset (Finset V)} {d : V → ℝ} {v u : V}
    (hv : v ∈ U (k + 1)) (hu : u ∈ U (k + 1)) {W : Finset V} (huW : u ∈ W)
    (h : ({v, u} : Finset V) ∈ edgesOf (Mdd A Wf Vs w0 ω g F Bs d)) :
    u ∈ dDeg A Wf Vs w0 ω v W := by
  classical
  obtain ⟨h2, T, hT, hsub⟩ := mem_edgesOf.1 h
  obtain ⟨x, hx, a, b, hab, rfl, hw0, hTA, hω, -⟩ := Mdd_spec hT
  have hvu : v ≠ u := fun h' => by rw [h', pair_eq_singleton, card_singleton] at h2; omega
  have hxU := hVs x hx
  have hv' : v = a.1 ∨ v = b.1 := by
    have := hsub (by simp : v ∈ ({v, u} : Finset V))
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact absurd (h' ▸ hv) hxU
    · exact Or.inl h'
    · exact Or.inr h'
  have hu' : u = a.1 ∨ u = b.1 := by
    have := hsub (by simp : u ∈ ({v, u} : Finset V))
    simp only [mem_insert, mem_singleton] at this
    rcases this with h' | h' | h'
    · exact absurd (h' ▸ hu) hxU
    · exact Or.inl h'
    · exact Or.inr h'
  have hs : s(v, u) = s(a.1, b.1) := by
    rcases hv' with h1 | h1 <;> rcases hu' with h3 | h3
    · exact absurd (h1.trans h3.symm) hvu
    · rw [h1, h3]
    · rw [h1, h3, Sym2.eq_swap]
    · exact absurd (h1.trans h3.symm) hvu
  refine mem_filter.2 ⟨huW, x, hx, ⟨⟨a.1, a.2, b.1, b.2, fun h' => hab (Subtype.ext h'), hTA, hs⟩,
    hw0⟩, ?_⟩
  rw [hs]; exact hω

/-- **Independent alternatives.** -/
theorem alt_le {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
    {π : ι → ℝ} (hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (Z : β → Finset ι)
    (hZd : ∀ b b', b ≠ b' → Disjoint (Z b) (Z b')) :
    pProb (bernLaw π) (fun ω => ∀ b, ∃ z ∈ Z b, ω z = true) ≤ ∏ b, ∑ z ∈ Z b, π z := by
  classical
  have hP := isPMF_bernLaw hπ
  have h1 : pProb (bernLaw π) (fun ω => ∀ b, ∃ z ∈ Z b, ω z = true) ≤
      pProb (bernLaw π) (fun ω => ∃ f ∈ Fintype.piFinset Z,
        ∀ i ∈ univ.image f, ω i = (fun _ : ι => true) i) := by
    refine pProb_mono hP fun ω h => ?_
    choose f hf hft using h
    refine ⟨f, Fintype.mem_piFinset.2 hf, fun i hi => ?_⟩
    obtain ⟨b, -, rfl⟩ := mem_image.1 hi
    exact hft b
  refine h1.trans ((pProb_exists_le hP _ _).trans (le_of_eq ?_))
  rw [prod_univ_sum]
  refine sum_congr rfl fun f hf => ?_
  beta_reduce
  rw [pProb_cylinder hP]
  have hfZ := Fintype.mem_piFinset.1 hf
  have hfi : Function.Injective f := fun b b' h => by
    by_contra hne
    exact disjoint_left.1 (hZd b b' hne) (hfZ b) (h ▸ hfZ b')
  rw [prod_image (fun x _ y _ h => hfi h)]
  simp [bernLaw]

open Classical in
/-- **The degrees of `G‡`** (Corollary 2.7 over the sparsification coins). -/
theorem dDeg_tail (Ty : Prop) (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V)
    {c γ pb Λ γt : ℝ} {w0 s : ℕ} (hc : 0 < c) (hγ1 : γ ≤ 1) (hw01 : 1 ≤ w0) (hpb0 : 0 ≤ pb)
    (hpb : spP c γ w0 ≤ pb) (hΛ0 : 0 ≤ Λ) (hγt : 0 < γt) (v : V) (W : Finset V)
    (hΛ : Ty → ∀ u ∈ W, ((Vs.filter (fun x => IsLinkEdge A x (Wf x) s(v, u))).card : ℝ) ≤ Λ) :
    ∑ ω, muS Ty A Wf Vs c γ ω *
      (if 2 * γt * max (pb * Λ * W.card) 1 ≤ ((dDeg A Wf Vs w0 ω v W).card : ℝ) then 1 else 0) ≤
      (s : ℝ) ^ s / γt ^ s := by
  have hRHS : 0 ≤ (s : ℝ) ^ s / γt ^ s := by positivity
  have hthr : 0 < 2 * γt * max (pb * Λ * W.card) 1 := by
    have : (0 : ℝ) < max (pb * Λ * W.card) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity
  by_cases hW : W.Nonempty
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hRHS
    have : dDeg A Wf Vs w0 ω v W = ∅ := by
      unfold dDeg; rw [not_nonempty_iff_eq_empty.1 hW, filter_empty]
    rw [this, card_empty, Nat.cast_zero, if_neg (not_le.2 hthr), mul_zero]
  haveI : Nonempty ↥W := hW.to_subtype
  set Rs : (V × Sym2 V → Bool) → Finset ↥W := fun ω =>
    univ.filter (fun u => u.1 ∈ dDeg A Wf Vs w0 ω v W) with hRs
  have hcard : ∀ ω, (dDeg A Wf Vs w0 ω v W).card ≤ (Rs ω).card := by
    intro ω
    refine (card_le_card ?_).trans (card_image_le (f := fun u : ↥W => u.1))
    intro u hu
    exact mem_image.2 ⟨⟨u, (mem_filter.1 hu).1⟩, mem_filter.2 ⟨mem_univ _, hu⟩, rfl⟩
  have ht := tail_rand (muS Ty A Wf Vs c γ) (muS_nonneg Ty A Wf Vs c γ) (muS_sum Ty A Wf Vs c γ) Rs
    (a := pb * Λ) (h := 0) (ε := 0) (γ := γt) (s := s) (mul_nonneg hpb0 hΛ0) le_rfl zero_le_one
    (by rw [zero_mul]; exact zero_le_one) (pow_nonneg le_rfl _) hγt ?_
  · refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_
      (muS_nonneg Ty A Wf Vs c γ ω)) ht
    refine ite_one_zero_mono fun h => ?_
    rw [Fintype.card_coe]
    exact h.trans (by exact_mod_cast hcard ω)
  -- the joint bound
  intro S hS1 _
  rw [add_zero]
  have hbnd0 : 0 ≤ (pb * Λ) ^ S.card := pow_nonneg (mul_nonneg hpb0 hΛ0) _
  by_cases hg : Ty ∧ ∀ i, 0 ≤ spPi A Wf Vs c γ i ∧ spPi A Wf Vs c γ i ≤ 1
  swap
  · rw [muS_neg hg, pw_zero_law (fun ω => if S ⊆ Rs ω then (1 : ℝ) else 0)]
    rw [if_neg]
    · exact hbnd0
    · intro hSR
      obtain ⟨u, hu⟩ := card_pos.1 hS1
      have h1 := (mem_filter.1 (hSR hu)).2
      obtain ⟨-, x, -, -, hω⟩ := mem_filter.1 h1
      exact Bool.false_ne_true hω
  rw [muS_pos hg]
  set Z : ↥S → Finset (V × Sym2 V) := fun u =>
    (Vs.filter (fun x => IsLinkEdge A x (Wf x) s(v, u.1.1) ∧ w0 ≤ (Wf x).card)).image
      (fun x => (x, s(v, u.1.1))) with hZ
  have hZd : ∀ u u' : ↥S, u ≠ u' → Disjoint (Z u) (Z u') := by
    intro u u' hne
    refine disjoint_left.2 fun z hz hz' => hne ?_
    obtain ⟨x, -, rfl⟩ := mem_image.1 hz
    obtain ⟨x', -, hx'⟩ := mem_image.1 hz'
    have hs : s(v, u'.1.1) = s(v, u.1.1) := (Prod.ext_iff.1 hx').2
    refine Subtype.ext (Subtype.ext ?_)
    rcases Sym2.eq_iff.1 hs with ⟨-, h⟩ | ⟨h1, h2⟩
    · exact h.symm
    · exact h1.symm.trans h2.symm
  have h1 := alt_le hg.2 Z hZd
  have hsumZ : ∀ u : ↥S, ∑ z ∈ Z u, spPi A Wf Vs c γ z ≤ pb * Λ := by
    intro u
    have hle : ∀ z ∈ Z u, spPi A Wf Vs c γ z ≤ pb := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨-, -, hw⟩ := mem_filter.1 hx
      unfold spPi
      split_ifs
      · exact (spP_anti hc hγ1 hw01 hw).trans hpb
      · exact hpb0
    refine (sum_le_sum hle).trans ?_
    rw [sum_const, nsmul_eq_mul, mul_comm]
    refine mul_le_mul_of_nonneg_left ?_ hpb0
    refine le_trans ?_ (hΛ hg.1 u.1.1 u.1.2)
    have : (Z u).card ≤ (Vs.filter (fun x => IsLinkEdge A x (Wf x) s(v, u.1.1))).card :=
      card_image_le.trans (card_le_card fun x hx =>
        mem_filter.2 ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩)
    exact_mod_cast this
  have h2 : ∏ u : ↥S, ∑ z ∈ Z u, spPi A Wf Vs c γ z ≤ (pb * Λ) ^ S.card := by
    refine (prod_le_prod₀ (fun u _ => sum_nonneg fun z _ => (hg.2 z).1) fun u _ => hsumZ u).trans
      (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_coe]
  refine le_trans ?_ (h1.trans h2)
  unfold pProb pE
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg (isPMF_bernLaw hg.2) ω)
  refine ite_one_zero_mono fun hSR u => ?_
  obtain ⟨-, x, hx, hl, hω⟩ := mem_filter.1 (mem_filter.1 (hSR u.2)).2
  exact ⟨(x, s(v, u.1.1)), mem_image.2 ⟨x, mem_filter.2 ⟨hx, hl⟩, rfl⟩, hω⟩

open Classical in
/-- The `Λ`-hypothesis of `dDeg_tail` from A4. -/
theorem lam_linkOv {U : ℕ → Finset V} {k : ℕ} {G A Ms Md : Finset (Finset V)} {ω : Finset V → Bool}
    {gd : Prop} {r t thrU thrA : ℝ} (hthrA : 0 ≤ thrA)
    (hT : TypEv U k G A Ms ω gd (U k \ U (k + 1)) r t thrU thrA) {v u : V} (hv : v ∈ U (k + 1))
    (hu : u ∈ U (k + 1)) :
    (((U k \ U (k + 1)).filter (fun x => IsLinkEdge A x (Wv U k G (Ms ∪ Md) x) s(v, u))).card : ℝ) ≤
      thrA := by
  by_cases hvu : v = u
  · subst hvu
    rw [card_eq_zero.2, Nat.cast_zero]
    · exact hthrA
    · refine filter_eq_empty_iff.2 fun x _ h => ?_
      obtain ⟨a', -, b', -, hne, -, hs⟩ := h
      rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hne (h1.symm.trans h2)
      · exact hne (h2.symm.trans h1)
  refine le_trans (Nat.cast_le.2 ?_) (hT.2.2.2 v hv u hu hvu).le
  refine (card_le_card fun x hx => ?_).trans (lam_le_linkOv (Md := Md) (A := A)
    (Vs := U k \ U (k + 1)) subset_rfl v v u)
  obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
  exact mem_filter.2 ⟨hx1, fun h => (mem_sdiff.1 hx1).2 (h ▸ hv), hx2⟩

end KSSS.Sec9
