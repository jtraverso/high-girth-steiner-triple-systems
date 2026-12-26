/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutC
public import KSSS.Sec9OutE
public import KSSS.Sec9MatchE
public import KSSS.Sec9MatchD

/-!
# §9.4: the output at one outcome

`mddC`: `𝓜‡` with `W_v = Wv U k G (𝓜* ∪ 𝓜†) v` and the blocking family `BsD2`; `mOut = 𝓜* ∪ 𝓜† ∪ 𝓜‡`.

* `mOut_facts`: `𝓜 ⊆ 𝒜` and its triangles are pairwise edge-disjoint (A1, B1, C1);
* `mOut_cov`: all edges of `G` outside `G[U_{k+1}]` are covered (B2, C2);
* `mOut_avoids`: `𝓘 ∪ 𝓓 ∪ 𝓜` contains no forbidden configuration (A2, B3, C3);
* **`out_det`**: `CovOut`, IG2, IG3, IG4 for the updated data at an outcome where B2, the matching conditions,
  the degree bounds of `G‡` (`dDeg`) and the bounds of `lostU` hold;
* `mdOf_avoids`: B3 for `MdOf`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `𝓜‡` for the data of stage `k`. -/
noncomputable def mddC (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (G A I D Ms Md : Finset (Finset V)) (w0 : ℕ) (d : ℝ) (ω : V × Sym2 V → Bool) :
    Finset (Finset V) :=
  Mdd A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω g F
    (BsD2 U k G A I D Ms Md w0 ω) (fun _ => d)

/-- The triangles chosen in stage `k`. -/
noncomputable def mOut (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (G A I D Ms Md : Finset (Finset V)) (w0 : ℕ) (d : ℝ) (ω : V × Sym2 V → Bool) :
    Finset (Finset V) :=
  Ms ∪ Md ∪ mddC U k g F G A I D Ms Md w0 d ω

section Det

variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {G A I D Ms Md R : Finset (Finset V)} {w0 : ℕ} {d : ℝ} {ω : V × Sym2 V → Bool}

theorem wv_sub (v : V) (hv : v ∈ U k \ U (k + 1)) :
    v ∉ U (k + 1) ∧ Wv U k G (Ms ∪ Md) v ⊆ U (k + 1) :=
  ⟨(mem_sdiff.1 hv).2, fun _ ha => (mem_Wv.1 ha).1⟩

/-- The triangles of `𝓜†` have no edge inside `U_{k+1}`. -/
theorem md_not_in (hS : SuppM U k G R Ms Md) : ∀ T ∈ Md, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1) := by
  intro T hT f hf hfU
  obtain ⟨h3, -, -, h4, -, -⟩ := hS.2.2.1 T hT
  have h2 := (mem_tEdges.1 h4).2
  obtain ⟨hfT, hf2⟩ := mem_tEdges.1 hf
  have h5 : f ⊆ T ∩ U (k + 1) := subset_inter hfT hfU
  have h6 := card_le_card h5
  have h7 := card_sdiff_add_card_inter T (U (k + 1))
  omega

theorem mOut_facts (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) (hGID : Disjoint G (edgesOf (I ∪ D)))
    (hS : SuppM U k G R Ms Md) (hX : ∀ T ∈ Ms, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
    (hMsA : Ms ⊆ A) (hMdA : Md ⊆ A) :
    mOut U k g F G A I D Ms Md w0 d ω ⊆ A ∧
      ∀ T ∈ mOut U k g F G A I D Ms Md w0 d ω, ∀ T' ∈ mOut U k g F G A I D Ms Md w0 d ω, T ≠ T' →
        Disjoint (tEdges T) (tEdges T') := by
  obtain ⟨hMs, hMsd, hMd, hMdd⟩ := id hS
  have hMin : ∀ T ∈ Ms ∪ Md, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1) := fun T hT =>
    (mem_union.1 hT).elim (hX T) (md_not_in hS T)
  have hsub : mddC U k g F G A I D Ms Md w0 d ω ⊆ A := fun T hT => by
    obtain ⟨v, -, a, b, -, -, -, hTA, -⟩ := Mdd_spec hT
    exact hTA
  have hsd : ∀ T ∈ Ms, ∀ T' ∈ Md, Disjoint (tEdges T) (tEdges T') := by
    intro T hT T' hT'
    obtain ⟨-, -, -, h4, h5, h6⟩ := hMd T' hT'
    refine disjoint_left.2 fun f hf hf' => ?_
    by_cases hfe : f = T' \ U (k + 1)
    · exact h5 (mem_biUnion.2 ⟨T, hT, hfe ▸ hf⟩)
    · exact disjoint_left.1 (hMs T hT).2.2 hf (h6 (mem_erase.2 ⟨hfe, hf'⟩))
  have hdc : ∀ T ∈ mddC U k g F G A I D Ms Md w0 d ω, ∀ T' ∈ Ms ∪ Md,
      Disjoint (tEdges T) (tEdges T') := by
    intro T hT T' hT'
    have h := Mdd_disj_old (G := G) (I := I) (D := D) (Mc := Ms ∪ Md) wv_sub
      (fun v _ u hu => (mem_Wv.1 hu).2) (fun T hT => (hA T hT).2) hGID hMin hT
    refine disjoint_of_subset_right (fun f hf => mem_biUnion.2 ⟨T', mem_union_right _ hT', hf⟩) h
  refine ⟨union_subset (union_subset hMsA hMdA) hsub, fun T hT T' hT' hne => ?_⟩
  rcases mem_union.1 hT with hT | hT <;> rcases mem_union.1 hT' with hT' | hT'
  · rcases mem_union.1 hT with hT | hT <;> rcases mem_union.1 hT' with hT' | hT'
    · exact hMsd T hT T' hT' hne
    · exact hsd T hT T' hT'
    · exact (hsd T' hT' T hT).symm
    · exact hMdd T hT T' hT' hne
  · exact (hdc T' hT' T hT).symm
  · exact hdc T hT T' hT'
  · exact Mdd_disj wv_sub hT hT' hne

theorem mOut_cov (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hB2 : leftE U k G Ms ⊆ edgesOf Md)
    (hMC : ∀ v ∈ U k \ U (k + 1), MCond A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω g F
      (BsD2 U k G A I D Ms Md w0 ω) (fun _ => d) v) :
    CovOut (U (k + 1)) G (mOut U k g F G A I D Ms Md w0 d ω) := by
  intro e he heU
  obtain ⟨he2, hek⟩ := hG e he
  unfold mOut
  by_cases hin : e ⊆ U k \ U (k + 1)
  · by_cases hc : e ∈ edgesOf Ms
    · exact edgesOf_mono (subset_union_left.trans subset_union_left) hc
    · exact edgesOf_mono (subset_union_right.trans subset_union_left)
        (hB2 (mem_sdiff.2 ⟨mem_filter.2 ⟨he, hin⟩, hc⟩))
  -- a crossing edge
  obtain ⟨v, hve, hvU⟩ := not_subset.1 heU
  obtain ⟨u, hue, hu'⟩ := not_subset.1 hin
  have huU : u ∈ U (k + 1) := by
    by_contra h; exact hu' (mem_sdiff.2 ⟨hek hue, h⟩)
  have hvu : v ≠ u := fun h => hvU (h ▸ huU)
  have hev : e = {v, u} := (eq_of_subset_of_card_le (by
    intro z hz; simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption) (by rw [he2, card_pair hvu])).symm
  have hvs : v ∈ U k \ U (k + 1) := mem_sdiff.2 ⟨hek hve, hvU⟩
  by_cases hc : e ∈ edgesOf (Ms ∪ Md)
  · exact edgesOf_mono subset_union_left hc
  · refine edgesOf_mono subset_union_right ?_
    rw [hev]
    exact c2_all hMC (fun v hv h => (mem_sdiff.1 hv).2 (mem_Wv.1 h).1) v hvs u
      (mem_Wv.2 ⟨huU, hev ▸ he, hev ▸ hc⟩)

theorem mOut_avoids (hav : AvoidsF g F (I ∪ D ∪ Ms ∪ Md)) :
    AvoidsF g F (I ∪ D ∪ mOut U k g F G A I D Ms Md w0 d ω) := by
  have e1 : I ∪ D ∪ Ms ∪ Md = I ∪ (D ∪ Ms ∪ Md) := by
    ext x; simp only [mem_union]; tauto
  rw [e1] at hav
  have h := Mdd_avoids (A := A) (Wf := fun v => Wv U k G (Ms ∪ Md) v) (Vs := U k \ U (k + 1))
    (w0 := w0) (ω := ω) (d := fun _ => d) hav
  have e2 : I ∪ D ∪ mOut U k g F G A I D Ms Md w0 d ω =
      I ∪ (D ∪ Ms ∪ Md) ∪ Mdd A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω g F
        (I ∪ (D ∪ Ms ∪ Md) ∪ SpAll A (fun v => Wv U k G (Ms ∪ Md) v) w0 ω (U k \ U (k + 1)))
        (fun _ => d) := by
    unfold mOut mddC BsD2
    ext x; simp only [mem_union]; tauto
  rw [e2]
  exact h

/-- The neighbours covered inside `U_{k+1}` are counted by `dDeg`. -/
theorem covN_sub (hS : SuppM U k G R Ms Md) (hX : ∀ T ∈ Ms, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
    {v : V} (hv : v ∈ U (k + 1)) {W : Finset V} (hW : W ⊆ U (k + 1)) :
    covN (mOut U k g F G A I D Ms Md w0 d ω) v W ⊆
      dDeg A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω v W := by
  intro u hu
  obtain ⟨huW, huM⟩ := mem_filter.1 hu
  have hsub : ({v, u} : Finset V) ⊆ U (k + 1) := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hv
    · exact hW huW
  obtain ⟨T, hT, hfT⟩ := mem_biUnion.1 huM
  rcases mem_union.1 hT with hT | hT
  · rcases mem_union.1 hT with hT | hT
    · exact absurd hsub (hX T hT _ hfT)
    · exact absurd hsub (md_not_in hS T hT _ hfT)
  · exact mdd_edge_dDeg (fun v hv => (mem_sdiff.1 hv).2) hv (hW huW) huW
      (mem_biUnion.2 ⟨T, hT, hfT⟩)

/-- **The output at one outcome.** -/
theorem out_det {ℓ : ℕ} {p q ξ ξ' : ℝ} (hU : IsVortex U ℓ) (hk : k < ℓ)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hIG : IG234 U ℓ g F k p q ξ G A I D) (hS : SuppM U k G R Ms Md)
    (hX : ∀ T ∈ Ms, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1)) (hMsA : Ms ⊆ A) (hMdA : Md ⊆ A)
    (hav : AvoidsF g F (I ∪ D ∪ Ms ∪ Md)) (hB2 : leftE U k G Ms ⊆ edgesOf Md)
    (hMC : ∀ v ∈ U k \ U (k + 1), MCond A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω g F
      (BsD2 U k G A I D Ms Md w0 ω) (fun _ => d) v)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hξ' : 0 ≤ ξ')
    (h1 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ), ∀ v ∈ U i,
      ((dDeg A (fun v => Wv U k G (Ms ∪ Md) v) (U k \ U (k + 1)) w0 ω v (U i')).card : ℝ) ≤
        ξ' / 8 * (p ^ 4 * q ^ 6 * (U i').card))
    (h2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      ∀ Q : Finset (Finset V), (∀ e ∈ Q, e.card = 2 ∧ e ⊆ U i) → (vset Q).card ≤ 4 → Q.Nonempty →
      ((lostU U i' g F A I (D ∪ mOut U k g F G A I D Ms Md w0 d ω) Q).card : ℝ) ≤
        ξ' / 2 * (p ^ (vset Q).card * q ^ Q.card * (U i').card)) :
    CovOut (U (k + 1)) G (mOut U k g F G A I D Ms Md w0 d ω) ∧
      IG234 U ℓ g F (k + 1) p q (ξ + ξ') (updG (U (k + 1)) G (mOut U k g F G A I D Ms Md w0 d ω))
        (updA (U (k + 1)) g F G A (I ∪ (D ∪ mOut U k g F G A I D Ms Md w0 d ω))) I
        (D ∪ mOut U k g F G A I D Ms Md w0 d ω) := by
  obtain ⟨hIG2, hT, hIG4⟩ := hIG
  have hGID := hIG4.1
  obtain ⟨hMA, hMd⟩ := mOut_facts (g := g) (F := F) (w0 := w0) (d := d) (ω := ω) hA hGID hS hX hMsA
    hMdA
  set M := mOut U k g F G A I D Ms Md w0 d ω with hM
  have hM3 : ∀ T ∈ M, T.card = 3 ∧ tEdges T ⊆ G := fun T hT => hA T (hMA hT)
  have hAv : AvoidsF g F (I ∪ D ∪ M) := mOut_avoids hav
  have hanti : ∀ i, k + 1 ≤ i → i ≤ ℓ → U i ⊆ U (k + 1) := fun i hi hil => hU.anti hi hil
  refine ⟨mOut_cov hG hB2 hMC, ig2_upd hIG2 hGID hM3 hMd hAv, ?_,
    ig4_upd hGID (by rw [← union_assoc]; exact hAv)⟩
  refine ig3_upd hU (fun e he => (hG e he).1) hA hGID hT hp0 hp1 hq0 hq1 hξ'
    (fun i hi hil i' hi' v hv => ?_) h2
  have hi'l : k + 1 ≤ i' ∧ i' ≤ ℓ := by
    simp only [mem_insert, mem_singleton] at hi'; omega
  refine le_trans ?_ (h1 i hi hil i' hi' v hv)
  exact_mod_cast card_le_card (covN_sub hS hX (hanti i hi hil.le hv) (hanti i' hi'l.1 hi'l.2))

end Det

/-- **B3 for `MdOf`.** -/
theorem mdOf_avoids {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A R I D Ms : Finset (Finset V)} (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial)
    (hB : AvoidsF g F (I ∪ D ∪ Ms)) : AvoidsF g F (I ∪ D ∪ Ms ∪ MdOf U k g F G A R I D Ms c m ω) := by
  classical
  unfold MdOf MdS
  by_cases hamb : GrAmb U k A R (leftE U k G Ms)
  · rw [if_pos hamb]; exact mdag_B3 c m ω hB
  · rw [if_neg hamb, union_empty]; exact hB

/-- `𝓜† ⊆ 𝒜`. -/
theorem mdOf_subA {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A R I D Ms : Finset (Finset V)} (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial) :
    MdOf U k g F G A R I D Ms c m ω ⊆ A := by
  classical
  intro T hT
  unfold MdOf MdS at hT
  by_cases hamb : GrAmb U k A R (leftE U k G Ms)
  · rw [if_pos hamb] at hT
    exact ((mdag_B1 (g := g) (F := F) (B := I ∪ D ∪ Ms) hamb c m ω).1 T hT).1
  · rw [if_neg hamb] at hT; exact absurd hT (notMem_empty T)

end KSSS.Sec9
