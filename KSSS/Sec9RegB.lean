/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9RegA
public import KSSS.Lemma74
public import KSSS.MomentsSupp
public import KSSS.Ext810QCrude

/-!
# §9, stage B (first part): the maximum degree of the dangerous configurations `𝔍_j`

Proof of Prop. 9.6, §9.1, "Regularizing the forbidden configurations", first paragraph: w.h.p.
`𝔍_j` has maximum degree `d_max ≤ p^{3(j−3)} n^{j−3+o(1)}`, by Lemma 7.4 and Lemma 2.5 /
Corollary 2.6, the joint probabilities being supplied by the strong well-distributedness of
`(𝓘, 𝓓)`.

* `Jcfg g F As ID j` (`𝔍_j`): the sets `𝒮 ⊆ 𝒜*` of `j − 2` triangles such that `𝒮 ∪ 𝓕 ∈ 𝔉_{j'}`
  for some `j' ≤ g` and some `𝓕 ⊆ 𝓘 ∪ 𝓓`;
* `resSet I D` (`ℛ`): the `2`-sets not covered by `𝓘 ∪ 𝓓` together with the triangles of `𝓘 ∪ 𝓓`;
* `wd_resSet`: `Pr[𝒰 ⊆ ℛ] ≤ (2C)^{|𝒰|}(Π_{x ∈ 𝒰} π_x + b)` with Lemma 7.4's weights `π_e = p`,
  `π_T = 1/|U_{lev T}|` (`piB`), from `StrongWD` (sum over the ways to split the triangles of `𝒰`
  between `𝓘` and `𝓓`);
* `deg_Jcfg_le`: on IG4, `deg_{𝔍_j}(T) ≤ Σ_{j ≤ j' ≤ g} X(𝔅_{T,j,j'})(ℛ)` (the multiset of
  Lemma 7.4);
* `tail_Bcfg`: Corollary 2.6 for `X(𝔅_{T,j,j'})(ℛ)`, with `κ` from Lemma 7.4;
* **`jdeg_whp`**: `Pr[IG4 ∧ ∃ T ∈ 𝒜*, deg_{𝔍_j}(T) > g Λ] ≤ n³ g · 2(4gs)^{4gs}/γ^s`, with
  `Λ = 2γ(2C)^{4g} 2^g (g+1)^k y p^{3(j−3)} n^{j−3}` (`y` the well-spreadness constant).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Weight KSSS.Sec7 KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- `ℛ`: the edges of `EG` not covered by `𝓘 ∪ 𝓓`, together with the triangles of `𝓘 ∪ 𝓓` (the paper has
"not covered by `𝓘`"; issue 64). -/
def resSet (EG I D : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter (fun e => (e.card = 2 ∧ e ∈ EG) ∧ e ∉ edgesOf (I ∪ D)) ∪ (I ∪ D)

theorem mem_resSet {I D : Finset (Finset V)} {x : Finset V} :
    x ∈ resSet EG I D ↔ ((x.card = 2 ∧ x ∈ EG) ∧ x ∉ edgesOf (I ∪ D)) ∨ x ∈ I ∪ D := by
  unfold resSet
  rw [mem_union, mem_filter]
  simp only [mem_univ, true_and]

open Classical in
/-- `𝔍_j`: the sets of `j − 2` triangles of `𝒜*` that form a configuration of some `𝔉_{j'}`
(`j' ≤ g`) together with triangles of `𝓘 ∪ 𝓓`. -/
noncomputable def Jcfg (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (As ID : Finset (Finset V)) (j : ℕ) :
    Finset (Finset (Finset V)) :=
  (As.powersetCard (j - 2)).filter (fun 𝒮 => ∃ j' ∈ Icc 4 g, ∃ 𝒮'' ∈ F j', 𝒮 ⊆ 𝒮'' ∧ 𝒮'' \ 𝒮 ⊆ ID)

theorem inv_card_le_lam {U : ℕ → Finset V} {k : ℕ} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (T : Finset V) : ((Fintype.card V : ℝ))⁻¹ ≤ lam U k T := by
  have h1 : (1 : ℝ) ≤ (U (lev U k T)).card := by exact_mod_cast hn.trans (card_U_le_lev hU T)
  have h2 : ((U (lev U k T)).card : ℝ) ≤ Fintype.card V := by exact_mod_cast card_le_univ _
  unfold lam
  rw [one_div]
  exact inv_anti₀ (by linarith) h2

theorem piB_nonneg {U : ℕ → Finset V} {k : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (x : Finset V) :
    0 ≤ piB U k p x := by
  unfold piB
  split_ifs
  · exact hp0
  · exact lam_nonneg x

/-- **Joint probabilities for `ℛ`** from strong well-distributedness. -/
theorem wd_resSet {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k : ℕ} {p C b : ℝ} {ν : Θ → ℝ}
    {I D : Θ → Finset (Finset V)} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hwd : StrongWD EG U k p C b ν I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 0 ≤ C) (hb : 0 ≤ b)
    (S : Finset (Finset V)) :
    ∑ θ, ν θ * (if S ⊆ resSet EG (I θ) (D θ) then 1 else 0) ≤
      (2 * C) ^ S.card * (∏ x ∈ S, piB U k p x + b) := by
  have hR0 : 0 ≤ (2 * C) ^ S.card * (∏ x ∈ S, piB U k p x + b) :=
    mul_nonneg (pow_nonneg (by linarith) _)
      (add_nonneg (prod_nonneg fun x _ => piB_nonneg hp0 x) hb)
  set Es := S.filter (fun x => x.card = 2) with hEs
  set Ts := S.filter (fun x => ¬ x.card = 2) with hTs_def
  by_cases hTs : ∀ x ∈ Ts, x.card = 3
  swap
  · push_neg at hTs
    obtain ⟨x, hxT, hx3⟩ := hTs
    refine le_trans (le_of_eq (sum_eq_zero fun θ _ => ?_)) hR0
    by_cases hνθ : ν θ = 0
    · rw [hνθ, zero_mul]
    rw [if_neg, mul_zero]
    intro hS
    have hx := hS (mem_filter.1 hxT).1
    rw [mem_resSet] at hx
    rcases hx with hx | hx
    · exact (mem_filter.1 hxT).2 hx.1.1
    · exact hx3 (h3 θ hνθ x hx)
  by_cases hEG : ∀ e ∈ Es, e ∈ EG
  swap
  · push_neg at hEG
    obtain ⟨x, hxE, hxG⟩ := hEG
    refine le_trans (le_of_eq (sum_eq_zero fun θ _ => ?_)) hR0
    by_cases hνθ : ν θ = 0
    · rw [hνθ, zero_mul]
    rw [if_neg, mul_zero]
    intro hS
    have hx := hS (mem_filter.1 hxE).1
    rw [mem_resSet] at hx
    rcases hx with hx | hx
    · exact hxG hx.1.2
    · have h1 := h3 θ hνθ x hx
      rw [(mem_filter.1 hxE).2] at h1
      norm_num at h1
  -- per outcome: split the triangles of `𝒰` between `𝓘` and `𝓓`
  have hper : ∀ θ, ν θ * (if S ⊆ resSet EG (I θ) (D θ) then 1 else 0) ≤
      ∑ Is ∈ Ts.powerset, ν θ *
        (if Disjoint Es (edgesOf (Ts \ Is)) ∧ Is ⊆ I θ ∧ Ts \ Is ⊆ D θ ∧
          Disjoint Es (edgesOf (I θ)) then 1 else 0) := by
    intro θ
    have hnn : ∀ Is ∈ Ts.powerset, 0 ≤ ν θ *
        (if Disjoint Es (edgesOf (Ts \ Is)) ∧ Is ⊆ I θ ∧ Ts \ Is ⊆ D θ ∧
          Disjoint Es (edgesOf (I θ)) then (1 : ℝ) else 0) :=
      fun Is _ => mul_nonneg (hν θ) (by split_ifs <;> norm_num)
    by_cases hνθ : ν θ = 0
    · simp [hνθ]
    by_cases hS : S ⊆ resSet EG (I θ) (D θ)
    swap
    · rw [if_neg hS, mul_zero]; exact sum_nonneg hnn
    have hEID : Disjoint Es (edgesOf (I θ ∪ D θ)) := by
      rw [disjoint_left]
      intro e he heI
      have heS := mem_filter.1 he
      have := hS heS.1
      rw [mem_resSet] at this
      rcases this with h | h
      · exact h.2 heI
      · have h' := h3 θ hνθ e h
        rw [heS.2] at h'
        norm_num at h'
    have hTD : Ts \ Ts.filter (· ∈ I θ) ⊆ D θ := by
      intro x hx
      obtain ⟨hxT, hxI⟩ := mem_sdiff.1 hx
      have hxS := mem_filter.1 hxT
      have := hS hxS.1
      rw [mem_resSet] at this
      rcases this with h | h
      · exact absurd h.1.1 hxS.2
      · rcases mem_union.1 h with h | h
        · exact absurd (mem_filter.2 ⟨hxT, h⟩) hxI
        · exact h
    have hc : Disjoint Es (edgesOf (Ts \ Ts.filter (· ∈ I θ))) ∧
        Ts.filter (· ∈ I θ) ⊆ I θ ∧ Ts \ Ts.filter (· ∈ I θ) ⊆ D θ ∧
        Disjoint Es (edgesOf (I θ)) :=
      ⟨disjoint_of_subset_right (biUnion_subset_biUnion_of_subset_left _
          (hTD.trans subset_union_right)) hEID,
        fun x hx => (mem_filter.1 hx).2, hTD,
        disjoint_of_subset_right (biUnion_subset_biUnion_of_subset_left _
          subset_union_left) hEID⟩
    refine le_trans (le_of_eq ?_) (single_le_sum hnn (mem_powerset.2 (filter_subset (· ∈ I θ) Ts)))
    rw [if_pos hS, if_pos hc]
  -- each split is bounded by strong well-distributedness
  have hterm : ∀ Is ∈ Ts.powerset, ∑ θ, ν θ *
      (if Disjoint Es (edgesOf (Ts \ Is)) ∧ Is ⊆ I θ ∧ Ts \ Is ⊆ D θ ∧
        Disjoint Es (edgesOf (I θ)) then 1 else 0) ≤
      C ^ S.card * (∏ x ∈ S, piB U k p x + b) := by
    intro Is hIs
    rw [mem_powerset] at hIs
    by_cases hdis : Disjoint Es (edgesOf (Ts \ Is))
    swap
    · refine le_trans (le_of_eq (sum_eq_zero fun θ _ => ?_)) (mul_nonneg (pow_nonneg hC _)
        (add_nonneg (prod_nonneg fun x _ => piB_nonneg hp0 x) hb))
      rw [if_neg (fun h' => hdis h'.1), mul_zero]
    have h := hwd Is (Ts \ Is) Es (fun T hT => hTs T (hIs hT))
      (fun T hT => hTs T (mem_sdiff.1 hT).1) disjoint_sdiff
      (fun e he => ⟨(mem_filter.1 he).2, hEG e he⟩) hdis
    simp only [hdis, true_and]
    have hcard : Is.card + (Ts \ Is).card + Es.card = S.card := by
      have h1 := card_sdiff_of_subset hIs
      have h2 := card_le_card hIs
      have h3 : (S.filter (fun x => x.card = 2)).card + (S.filter (fun x => ¬ x.card = 2)).card =
          S.card := card_filter_add_card_filter_not _
      rw [← hEs, ← hTs_def] at h3
      omega
    rw [hcard] at h
    refine h.trans (mul_le_mul_of_nonneg_left (add_le_add ?_ le_rfl) (pow_nonneg hC _))
    -- the product
    have hEp : ∏ x ∈ Es, piB U k p x = p ^ Es.card := by
      rw [prod_congr rfl fun x hx => (by unfold piB; rw [if_pos (mem_filter.1 hx).2]),
        prod_const]
    have hTl : ∏ x ∈ Ts, piB U k p x = ∏ x ∈ Ts, lam U k x :=
      prod_congr rfl fun x hx => by unfold piB; rw [if_neg (mem_filter.1 hx).2]
    rw [← prod_filter_mul_prod_filter_not S (fun x => x.card = 2), ← hEs, ← hTs_def, hEp, hTl,
      ← prod_sdiff hIs]
    have hlam0 : ∀ T, 0 ≤ lam U k T := lam_nonneg
    have hA : ((Fintype.card V : ℝ) ^ Is.card)⁻¹ ≤ ∏ x ∈ Is, lam U k x := by
      rw [← inv_pow, ← prod_const]
      exact prod_le_prod₀ (fun _ _ => inv_nonneg.2 (Nat.cast_nonneg _))
        fun T _ => inv_card_le_lam hU hn T
    have hB : ∏ T ∈ Ts \ Is, (p * lamU U k T) ≤ ∏ x ∈ Ts \ Is, lam U k x := by
      refine prod_le_prod₀ (fun T _ => mul_nonneg hp0 (lamU_nonneg T)) fun T _ => ?_
      have : lamU U k T = lam U k T := rfl
      rw [this]
      nlinarith [hlam0 T]
    have hA0 : 0 ≤ ((Fintype.card V : ℝ) ^ Is.card)⁻¹ := by positivity
    have hB0 : 0 ≤ ∏ T ∈ Ts \ Is, (p * lamU U k T) :=
      prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
    have hpE : 0 ≤ p ^ Es.card := pow_nonneg hp0 _
    calc p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ts \ Is, (p * lamU U k T)
        ≤ p ^ Es.card * (∏ x ∈ Is, lam U k x) * ∏ x ∈ Ts \ Is, lam U k x :=
          mul_le_mul (mul_le_mul_of_nonneg_left hA hpE) hB hB0
            (mul_nonneg hpE (prod_nonneg fun x _ => hlam0 x))
      _ = p ^ Es.card * ((∏ x ∈ Ts \ Is, lam U k x) * ∏ x ∈ Is, lam U k x) := by ring
  calc ∑ θ, ν θ * (if S ⊆ resSet EG (I θ) (D θ) then 1 else 0)
      ≤ ∑ θ, ∑ Is ∈ Ts.powerset, ν θ *
          (if Disjoint Es (edgesOf (Ts \ Is)) ∧ Is ⊆ I θ ∧ Ts \ Is ⊆ D θ ∧
            Disjoint Es (edgesOf (I θ)) then 1 else 0) :=
        sum_le_sum fun θ _ => hper θ
    _ = ∑ Is ∈ Ts.powerset, ∑ θ, ν θ *
          (if Disjoint Es (edgesOf (Ts \ Is)) ∧ Is ⊆ I θ ∧ Ts \ Is ⊆ D θ ∧
            Disjoint Es (edgesOf (I θ)) then 1 else 0) := sum_comm
    _ ≤ ∑ _Is ∈ Ts.powerset, C ^ S.card * (∏ x ∈ S, piB U k p x + b) := sum_le_sum hterm
    _ = (2 : ℝ) ^ Ts.card * (C ^ S.card * (∏ x ∈ S, piB U k p x + b)) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring
    _ ≤ (2 : ℝ) ^ S.card * (C ^ S.card * (∏ x ∈ S, piB U k p x + b)) := by
        refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (card_filter_le _ _)) ?_
        exact mul_nonneg (pow_nonneg hC _)
          (add_nonneg (prod_nonneg fun x _ => piB_nonneg hp0 x) hb)
    _ = (2 * C) ^ S.card * (∏ x ∈ S, piB U k p x + b) := by rw [mul_pow]; ring

/-- `X(𝔅_{T,j,j'})(ℛ)` counts the data `(𝓢, 𝓕)` of `𝔅_{T,j,j'}` whose copy lies in `ℛ`. -/
theorem Xc_Bcfg_eq (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (T : Finset V)
    (j j' : ℕ) (R : Finset (Finset V)) :
    Xc (Bcfg U k 𝔉 T j j') R = (((𝔉 ×ˢ (univ : Finset (Finset (Finset V)))).filter (fun d =>
      (T ∈ d.1 ∧ d.2 ⊆ d.1 \ {T} ∧ d.2.card = j' - j ∧
        ∀ T'' ∈ (d.1 \ {T}) \ d.2, T'' ⊆ U k) ∧
      edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2 ⊆ R)).card : ℝ) := by
  set D0 := 𝔉 ×ˢ (univ : Finset (Finset (Finset V)))
  set P : Finset (Finset V) × Finset (Finset V) → Prop := fun d =>
    T ∈ d.1 ∧ d.2 ⊆ d.1 \ {T} ∧ d.2.card = j' - j ∧ ∀ T'' ∈ (d.1 \ {T}) \ d.2, T'' ⊆ U k
  set c : Finset (Finset V) × Finset (Finset V) → Finset (Finset V) := fun d =>
    edgesOf ((d.1 \ {T}) \ d.2) ∪ d.2
  set D1 := D0.filter (fun d => P d ∧ c d ⊆ R)
  have h1 : Xc (Bcfg U k 𝔉 T j j') R = ∑ S, ((D1.filter (fun d => c d = S)).card : ℝ) := by
    unfold Xc Bcfg
    refine sum_congr rfl fun S _ => ?_
    split_ifs with hS
    · rw [mul_one, filter_filter]
      congr 2
      refine filter_congr fun d _ => ?_
      constructor
      · rintro ⟨hP, hc⟩
        have h' : c d = S := hc
        exact ⟨⟨hP, by rw [h']; exact hS⟩, hc⟩
      · rintro ⟨⟨hP, _⟩, hc⟩; exact ⟨hP, hc⟩
    · rw [mul_zero]
      symm
      rw [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      intro d hd hc
      exact hS (by rw [← hc]; exact (mem_filter.1 hd).2.2)
  rw [h1, card_eq_sum_card_fiberwise (f := c) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))]
  push_cast
  rfl

/-- **Domination of the degrees of `𝔍_j`** by the configuration counts of Lemma 7.4 (on IG4). -/
theorem deg_Jcfg_le {U : ℕ → Finset V} {k g j : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G As I D : Finset (Finset V)} (hj : 4 ≤ j)
    (hF : ∀ j' ∈ Icc 4 g, ∀ 𝒮 ∈ F j', 𝒮.card + 2 = j')
    (hAs : ∀ T ∈ As, tEdges T ⊆ G ∧ T ⊆ U k) (hG : ∀ e ∈ G, e.card = 2) (hGE : G ⊆ EG)
    (h4 : Disjoint G (edgesOf (I ∪ D))) (T : Finset V) :
    (((Jcfg g F As (I ∪ D) j).filter (T ∈ ·)).card : ℝ) ≤
      ∑ j' ∈ Icc j g, Xc (Bcfg U k (F j') T j j') (resSet EG I D) := by
  simp_rw [Xc_Bcfg_eq]
  rw [← Nat.cast_sum, Nat.cast_le, ← card_sigma]
  refine card_le_card_of_surjOn (fun d => d.2.1 \ d.2.2) ?_
  intro 𝒮 h𝒮
  obtain ⟨h𝒮J, hT⟩ := mem_filter.1 h𝒮
  simp only [Jcfg, mem_filter] at h𝒮J
  obtain ⟨h𝒮A, j', hj', 𝒮'', h𝒮'', hsub, hID⟩ := h𝒮J
  obtain ⟨h𝒮A, h𝒮c⟩ := mem_powersetCard.1 h𝒮A
  have hc'' := hF j' hj' 𝒮'' h𝒮''
  have hle := card_le_card hsub
  have hj'4 := (mem_Icc.1 hj').1
  have hj'g := (mem_Icc.1 hj').2
  refine ⟨⟨j', (𝒮'', 𝒮'' \ 𝒮)⟩, ?_, ?_⟩
  · rw [mem_coe, mem_sigma]
    dsimp only
    refine ⟨mem_Icc.2 ⟨by omega, hj'g⟩, mem_filter.2 ⟨mem_product.2 ⟨h𝒮'', mem_univ _⟩, ?_, ?_⟩⟩
    · refine ⟨hsub hT, ?_, ?_, ?_⟩
      · intro x hx
        obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        exact mem_sdiff.2 ⟨hx1, fun h => hx2 (by rw [mem_singleton.1 h]; exact hT)⟩
      · rw [card_sdiff_of_subset hsub]; omega
      · intro T'' hT''
        have : T'' ∈ 𝒮 := by
          obtain ⟨h1, h2⟩ := mem_sdiff.1 hT''
          by_contra h
          exact h2 (mem_sdiff.2 ⟨(mem_sdiff.1 h1).1, h⟩)
        exact (hAs T'' (h𝒮A this)).2
    · intro x hx
      rw [mem_resSet]
      rcases mem_union.1 hx with hx | hx
      · left
        obtain ⟨T'', hT'', hxT⟩ := mem_biUnion.1 hx
        have hT''S : T'' ∈ 𝒮 := by
          obtain ⟨h1, h2⟩ := mem_sdiff.1 hT''
          by_contra h
          exact h2 (mem_sdiff.2 ⟨(mem_sdiff.1 h1).1, h⟩)
        have hxG := (hAs T'' (h𝒮A hT''S)).1 hxT
        exact ⟨⟨hG x hxG, hGE hxG⟩, fun hxI => disjoint_left.1 h4 hxG hxI⟩
      · right
        exact hID hx
  · show 𝒮'' \ (𝒮'' \ 𝒮) = 𝒮
    exact Finset.sdiff_sdiff_eq_self hsub

theorem card_edgesOf_le {𝒵 : Finset (Finset V)} (h : ∀ T ∈ 𝒵, T.card = 3) :
    (edgesOf 𝒵).card ≤ 3 * 𝒵.card := by
  unfold edgesOf
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl fun T hT => by unfold tEdges; rw [card_powersetCard, h T hT]]
  simp [mul_comm]

/-- The sizes of the configurations of `𝔅_{T,j,j'}` (`j' ≤ g`) are at most `4g`. -/
theorem Bcfg_size {U : ℕ → Finset V} {k g j j' : ℕ} {𝔉 : Finset (Finset (Finset V))}
    (h𝔉 : ∀ 𝒮 ∈ 𝔉, 𝒮.card + 2 = j' ∧ IsTriSys 𝒮) (hj'g : j' ≤ g) (T : Finset V)
    (S : Finset (Finset V)) (hS : 4 * g < S.card) : Bcfg U k 𝔉 T j j' S = 0 := by
  unfold Bcfg
  rw [card_eq_zero, filter_eq_empty_iff]
  rintro ⟨𝒮, 𝓕⟩ hd ⟨⟨_, h𝓕, _, _⟩, hc⟩
  obtain ⟨h𝒮, -⟩ := mem_product.1 hd
  obtain ⟨hc1, htri⟩ := h𝔉 𝒮 h𝒮
  have h1 : (edgesOf ((𝒮 \ {T}) \ 𝓕)).card ≤ 3 * ((𝒮 \ {T}) \ 𝓕).card :=
    card_edgesOf_le fun T' hT' => htri T' (mem_sdiff.1 (mem_sdiff.1 hT').1).1
  have h2 : ((𝒮 \ {T}) \ 𝓕).card ≤ 𝒮.card :=
    card_le_card ((sdiff_subset).trans sdiff_subset)
  have h3 : 𝓕.card ≤ 𝒮.card := card_le_card (h𝓕.trans sdiff_subset)
  have h4 := card_union_le (edgesOf ((𝒮 \ {T}) \ 𝓕)) 𝓕
  rw [hc] at h4
  omega

/-- The support of `𝔅_{T,j,j'}`: `2`-sets of `U_k` and triangles. -/
theorem Bcfg_supp {U : ℕ → Finset V} {k j j' : ℕ} {𝔉 : Finset (Finset (Finset V))}
    (h𝔉 : ∀ 𝒮 ∈ 𝔉, IsTriSys 𝒮) (T : Finset V) (S : Finset (Finset V))
    (hS : Bcfg U k 𝔉 T j j' S ≠ 0) :
    S ⊆ (U k).powersetCard 2 ∪ (univ : Finset V).powersetCard 3 := by
  unfold Bcfg at hS
  obtain ⟨⟨𝒮, 𝓕⟩, hd⟩ := card_ne_zero.1 hS
  obtain ⟨hd, ⟨_, h𝓕, _, hU⟩, hc⟩ := mem_filter.1 hd
  obtain ⟨h𝒮, -⟩ := mem_product.1 hd
  rw [← hc]
  intro x hx
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨T', hT', hxT'⟩ := mem_biUnion.1 hx
    obtain ⟨hx1, hx2⟩ := mem_tEdges.1 hxT'
    exact mem_union_left _ (mem_powersetCard.2 ⟨hx1.trans (hU T' hT'), hx2⟩)
  · exact mem_union_right _ (mem_powersetCard.2
      ⟨subset_univ _, h𝔉 𝒮 h𝒮 x (mem_sdiff.1 (h𝓕 hx)).1⟩)

/-- Pushing a random set forward: `Σ_R Pr[X = R] f(R) = E f(X)`. -/
theorem sum_law {Θ W : Type*} [Fintype Θ] [Fintype W] [DecidableEq W] (ν : Θ → ℝ) (X : Θ → W)
    (f : W → ℝ) :
    ∑ R, (∑ θ, ν θ * (if X θ = R then 1 else 0)) * f R = ∑ θ, ν θ * f (X θ) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [sum_eq_single (X θ)]
  · simp
  · intro R _ hR; rw [if_neg (Ne.symm hR)]; ring
  · simp

/-- **Corollary 2.6 for `X(𝔅_{T,j,j'})(ℛ)`**, with `κ` from Lemma 7.4. -/
theorem tail_Bcfg {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g j j' : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p C b y z ε γ : ℝ} {s : ℕ} {ν : Θ → ℝ}
    {I D : Θ → Finset (Finset V)} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hwd : StrongWD EG U k p C b ν I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 1 ≤ 2 * C) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hz : 0 ≤ z) (hws : IsWellSpread U k j' y z (F j')) (hj : 4 ≤ j) (hjj : j ≤ j')
    (hj'g : j' ≤ g) (hyz : z ≤ y * p ^ (3 * (j - 3)) * (U k).card)
    (hε0 : 0 ≤ ε)
    (hε : ε * (((U k).card ^ 2 + Fintype.card V ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1)
    (hbε : ∀ m ≤ 4 * g * s, (2 * C) ^ m * b ≤ ε ^ m) (hγ : 0 < γ)
    {T : Finset V} (hT3 : T.card = 3) :
    ∑ θ, ν θ * (if 2 * γ * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
        p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3))) <
        Xc (Bcfg U k (F j') T j j') (resSet EG (I θ) (D θ)) then 1 else 0) ≤
      2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / γ ^ s := by
  set x := Bcfg U k (F j') T j j'
  set Λ := 2 * γ * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
        p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)))
  have hC0 : 0 ≤ C := by linarith
  have hRHS : 0 ≤ 2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / γ ^ s := by positivity
  have hg1 : 1 ≤ g := by omega
  have hd : 1 ≤ 4 * g := by omega
  have h𝔉 : ∀ 𝒮 ∈ F j', 𝒮.card + 2 = j' ∧ IsTriSys 𝒮 := fun 𝒮 h𝒮 =>
    ⟨(hws.1 𝒮 h𝒮).1, (hws.1 𝒮 h𝒮).2.1⟩
  have hx : ∀ S, 4 * g < S.card → x S = 0 := fun S hS => Bcfg_size h𝔉 hj'g T S hS
  by_cases hne : ∃ S, x S ≠ 0
  swap
  · push_neg at hne
    refine le_trans (le_of_eq (sum_eq_zero fun θ _ => ?_)) hRHS
    have hX : Xc x (resSet EG (I θ) (D θ)) = 0 := by
      unfold Xc; exact sum_eq_zero fun S _ => by rw [hne S]; simp
    have hΛ : 0 ≤ Λ := by positivity
    rw [hX, if_neg (not_lt.2 hΛ), mul_zero]
  -- the law of `ℛ`
  set P : Finset (Finset V) → ℝ := fun R => ∑ θ, ν θ * (if resSet EG (I θ) (D θ) = R then 1 else 0)
  have hP0 : ∀ R, 0 ≤ P R := fun R => sum_nonneg fun θ _ =>
    mul_nonneg (hν θ) (by split_ifs <;> norm_num)
  have hpr : ∀ S : Finset (Finset V), S.card ≤ 4 * g * s →
      prSub P S ≤ 2 * ∏ x ∈ S, (2 * C * piB U k p x + ε) := by
    intro S hS
    have h1 : prSub P S = ∑ θ, ν θ * (if S ⊆ resSet EG (I θ) (D θ) then 1 else 0) := by
      unfold prSub
      exact sum_law ν (fun θ => resSet EG (I θ) (D θ)) (fun R => if S ⊆ R then 1 else 0)
    rw [h1]
    exact (wd_resSet hU hn hν h3 hwd hp0 hp1 hC0 hb S).trans
      (wd_shift hC0 (fun x => piB_nonneg hp0 x) hε0 S (hbε S.card hS))
  set Ws := (U k).powersetCard 2 ∪ (univ : Finset V).powersetCard 3
  have hWs : Ws.card ≤ (U k).card ^ 2 + Fintype.card V ^ 3 := by
    refine (card_union_le _ _).trans (add_le_add ?_ ?_)
    · rw [card_powersetCard]; exact Nat.choose_le_pow _ _
    · rw [card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _
  have hεW : ε * ((Ws.card + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1 := by
    refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by exact_mod_cast (by omega : Ws.card + 1 ≤ (U k).card ^ 2 + Fintype.card V ^ 3 + 1)) _)
      hε0) hε
  have ht := tail_shift_le_supp (π := fun x => 2 * C * piB U k p x) hP0
    (by norm_num : (0 : ℝ) < 2) (fun S hS => Bcfg_supp (fun 𝒮 h𝒮 => (h𝔉 𝒮 h𝒮).2) T S hS) hd hx
    (fun x => mul_nonneg (by linarith) (piB_nonneg hp0 x)) hne hε0 hεW hpr hγ
  -- `κ` from Lemma 7.4
  have hκ : kappa x (fun x => 2 * C * piB U k p x) ≤
      (2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y * p ^ (3 * (j - 3)) *
        ((U k).card : ℝ) ^ (j - 3)) := by
    refine (KSSS.P810.kappa_scale_le hx hC (fun x => piB_nonneg hp0 x)).trans
      (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by linarith) _))
    refine (lemma_7_4 hU hn hp0 hp1 hy hz hws hj hjj hT3 hyz).trans ?_
    have h2 : (2 : ℝ) ^ j' ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hj'g
    have h3' : ((j' : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : j' + 1 ≤ g + 1)) k
    have hr : 0 ≤ y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3) := by positivity
    calc 2 ^ j' * ((j' : ℝ) + 1) ^ k * y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)
        = 2 ^ j' * ((j' : ℝ) + 1) ^ k * (y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)) := by
          ring
      _ ≤ 2 ^ g * ((g : ℝ) + 1) ^ k * (y * p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)) := by
          gcongr
      _ = _ := by ring
  -- back to the outcomes `θ`
  have h1 : ∑ R ∈ univ.filter (fun R => 2 * γ * kappa x (fun x => 2 * C * piB U k p x) ≤ Xc x R),
      P R = ∑ θ, ν θ * (if 2 * γ * kappa x (fun x => 2 * C * piB U k p x) ≤
        Xc x (resSet EG (I θ) (D θ)) then 1 else 0) := by
    rw [sum_filter, ← sum_law ν (fun θ => resSet EG (I θ) (D θ))
      (fun R => if 2 * γ * kappa x (fun x => 2 * C * piB U k p x) ≤ Xc x R then (1 : ℝ) else 0)]
    refine sum_congr rfl fun R _ => ?_
    split_ifs <;> simp [P]
  refine le_trans ?_ (le_trans (le_of_eq h1.symm) ht)
  refine sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hν θ)
  split_ifs with hA hB
  · exact le_rfl
  · exfalso; exact hB (le_trans (mul_le_mul_of_nonneg_left hκ (by positivity)) hA.le)
  · norm_num
  · exact le_rfl

/-- **Maximum degree of `𝔍_j`** (Lemma 7.4 + Corollary 2.6 + union bound): for any random
`𝒜*` (inside the triangles of `G[U_k]`), the probability that IG4 holds and some `T ∈ 𝒜*` has
`deg_{𝔍_j}(T) > gΛ` is at most `n³ g · 2(4gs)^{4gs}/γ^s`. -/
theorem jdeg_whp {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g j : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p C b y ε γ β : ℝ} {s : ℕ} {ν : Θ → ℝ}
    {G As I D : Θ → Finset (Finset V)} (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hwd : StrongWD EG U k p C b ν I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 1 ≤ 2 * C) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hws : ∀ j' ∈ Icc 4 g, IsWellSpread U k j' y (((U k).card : ℝ) ^ β) (F j'))
    (hj : 4 ≤ j) (hyz : ((U k).card : ℝ) ^ β ≤ y * p ^ (3 * (j - 3)) * (U k).card)
    (hε0 : 0 ≤ ε)
    (hε : ε * (((U k).card ^ 2 + Fintype.card V ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1)
    (hbε : ∀ m ≤ 4 * g * s, (2 * C) ^ m * b ≤ ε ^ m) (hγ : 0 < γ)
    (hAs : ∀ θ, ∀ T ∈ As θ, tEdges T ⊆ G θ ∧ T ⊆ U k ∧ T.card = 3)
    (hG : ∀ θ, ∀ e ∈ G θ, e.card = 2) (hGE : ∀ θ, G θ ⊆ EG) :
    ∑ θ, ν θ * (if Disjoint (G θ) (edgesOf (I θ ∪ D θ)) ∧ ∃ T ∈ As θ,
        (g : ℝ) * (2 * γ * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
          p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)))) <
        ((Jcfg g F (As θ) (I θ ∪ D θ) j).filter (T ∈ ·)).card then 1 else 0) ≤
      ((U k).card : ℝ) ^ 3 * g * (2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / γ ^ s) := by
  set Λ := 2 * γ * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
          p ^ (3 * (j - 3)) * ((U k).card : ℝ) ^ (j - 3)))
  set B := 2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / γ ^ s
  have hC0 : 0 ≤ C := by linarith
  have hΛ : 0 ≤ Λ := by positivity
  have hB : 0 ≤ B := by positivity
  set Tr := (U k).powersetCard 3
  have hF : ∀ j' ∈ Icc 4 g, ∀ 𝒮 ∈ F j', 𝒮.card + 2 = j' := fun j' hj' 𝒮 h𝒮 =>
    ((hws j' hj').1 𝒮 h𝒮).1
  -- the indicator is dominated by a union bound over `T` and `j'`
  have hper : ∀ θ, ν θ * (if Disjoint (G θ) (edgesOf (I θ ∪ D θ)) ∧ ∃ T ∈ As θ,
        (g : ℝ) * Λ < ((Jcfg g F (As θ) (I θ ∪ D θ) j).filter (T ∈ ·)).card then 1 else 0) ≤
      ∑ T ∈ Tr, ∑ j' ∈ Icc j g, ν θ * (if Λ < Xc (Bcfg U k (F j') T j j')
        (resSet EG (I θ) (D θ)) then 1 else 0) := by
    intro θ
    have hnn : ∀ T ∈ Tr, 0 ≤ ∑ j' ∈ Icc j g, ν θ * (if Λ < Xc (Bcfg U k (F j') T j j')
        (resSet EG (I θ) (D θ)) then (1 : ℝ) else 0) := fun T _ =>
      sum_nonneg fun j' _ => mul_nonneg (hν θ) (by split_ifs <;> norm_num)
    split_ifs with hev
    swap
    · rw [mul_zero]; exact sum_nonneg hnn
    obtain ⟨h4, T, hT, hdeg⟩ := hev
    obtain ⟨hTG, hTU, hT3⟩ := hAs θ T hT
    have hTr : T ∈ Tr := mem_powersetCard.2 ⟨hTU, hT3⟩
    have hdom := deg_Jcfg_le (U := U) (k := k) hj hF (fun T' hT' => ⟨(hAs θ T' hT').1,
      (hAs θ T' hT').2.1⟩) (hG θ) (hGE θ) h4 T
    -- some `j'` has `X > Λ`
    obtain ⟨j', hj', hX⟩ : ∃ j' ∈ Icc j g,
        Λ < Xc (Bcfg U k (F j') T j j') (resSet EG (I θ) (D θ)) := by
      by_contra hcon
      push_neg at hcon
      have h1 := sum_le_sum hcon
      rw [sum_const, nsmul_eq_mul] at h1
      have h2 : ((Icc j g).card : ℝ) ≤ g := by
        rw [Nat.card_Icc]; exact_mod_cast (by omega : g + 1 - j ≤ g)
      have h3' : ((Icc j g).card : ℝ) * Λ ≤ g * Λ := mul_le_mul_of_nonneg_right h2 hΛ
      linarith
    refine le_trans ?_ (single_le_sum hnn hTr)
    refine le_trans ?_ (single_le_sum (f := fun j' => ν θ * (if Λ < Xc (Bcfg U k (F j') T j j')
        (resSet EG (I θ) (D θ)) then (1 : ℝ) else 0))
      (fun j' _ => mul_nonneg (hν θ) (by split_ifs <;> norm_num)) hj')
    simp only [if_pos hX, le_refl]
  calc ∑ θ, ν θ * (if Disjoint (G θ) (edgesOf (I θ ∪ D θ)) ∧ ∃ T ∈ As θ,
        (g : ℝ) * Λ < ((Jcfg g F (As θ) (I θ ∪ D θ) j).filter (T ∈ ·)).card then 1 else 0)
      ≤ ∑ θ, ∑ T ∈ Tr, ∑ j' ∈ Icc j g, ν θ * (if Λ < Xc (Bcfg U k (F j') T j j')
        (resSet EG (I θ) (D θ)) then 1 else 0) := sum_le_sum fun θ _ => hper θ
    _ = ∑ T ∈ Tr, ∑ j' ∈ Icc j g, ∑ θ, ν θ * (if Λ < Xc (Bcfg U k (F j') T j j')
        (resSet EG (I θ) (D θ)) then 1 else 0) := by
        rw [sum_comm]; exact sum_congr rfl fun T _ => sum_comm
    _ ≤ ∑ T ∈ Tr, ∑ j' ∈ Icc j g, B := by
        refine sum_le_sum fun T hT => sum_le_sum fun j' hj' => ?_
        have hj'4 : 4 ≤ j' := hj.trans (mem_Icc.1 hj').1
        exact tail_Bcfg hU hn hν h3 hwd hp0 hp1 hC hb hy (by positivity)
          (hws j' (mem_Icc.2 ⟨hj'4, (mem_Icc.1 hj').2⟩)) hj (mem_Icc.1 hj').1 (mem_Icc.1 hj').2
          hyz hε0 hε hbε hγ (mem_powersetCard.1 hT).2
    _ = (Tr.card : ℝ) * ((Icc j g).card * B) := by
        rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
    _ ≤ ((U k).card : ℝ) ^ 3 * (g * B) := by
        have h1 : (Tr.card : ℝ) ≤ ((U k).card : ℝ) ^ 3 := by
          rw [card_powersetCard]; exact_mod_cast Nat.choose_le_pow _ _
        have h2 : ((Icc j g).card : ℝ) ≤ g := by
          rw [Nat.card_Icc]; exact_mod_cast (by omega : g + 1 - j ≤ g)
        exact mul_le_mul h1 (mul_le_mul_of_nonneg_right h2 hB) (by positivity) (by positivity)
    _ = ((U k).card : ℝ) ^ 3 * g * B := by ring

end KSSS.Sec9
