/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Block

/-!
# §9.2: property B2 (deterministic core) and the vertex-degree tail of the leftover

* **`degL_tail`** (A3 + Corollary 2.7 with `m = 1`): at an outcome where A3 holds, the number of
  leftover internal edges at a vertex `v` is below `2γ max(ρ|U_k|, 1)` with probability
  `≥ 1 − s^s/γ^s` over the process (`ρ = K(|E| − 3τ)/|E|`; the paper's
  "`n^{o(1)−β}p|U_{k+1}|`" with `γ = n^{o(1)}`);
* **`b2_det`**: at one outcome, if every leftover internal edge `f` has at least `c₀` basic
  candidates, `Σ_j X(𝔏_{f,j})(ℛ) ≤ D₂` (with `ℛ` the marked set of the final `𝓜†`), every vertex
  meets at most `D₁` leftover edges, and `c ≤ c₀ − D₂ − 2D₁`, then the greedy procedure covers every
  leftover internal edge (B2). The avoidance `AvoidsF (𝓘 ∪ 𝓓 ∪ 𝓜*)` (property A2 of the process
  output) is a hypothesis here.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The leftover degree at a vertex** (A3 + Corollary 2.7 with `m = 1`). -/
theorem degL_tail {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {β K b α : ℝ} {G E0 A0 : Finset (Finset V)}
    {Jf : ℕ → Finset (Finset (Finset V))} (hA3 : ¬ A3fail g U k β K b α E0 A0 Jf) {τ : ℕ}
    (hτ : τ ≤ ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊) (v : V)
    (hG : ∀ e ∈ G, e.card = 2) (hE0 : ∀ e ∈ G, e ⊆ U k \ U (k + 1) → e ∈ E0)
    (hE0U : ∀ e ∈ E0, e ⊆ U k) {ε γ : ℝ} {s : ℕ} (hρ : 0 ≤ K * (((E0.card : ℝ) - 3 * τ) / E0.card)) (hε0 : 0 ≤ ε)
    (hε1 : ε ≤ 1) (hεW : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α β ≤ ε ^ s) (hγ : 0 < γ) :
    pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊ A0.card.factorial) (fun ω =>
      2 * γ * max (K * (((E0.card : ℝ) - 3 * τ) / E0.card) * (U k).card) 1 ≤
        ((degL (leftE U k G (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) v).card : ℝ)) ≤
      (s : ℝ) ^ s / γ ^ s := by
  classical
  set ρ := K * (((E0.card : ℝ) - 3 * τ) / E0.card) with hρdef
  set L := ⌈(1 - ((U k).card : ℝ) ^ (-β)) * E0.card / 3⌉₊
  have hpmf : IsPMF (unifP L A0.card.factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hRHS : 0 ≤ (s : ℝ) ^ s / γ ^ s := by positivity
  set W := {w : V // ({v, w} : Finset V) ∈ E0 ∧ w ≠ v}
  -- the leftover degree is at most the number of uncovered `W`-edges
  have hdeg : ∀ C : Finset (Finset V), (degL (leftE U k G C) v).card ≤
      (univ.filter (fun w : W => Disjoint ({{v, w.1}} : Finset (Finset V)) (edgesOf C))).card := by
    intro C
    refine (card_le_card ?_).trans (card_image_le (f := fun w : W => ({v, w.1} : Finset V)))
    intro e he
    obtain ⟨hel, hve⟩ := mem_filter.1 he
    obtain ⟨he1, heC⟩ := mem_sdiff.1 hel
    obtain ⟨heG, heU⟩ := mem_filter.1 he1
    obtain ⟨w, hwe, hwv⟩ := exists_mem_ne (by rw [hG e heG]; norm_num : 1 < e.card) v
    have hev : e = {v, w} := (eq_of_subset_of_card_le (by
      intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption)
      (by rw [hG e heG, card_pair (Ne.symm hwv)])).symm
    have hE : ({v, w} : Finset V) ∈ E0 := hev ▸ hE0 e heG heU
    refine mem_image.2 ⟨⟨w, hE, hwv⟩, mem_filter.2 ⟨mem_univ _, ?_⟩, hev.symm⟩
    rw [disjoint_singleton_left, ← hev]; exact heC
  by_cases hW : Nonempty W
  · have hfd : ∀ w w' : W, w ≠ w' → Disjoint ({{v, w.1}} : Finset (Finset V)) {{v, w'.1}} := by
      intro w w' hne
      rw [disjoint_singleton]
      intro h
      apply hne
      have : w.1 ∈ ({v, w'.1} : Finset V) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h1 | h1
      · exact absurd h1 w.2.2
      · exact Subtype.ext h1
    have hWU : Fintype.card W ≤ (U k).card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_le_of_injective (fun w : W => (⟨w.1, hE0U _ w.2.1 (by simp)⟩ : ↥(U k)))
        fun w w' h => Subtype.ext (congrArg (fun x : ↥(U k) => x.1) h)
    have hWn : (Fintype.card W : ℝ) ≤ (U k).card := by exact_mod_cast hWU
    have hWV : (Fintype.card W : ℝ) ≤ Fintype.card V := by
      exact_mod_cast hWU.trans (card_le_univ _)
    have hεW' : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (by push_cast; linarith) hε0) hεW
    have ht := a3_tail hA3 hτ (fun w : W => ({{v, w.1}} : Finset (Finset V))) 1
      (fun w => singleton_subset_iff.2 w.2.1) (fun w => card_singleton _) hfd hρ hε0 hε1 hεW' hh hγ
    refine le_trans ?_ ht
    unfold pProb pE
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf ω)
    beta_reduce
    have h1 := hdeg (run ((Icc 4 g).biUnion Jf) A0 τ ω).C
    have h2 : 2 * γ * max (ρ ^ 1 * Fintype.card W) 1 ≤ 2 * γ * max (ρ * (U k).card) 1 := by
      rw [pow_one]
      exact mul_le_mul_of_nonneg_left (max_le_max (mul_le_mul_of_nonneg_left hWn hρ) le_rfl)
        (by positivity)
    have h1' : (((degL (leftE U k G (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) v).card : ℕ) : ℝ) ≤
        ((univ.filter (fun w : W => Disjoint ({{v, w.1}} : Finset (Finset V))
          (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))).card : ℝ) := by exact_mod_cast h1
    split_ifs with c1 c2 <;> first | exact absurd (h2.trans (c1.trans h1')) c2 | norm_num
  · refine le_trans (le_of_eq ?_) hRHS
    unfold pProb pE
    refine sum_eq_zero fun ω _ => ?_
    have h0 : (degL (leftE U k G (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) v).card = 0 := by
      have := hdeg (run ((Icc 4 g).biUnion Jf) A0 τ ω).C
      have hW0 : (univ : Finset W) = ∅ := univ_eq_empty_iff.2 (not_nonempty_iff.1 hW)
      rw [hW0, filter_empty, card_empty] at this
      omega
    beta_reduce
    rw [if_neg, mul_zero]
    rw [h0, Nat.cast_zero, not_le]
    have : (0 : ℝ) < max (ρ * (U k).card) 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
    positivity

open Classical in
/-- **B2, deterministic core**: enough basic candidates, few forbidden ones and few
edge-intersections imply that every leftover internal edge is covered by `𝓜†`. -/
theorem b2_det {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D Ms : Finset (Finset V)} (ω : Finset V → Bool) {c m : ℕ} (hc : 0 < c)
    (ωg : Fin m → Fin (Fintype.card V).factorial)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hGID : Disjoint G (edgesOf (I ∪ D))) (hIG4 : ∀ T ∈ A, AvoidsF g F (insert T (I ∪ D)))
    (hAv : AvoidsF g F (I ∪ D ∪ Ms)) (hm : (leftE U k G Ms).card ≤ m) {c0 D1 D2 : ℝ}
    (hbasic : ∀ f ∈ leftE U k G Ms, c0 ≤ ((basicG A (resR U k G ω) f).card : ℝ))
    (hforb : ∀ f ∈ leftE U k G Ms, ∑ j ∈ Icc 4 g, Xc (Lcfg U k (F j) f)
      (rSet I D (resR U k G ω) Ms
        (Mdag g F A (resR U k G ω) (I ∪ D ∪ Ms) (leftE U k G Ms) c m ωg)) ≤ D2)
    (hdeg : ∀ v, ((degL (leftE U k G Ms) v).card : ℝ) ≤ D1) (hcc : (c : ℝ) ≤ c0 - D2 - 2 * D1) :
    leftE U k G Ms ⊆
      edgesOf (Mdag g F A (resR U k G ω) (I ∪ D ∪ Ms) (leftE U k G Ms) c m ωg) := by
  set R := resR U k G ω with hRdef
  set L := leftE U k G Ms with hLdef
  set B := I ∪ D ∪ Ms with hBdef
  set M := Mdag g F A R B L c m ωg with hMdef
  have hamb : GrAmb U k A R L := grAmb_inst hG hA ω
  have hRc : ∀ x ∈ R, x ∈ G := fun x hx => (mem_filter.1 hx).1
  have hRI : ∀ x ∈ R, x ∉ edgesOf I := fun x hx hxI =>
    disjoint_left.1 hGID (hRc x hx) (edgesOf_mono subset_union_left hxI)
  have hB3 : AvoidsF g F (B ∪ M) := mdag_B3 c m ωg hAv
  obtain ⟨hB1, hB1'⟩ := mdag_B1 (g := g) (F := F) (B := B) hamb c m ωg
  refine mdag_B2_det hamb hc hm ωg fun i hi => ?_
  set f := fL L i with hfdef
  have hfL : f ∈ L := fL_mem hi
  obtain ⟨hf2, hfU⟩ := hamb.1 f hfL
  obtain ⟨x, y, hxy, hfxy⟩ := card_eq_two.1 hf2
  -- the candidates contain the basic ones minus the forbidden and blocked ones
  have hsub : basicG A R f \ (forbG g F A R B M f ∪ blockedG A R M f) ⊆
      candG g F A R B L i M := by
    intro T hT
    obtain ⟨hTb, hTn⟩ := mem_sdiff.1 hT
    obtain ⟨hTA, hfT, hRT⟩ := mem_filter.1 hTb
    refine mem_candG.2 ⟨hi, hTA, hfT, hRT, ?_, ?_⟩
    · by_contra h
      exact hTn (mem_union_right _ (mem_filter.2 ⟨hTb, h⟩))
    · by_contra h
      exact hTn (mem_union_left _ (mem_filter.2 ⟨hTA, hfT, hRT, h⟩))
  have hforb' : ((forbG g F A R B M f).card : ℝ) ≤ D2 := by
    have h := card_forbG_le (U := U) (k := k) (g := g) (F := F) (A := A) (R := R) (I := I)
      (D := D) (Ms := Ms) (M := M) hf2 hfU (fun T hT => (hA T hT).1) hamb.2.1 hRI hIG4 hB3
    exact h.trans (hforb f hfL)
  have hblock : ((blockedG A R M f).card : ℝ) ≤ 2 * D1 := by
    have h1 := card_blockedG_le (U := U) (k := k) (L := L) hf2 hfU (fun T hT => (hA T hT).1)
      hamb.2.1 hamb.1 (fun T hT => by
        obtain ⟨hTA, j, hj, hfj, hRj⟩ := hB1 T hT
        exact ⟨hTA, fL L j, fL_mem hj, hfj, hRj⟩) hB1'
    have h2 := card_meetL_le L x y
    rw [hfxy] at h1
    have h3 : ((blockedG A R M f).card : ℝ) ≤
        ((degL L x).card : ℝ) + ((degL L y).card : ℝ) := by
      rw [hfxy]; exact_mod_cast h1.trans h2
    linarith [hdeg x, hdeg y]
  have hcard : ((basicG A R f).card : ℝ) ≤ ((candG g F A R B L i M).card : ℝ) +
      ((forbG g F A R B M f).card : ℝ) + ((blockedG A R M f).card : ℝ) := by
    have h1 := card_le_card_sdiff_add_card (s := basicG A R f)
      (t := forbG g F A R B M f ∪ blockedG A R M f)
    have h2 := card_le_card hsub
    have h3 := card_union_le (forbG g F A R B M f) (blockedG A R M f)
    have : (basicG A R f).card ≤ (candG g F A R B L i M).card + (forbG g F A R B M f).card +
        (blockedG A R M f).card := by omega
    exact_mod_cast this
  have hb := hbasic f hfL
  have : (c : ℝ) ≤ ((candG g F A R B L i M).card : ℝ) := by linarith
  exact_mod_cast this

end KSSS.Sec9
