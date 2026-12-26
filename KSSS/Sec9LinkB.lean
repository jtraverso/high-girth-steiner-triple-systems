/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9LinkA

/-!
# §9.3: link graphs, second part (deterministic typicality)

The link graph `L_v[W]` (`linkG 𝒜 v W`, a simple graph on `↥W`): `a ~ b` iff `a ≠ b` and
`vab ∈ 𝒜`. Its degrees and codegrees are the sizes of `E ∩ W` for the sets `E` of apices
(`deg_linkG`, `codeg_linkG`).

**`link_typical`** (the deterministic half of "`L_v[W_v]` is `(pq, o(1))`-typical", §9.3): if
`|W ∖ N_R| + |N_R ∖ W| ≤ D`, every degree set `E_a` satisfies `|E_a ∩ N_R| = c|N_R| ± e₁` and every
codegree set `E_{ab}` satisfies `|E_{ab} ∩ N_R| = c²|N_R| ± e₂`, with `e₁ + 2D ≤ ξc|W|` and
`e₂ + 2D ≤ ξc²|W|`, then
`L_v[W]` is `(c, ξ)`-typical (Definition 5.1, `IsTypical`). In the paper `c = pq`, `N_R = N_R(v)`,
`W = W_v`, the counts come from iteration-typicality and Chernoff over `R` (`resLink_abs`), and
`D = n^{o(1)−β}p|U_{k+1}|` from A3 (leftover degrees).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The link graph `L_v[W]`: `a ~ b` iff `a ≠ b` and `vab ∈ 𝒜`. -/
def linkG (A : Finset (Finset V)) (v : V) (W : Finset V) : SimpleGraph ↥W where
  Adj a b := a ≠ b ∧ ({v, a.1, b.1} : Finset V) ∈ A
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem linkG_adj {A : Finset (Finset V)} {v : V} {W : Finset V} {a b : ↥W} :
    (linkG A v W).Adj a b ↔ a ≠ b ∧ ({v, a.1, b.1} : Finset V) ∈ A := Iff.rfl

noncomputable instance (A : Finset (Finset V)) (v : V) (W : Finset V) :
    DecidableRel (linkG A v W).Adj := Classical.decRel _

theorem card_inter_le_sd (E W N : Finset V) :
    (E ∩ W).card ≤ (E ∩ N).card + (W \ N).card := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le _ _)
  obtain ⟨hxE, hxW⟩ := mem_inter.1 hx
  by_cases hxN : x ∈ N
  · exact mem_union_left _ (mem_inter.2 ⟨hxE, hxN⟩)
  · exact mem_union_right _ (mem_sdiff.2 ⟨hxW, hxN⟩)

theorem card_sub_le_sd (W N : Finset V) : N.card ≤ W.card + (N \ W).card := by
  refine (card_le_card fun x hx => ?_).trans (card_union_le W (N \ W))
  by_cases hxW : x ∈ W
  · exact mem_union_left _ hxW
  · exact mem_union_right _ (mem_sdiff.2 ⟨hx, hxW⟩)

/-- Degrees of the link graph: `deg(a) = |E ∩ W|` for any set `E` that agrees on `W` with the apices
of `a`. -/
theorem deg_linkG {A : Finset (Finset V)} {v : V} {W : Finset V} (a : ↥W) {E : Finset V}
    (hE : ∀ x ∈ W, x ∈ E ↔ x ≠ a.1 ∧ ({v, a.1, x} : Finset V) ∈ A) :
    (linkG A v W).degree a = (E ∩ W).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine card_bij (fun b _ => b.1) (fun b hb => ?_) (fun _ _ _ _ h => Subtype.ext h) fun x hx => ?_
  · rw [SimpleGraph.mem_neighborFinset, linkG_adj] at hb
    refine mem_inter.2 ⟨(hE b.1 b.2).2 ⟨fun h => hb.1 (Subtype.ext h.symm), hb.2⟩, b.2⟩
  · obtain ⟨hxE, hxW⟩ := mem_inter.1 hx
    obtain ⟨h1, h2⟩ := (hE x hxW).1 hxE
    refine ⟨⟨x, hxW⟩, ?_, rfl⟩
    rw [SimpleGraph.mem_neighborFinset, linkG_adj]
    exact ⟨fun h => h1 (congrArg Subtype.val h).symm, h2⟩

/-- Codegrees of the link graph: `codeg(a, b) = |E ∩ W|` for any set `E` that agrees on `W` with the
common apices of `a, b`. -/
theorem codeg_linkG {A : Finset (Finset V)} {v : V} {W : Finset V} (a b : ↥W) {E : Finset V}
    (hE : ∀ x ∈ W, x ∈ E ↔ x ≠ a.1 ∧ x ≠ b.1 ∧ ({v, a.1, x} : Finset V) ∈ A ∧
      ({v, b.1, x} : Finset V) ∈ A) :
    codeg (linkG A v W) a b = (E ∩ W).card := by
  classical
  unfold codeg
  refine card_bij (fun u _ => u.1) (fun u hu => ?_) (fun _ _ _ _ h => Subtype.ext h)
    fun x hx => ?_
  · obtain ⟨-, h12, h34⟩ := mem_filter.1 hu
    obtain ⟨h1, h2⟩ := linkG_adj.1 h12
    obtain ⟨h3, h4⟩ := linkG_adj.1 h34
    refine mem_inter.2 ⟨(hE u.1 u.2).2 ⟨fun h => h1 (Subtype.ext h), fun h => h3 (Subtype.ext h),
      by rw [pair_comm]; exact h2, by rw [pair_comm]; exact h4⟩, u.2⟩
  · obtain ⟨hxE, hxW⟩ := mem_inter.1 hx
    obtain ⟨h1, h2, h3, h4⟩ := (hE x hxW).1 hxE
    refine ⟨⟨x, hxW⟩, mem_filter.2 ⟨mem_univ _, linkG_adj.2 ⟨fun h => h1 (congrArg Subtype.val h),
      by rw [pair_comm]; exact h3⟩, linkG_adj.2 ⟨fun h => h2 (congrArg Subtype.val h),
      by rw [pair_comm]; exact h4⟩⟩, rfl⟩

/-- The count transfer: `||E ∩ W| − c|W|| ≤ e₁ + D + cD` from `||E ∩ N| − c|N|| ≤ e₁` and
`|W ∖ N| + |N ∖ W| ≤ D`. -/
theorem count_transfer {E W N : Finset V} {c e1 D : ℝ} (hc0 : 0 ≤ c)
    (hsd : ((W \ N).card : ℝ) + (N \ W).card ≤ D)
    (hN : |((E ∩ N).card : ℝ) - c * N.card| ≤ e1) :
    |((E ∩ W).card : ℝ) - c * W.card| ≤ e1 + D + c * D := by
  have h1 : ((E ∩ W).card : ℝ) ≤ (E ∩ N).card + (W \ N).card := by
    exact_mod_cast card_inter_le_sd E W N
  have h2 : ((E ∩ N).card : ℝ) ≤ (E ∩ W).card + (N \ W).card := by
    exact_mod_cast card_inter_le_sd E N W
  have h3 : (N.card : ℝ) ≤ W.card + (N \ W).card := by exact_mod_cast card_sub_le_sd W N
  have h4 : (W.card : ℝ) ≤ N.card + (W \ N).card := by exact_mod_cast card_sub_le_sd N W
  have hA : (0 : ℝ) ≤ (W \ N).card := Nat.cast_nonneg _
  have hB : (0 : ℝ) ≤ (N \ W).card := Nat.cast_nonneg _
  rw [abs_le] at hN ⊢
  constructor
  · nlinarith only [hN.1, h2, h4, hc0, hsd, hA, hB]
  · nlinarith only [hN.2, h1, h3, hc0, hsd, hA, hB]

/-- **Typicality of the link graph** (deterministic half, §9.3). -/
theorem link_typical {A : Finset (Finset V)} {v : V} {W N : Finset V} {c ξ e1 e2 D : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hξ0 : 0 ≤ ξ)
    (hsd : ((W \ N).card : ℝ) + (N \ W).card ≤ D)
    (hdeg : ∀ a ∈ W, ∃ E : Finset V,
      (∀ x ∈ W, x ∈ E ↔ x ≠ a ∧ ({v, a, x} : Finset V) ∈ A) ∧
      |((E ∩ N).card : ℝ) - c * N.card| ≤ e1)
    (hcod : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ∃ E : Finset V,
      (∀ x ∈ W, x ∈ E ↔ x ≠ a ∧ x ≠ b ∧ ({v, a, x} : Finset V) ∈ A ∧
        ({v, b, x} : Finset V) ∈ A) ∧
      |((E ∩ N).card : ℝ) - c ^ 2 * N.card| ≤ e2)
    (he1 : e1 + 2 * D ≤ ξ * c * W.card) (he : e2 + 2 * D ≤ ξ * c ^ 2 * W.card) :
    IsTypical (linkG A v W) c ξ := by
  have hD0 : 0 ≤ D := le_trans (by positivity) hsd
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have hcard : (Fintype.card ↥W : ℝ) = W.card := by rw [Fintype.card_coe]
  have hc2 : c ^ 2 ≤ c := by nlinarith only [hc0, hc1]
  refine ⟨fun a => ?_, fun a b hab => ?_⟩
  · obtain ⟨E, hE, hEN⟩ := hdeg a.1 a.2
    have h := count_transfer hc0 hsd hEN
    rw [← deg_linkG a hE] at h
    rw [hcard]
    have hcD : c * D ≤ D := by nlinarith only [hc1, hD0]
    rw [abs_le] at h
    constructor <;> nlinarith only [h.1, h.2, hcD, he1]
  · have hab' : a.1 ≠ b.1 := fun h => hab (Subtype.ext h)
    obtain ⟨E, hE, hEN⟩ := hcod a.1 a.2 b.1 b.2 hab'
    have h := count_transfer (pow_nonneg hc0 2) hsd hEN
    rw [← codeg_linkG a b hE] at h
    rw [hcard]
    have hcD : c ^ 2 * D ≤ D := by nlinarith only [hc2, hc1, hD0]
    rw [abs_le] at h
    constructor <;> nlinarith only [h.1, h.2, hcD, he]

end KSSS.Sec9
