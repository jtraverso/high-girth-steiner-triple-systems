/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreB

/-!
# §9.3, deterministic core: C1 and the degree of the deletion graph

* **`delG_deg_le`**: the degree of `a` in `D₁ ∪ D₂` is at most `|D1nb v a| + Σ_{j=4}^g |d2nb_j v a|`
  (so the bounds `d1_whp`, `d2_whp` give the hypothesis of `RobustPM`);
* **`Mdd_disj`** (C1 inside `𝓜‡`): distinct triangles of `𝓜‡` are edge-disjoint: two triangles at the
  same `v` share an edge only if they come from the same pair of the involution `σ_v`, and at
  different `v ≠ v'` a common edge `ab` lies in `S_v` and `S_{v'}`, i.e. in `D₁`, which the
  matching avoids;
* **`Mdd_disj_old`** (C1 against `𝓘 ∪ 𝓓 ∪ 𝓜* ∪ 𝓜†`): the edges `va, vσ(a)` are uncovered (`a ∈ W_v`)
  and in `G`, and the edge `aσ(a)` is an edge of `G` inside `U_{k+1}`, where `𝓜* ∪ 𝓜†` has no edge.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **The degree of the deletion graph.** -/
theorem delG_deg_le (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (w0 : ℕ)
    (ω : V × Sym2 V → Bool) (g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : Finset (Finset V)) (v : V) (a : ↥(Wf v)) :
    (((delG A Wf Vs w0 ω g F Bs v).neighborSet a).ncard : ℝ) ≤
      (D1nb A Wf Vs ω v a.1).card + ∑ j ∈ Icc 4 g, ((d2nb A Wf w0 ω (F j) Bs v a.1).card : ℝ) := by
  set N1 := D1nb A Wf Vs ω v a.1
  set N2 := (Icc 4 g).biUnion (fun j => (d2nb A Wf w0 ω (F j) Bs v a.1).subtype (· ∈ Wf v))
  have hsub : (delG A Wf Vs w0 ω g F Bs v).neighborSet a ⊆ ((N1 ∪ N2 : Finset ↥(Wf v)) :
      Set ↥(Wf v)) := by
    intro b hb
    obtain ⟨hab, h⟩ := (SimpleGraph.mem_neighborSet _ _ _).1 hb
    have hab' : b.1 ≠ a.1 := fun h' => hab (Subtype.ext h'.symm)
    rw [mem_coe]
    rcases h with ⟨hω, v', hv', hv'v, hlink, hω'⟩ | ⟨hSpT, j, hj, 𝒮, h𝒮, hT𝒮, h𝒮B⟩
    · refine mem_union_left _ (mem_filter.2 ⟨mem_univ _, hab', hω, v', ?_, hω'⟩)
      exact mem_filter.2 ⟨hv', hv'v, hlink⟩
    · refine mem_union_right _ (mem_biUnion.2 ⟨j, hj, mem_subtype.2 ?_⟩)
      exact mem_filter.2 ⟨b.2, hab', hSpT, 𝒮, h𝒮, hT𝒮, h𝒮B⟩
  have h1 : ((delG A Wf Vs w0 ω g F Bs v).neighborSet a).ncard ≤ (N1 ∪ N2).card := by
    rw [← Set.ncard_coe_finset]; exact Set.ncard_le_ncard hsub (Set.toFinite _)
  have h2 : (N1 ∪ N2).card ≤ N1.card + ∑ j ∈ Icc 4 g, (d2nb A Wf w0 ω (F j) Bs v a.1).card := by
    refine (card_union_le _ _).trans (Nat.add_le_add_left (card_biUnion_le.trans
      (sum_le_sum fun j _ => ?_)) _)
    rw [card_subtype]; exact card_filter_le _ _
  have h3 := h1.trans h2
  exact_mod_cast h3

theorem pair_eq_sym2 {x y x' y' : V} (hxy : x ≠ y) (h : ({x, y} : Finset V) = {x', y'}) :
    s(x, y) = s(x', y') := by
  have hx : x ∈ ({x', y'} : Finset V) := h ▸ (by simp)
  have hy : y ∈ ({x', y'} : Finset V) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact absurd rfl hxy
  · rfl
  · exact Sym2.eq_swap
  · exact absurd rfl hxy

/-- Two triangles of the involution at the same vertex meeting outside `v` are equal. -/
theorem tri_sig_eq {W : Finset V} {σ : ↥W → ↥W} (hσ : ∀ a, σ (σ a) = a) (v : V) {a a' : ↥W}
    {y : V} (hy : y = a.1 ∨ y = (σ a).1) (hy' : y = a'.1 ∨ y = (σ a').1) :
    ({v, a.1, (σ a).1} : Finset V) = {v, a'.1, (σ a').1} := by
  have key : a = a' ∨ a = σ a' := by
    rcases hy with rfl | rfl <;> rcases hy' with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
    · right; rw [← hσ a, Subtype.ext h]
    · left; rw [← hσ a, Subtype.ext h, hσ a']
  rcases key with rfl | rfl
  · rfl
  · rw [hσ a']; ext z; simp only [mem_insert, mem_singleton]; tauto

/-- **C1 inside `𝓜‡`.** -/
theorem Mdd_disj {U : ℕ → Finset V} {k : ℕ} {A : Finset (Finset V)} {Wf : V → Finset V}
    {Vs : Finset V} {w0 : ℕ} {ω : V × Sym2 V → Bool} {g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {Bs : Finset (Finset V)} {d : V → ℝ}
    (hVs : ∀ v ∈ Vs, v ∉ U (k + 1) ∧ Wf v ⊆ U (k + 1)) {T T' : Finset V}
    (hT : T ∈ Mdd A Wf Vs w0 ω g F Bs d) (hT' : T' ∈ Mdd A Wf Vs w0 ω g F Bs d)
    (hne : T ≠ T') : Disjoint (tEdges T) (tEdges T') := by
  obtain ⟨v, hv, h, a, rfl⟩ := mem_Mdd.1 hT
  obtain ⟨v', hv', h', a', rfl⟩ := mem_Mdd.1 hT'
  rw [disjoint_left]
  intro x hxT hxT'
  obtain ⟨hxs, hx2⟩ := mem_tEdges.1 hxT
  obtain ⟨hxs', -⟩ := mem_tEdges.1 hxT'
  have hσ := fun b => (sigV_spec h b).1
  have hvU := (hVs v hv).1
  have hv'U := (hVs v' hv').1
  have hWU := (hVs v hv).2
  have hW'U := (hVs v' hv').2
  by_cases hvv : v = v'
  · subst hvv
    -- a vertex `y ≠ v` of the common edge
    obtain ⟨y, hyx, hyv⟩ : ∃ y ∈ x, y ≠ v := by
      obtain ⟨y1, y2, hy12, rfl⟩ := card_eq_two.1 hx2
      by_cases h1 : y1 = v
      · exact ⟨y2, by simp, fun h2 => hy12 (h1.trans h2.symm)⟩
      · exact ⟨y1, by simp, h1⟩
    have e1 := hxs hyx
    have e2 := hxs' hyx
    simp only [mem_insert, mem_singleton] at e1 e2
    rcases e1 with e1 | e1
    · exact absurd e1 hyv
    rcases e2 with e2 | e2
    · exact absurd e2 hyv
    exact hne (tri_sig_eq hσ v e1 e2)
  · -- different vertices: the common edge is `aσ(a)` and lies in `D₁`
    have hvx : v ∉ x := fun hvx => by
      have := hxs' hvx
      simp only [mem_insert, mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact hvv h1
      · exact hvU (h1 ▸ hW'U a'.2)
      · exact hvU (h1 ▸ hW'U (sigV h' a').2)
    have hv'x : v' ∉ x := fun hvx => by
      have := hxs hvx
      simp only [mem_insert, mem_singleton] at this
      rcases this with h1 | h1 | h1
      · exact hvv h1.symm
      · exact hv'U (h1 ▸ hWU a.2)
      · exact hv'U (h1 ▸ hWU (sigV h a).2)
    obtain ⟨-, hne1, hrs, hnadj⟩ := sigV_spec h a
    obtain ⟨-, hne1', hrs', -⟩ := sigV_spec h' a'
    obtain ⟨hab, hA, hω⟩ := rsub_link hrs
    obtain ⟨hab', hA', hω'⟩ := rsub_link hrs'
    have hab1 : a.1 ≠ (sigV h a).1 := fun e => hab (Subtype.ext e)
    have hab1' : a'.1 ≠ (sigV h' a').1 := fun e => hab' (Subtype.ext e)
    -- `x = {a, σa} = {a', σ'a'}`
    have hsub2 : ∀ {u b c : V}, u ∉ x → x ⊆ {u, b, c} → b ≠ c → x = {b, c} := by
      intro u b c hux hx hbc
      refine eq_of_subset_of_card_le (fun z hz => ?_) (by rw [hx2, card_pair hbc])
      have := hx hz
      simp only [mem_insert, mem_singleton] at this ⊢
      rcases this with h1 | h1 | h1
      · exact absurd (h1 ▸ hz) hux
      · exact Or.inl h1
      · exact Or.inr h1
    have hx1 := hsub2 hvx hxs hab1
    have hx1' := hsub2 hv'x hxs' hab1'
    have hs : s(a.1, (sigV h a).1) = s(a'.1, (sigV h' a').1) :=
      pair_eq_sym2 hab1 (hx1.symm.trans hx1')
    refine hnadj ⟨hab, Or.inl ⟨hω, v', hv', Ne.symm hvv, ?_, ?_⟩⟩
    · exact ⟨a'.1, a'.2, (sigV h' a').1, (sigV h' a').2, hab1', hA', hs⟩
    · rw [hs]; exact hω'

/-- **C1 against `𝓘 ∪ 𝓓 ∪ 𝓜* ∪ 𝓜†`.** -/
theorem Mdd_disj_old {U : ℕ → Finset V} {k : ℕ} {G A I D Mc : Finset (Finset V)}
    {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ} {ω : V × Sym2 V → Bool} {g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {Bs : Finset (Finset V)} {d : V → ℝ}
    (hVs : ∀ v ∈ Vs, v ∉ U (k + 1) ∧ Wf v ⊆ U (k + 1))
    (hWunc : ∀ v ∈ Vs, ∀ u ∈ Wf v, ({v, u} : Finset V) ∈ G ∧ ({v, u} : Finset V) ∉ edgesOf Mc)
    (hA : ∀ T ∈ A, tEdges T ⊆ G) (hGI : Disjoint G (edgesOf (I ∪ D)))
    (hMin : ∀ T ∈ Mc, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1)) {T : Finset V}
    (hT : T ∈ Mdd A Wf Vs w0 ω g F Bs d) :
    Disjoint (tEdges T) (edgesOf (I ∪ D ∪ Mc)) := by
  obtain ⟨v, hv, a, b, hab, rfl, -, hTA, -, -⟩ := Mdd_spec hT
  have hvU := (hVs v hv).1
  have hWU := (hVs v hv).2
  have hva : v ≠ a.1 := fun e => hvU (e ▸ hWU a.2)
  have hvb : v ≠ b.1 := fun e => hvU (e ▸ hWU b.2)
  rw [disjoint_left]
  intro x hx hxE
  obtain ⟨-, T', hT', hxT'⟩ := mem_edgesOf.1 hxE
  obtain ⟨hxs, hx2⟩ := mem_tEdges.1 hx
  rcases mem_union.1 hT' with h1 | h1
  · exact disjoint_left.1 hGI (hA _ hTA hx) (mem_edgesOf.2 ⟨hx2, T', h1, hxT'⟩)
  · rcases edge_cases hva hvb hxs hx2 with h2 | h2 | h2
    · refine hMin T' h1 x (mem_tEdges.2 ⟨hxT', hx2⟩) fun z hz => ?_
      have := hxs hz
      simp only [mem_insert, mem_singleton] at this
      rcases this with h3 | h3 | h3
      · exact absurd (h3 ▸ hz) h2
      · exact h3 ▸ hWU a.2
      · exact h3 ▸ hWU b.2
    · exact (hWunc v hv a.1 a.2).2 (h2 ▸ mem_edgesOf.2 ⟨hx2, T', h1, hxT'⟩)
    · exact (hWunc v hv b.1 b.2).2 (h2 ▸ mem_edgesOf.2 ⟨hx2, T', h1, hxT'⟩)

end KSSS.Sec9
