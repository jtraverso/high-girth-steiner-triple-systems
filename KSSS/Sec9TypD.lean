/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypW

/-!
# §9.3: deterministic per-vertex facts on the support

At an outcome of the first four layers:

* `ig3_at`: IG3 (Definition 9.1 with `h ≥ 3`, at level `k`, `i* = k + 1`) at `v ∈ U_k ∖ U_{k+1}`
  gives the three counts used by `typ_vertex` (`|N_G(v) ∩ U_{k+1}|`, `|E_a|`, `|E_{ab}|`);
* `wv_even_at`: `|W_v|` is even, from IG0, the edge-disjointness of `𝓜* ∪ 𝓜†` (the triangles of
  `𝓜†` meet `𝓜*` neither in their internal edge nor in their reserve edges) and B2;
* `lam_le_linkOv`, `lam_self`: the `Λ`-count of `mcond_whp` at a pair `a, b` is at most
  `|linkOv a b|` (A4), and is `0` for `a = b`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem pair_of_mem {e : Finset V} (he : e.card = 2) {v : V} (hv : v ∈ e) :
    ∃ u, u ≠ v ∧ e = {v, u} := by
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 he
  rcases mem_insert.1 hv with h | h
  · subst h; exact ⟨y, fun h' => hxy h'.symm, rfl⟩
  · rw [mem_singleton] at h; subst h; exact ⟨x, hxy, pair_comm _ _⟩

omit [Fintype V] in
theorem vset_one (v a : V) : vset ({{v, a}} : Finset (Finset V)) = {v, a} := by
  ext x; simp [vset]

omit [Fintype V] in
theorem vset_two (v a b : V) : vset ({{v, a}, {v, b}} : Finset (Finset V)) = {v, a, b} := by
  ext x; simp only [vset, mem_biUnion, mem_insert, mem_singleton, id]
  constructor
  · rintro ⟨e, he, hx⟩
    rcases he with rfl | rfl
    · simp only [mem_insert, mem_singleton] at hx; tauto
    · simp only [mem_insert, mem_singleton] at hx; tauto
  · rintro (rfl | rfl | rfl)
    · exact ⟨{x, a}, Or.inl rfl, by simp⟩
    · exact ⟨{v, x}, Or.inl rfl, by simp⟩
    · exact ⟨{v, x}, Or.inr rfl, by simp⟩

/-- **IG3 at a vertex of `U_k ∖ U_{k+1}`.** -/
theorem ig3_at {U : ℕ → Finset V} {k ℓ h : ℕ} {G A : Finset (Finset V)} {p q ξ : ℝ}
    (hIT : IterTyp U k ℓ G A p q ξ h) (hk : k < ℓ) (hh : 3 ≤ h)
    (hG : ∀ e ∈ G, e ⊆ U k) {v : V} (hv : v ∈ U k \ U (k + 1)) :
    |((nbrIn G v (U (k + 1))).card : ℝ) - p * (U (k + 1)).card| ≤ ξ * (p * (U (k + 1)).card) ∧
    (∀ a, ({v, a} : Finset V) ∈ G → v ≠ a →
      |((extIn A {{v, a}} (U (k + 1))).card : ℝ) - p ^ 2 * q * (U (k + 1)).card| ≤
        ξ * (p ^ 2 * q * (U (k + 1)).card)) ∧
    (∀ a b, ({v, a} : Finset V) ∈ G → ({v, b} : Finset V) ∈ G → v ≠ a → v ≠ b → a ≠ b →
      |((extIn A {{v, a}, {v, b}} (U (k + 1))).card : ℝ) - p ^ 3 * q ^ 2 * (U (k + 1)).card| ≤
        ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) := by
  have hvk := (mem_sdiff.1 hv).1
  have hk1 : k + 1 ∈ ({k, k + 1} : Finset ℕ) := by simp
  have hout : ∀ a, ¬ ({v, a} : Finset V) ⊆ U (k + 1) := fun a h =>
    (mem_sdiff.1 hv).2 (h (mem_insert_self _ _))
  refine ⟨(hIT.1 k le_rfl hk v hvk).2, fun a ha hva => ?_, fun a b ha hb hva hvb hab => ?_⟩
  · have hQ : ({{v, a}} : Finset (Finset V)) ⊆ G.filter (fun e => e ⊆ U k ∧ ¬ e ⊆ U (k + 1)) :=
      singleton_subset_iff.2 (mem_filter.2 ⟨ha, hG _ ha, hout a⟩)
    have hc : (vset ({{v, a}} : Finset (Finset V))).card = 2 := by
      rw [vset_one]; exact card_pair hva
    have := hIT.2 k le_rfl hk (k + 1) hk1 _ hQ (by omega)
    rw [hc, card_singleton, pow_one] at this
    exact this
  · have hQ : ({{v, a}, {v, b}} : Finset (Finset V)) ⊆
        G.filter (fun e => e ⊆ U k ∧ ¬ e ⊆ U (k + 1)) := by
      intro e he
      rcases mem_insert.1 he with rfl | he
      · exact mem_filter.2 ⟨ha, hG _ ha, hout a⟩
      · rw [mem_singleton] at he; subst he; exact mem_filter.2 ⟨hb, hG _ hb, hout b⟩
    have hc : (vset ({{v, a}, {v, b}} : Finset (Finset V))).card = 3 := by
      rw [vset_two]; exact card_eq_three.2 ⟨v, a, b, hva, hvb, hab, rfl⟩
    have hne : ({v, a} : Finset V) ≠ {v, b} := by
      intro h'
      have : a ∈ ({v, b} : Finset V) := h' ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this
      rcases this with h1 | h1
      · exact hva h1.symm
      · exact hab h1
    have hc2 : ({{v, a}, {v, b}} : Finset (Finset V)).card = 2 := card_pair hne
    have := hIT.2 k le_rfl hk (k + 1) hk1 _ hQ (by omega)
    rw [hc, hc2] at this
    exact this

/-- **`|W_v|` is even** on the support, given B2. -/
theorem wv_even_at {U : ℕ → Finset V} {k : ℕ} {G Ms Md R : Finset (Finset V)} {v : V}
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hEven : EvenDeg G)
    (hMs : ∀ T ∈ Ms, T.card = 3 ∧ tEdges T ⊆ G ∧ Disjoint (tEdges T) R)
    (hMsd : ∀ T ∈ Ms, ∀ T' ∈ Ms, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hMd : ∀ T ∈ Md, T.card = 3 ∧ tEdges T ⊆ G ∧ T \ U (k + 1) ∉ edgesOf Ms ∧
      (tEdges T).erase (T \ U (k + 1)) ⊆ R)
    (hMdd : ∀ T ∈ Md, ∀ T' ∈ Md, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hB2 : leftE U k G Ms ⊆ edgesOf Md) (hv : v ∈ U k \ U (k + 1)) :
    Even (Wv U k G (Ms ∪ Md) v).card := by
  have hmix : ∀ T ∈ Ms, ∀ T' ∈ Md, Disjoint (tEdges T) (tEdges T') := by
    intro T hT T' hT'
    refine disjoint_left.2 fun e heT heT' => ?_
    obtain ⟨-, -, hf, hR⟩ := hMd T' hT'
    by_cases he : e = T' \ U (k + 1)
    · subst he
      exact hf (mem_edgesOf.2 ⟨(mem_tEdges.1 heT).2, T, hT, (mem_tEdges.1 heT).1⟩)
    · exact disjoint_left.1 (hMs T hT).2.2 heT (hR (mem_erase.2 ⟨he, heT'⟩))
  refine Wv_even (fun e he => (hG e he).1) (hEven v) (fun T hT => ?_) (fun T hT T' hT' hne => ?_)
    (fun e he hve hunc => ?_)
  · rcases mem_union.1 hT with h | h
    · exact ⟨(hMs T h).1, (hMs T h).2.1⟩
    · exact ⟨(hMd T h).1, (hMd T h).2.1⟩
  · rcases mem_union.1 hT with h | h <;> rcases mem_union.1 hT' with h' | h'
    · exact hMsd T h T' h' hne
    · exact hmix T h T' h'
    · exact (hmix T' h' T h).symm
    · exact hMdd T h T' h' hne
  · obtain ⟨u, huv, rfl⟩ := pair_of_mem (hG e he).1 hve
    refine ⟨u, ?_, rfl⟩
    by_contra hu
    have huk : u ∈ U k := (hG _ he).2 (by simp)
    have hvk : v ∈ U k := (hG _ he).2 (by simp)
    have hvk1 : v ∉ U (k + 1) := (mem_sdiff.1 hv).2
    have hsub : ({v, u} : Finset V) ⊆ U k \ U (k + 1) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_sdiff.2 ⟨hvk, hvk1⟩
      · exact mem_sdiff.2 ⟨huk, hu⟩
    exact hunc (edgesOf_mono subset_union_right (hB2 (mem_sdiff.2 ⟨mem_filter.2 ⟨he, hsub⟩,
      fun hm => hunc (edgesOf_mono subset_union_left hm)⟩)))

open Classical in
/-- The `Λ`-count at `a, b` is at most `|linkOv a b|`. -/
theorem lam_le_linkOv {U : ℕ → Finset V} {k : ℕ} {G Ms Md A : Finset (Finset V)} {Vs : Finset V}
    (hVs : Vs ⊆ U k \ U (k + 1)) (v a b : V) :
    (Vs.filter (fun v' => v' ≠ v ∧
      IsLinkEdge A v' (Wv U k G (Ms ∪ Md) v') s(a, b))).card ≤ (linkOv U k G Ms a b).card := by
  refine card_le_card fun v' hv' => ?_
  obtain ⟨hv'V, -, a', ha', b', hb', -, -, hs⟩ := mem_filter.1 hv'
  have hab : (a ∈ Wv U k G (Ms ∪ Md) v') ∧ (b ∈ Wv U k G (Ms ∪ Md) v') := by
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨ha', hb'⟩
    · exact ⟨hb', ha'⟩
  obtain ⟨-, haG, haM⟩ := mem_Wv.1 hab.1
  obtain ⟨-, hbG, hbM⟩ := mem_Wv.1 hab.2
  exact mem_filter.2 ⟨hVs hv'V, haG, hbG, fun h => haM (edgesOf_mono subset_union_left h),
    fun h => hbM (edgesOf_mono subset_union_left h)⟩

open Classical in
/-- The `Λ`-count at `a, a` is `0`. -/
theorem lam_self {U : ℕ → Finset V} {k : ℕ} {G M A : Finset (Finset V)} (Vs : Finset V)
    (v a : V) :
    (Vs.filter (fun v' => v' ≠ v ∧ IsLinkEdge A v' (Wv U k G M v') s(a, a))).card = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun v' _ h => ?_)
  obtain ⟨-, a', -, b', -, hne, -, hs⟩ := h
  rcases Sym2.eq_iff.1 hs with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact hne (h1.symm.trans h2)
  · exact hne (h2.symm.trans h1)

end KSSS.Sec9
