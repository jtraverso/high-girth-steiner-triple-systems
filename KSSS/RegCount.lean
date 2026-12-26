/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegDelta

/-!
# Counting `K₅`'s in Lemma 4.1

Given a graph `E` and a set `𝒯` of its triangles, `ext 𝒯 S` is the set of vertices `u ∉ S` forming
a triangle of `𝒯` with every pair of `S`, and `K5 𝒯` the set of `5`-sets all of whose triangles
lie in `𝒯`. From the extension bounds of Lemma 4.1(2):

* `card_K5_edge_ge`: `L₂ L₃ L₄ ≤ 6 |{J ∈ K5 𝒯 : e ⊆ J}|` for every edge `e`
  (lower bounds `L_k ≤ |ext 𝒯 S|` for cliques of size `k`);
* `card_K5_tri_le`: `2 |{J ∈ K5 𝒯 : T ⊆ J}| ≤ U₃ U₄` for every `T ∈ 𝒯`
  (upper bounds `|ext 𝒯 S| ≤ U_k`).
-/

@[expose] public section

namespace KSSS.Reg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `S` is a clique of the graph `E`. -/
def IsClique (E : Finset (Finset V)) (S : Finset V) : Prop :=
  ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ({v, w} : Finset V) ∈ E

/-- `𝒯` is a set of triangles of the graph `E`. -/
def IsTriOf (E 𝒯 : Finset (Finset V)) : Prop :=
  ∀ T ∈ 𝒯, T.card = 3 ∧ ∀ v ∈ T, ∀ w ∈ T, v ≠ w → ({v, w} : Finset V) ∈ E

/-- The vertices `u ∉ S` forming a triangle of `𝒯` with every pair of distinct vertices of `S`. -/
def ext (𝒯 : Finset (Finset V)) (S : Finset V) : Finset V :=
  univ.filter (fun u => u ∉ S ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ({u, v, w} : Finset V) ∈ 𝒯)

/-- The `5`-sets all of whose triangles belong to `𝒯` (copies of `K₅` in `𝒯`). -/
def K5 (𝒯 : Finset (Finset V)) : Finset (Finset V) :=
  (univ.powersetCard 5).filter (fun J => ∀ T ∈ J.powersetCard 3, T ∈ 𝒯)

theorem mem_ext {𝒯 : Finset (Finset V)} {S : Finset V} {u : V} :
    u ∈ ext 𝒯 S ↔ u ∉ S ∧ ∀ v ∈ S, ∀ w ∈ S, v ≠ w → ({u, v, w} : Finset V) ∈ 𝒯 := by
  simp [ext]

theorem card_triple {u v w : V} (huv : u ≠ v) (huw : u ≠ w) (hvw : v ≠ w) :
    ({u, v, w} : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [huv, huw]), card_pair hvw]

theorem K5_tri {𝒯 : Finset (Finset V)} {J : Finset V} (hJ : J ∈ K5 𝒯) {T : Finset V}
    (hT : T ⊆ J) (h3 : T.card = 3) : T ∈ 𝒯 :=
  (mem_filter.1 hJ).2 T (mem_powersetCard.2 ⟨hT, h3⟩)

theorem K5_card {𝒯 : Finset (Finset V)} {J : Finset V} (hJ : J ∈ K5 𝒯) : J.card = 5 :=
  (mem_powersetCard.1 (mem_filter.1 hJ).1).2

theorem mem_ext_of_K5 {𝒯 : Finset (Finset V)} {J S : Finset V} (hJ : J ∈ K5 𝒯) (hS : S ⊆ J)
    {u : V} (hu : u ∈ J) (huS : u ∉ S) : u ∈ ext 𝒯 S := by
  refine mem_ext.2 ⟨huS, fun v hv w hw hvw => K5_tri hJ ?_ ?_⟩
  · intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hu
    · exact hS hv
    · exact hS hw
  · exact card_triple (fun h => huS (h ▸ hv)) (fun h => huS (h ▸ hw)) hvw

/-- A triangle through the new vertex of `insert u S`, for `u ∈ ext 𝒯 S`, lies in `𝒯`. -/
theorem tri_mem_of_ext {𝒯 : Finset (Finset V)} {S : Finset V} {u : V} (hu : u ∈ ext 𝒯 S)
    {T : Finset V} (hT : T ⊆ insert u S) (h3 : T.card = 3) (huT : u ∈ T) : T ∈ 𝒯 := by
  have h2 : (T.erase u).card = 2 := by rw [card_erase_of_mem huT, h3]
  obtain ⟨v, w, hvw, hTe⟩ := card_eq_two.1 h2
  have hvT : v ∈ T.erase u := by rw [hTe]; simp
  have hwT : w ∈ T.erase u := by rw [hTe]; simp
  have hvS : v ∈ S := by
    rcases mem_insert.1 (hT (mem_of_mem_erase hvT)) with h | h
    · exact absurd h (ne_of_mem_erase hvT)
    · exact h
  have hwS : w ∈ S := by
    rcases mem_insert.1 (hT (mem_of_mem_erase hwT)) with h | h
    · exact absurd h (ne_of_mem_erase hwT)
    · exact h
  have : T = {u, v, w} := by rw [← insert_erase huT, hTe]
  rw [this]
  exact (mem_ext.1 hu).2 v hvS w hwS hvw

theorem all_tri_insert {𝒯 : Finset (Finset V)} {S : Finset V} {u : V}
    (hS : ∀ T ⊆ S, T.card = 3 → T ∈ 𝒯) (hu : u ∈ ext 𝒯 S) :
    ∀ T ⊆ insert u S, T.card = 3 → T ∈ 𝒯 := by
  intro T hT h3
  by_cases huT : u ∈ T
  · exact tri_mem_of_ext hu hT h3 huT
  · refine hS T (fun x hx => ?_) h3
    rcases mem_insert.1 (hT hx) with rfl | h
    · exact absurd hx huT
    · exact h

theorem isClique_insert {E 𝒯 : Finset (Finset V)} (h𝒯 : IsTriOf E 𝒯) {S : Finset V}
    (hS : IsClique E S) (h2 : 2 ≤ S.card) {u : V} (hu : u ∈ ext 𝒯 S) :
    IsClique E (insert u S) := by
  have key : ∀ v ∈ S, ({u, v} : Finset V) ∈ E := by
    intro v hv
    obtain ⟨w, hw, hwv⟩ : ∃ w ∈ S, w ≠ v := by
      by_contra h
      push_neg at h
      have : S ⊆ {v} := fun x hx => mem_singleton.2 (h x hx)
      have := card_le_card this
      simp at this; omega
    have hT := (mem_ext.1 hu).2 v hv w hw hwv.symm
    have huv : u ≠ v := fun h => (mem_ext.1 hu).1 (h ▸ hv)
    exact (h𝒯 _ hT).2 u (by simp) v (by simp) huv
  intro v hv w hw hvw
  rcases mem_insert.1 hv with hv1 | hv1 <;> rcases mem_insert.1 hw with hw1 | hw1
  · exact absurd (hv1.trans hw1.symm) hvw
  · rw [hv1]; exact key w hw1
  · rw [hw1, pair_comm]; exact key v hv1
  · exact hS v hv1 w hw1 hvw

/-! ### Distinct triples -/

/-- Ordered triples of distinct elements of `s`. -/
def dtrip (s : Finset V) : Finset (V × V × V) :=
  (s ×ˢ s ×ˢ s).filter (fun x => x.1 ≠ x.2.1 ∧ x.1 ≠ x.2.2 ∧ x.2.1 ≠ x.2.2)

theorem card_dtrip_le {s : Finset V} (hs : s.card = 3) : (dtrip s).card ≤ 6 := by
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hs
  have hsub : dtrip {a, b, c} ⊆
      [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)].toFinset := by
    intro x hx
    obtain ⟨x1, x2, x3⟩ := x
    simp only [dtrip, mem_filter, mem_product, mem_insert, mem_singleton] at hx
    obtain ⟨⟨h1, h2, h3⟩, d12, d13, d23⟩ := hx
    simp only [List.mem_toFinset, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false]
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl <;> simp_all
  exact (card_le_card hsub).trans (List.toFinset_card_le _)

/-! ### The lower bound for `K₅`'s through an edge -/

theorem card_K5_edge_ge {E 𝒯 : Finset (Finset V)} (h𝒯 : IsTriOf E 𝒯) (L : ℕ → ℝ)
    (hL3 : 0 ≤ L 3) (hL4 : 0 ≤ L 4)
    (hlo : ∀ S, IsClique E S → 2 ≤ S.card → S.card ≤ 4 → L S.card ≤ (ext 𝒯 S).card)
    {e : Finset V} (he : e.card = 2) (heE : IsClique E e) :
    L 2 * L 3 * L 4 ≤ 6 * ((K5 𝒯).filter (fun J => e ⊆ J)).card := by
  set A := (ext 𝒯 e).sigma (fun u => ext 𝒯 (insert u e))
  set B := A.sigma (fun p => ext 𝒯 (insert p.2 (insert p.1 e)))
  have hc3 : ∀ u ∈ ext 𝒯 e, IsClique E (insert u e) ∧ (insert u e).card = 3 := fun u hu =>
    ⟨isClique_insert h𝒯 heE (by omega) hu, by rw [card_insert_of_notMem (mem_ext.1 hu).1, he]⟩
  have hc4 : ∀ p ∈ A, IsClique E (insert p.2 (insert p.1 e)) ∧
      (insert p.2 (insert p.1 e)).card = 4 := by
    intro p hp
    obtain ⟨h1, h2⟩ := mem_sigma.1 hp
    obtain ⟨hc, hcard⟩ := hc3 _ h1
    exact ⟨isClique_insert h𝒯 hc (by omega) h2,
      by rw [card_insert_of_notMem (mem_ext.1 h2).1, hcard]⟩
  -- lower bound for `|B|`
  have hA : L 2 * L 3 ≤ (A.card : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    calc L 2 * L 3 ≤ ((ext 𝒯 e).card : ℝ) * L 3 := by
          have := hlo e heE (by omega) (by omega); rw [he] at this
          exact mul_le_mul_of_nonneg_right this hL3
      _ = ∑ u ∈ ext 𝒯 e, L 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ ext 𝒯 e, ((ext 𝒯 (insert u e)).card : ℝ) := by
          refine sum_le_sum fun u hu => ?_
          obtain ⟨hc, hcard⟩ := hc3 u hu
          have := hlo _ hc (by omega) (by omega); rwa [hcard] at this
  have hB : L 2 * L 3 * L 4 ≤ (B.card : ℝ) := by
    rw [card_sigma, Nat.cast_sum]
    calc L 2 * L 3 * L 4 ≤ (A.card : ℝ) * L 4 := mul_le_mul_of_nonneg_right hA hL4
      _ = ∑ p ∈ A, L 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := by
          refine sum_le_sum fun p hp => ?_
          obtain ⟨hc, hcard⟩ := hc4 p hp
          have := hlo _ hc (by omega) (by omega); rwa [hcard] at this
  -- the map to `K₅`'s
  let f : (Σ _ : (Σ _ : V, V), V) → Finset V := fun x => insert x.2 (insert x.1.2 (insert x.1.1 e))
  have hmem : ∀ x ∈ B, x.1.1 ∉ e ∧ x.1.2 ∉ insert x.1.1 e ∧
      x.2 ∉ insert x.1.2 (insert x.1.1 e) ∧ f x ∈ (K5 𝒯).filter (fun J => e ⊆ J) := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sigma.1 hx
    obtain ⟨hx11, hx12⟩ := mem_sigma.1 hx1
    have n1 := (mem_ext.1 hx11).1
    have n2 := (mem_ext.1 hx12).1
    have n3 := (mem_ext.1 hx2).1
    refine ⟨n1, n2, n3, mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, ?_⟩, ?_⟩,
      (subset_insert _ _).trans ((subset_insert _ _).trans (subset_insert _ _))⟩⟩
    · rw [card_insert_of_notMem n3, card_insert_of_notMem n2, card_insert_of_notMem n1, he]
    · have h0 : ∀ T ⊆ e, T.card = 3 → T ∈ 𝒯 := fun T hT h3 => by
        have := card_le_card hT; omega
      intro T hT
      obtain ⟨hTs, h3⟩ := mem_powersetCard.1 hT
      exact all_tri_insert (all_tri_insert (all_tri_insert h0 hx11) hx12) hx2 T hTs h3
  have hfib : ∀ J ∈ B.image f, (B.filter (fun x => f x = J)).card ≤ 6 := by
    intro J hJ
    obtain ⟨x₀, hx₀, rfl⟩ := mem_image.1 hJ
    obtain ⟨-, -, -, hK⟩ := hmem x₀ hx₀
    have hJ5 := K5_card (mem_filter.1 hK).1
    have hJe : (f x₀ \ e).card = 3 := by
      rw [card_sdiff_of_subset (mem_filter.1 hK).2, hJ5, he]
    refine le_trans (card_le_card_of_injOn (fun x => (x.1.1, x.1.2, x.2)) ?_ ?_)
      (card_dtrip_le hJe)
    · intro x hx
      obtain ⟨hxB, hfx⟩ := mem_filter.1 (mem_coe.1 hx)
      obtain ⟨n1, n2, n3, -⟩ := hmem x hxB
      have hsub : f x = f x₀ := hfx
      have h1 : x.1.1 ∈ f x₀ := hsub ▸ (by simp [f])
      have h2 : x.1.2 ∈ f x₀ := hsub ▸ (by simp [f])
      have h3 : x.2 ∈ f x₀ := hsub ▸ (by simp [f])
      simp only [mem_insert, not_or] at n2 n3
      rw [mem_coe]
      unfold dtrip
      exact mem_filter.2 ⟨mem_product.2 ⟨mem_sdiff.2 ⟨h1, n1⟩, mem_product.2
        ⟨mem_sdiff.2 ⟨h2, n2.2⟩, mem_sdiff.2 ⟨h3, n3.2.2⟩⟩⟩, fun h => n2.1 h.symm,
        fun h => n3.2.1 h.symm, fun h => n3.1 h.symm⟩
    · rintro ⟨⟨a, b⟩, c⟩ - ⟨⟨a', b'⟩, c'⟩ - h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rfl
  have hcard := card_le_mul_card_image B 6 hfib
  have himg : B.image f ⊆ (K5 𝒯).filter (fun J => e ⊆ J) := by
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hJ
    exact (hmem x hx).2.2.2
  have h2 : (B.card : ℝ) ≤ 6 * ((K5 𝒯).filter (fun J => e ⊆ J)).card := by
    exact_mod_cast hcard.trans (Nat.mul_le_mul_left 6 (card_le_card himg))
  exact hB.trans h2

/-! ### The upper bound for `K₅`'s through a triangle -/

theorem card_K5_tri_le {E 𝒯 : Finset (Finset V)} (h𝒯 : IsTriOf E 𝒯) (U : ℕ → ℝ) (hU4 : 0 ≤ U 4)
    (hup : ∀ S, IsClique E S → 2 ≤ S.card → S.card ≤ 4 → ((ext 𝒯 S).card : ℝ) ≤ U S.card)
    {T : Finset V} (hT : T ∈ 𝒯) :
    2 * (((K5 𝒯).filter (fun J => T ⊆ J)).card : ℝ) ≤ U 3 * U 4 := by
  obtain ⟨hT3, hTc⟩ := h𝒯 T hT
  set A := (ext 𝒯 T).sigma (fun u => ext 𝒯 (insert u T))
  have hA : (A.card : ℝ) ≤ U 3 * U 4 := by
    rw [card_sigma, Nat.cast_sum]
    calc ∑ u ∈ ext 𝒯 T, ((ext 𝒯 (insert u T)).card : ℝ) ≤ ∑ u ∈ ext 𝒯 T, U 4 := by
          refine sum_le_sum fun u hu => ?_
          have hc := isClique_insert h𝒯 hTc (by omega) hu
          have hcard : (insert u T).card = 4 := by
            rw [card_insert_of_notMem (mem_ext.1 hu).1, hT3]
          have := hup _ hc (by omega) (by omega); rwa [hcard] at this
      _ = ((ext 𝒯 T).card : ℝ) * U 4 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ U 3 * U 4 := by
          have := hup T hTc (by omega) (by omega); rw [hT3] at this
          exact mul_le_mul_of_nonneg_right this hU4
  let f : (Σ _ : V, V) → Finset V := fun x => insert x.2 (insert x.1 T)
  set A' := A.filter (fun x => f x ∈ K5 𝒯)
  have hfib : ∀ J ∈ A'.image f, 2 ≤ (A'.filter (fun x => f x = J)).card := by
    intro J hJ
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hJ
    obtain ⟨hxA, hxK⟩ := mem_filter.1 hx
    obtain ⟨hx1, hx2⟩ := mem_sigma.1 hxA
    have n1 := (mem_ext.1 hx1).1
    have n2 := (mem_ext.1 hx2).1
    simp only [mem_insert, not_or] at n2
    let y : (Σ _ : V, V) := ⟨x.2, x.1⟩
    have hfy : f y = f x := by simp only [f, y]; rw [insert_comm]
    have hyA : y ∈ A' := by
      refine mem_filter.2 ⟨mem_sigma.2 ⟨?_, ?_⟩, hfy ▸ hxK⟩
      · exact mem_ext_of_K5 hxK ((subset_insert _ _).trans (subset_insert _ _)) (by simp [f, y])
          n2.2
      · refine mem_ext_of_K5 hxK ?_ (by simp [f, y]) ?_
        · intro v hv
          rcases mem_insert.1 hv with rfl | hv
          · simp [f, y]
          · simp [f, hv]
        · simp only [y, mem_insert, not_or]; exact ⟨fun h => n2.1 h.symm, n1⟩
    have hxy : x ≠ y := by
      intro h
      have : x.1 = x.2 := by
        have := congrArg (fun z : (Σ _ : V, V) => z.1) h
        simpa [y] using this
      exact n2.1 this.symm
    have hsub : ({x, y} : Finset _) ⊆ A'.filter (fun z => f z = f x) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.2 ⟨hx, rfl⟩
      · exact mem_filter.2 ⟨hyA, hfy⟩
    have := card_le_card hsub
    rwa [card_pair hxy] at this
  have hmul := mul_card_image_le_card A' 2 hfib
  have himg : (K5 𝒯).filter (fun J => T ⊆ J) ⊆ A'.image f := by
    intro J hJ
    obtain ⟨hJK, hTJ⟩ := mem_filter.1 hJ
    have h2 : (J \ T).card = 2 := by rw [card_sdiff_of_subset hTJ, K5_card hJK, hT3]
    obtain ⟨a, b, hab, hJT⟩ := card_eq_two.1 h2
    have ha : a ∈ J \ T := by rw [hJT]; simp
    have hb : b ∈ J \ T := by rw [hJT]; simp
    have hfJ : insert b (insert a T) = J := by
      ext v
      simp only [mem_insert]
      constructor
      · rintro (rfl | rfl | hv)
        · exact (mem_sdiff.1 hb).1
        · exact (mem_sdiff.1 ha).1
        · exact hTJ hv
      · intro hv
        by_cases hvT : v ∈ T
        · exact Or.inr (Or.inr hvT)
        · have : v ∈ J \ T := mem_sdiff.2 ⟨hv, hvT⟩
          rw [hJT] at this
          simp only [mem_insert, mem_singleton] at this
          rcases this with rfl | rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inl rfl
    refine mem_image.2 ⟨⟨a, b⟩, mem_filter.2 ⟨mem_sigma.2 ⟨?_, ?_⟩, ?_⟩, hfJ⟩
    · exact mem_ext_of_K5 hJK hTJ (mem_sdiff.1 ha).1 (mem_sdiff.1 ha).2
    · refine mem_ext_of_K5 hJK (insert_subset (mem_sdiff.1 ha).1 hTJ) (mem_sdiff.1 hb).1 ?_
      simp only [mem_insert, not_or]; exact ⟨fun h => hab h.symm, (mem_sdiff.1 hb).2⟩
    · show insert b (insert a T) ∈ K5 𝒯
      rw [hfJ]; exact hJK
  have h1 : 2 * ((K5 𝒯).filter (fun J => T ⊆ J)).card ≤ A.card :=
    (Nat.mul_le_mul_left 2 (card_le_card himg)).trans (hmul.trans (card_filter_le _ _))
  have h1' : (2 * ((K5 𝒯).filter (fun J => T ⊆ J)).card : ℝ) ≤ A.card := by exact_mod_cast h1
  exact h1'.trans hA

end KSSS.Reg
