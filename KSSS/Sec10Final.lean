/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Data
public import KSSS.Lemma62a
public import KSSS.Lemma74
public import KSSS.Transport

/-!
# §10: the final absorption

* `Planted g M 𝓑 EH X X₀`: an absorbing structure of Theorem 3.1 planted in the vertex set `V`: edge set
  `EH`, flexible set `X`, other vertices `X₀`, absorber triangles `𝓑`;
* `triDecomp_union`: decompositions of two edge-disjoint graphs combine;
* `even_edgesOf`: the graph covered by edge-disjoint triangles has even degrees;
* **`final_absorb`**: if `|V| ≡ 1, 3 (mod 6)` and `𝓜 ⊆ 𝒜` is a partial Steiner triple system avoiding the
  configurations of `𝔉_j^𝓑` (`4 ≤ j ≤ g`) and covering every edge of `K_N ∖ H` except edges inside `X`, then
  there is a Steiner triple system on `V` of girth greater than `g`.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset KSSS KSSS.P810

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- An absorbing structure planted in `V` (the properties of Theorem 3.1 after the embedding). -/
structure Planted (g M : ℕ) (𝓑 EH : Finset (Finset V)) (X X₀ : Finset V) : Prop where
  /-- the edges of `H` -/
  EH_two : IsGraph EH
  EH_sub : ∀ e ∈ EH, e ⊆ X ∪ X₀
  /-- `X` is independent in `H` -/
  EH_X : ∀ e ∈ EH, ¬ e ⊆ X
  B_three : ∀ K ∈ 𝓑, K.card = 3
  B_sub : ∀ K ∈ 𝓑, K ⊆ X ∪ X₀
  disj : Disjoint X X₀
  /-- Ab1 -/
  ab1 : ∀ L : Finset (Finset V), IsGraph L → (∀ e ∈ L, e ⊆ X) →
    (∀ v : V, Even (L.filter (fun e => v ∈ e)).card) → 3 ∣ L.card →
    ∃ 𝓚 ⊆ 𝓑, IsTriDecomp (L ∪ EH) 𝓚 ∧ GirthGT 𝓚 g
  /-- Ab2 -/
  ab2 : AbHyp g M 𝓑 X₀

omit [Fintype V] in
/-- Decompositions of two edge-disjoint graphs combine. -/
theorem triDecomp_union {G₁ G₂ 𝓓₁ 𝓓₂ : Finset (Finset V)} (h : Disjoint G₁ G₂)
    (h1 : IsTriDecomp G₁ 𝓓₁) (h2 : IsTriDecomp G₂ 𝓓₂) : IsTriDecomp (G₁ ∪ G₂) (𝓓₁ ∪ 𝓓₂) := by
  have key := isTriDecomp_biUnion (univ : Finset Bool) (fun b => if b then G₁ else G₂)
    (fun b => if b then 𝓓₁ else 𝓓₂) (by
      rintro (_ | _) - (_ | _) - hne
      · exact absurd rfl hne
      · simpa using h.symm
      · simpa using h
      · exact absurd rfl hne) (by rintro (_ | _) - <;> simpa)
  have e1 : (univ : Finset Bool).biUnion (fun b => if b then G₁ else G₂) = G₁ ∪ G₂ := by
    ext x; simp [or_comm]
  have e2 : (univ : Finset Bool).biUnion (fun b => if b then 𝓓₁ else 𝓓₂) = 𝓓₁ ∪ 𝓓₂ := by
    ext x; simp [or_comm]
  rwa [e1, e2] at key

omit [Fintype V] in
theorem card_tEdges_mem {T : Finset V} {v : V} (hT : T.card = 3) (hv : v ∈ T) :
    ((tEdges T).filter (fun e => v ∈ e)).card = 2 := by
  have h1 : (tEdges T).filter (fun e => v ∈ e) = T.powersetCard 2 \ (T.erase v).powersetCard 2 := by
    ext e
    simp only [tEdges, mem_filter, mem_sdiff, mem_powersetCard, not_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h1, h2⟩, fun h => absurd (h h3) (notMem_erase v T)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨⟨h1, h2⟩, by_contra fun hve => h3 (fun x hx => mem_erase.2 ⟨?_, h1 hx⟩) h2⟩
      rintro rfl; exact hve hx
  rw [h1, card_sdiff_of_subset (powersetCard_mono (erase_subset _ _)), card_powersetCard,
    card_powersetCard, card_erase_of_mem hv, hT]
  rfl

omit [Fintype V] in
/-- Edge-disjoint triangles cover a graph with even degrees. -/
theorem even_edgesOf {𝓓 : Finset (Finset V)} (htri : IsTriSys 𝓓) (hlin : IsLinear 𝓓) (v : V) :
    Even ((edgesOf 𝓓).filter (fun e => v ∈ e)).card := by
  have h1 : (edgesOf 𝓓).filter (fun e => v ∈ e) = (𝓓.filter (fun T => v ∈ T)).biUnion
      (fun T => (tEdges T).filter (fun e => v ∈ e)) := by
    ext e
    simp only [edgesOf, mem_filter, mem_biUnion]
    constructor
    · rintro ⟨⟨T, hT, he⟩, hve⟩
      exact ⟨T, ⟨hT, (mem_tEdges.1 he).1 hve⟩, he, hve⟩
    · rintro ⟨T, ⟨hT, -⟩, he, hve⟩
      exact ⟨⟨T, hT, he⟩, hve⟩
  rw [h1, card_biUnion]
  · rw [sum_congr rfl fun T hT => card_tEdges_mem (htri T (mem_filter.1 hT).1) (mem_filter.1 hT).2,
      sum_const, smul_eq_mul]
    exact ⟨_, (mul_two _)⟩
  · intro T hT T' hT' hne
    refine disjoint_left.2 fun e he he' => ?_
    have h2 := mem_tEdges.1 (mem_filter.1 he).1
    have h3 := mem_tEdges.1 (mem_filter.1 he').1
    have h4 := hlin T (mem_filter.1 hT).1 T' (mem_filter.1 hT').1 hne
    have h5 := card_le_card (subset_inter h2.1 h3.1)
    omega

/-- The degree of a vertex in `K_N`. -/
theorem card_pairs_at (v : V) :
    (((univ : Finset V).powersetCard 2).filter (fun e => v ∈ e)).card = Fintype.card V - 1 := by
  have h1 : ((univ : Finset V).powersetCard 2).filter (fun e => v ∈ e) =
      (univ.erase v).image (fun u => ({v, u} : Finset V)) := by
    ext e
    simp only [mem_filter, mem_powersetCard_univ, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨h2, hv⟩
      obtain ⟨u, hu⟩ := card_eq_one.1 (show (e.erase v).card = 1 by rw [card_erase_of_mem hv, h2])
      refine ⟨u, (mem_erase.1 (hu ▸ mem_singleton_self u)).1, ?_⟩
      rw [← hu, insert_erase hv]
    · rintro ⟨u, hu, rfl⟩
      exact ⟨card_pair hu.symm, mem_insert_self _ _⟩
  rw [h1, card_image_of_injOn, card_erase_of_mem (mem_univ v), card_univ]
  intro a ha b hb hab
  have ha' : a ≠ v := (mem_erase.1 ha).1
  have h2 : a ∈ ({v, b} : Finset V) := by
    rw [← show ({v, a} : Finset V) = {v, b} from hab]; simp
  simpa [ha'] using h2

theorem even_tsub {a b : ℕ} (ha : Even a) (hb : Even b) : Even (a - b) := by
  obtain ⟨x, rfl⟩ := ha
  obtain ⟨y, rfl⟩ := hb
  exact ⟨x - y, by omega⟩

theorem three_dvd_choose {N : ℕ} (hN : N % 6 = 1 ∨ N % 6 = 3) : 3 ∣ N.choose 2 := by
  rw [Nat.choose_two_right]
  rcases hN with h | h
  · obtain ⟨k, rfl⟩ : ∃ k, N = 6 * k + 1 := ⟨N / 6, by omega⟩
    refine ⟨(6 * k + 1) * k, ?_⟩
    rw [Nat.add_sub_cancel]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)
  · obtain ⟨k, rfl⟩ : ∃ k, N = 6 * k + 3 := ⟨N / 6, by omega⟩
    refine ⟨(2 * k + 1) * (3 * k + 1), ?_⟩
    rw [show 6 * k + 3 - 1 = 6 * k + 2 by omega]
    exact Nat.div_eq_of_eq_mul_left (by norm_num) (by ring)

/-- What is left of `K_N` after removing a triangle-decomposable graph is triangle-divisible. -/
theorem rest_divisible {G 𝓓 : Finset (Finset V)} (hG : IsGraph G) (hD : IsTriDecomp G 𝓓)
    (hN : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) :
    (∀ v : V, Even ((((univ : Finset V).powersetCard 2) \ G).filter (fun e => v ∈ e)).card) ∧
      3 ∣ (((univ : Finset V).powersetCard 2) \ G).card := by
  have hE := hD.edgesOf_eq hG
  have hsub : G ⊆ (univ : Finset V).powersetCard 2 := fun e he =>
    mem_powersetCard.2 ⟨subset_univ _, hG e he⟩
  constructor
  · intro v
    have h1 := even_edgesOf hD.1 hD.isLinear v
    rw [hE] at h1
    have h2 : (((univ : Finset V).powersetCard 2) \ G).filter (fun e => v ∈ e) =
        ((univ : Finset V).powersetCard 2).filter (fun e => v ∈ e) \ G.filter (fun e => v ∈ e) := by
      ext e; simp only [mem_filter, mem_sdiff]; tauto
    rw [h2, card_sdiff_of_subset (filter_subset_filter _ hsub), card_pairs_at]
    refine even_tsub ?_ h1
    rcases hN with h | h
    · exact ⟨3 * (Fintype.card V / 6), by omega⟩
    · exact ⟨3 * (Fintype.card V / 6) + 1, by omega⟩
  · rw [card_sdiff_of_subset hsub, card_powersetCard, card_univ]
    refine Nat.dvd_sub (three_dvd_choose hN) ?_
    rw [← hE, KSSS.Sec7.card_edgesOf_lin hD.1 hD.isLinear]
    exact dvd_mul_right _ _

omit [Fintype V] in
/-- The graph `H` has a triangle decomposition (Ab1 for `L = ∅`). -/
theorem Planted.decompH {g M : ℕ} {𝓑 EH : Finset (Finset V)} {X X₀ : Finset V}
    (h : Planted g M 𝓑 EH X X₀) : ∃ 𝓚 ⊆ 𝓑, IsTriDecomp EH 𝓚 := by
  obtain ⟨𝓚, h1, h2, -⟩ := h.ab1 ∅ (fun e he => absurd he (notMem_empty e))
    (fun e he => absurd he (notMem_empty e)) (fun v => by simp) (by simp)
  exact ⟨𝓚, h1, by simpa using h2⟩

/-- **IG0 for the initial graph**: `K_N ∖ H` has even degrees. -/
theorem Planted.even_Gab {g M : ℕ} {𝓑 EH : Finset (Finset V)} {X X₀ : Finset V}
    (h : Planted g M 𝓑 EH X X₀) (hN : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) (v : V) :
    Even ((Gab EH).filter (fun e => v ∈ e)).card := by
  obtain ⟨𝓚, -, h2⟩ := h.decompH
  exact (rest_divisible h.EH_two h2 hN).1 v

/-- **The final absorption** (last step of the proof of Theorem 1.1). -/
theorem final_absorb {g M : ℕ} {𝓑 EH : Finset (Finset V)} {X X₀ : Finset V}
    (h : Planted g M 𝓑 EH X X₀) (hN : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3)
    {𝓜 : Finset (Finset V)} (hMA : 𝓜 ⊆ Aab EH 𝓑) (hlin : IsLinear 𝓜)
    (hav : ∀ j ∈ Icc 4 g, ∀ S, IsAbsConfig g j 𝓑 S → ¬ S ⊆ 𝓜)
    (hcov : ∀ e ∈ Gab EH, e ∉ edgesOf 𝓜 → e ⊆ X) :
    ∃ 𝓣 : Finset (Finset V), IsTriSys 𝓣 ∧ (∀ e : Finset V, e.card = 2 → ∃! T, T ∈ 𝓣 ∧ e ⊆ T) ∧
      GirthGT 𝓣 g := by
  classical
  have hM3 : IsTriSys 𝓜 := fun T hT => (mem_Aab.1 (hMA hT)).1
  have hMG : edgesOf 𝓜 ⊆ Gab EH := fun e he => by
    obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he
    exact (mem_Aab.1 (hMA hT)).2.1 heT
  have hdM : IsTriDecomp (edgesOf 𝓜) 𝓜 := isTriDecomp_of_linear hM3 hlin
  obtain ⟨𝓚₀, -, hK₀⟩ := h.decompH
  have hdisj : Disjoint (edgesOf 𝓜) EH := disjoint_left.2 fun e he heH =>
    (mem_Gab.1 (hMG he)).2 heH
  -- the leftover
  set L : Finset (Finset V) := (univ : Finset V).powersetCard 2 \ (edgesOf 𝓜 ∪ EH) with hL
  have hgr : IsGraph (edgesOf 𝓜 ∪ EH) := fun e he => (mem_union.1 he).elim
    (fun h1 => (mem_edgesOf.1 h1).1) (h.EH_two e)
  obtain ⟨hev, h3⟩ := rest_divisible hgr (triDecomp_union hdisj hdM hK₀) hN
  have hL2 : IsGraph L := fun e he => (mem_powersetCard.1 (mem_sdiff.1 he).1).2
  have hLX : ∀ e ∈ L, e ⊆ X := by
    intro e he
    have h1 := (mem_sdiff.1 he).2
    rw [mem_union, not_or] at h1
    exact hcov e (mem_Gab.2 ⟨hL2 e he, h1.2⟩) h1.1
  obtain ⟨𝓚, hKB, hKd, hKg⟩ := h.ab1 L hL2 hLX hev h3
  have hdisj2 : Disjoint (edgesOf 𝓜) (L ∪ EH) := by
    refine disjoint_union_right.2 ⟨disjoint_left.2 fun e he heL => ?_, hdisj⟩
    exact (mem_sdiff.1 heL).2 (mem_union_left _ he)
  have hfin := triDecomp_union hdisj2 hdM hKd
  have hall : ∀ e : Finset V, e.card = 2 → e ∈ edgesOf 𝓜 ∪ (L ∪ EH) := by
    intro e he
    by_cases h1 : e ∈ edgesOf 𝓜 ∪ EH
    · rcases mem_union.1 h1 with h2 | h2
      · exact mem_union_left _ h2
      · exact mem_union_right _ (mem_union_right _ h2)
    · exact mem_union_right _ (mem_union_left _
        (mem_sdiff.2 ⟨mem_powersetCard.2 ⟨subset_univ _, he⟩, h1⟩))
  refine ⟨𝓜 ∪ 𝓚, hfin.1, fun e he => ?_, ?_⟩
  · have h1 := hfin.2 e he
    simp only [hall e he, if_true] at h1
    obtain ⟨T, hT⟩ := card_eq_one.1 h1
    have h2 : T ∈ (𝓜 ∪ 𝓚).filter (fun T => e ⊆ T) := hT ▸ mem_singleton_self T
    refine ⟨T, mem_filter.1 h2, fun T' hT' => ?_⟩
    exact mem_singleton.1 (hT ▸ mem_filter.2 hT')
  · rw [girthGT_iff_no_erdos hfin.1 hfin.isLinear]
    intro j hj5 hjg 𝓔 hsub hErd
    -- the triangles of `𝓔` in `𝓜` and the others (in `𝓑`)
    set S := 𝓔.filter (fun T => T ∈ 𝓜) with hS
    set K := 𝓔.filter (fun T => T ∉ 𝓜) with hK
    have hSM : S ⊆ 𝓜 := fun T hT => (mem_filter.1 hT).2
    have hKK : K ⊆ 𝓚 := fun T hT => (mem_union.1 (hsub (mem_filter.1 hT).1)).resolve_left
      (mem_filter.1 hT).2
    have hun : S ∪ K = 𝓔 := filter_union_filter_not_eq _ _
    have hdSK : Disjoint K S := (disjoint_filter_filter_not 𝓔 𝓔 _).symm
    have hcard : S.card + K.card = 𝓔.card := by rw [← hun, card_union_of_disjoint hdSK.symm]
    have hEj := hErd.2.2.1
    rcases Nat.lt_or_ge S.card 2 with hS2 | hS2
    · rcases Nat.lt_or_ge S.card 1 with hS1 | hS1
      · -- all triangles in `𝓚`
        have h0 : S = ∅ := card_eq_zero.1 (by omega)
        rw [h0, empty_union] at hun
        have h1 := (girthGT_iff_no_erdos hKd.1 hKd.isLinear g).1 hKg j hj5 hjg 𝓔 (hun ▸ hKK)
        exact h1 hErd
      · -- exactly one triangle in `𝒜`
        obtain ⟨T, hT⟩ := card_eq_one.1 (show S.card = 1 by omega)
        have hTS : T ∈ S := hT ▸ mem_singleton_self T
        refine (mem_Aab.1 (hMA (hSM hTS))).2.2.2 j 𝓔 ?_ (mem_filter.1 hTS).1 hErd
        rw [← hun, hT]
        exact union_subset (singleton_subset_iff.2 (mem_insert_self _ _))
          ((hKK.trans hKB).trans (subset_insert _ _))
    · -- a configuration of `𝔉^𝓑`
      refine hav (S.card + 2) (mem_Icc.2 ⟨by omega, by omega⟩) S ⟨rfl, K, hKK.trans hKB, hdSK,
        by omega, ?_⟩ hSM
      rw [hun, show S.card + 2 + K.card = j by omega]
      exact hErd

end KSSS.Sec10
