/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma77

/-!
# Lemma 7.9: the moment bound for quasirandomness

Ground set as in Lemma 7.7 (`Finset V × Fin 3`): edges (mark `0`, weight `p`), and two marked
copies of every triangle (`π_{T,1} = 1/N`, `π_{T,2} = p/|U_{lev T}|`); the weight system is
`piL U k 1 p`. For a set `Q` of edges of `K_N[U_k]` and `i* ∈ {k, k+1}`, the multiset `ℜ_{Q,i*,j}`
collects, for `e ∈ Q`, `𝓢 ∈ 𝔉_j`, `T ∈ 𝓢 ∩ 𝒩_e(U_{i*})` and a marking of `𝓢 ∖ {T}` with at least one
mark `2` (the nonempty set `𝓐` of triangles marked `2`), the set
`{uv : v ∈ V(Q) ∖ {u}} ∪ {(T', Φ(T'))}` where `u` is the vertex of `T ∖ e` (`mset`, `qEdges`).

**Lemma 7.9** (`lemma_7_9`): if `|V(Q)| ≤ h` and `z ≤ y p^{h+1} |U_{i*}|` then
`κ(ℜ_{Q,i*,j}) ≤ |Q| (|V(Q)| + 2) 4^j (j+1)^k y p^{|V(Q)|+1} |U_{i*}|`.

This includes the repair of paper issue 19: if `u ∈ V(Q)` there are only `|V(Q)| − 1` edges `uv`;
those at most `|V(Q)|` triangles `T` are handled with the `z`-bound of Lemma 7.1(1) and the hypothesis
`z ≤ y p^{h+1}|U_{i*}|`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- The edges `uv`, `v ∈ V(Q) ∖ {u}`, where `{u} = T ∖ e`. -/
def qEdges (Q : Finset (Finset V)) (e T : Finset V) : Finset (Finset V) :=
  (vset Q \ (T \ e)).image (fun v => insert v (T \ e))

/-- The multiset `ℜ_{Q,i*,j}` of Lemma 7.9: data `(((e, T), 𝓢), 𝓐)` with `e ∈ Q`,
`T ∈ 𝓢 ∩ 𝒩_e(U_{i*})`, `𝓢 ∈ 𝔉_j`, `∅ ≠ 𝓐 ⊆ 𝓢 ∖ {T}` (the triangles marked `2`). -/
def Rcfg (U : ℕ → Finset V) (i' : ℕ) (𝔉 : Finset (Finset (Finset V))) (Q : Finset (Finset V))
    (𝓚 : Finset (Finset V × Fin 3)) : ℕ :=
  ((((Q ×ˢ (univ : Finset (Finset V))) ×ˢ 𝔉) ×ˢ (univ : Finset (Finset (Finset V)))).filter
    (fun d => (d.1.1.2 ∈ fan d.1.1.1 (U i') ∧ d.1.1.2 ∈ d.1.2 ∧ d.2 ⊆ d.1.2 \ {d.1.1.2} ∧
      d.2.Nonempty) ∧ mset (qEdges Q d.1.1.1 d.1.1.2) d.1.1.2 d.1.2 d.2 = 𝓚)).card

/-! ### Weights of marked configurations -/

/-- The exact weight bound for `ℋ = ∅`. -/
theorem prod_mset_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (X : Finset (Finset V)) {T : Finset V} {S A : Finset (Finset V)}
    (hA : A ⊆ S \ {T}) (hAne : A.Nonempty) :
    ∏ x ∈ mset X T S A, piL U k r p x ≤ (r * p) ^ X.card * p * ∏ x ∈ S \ {T}, lam U k x := by
  have hd01 : Disjoint (X.image (fun x => (x, (0 : Fin 3))))
      (((S \ {T}) \ A).image (fun x => (x, (1 : Fin 3)))) := disjoint_left.2 fun x hx hx' => by
    obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    obtain ⟨_, -, h'⟩ := mem_image.1 hx'
    exact absurd (congrArg Prod.snd h') (by simp)
  have hd2 : Disjoint (X.image (fun x => (x, (0 : Fin 3))) ∪
      ((S \ {T}) \ A).image (fun x => (x, (1 : Fin 3)))) (A.image (fun x => (x, (2 : Fin 3)))) :=
    disjoint_left.2 fun x hx hx' => by
      obtain ⟨_, -, rfl⟩ := mem_image.1 hx'
      rcases mem_union.1 hx with h1 | h1
      · obtain ⟨_, -, h'⟩ := mem_image.1 h1
        exact absurd (congrArg Prod.snd h') (by simp)
      · obtain ⟨_, -, h'⟩ := mem_image.1 h1
        exact absurd (congrArg Prod.snd h') (by simp)
  unfold mset
  rw [prod_union hd2, prod_union hd01, prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h)]
  simp only [piL_zero, piL_one, piL_two]
  rw [prod_const, prod_const, prod_mul_distrib, prod_const]
  have hX : (1 / (Fintype.card V : ℝ)) ^ ((S \ {T}) \ A).card ≤ ∏ x ∈ (S \ {T}) \ A, lam U k x := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) fun x _ => inv_N_le_lam x (lam_pos hU hn x)
  have hP : p ^ A.card ≤ p := pow_le_of_le_one hp0 hp1 (card_pos.2 hAne).ne'
  have hAl : 0 ≤ ∏ x ∈ A, lam U k x := prod_nonneg fun x _ => lam_nonneg x
  have hBl : 0 ≤ ∏ x ∈ (S \ {T}) \ A, lam U k x := prod_nonneg fun x _ => lam_nonneg x
  have hrp : 0 ≤ (r * p) ^ X.card := pow_nonneg (mul_nonneg hr0 hp0) _
  calc (r * p) ^ X.card * (1 / (Fintype.card V : ℝ)) ^ ((S \ {T}) \ A).card *
        (p ^ A.card * ∏ x ∈ A, lam U k x)
      ≤ (r * p) ^ X.card * (∏ x ∈ (S \ {T}) \ A, lam U k x) * (p * ∏ x ∈ A, lam U k x) :=
        mul_le_mul (mul_le_mul_of_nonneg_left hX hrp)
          (mul_le_mul_of_nonneg_right hP hAl) (mul_nonneg (pow_nonneg hp0 _) hAl)
          (mul_nonneg hrp hBl)
    _ = (r * p) ^ X.card * p * ((∏ x ∈ (S \ {T}) \ A, lam U k x) * ∏ x ∈ A, lam U k x) := by ring
    _ = (r * p) ^ X.card * p * ∏ x ∈ S \ {T}, lam U k x := by rw [prod_sdiff hA]

/-- The crude bound for `ℋ ≠ ∅`: drop the edge weights and the marks. -/
theorem prod_mset_crude (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) {X : Finset (Finset V)} {T : Finset V}
    {S A : Finset (Finset V)} (H : Finset (Finset V × Fin 3)) :
    ∏ x ∈ mset X T S A \ H, piL U k r p x ≤
      ∏ x ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k x := by
  set L := mset X T S A \ H with hL
  set M := L.filter (fun x => x.2 ≠ 0) with hM
  have hmem : ∀ x ∈ mset X T S A, x.2 ≠ 0 → (x.2 = 1 ∧ x.1 ∉ A) ∨ (x.2 = 2 ∧ x.1 ∈ A) := by
    intro x hx hx0
    unfold mset at hx
    rcases mem_union.1 hx with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · obtain ⟨_, -, rfl⟩ := mem_image.1 h2; exact absurd rfl hx0
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h2; exact Or.inl ⟨rfl, (mem_sdiff.1 hy).2⟩
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1; exact Or.inr ⟨rfl, hy⟩
  rw [← prod_filter_mul_prod_filter_not L (fun x => x.2 = 0)]
  have h0 : ∏ x ∈ L.filter (fun x => x.2 = 0), piL U k r p x ≤ 1 :=
    prod_le_one₀ (fun x hx => by
        unfold piL; rw [if_pos (mem_filter.1 hx).2]; exact mul_nonneg hr0 hp0)
      (fun x hx => by
        unfold piL; rw [if_pos (mem_filter.1 hx).2]
        calc r * p ≤ 1 * 1 := mul_le_mul hr1 hp1 hp0 zero_le_one
          _ = 1 := one_mul 1)
  have hpiL : ∀ x ∈ M, 0 ≤ piL U k r p x ∧ piL U k r p x ≤ lam U k x.1 := by
    intro x hx
    have hx0 := (mem_filter.1 hx).2
    unfold piL
    rw [if_neg hx0]
    split_ifs
    · exact ⟨by positivity, inv_N_le_lam x.1 (lam_pos hU hn x.1)⟩
    · exact ⟨mul_nonneg hp0 (lam_nonneg _),
        by have := lam_nonneg (U := U) (k := k) x.1; nlinarith⟩
  have hM' : L.filter (fun x => ¬ x.2 = 0) = M := rfl
  rw [hM']
  have h1 : ∏ x ∈ M, piL U k r p x ≤ ∏ x ∈ M, lam U k x.1 :=
    prod_le_prod₀ (fun x hx => (hpiL x hx).1) fun x hx => (hpiL x hx).2
  have hinj : Set.InjOn Prod.fst (M : Set (Finset V × Fin 3)) := by
    intro x hx x' hx' h
    have hxl := (mem_sdiff.1 (mem_filter.1 hx).1).1
    have hxl' := (mem_sdiff.1 (mem_filter.1 hx').1).1
    refine Prod.ext h ?_
    rcases hmem x hxl (mem_filter.1 hx).2 with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
      rcases hmem x' hxl' (mem_filter.1 hx').2 with ⟨b1, b2⟩ | ⟨b1, b2⟩
    · rw [a1, b1]
    · exact absurd (h ▸ b2) a2
    · exact absurd (h ▸ a2) b2
    · rw [a1, b1]
  rw [← prod_image (f := fun T' => lam U k T') hinj] at h1
  have hsup : (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst ⊆ M.image Prod.fst := by
    intro T' hT'
    obtain ⟨hT'1, hT'2⟩ := mem_sdiff.1 hT'
    by_cases hTA : T' ∈ A
    · refine mem_image.2 ⟨(T', 2), mem_filter.2 ⟨mem_sdiff.2 ⟨?_, fun hH => hT'2
        (mem_image.2 ⟨(T', 2), mem_filter.2 ⟨hH, by simp⟩, rfl⟩)⟩, by simp⟩, rfl⟩
      unfold mset; exact mem_union_right _ (mem_image.2 ⟨T', hTA, rfl⟩)
    · refine mem_image.2 ⟨(T', 1), mem_filter.2 ⟨mem_sdiff.2 ⟨?_, fun hH => hT'2
        (mem_image.2 ⟨(T', 1), mem_filter.2 ⟨hH, by simp⟩, rfl⟩)⟩, by simp⟩, rfl⟩
      unfold mset
      exact mem_union_left _ (mem_union_right _ (mem_image.2 ⟨T', mem_sdiff.2 ⟨hT'1, hTA⟩, rfl⟩))
  have h2 : ∏ T' ∈ M.image Prod.fst, lam U k T' ≤
      ∏ T' ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k T' := by
    rw [← prod_sdiff hsup]
    have h3 : ∏ T' ∈ M.image Prod.fst \ ((S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst),
        lam U k T' ≤ 1 := prod_le_one₀ (fun x _ => lam_nonneg x) fun x _ => lam_le_one hU hn x
    calc _ ≤ 1 * ∏ T' ∈ (S \ {T}) \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k T' :=
          mul_le_mul_of_nonneg_right h3 (prod_nonneg fun x _ => lam_nonneg x)
      _ = _ := one_mul _
  have hM0 : 0 ≤ ∏ x ∈ M, piL U k r p x := prod_nonneg fun x hx => (hpiL x hx).1
  calc (∏ x ∈ L.filter (fun x => x.2 = 0), piL U k r p x) * ∏ x ∈ M, piL U k r p x
      ≤ 1 * ∏ x ∈ M, piL U k r p x := mul_le_mul_of_nonneg_right h0 hM0
    _ ≤ _ := by rw [one_mul]; exact h1.trans h2

theorem mem_mset_zero {X : Finset (Finset V)} {T : Finset V} {S A : Finset (Finset V)}
    {x : Finset V × Fin 3} (hx : x ∈ mset X T S A) (hx0 : x.2 = 0) : x.1 ∈ X := by
  unfold mset at hx
  rcases mem_union.1 hx with h1 | h1
  · rcases mem_union.1 h1 with h2 | h2
    · obtain ⟨y', hy', rfl⟩ := mem_image.1 h2; exact hy'
    · obtain ⟨y', -, rfl⟩ := mem_image.1 h2; exact absurd hx0 (by simp)
  · obtain ⟨y', -, rfl⟩ := mem_image.1 h1; exact absurd hx0 (by simp)

theorem mem_mset_ne_zero {X : Finset (Finset V)} {T : Finset V} {S A : Finset (Finset V)}
    (hA : A ⊆ S \ {T}) {x : Finset V × Fin 3} (hx : x ∈ mset X T S A) (hx0 : x.2 ≠ 0) :
    x.1 ∈ S \ {T} := by
  unfold mset at hx
  rcases mem_union.1 hx with h1 | h1
  · rcases mem_union.1 h1 with h2 | h2
    · obtain ⟨_, -, rfl⟩ := mem_image.1 h2; exact absurd rfl hx0
    · obtain ⟨y', hy', rfl⟩ := mem_image.1 h2; exact (mem_sdiff.1 hy').1
  · obtain ⟨y', hy', rfl⟩ := mem_image.1 h1; exact hA hy'

/-! ### Fans -/

theorem fan_sdiff {e S T : Finset V} (hT : T ∈ fan e S) :
    ∃ v ∈ S, v ∉ e ∧ insert v e = T ∧ T \ e = {v} := by
  obtain ⟨v, hv, hve, rfl⟩ := mem_fan.1 hT
  refine ⟨v, hv, hve, rfl, ?_⟩
  ext x
  simp only [mem_sdiff, mem_insert, mem_singleton]
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact h1
    · exact absurd h1 h2
  · rintro rfl; exact ⟨Or.inl rfl, hve⟩

/-- `|{uv : v ∈ V(Q) ∖ {u}}|` is `|V(Q)|` or `|V(Q)| − 1`. -/
theorem card_qEdges {Q : Finset (Finset V)} {e S T : Finset V} (hT : T ∈ fan e S) :
    (qEdges Q e T).card + (if T \ e ⊆ vset Q then 1 else 0) = (vset Q).card := by
  obtain ⟨v, -, -, -, hTe⟩ := fan_sdiff hT
  unfold qEdges
  rw [hTe, card_image_of_injOn]
  · split_ifs with hs
    · rw [card_sdiff_of_subset hs, card_singleton]
      have : 1 ≤ (vset Q).card := card_pos.2 ⟨v, hs (mem_singleton_self v)⟩
      omega
    · have hd : vset Q \ {v} = vset Q := by
        refine sdiff_eq_self_of_disjoint (disjoint_singleton_right.2 fun hv => hs ?_)
        exact singleton_subset_iff.2 hv
      rw [hd, add_zero]
  · intro a ha b hb hab
    have ha' := (mem_sdiff.1 ha).2
    have hb' := (mem_sdiff.1 hb).2
    have : a ∈ insert b ({v} : Finset V) := by
      have h1 : a ∈ insert a ({v} : Finset V) := mem_insert_self _ _
      simp only at hab
      rwa [hab] at h1
    rcases mem_insert.1 this with h | h
    · exact h
    · exact absurd h ha'

theorem card_qEdge_le {Q : Finset (Finset V)} {e T x : Finset V} (hx : x ∈ qEdges Q e T)
    (hT : T ∈ fan e (univ : Finset V)) : x.card ≤ 2 ∧ T \ e ⊆ x := by
  obtain ⟨v, -, -, -, hTe⟩ := fan_sdiff hT
  unfold qEdges at hx
  obtain ⟨a, -, rfl⟩ := mem_image.1 hx
  rw [hTe]
  refine ⟨(card_insert_le _ _).trans (by rw [card_singleton]), subset_insert _ _⟩

/-! ### Sums over pairs `(𝓢, T)` with `T ∈ 𝓢` -/

/-- `Σ_{(𝓢,T)} Π_{𝓢∖{T}} λ ≤ |𝒯| 2^j (j+1)^k y`, the second components ranging in `𝒯`. -/
theorem sum_pairs_y (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hy : 0 ≤ y)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) (G : Finset (Finset (Finset V) × Finset V))
    (TT : Finset (Finset V)) (hG : ∀ a ∈ G, a.1 ∈ 𝔉 ∧ a.2 ∈ a.1 ∧ a.2 ∈ TT) :
    ∑ a ∈ G, ∏ x ∈ a.1 \ {a.2}, lam U k x ≤ TT.card * (2 ^ j * ((j : ℝ) + 1) ^ k * y) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := TT) (fun a ha => (hG a ha).2.2)]
  calc ∑ T ∈ TT, ∑ a ∈ G.filter (fun a => a.2 = T), ∏ x ∈ a.1 \ {a.2}, lam U k x
      ≤ ∑ _T ∈ TT, 2 ^ j * ((j : ℝ) + 1) ^ k * y := by
        refine sum_le_sum fun T _ => ?_
        have hmain := sum_data_A1_y hU hn zero_le_one hy h (G.filter (fun a => a.2 = T))
          (fun a => a.1) (fun a => a.1 \ {a.2}) T (j - 3)
          (fun a ha a' ha' h1 _ => Prod.ext h1
            ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)) (fun a ha => by
            beta_reduce
            obtain ⟨ha1, haT⟩ := mem_filter.1 ha
            obtain ⟨hE, hT, -⟩ := hG a ha1
            rw [haT] at hT ⊢
            refine ⟨hE, singleton_subset_iff.2 hT, subset_rfl, ?_, ?_⟩
            · rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton]
              have := (h.1 _ hE).1; omega
            · intro x hx; simp at hx)
        rw [one_pow, mul_one, show 3 + (j - 3) = j by omega] at hmain
        simp only [piLev_one] at hmain
        exact le_of_mul_le_mul_right hmain (pow_pos hn0 j)
    _ = (TT.card : ℝ) * (2 ^ j * ((j : ℝ) + 1) ^ k * y) := by rw [sum_const, nsmul_eq_mul]

/-- The `z`-version of `sum_pairs_y` (WS1 for `𝓡 = {T}`). -/
theorem sum_pairs_z (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) (G : Finset (Finset (Finset V) × Finset V))
    (TT : Finset (Finset V)) (hG : ∀ a ∈ G, a.1 ∈ 𝔉 ∧ a.2 ∈ a.1 ∧ a.2 ∈ TT) :
    ∑ a ∈ G, ∏ x ∈ a.1 \ {a.2}, lam U k x ≤ TT.card * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  rw [← sum_fiberwise_of_maps_to (g := Prod.snd) (t := TT) (fun a ha => (hG a ha).2.2)]
  calc ∑ T ∈ TT, ∑ a ∈ G.filter (fun a => a.2 = T), ∏ x ∈ a.1 \ {a.2}, lam U k x
      ≤ ∑ _T ∈ TT, 2 ^ j * ((j : ℝ) + 1) ^ k * z := by
        refine sum_le_sum fun T _ => ?_
        have hv : vj j ({T} : Finset (Finset V)) = 3 := by simp [vj]
        have hmain := sum_data_A1 hU hn zero_le_one hz h (G.filter (fun a => a.2 = T))
          (fun a => a.1) (fun a => a.1 \ {a.2}) (Q := {T}) ⟨T, mem_singleton_self T⟩ (j - 3)
          (fun a ha a' ha' h1 _ => Prod.ext h1
            ((mem_filter.1 ha).2.trans (mem_filter.1 ha').2.symm)) (fun a ha => by
            beta_reduce
            obtain ⟨ha1, haT⟩ := mem_filter.1 ha
            obtain ⟨hE, hT, -⟩ := hG a ha1
            rw [haT] at hT ⊢
            refine ⟨hE, singleton_subset_iff.2 hT, subset_rfl, ?_, ?_⟩
            · rw [card_sdiff_of_subset (singleton_subset_iff.2 hT), card_singleton]
              have := (h.1 _ hE).1; omega
            · intro x hx; simp at hx)
        rw [hv, one_pow, mul_one, show 3 + (j - 3) = j by omega] at hmain
        simp only [piLev_one] at hmain
        exact le_of_mul_le_mul_right hmain (pow_pos hn0 j)
    _ = (TT.card : ℝ) * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by rw [sum_const, nsmul_eq_mul]

/-! ### Lemma 7.9 -/

/-- The bound of Lemma 7.9 for one edge `e ∈ Q` and one planted set `ℋ`. -/
theorem rcfg_bound (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {i' : ℕ} (hi : k ≤ i')
    (hi' : i' ≤ k + 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {Q : Finset (Finset V)} {hh : ℕ}
    (hVQ : (vset Q).card ≤ hh) (hyz : z ≤ y * p ^ (hh + 1) * (U i').card)
    {e : Finset V} (he : e.card = 2) (heU : e ⊆ U k) (H : Finset (Finset V × Fin 3))
    (D : Finset (((Finset V × Finset V) × Finset (Finset V)) × Finset (Finset V)))
    (hD : ∀ d ∈ D, d.1.1.1 = e ∧ d.1.2 ∈ 𝔉 ∧ (d.1.1.2 ∈ fan e (U i') ∧ d.1.1.2 ∈ d.1.2 ∧
      d.2 ⊆ d.1.2 \ {d.1.1.2} ∧ d.2.Nonempty) ∧
      H ⊆ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2) :
    ∑ d ∈ D, ∏ x ∈ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2 \ H, piL U k 1 p x ≤
      ((vset Q).card + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) *
        (U i').card := by
  have hUk : IsVortex U k := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hsub : U i' ⊆ U k := hU.anti hi hi'
  have hm0 : (0 : ℝ) ≤ (U i').card := Nat.cast_nonneg _
  have h4 : (4 : ℝ) ^ j = 2 ^ j * 2 ^ j := by rw [← mul_pow]; norm_num
  have hσ : ∀ d ∈ D, (d.1.2 \ {d.1.1.2}).card ≤ j := fun d hd =>
    (card_le_card sdiff_subset).trans (by have := (h.1 _ (hD d hd).2.1).1; omega)
  have hlam0 : ∀ S : Finset (Finset V), 0 ≤ ∏ x ∈ S, lam U k x :=
    fun S => prod_nonneg fun x _ => lam_nonneg x
  have hzy : z ≤ y * p ^ ((vset Q).card + 1) * (U i').card := by
    refine hyz.trans ?_
    have : p ^ (hh + 1) ≤ p ^ ((vset Q).card + 1) := pow_le_pow_of_le_one hp0 hp1 (by omega)
    gcongr
  have hB0 : 0 ≤ y * p ^ ((vset Q).card + 1) * (U i').card := by positivity
  have hC0 : (0 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k := by positivity
  -- the pairs `(𝓢, T)`
  set G := (D.image Prod.fst).image (fun a => (a.2, a.1.2)) with hG
  have hGinj : Set.InjOn (fun a : (Finset V × Finset V) × Finset (Finset V) => (a.2, a.1.2))
      (D.image Prod.fst : Set _) := by
    intro a ha a' ha' haa
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    obtain ⟨d', hd', rfl⟩ := mem_image.1 ha'
    simp only [Prod.mk.injEq] at haa
    exact Prod.ext (Prod.ext ((hD d hd).1.trans (hD d' hd').1.symm) haa.2) haa.1
  have hGmem : ∀ b ∈ G, ∃ d ∈ D, b = (d.1.2, d.1.1.2) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hb
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ha
    exact ⟨d, hd, rfl⟩
  have hGsum : ∀ F : Finset (Finset V) × Finset V → ℝ,
      ∑ a ∈ D.image Prod.fst, F (a.2, a.1.2) = ∑ b ∈ G, F b := fun F => by
    rw [hG, sum_image hGinj]
  rcases H.eq_empty_or_nonempty with rfl | hHne
  · -- exact weights
    have h1 : ∑ d ∈ D, ∏ x ∈ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2 \ ∅, piL U k 1 p x ≤
        ∑ d ∈ D, p ^ ((qEdges Q e d.1.1.2).card + 1) * ∏ x ∈ d.1.2 \ {d.1.1.2}, lam U k x := by
      refine sum_le_sum fun d hd => ?_
      rw [sdiff_empty]
      obtain ⟨-, -, ⟨-, -, hA, hAne⟩, -⟩ := hD d hd
      have := prod_mset_le hUk hn zero_le_one hp0 hp1 (qEdges Q e d.1.1.2) hA hAne
      rw [one_mul, ← pow_succ] at this
      exact this
    have h2 := sum_fiber_powerset D (fun a => a.2 \ {a.1.2}) hσ (fun d hd => (hD d hd).2.2.1.2.2.1)
      (fun a => p ^ ((qEdges Q e a.1.2).card + 1) * ∏ x ∈ a.2 \ {a.1.2}, lam U k x)
      (fun a => mul_nonneg (pow_nonneg hp0 _) (hlam0 _))
    rw [hGsum (fun b => p ^ ((qEdges Q e b.2).card + 1) * ∏ x ∈ b.1 \ {b.2}, lam U k x)] at h2
    rw [← sum_filter_add_sum_filter_not G (fun b => b.2 \ e ⊆ vset Q)] at h2
    -- `u ∈ V(Q)`: at most `|V(Q)|` triangles, the `z`-bound
    have h3 : ∑ b ∈ G.filter (fun b => b.2 \ e ⊆ vset Q),
        p ^ ((qEdges Q e b.2).card + 1) * ∏ x ∈ b.1 \ {b.2}, lam U k x ≤
        p ^ (vset Q).card * ((vset Q).card * (2 ^ j * ((j : ℝ) + 1) ^ k * z)) := by
      have hc : ∀ b ∈ G.filter (fun b => b.2 \ e ⊆ vset Q),
          (qEdges Q e b.2).card + 1 = (vset Q).card := by
        intro b hb
        obtain ⟨d, hd, rfl⟩ := hGmem b (mem_filter.1 hb).1
        have := card_qEdges (Q := Q) (hD d hd).2.2.1.1
        rw [if_pos (mem_filter.1 hb).2] at this
        exact this
      rw [sum_congr rfl fun b hb => by rw [hc b hb], ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
      refine (sum_pairs_z hUk hn hz h hj _ (fan e (vset Q)) fun b hb => ?_).trans ?_
      · obtain ⟨d, hd, rfl⟩ := hGmem b (mem_filter.1 hb).1
        obtain ⟨-, hE, ⟨hT, hTS, -, -⟩, -⟩ := hD d hd
        refine ⟨hE, hTS, ?_⟩
        obtain ⟨v, -, hve, hvT, hTe⟩ := fan_sdiff hT
        have hs := (mem_filter.1 hb).2
        simp only at hs
        rw [hTe] at hs
        exact mem_fan.2 ⟨v, hs (mem_singleton_self v), hve, hvT⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fan_le e (vset Q)) (by positivity)
    -- `u ∉ V(Q)`: all `|V(Q)|` edges, the `y`-bound
    have h3' : ∑ b ∈ G.filter (fun b => ¬ b.2 \ e ⊆ vset Q),
        p ^ ((qEdges Q e b.2).card + 1) * ∏ x ∈ b.1 \ {b.2}, lam U k x ≤
        p ^ ((vset Q).card + 1) * ((U i').card * (2 ^ j * ((j : ℝ) + 1) ^ k * y)) := by
      have hc : ∀ b ∈ G.filter (fun b => ¬ b.2 \ e ⊆ vset Q),
          (qEdges Q e b.2).card + 1 = (vset Q).card + 1 := by
        intro b hb
        obtain ⟨d, hd, rfl⟩ := hGmem b (mem_filter.1 hb).1
        have := card_qEdges (Q := Q) (hD d hd).2.2.1.1
        rw [if_neg (mem_filter.1 hb).2, add_zero] at this
        rw [this]
      rw [sum_congr rfl fun b hb => by rw [hc b hb], ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hp0 _)
      refine (sum_pairs_y hUk hn hy h hj _ (fan e (U i')) fun b hb => ?_).trans ?_
      · obtain ⟨d, hd, rfl⟩ := hGmem b (mem_filter.1 hb).1
        obtain ⟨-, hE, ⟨hT, hTS, -, -⟩, -⟩ := hD d hd
        exact ⟨hE, hTS, hT⟩
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_fan_le e (U i')) (by positivity)
    have hpz : p ^ (vset Q).card * z ≤ y * p ^ ((vset Q).card + 1) * (U i').card :=
      (mul_le_of_le_one_left hz (pow_le_one₀ hp0 hp1)).trans hzy
    have hV0 : (0 : ℝ) ≤ (vset Q).card := Nat.cast_nonneg _
    calc ∑ d ∈ D, ∏ x ∈ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2 \ ∅, piL U k 1 p x
        ≤ 2 ^ j * (p ^ (vset Q).card * ((vset Q).card * (2 ^ j * ((j : ℝ) + 1) ^ k * z)) +
            p ^ ((vset Q).card + 1) * ((U i').card * (2 ^ j * ((j : ℝ) + 1) ^ k * y))) :=
          h1.trans (h2.trans (mul_le_mul_of_nonneg_left (add_le_add h3 h3') (by positivity)))
      _ = 2 ^ j * (2 ^ j * ((j : ℝ) + 1) ^ k) * ((vset Q).card * (p ^ (vset Q).card * z) +
            y * p ^ ((vset Q).card + 1) * (U i').card) := by ring
      _ ≤ 2 ^ j * (2 ^ j * ((j : ℝ) + 1) ^ k) * ((vset Q).card *
            (y * p ^ ((vset Q).card + 1) * (U i').card) +
            y * p ^ ((vset Q).card + 1) * (U i').card) := by gcongr
      _ = ((vset Q).card + 1) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) *
            (U i').card := by rw [h4]; ring
      _ ≤ _ := by
          have h5 : 0 ≤ 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) * (U i').card := by
            positivity
          nlinarith
  -- crude bound
  set H3 := (H.filter (fun x => x.2 ≠ 0)).image Prod.fst with hH3
  have h1 : ∑ d ∈ D, ∏ x ∈ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2 \ H, piL U k 1 p x ≤
      ∑ d ∈ D, ∏ x ∈ (d.1.2 \ {d.1.1.2}) \ H3, lam U k x :=
    sum_le_sum fun d _ => prod_mset_crude hUk hn zero_le_one le_rfl hp0 hp1 H
  have h2 := sum_fiber_powerset D (fun a => a.2 \ {a.1.2}) hσ (fun d hd => (hD d hd).2.2.1.2.2.1)
    (fun a => ∏ x ∈ (a.2 \ {a.1.2}) \ H3, lam U k x) (fun a => hlam0 _)
  rw [hGsum (fun b => ∏ x ∈ (b.1 \ {b.2}) \ H3, lam U k x)] at h2
  have hH3S : ∀ d ∈ D, H3 ⊆ d.1.2 \ {d.1.1.2} := by
    intro d hd T' hT'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hT'
    obtain ⟨hxH, hx0⟩ := mem_filter.1 hx
    exact mem_mset_ne_zero (hD d hd).2.2.1.2.2.1 ((hD d hd).2.2.2 hxH) hx0
  have hbound : ∑ b ∈ G, ∏ x ∈ (b.1 \ {b.2}) \ H3, lam U k x ≤
      2 * (2 ^ j * ((j : ℝ) + 1) ^ k * z) := by
    rcases H3.eq_empty_or_nonempty with hH30 | hH3ne
    · -- only edges planted: `T` is determined up to two choices
      obtain ⟨x, hx⟩ := hHne
      have hx0 : x.2 = 0 := by
        by_contra hx0
        have : x.1 ∈ H3 := mem_image.2 ⟨x, mem_filter.2 ⟨hx, hx0⟩, rfl⟩
        rw [hH30] at this; exact notMem_empty _ this
      rw [hH30]
      simp only [sdiff_empty]
      have hxq : ∀ d ∈ D, x.1 ∈ qEdges Q e d.1.1.2 := fun d hd =>
        mem_mset_zero ((hD d hd).2.2.2 hx) hx0
      rcases D.eq_empty_or_nonempty with hD0 | ⟨d0, hd0⟩
      · rw [hG, hD0, image_empty, image_empty, sum_empty]; positivity
      have hx2 : x.1.card ≤ 2 :=
        (card_qEdge_le (hxq d0 hd0) (fan_mono (subset_univ _) (hD d0 hd0).2.2.1.1)).1
      refine (sum_pairs_z hUk hn hz h hj G (fan e x.1) fun b hb => ?_).trans ?_
      · obtain ⟨d, hd, rfl⟩ := hGmem b hb
        obtain ⟨-, hE, ⟨hT, hTS, -, -⟩, -⟩ := hD d hd
        refine ⟨hE, hTS, ?_⟩
        obtain ⟨v, -, hve, hvT, hTe⟩ := fan_sdiff hT
        have hux := (card_qEdge_le (hxq d hd) (fan_mono (subset_univ _) hT)).2
        rw [hTe] at hux
        exact mem_fan.2 ⟨v, hux (mem_singleton_self v), hve, hvT⟩
      · have : ((fan e x.1).card : ℝ) ≤ 2 := by exact_mod_cast (card_fan_le e x.1).trans hx2
        exact mul_le_mul_of_nonneg_right this (by positivity)
    · -- a planted triangle: the fan lemma (1) with `𝓠 = ℋ³`
      have hc := c1_bound hUk hn le_rfl hz h le_rfl hH3ne he heU G (fun b hb => by
          obtain ⟨d, hd, rfl⟩ := hGmem b hb
          obtain ⟨-, hE, ⟨hT, hTS, -, -⟩, -⟩ := hD d hd
          exact ⟨hE, fan_mono hsub hT, hTS, (hH3S d hd).trans sdiff_subset,
            fun hT' => (mem_sdiff.1 (hH3S d hd hT')).2 (mem_singleton_self _)⟩)
      simp only [piLev_one, one_pow, mul_one] at hc
      have heq : ∀ b : Finset (Finset V) × Finset V,
          (b.1 \ {b.2}) \ H3 = b.1 \ insert b.2 H3 := fun b => by
        ext x; simp only [mem_sdiff, mem_insert, mem_singleton]; tauto
      rw [sum_congr rfl fun b _ => by rw [heq b]]
      refine hc.trans ?_
      have : (0 : ℝ) ≤ 2 ^ j * ((j : ℝ) + 1) ^ k * z := by positivity
      linarith
  calc ∑ d ∈ D, ∏ x ∈ mset (qEdges Q e d.1.1.2) d.1.1.2 d.1.2 d.2 \ H, piL U k 1 p x
      ≤ 2 ^ j * ∑ b ∈ G, ∏ x ∈ (b.1 \ {b.2}) \ H3, lam U k x := h1.trans h2
    _ ≤ 2 ^ j * (2 * (2 ^ j * ((j : ℝ) + 1) ^ k * z)) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ ≤ 2 ^ j * (2 * (2 ^ j * ((j : ℝ) + 1) ^ k * (y * p ^ ((vset Q).card + 1) * (U i').card))) := by
        gcongr
    _ = 2 * 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) * (U i').card := by
        rw [h4]; ring
    _ ≤ _ := by
        have h5 : 0 ≤ 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) * (U i').card := by
          positivity
        have hV0 : (0 : ℝ) ≤ (vset Q).card := Nat.cast_nonneg _
        nlinarith

/-- **Lemma 7.9** (Kwan–Sah–Sawhney–Simkin), with the repair of paper issue 19: let
`U₀ ⊇ ⋯ ⊇ U_k ⊇ U_{k+1}` be a vortex, `𝔉_j` `(y, z)`-well-spread with respect to `U₀ ⊇ ⋯ ⊇ U_k`
(`4 ≤ j`), `0 ≤ p ≤ 1`, `Q` a set of edges of `K_N[U_k]` with `|V(Q)| ≤ h`, and `i* ∈ {k, k+1}`.
With the weights `π_{T,1} = 1/N`, `π_{T,2} = p/|U_{lev T}|`, `π_e = p`: if
`z p^{−h−1}/|U_{i*}| ≤ y` then `κ(ℜ_{Q,i*,j}) = O(y p^{|V(Q)|+1} |U_{i*}|)`; explicitly
`κ ≤ |Q| (|V(Q)| + 2) 4^j (j+1)^k y p^{|V(Q)|+1} |U_{i*}|`. -/
theorem lemma_7_9 (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {i' : ℕ} (hi : k ≤ i')
    (hi' : i' ≤ k + 1) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {Q : Finset (Finset V)}
    (hQ : ∀ e ∈ Q, e.card = 2 ∧ e ⊆ U k) {hh : ℕ} (hVQ : (vset Q).card ≤ hh)
    (hyz : z ≤ y * p ^ (hh + 1) * (U i').card) :
    kappa (Rcfg U i' 𝔉 Q) (piL U k 1 p) ≤
      Q.card * ((vset Q).card + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y * p ^ ((vset Q).card + 1) *
        (U i').card := by
  refine kappa_le fun H => ?_
  unfold Rcfg
  rw [psi_count_fun']
  rw [← sum_fiberwise_of_maps_to (g := fun d => d.1.1.1) (t := Q) (fun d hd =>
    (mem_product.1 (mem_product.1 (mem_product.1 (mem_filter.1 hd).1).1).1).1)]
  refine (sum_le_sum (g := fun _ => ((vset Q).card + 2) * 4 ^ j * ((j : ℝ) + 1) ^ k * y *
    p ^ ((vset Q).card + 1) * (U i').card) fun e he => ?_).trans ?_
  · rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2]]
    refine rcfg_bound hU hn hi hi' hp0 hp1 hy hz h hj hVQ hyz (hQ e he).1 (hQ e he).2 H _
      fun d hd => ?_
    obtain ⟨hd1, hde⟩ := mem_filter.1 hd
    obtain ⟨hd2, ⟨hT, hTS, hA, hAne⟩, hH⟩ := mem_filter.1 hd1
    rw [hde] at hT hH
    exact ⟨hde, (mem_product.1 (mem_product.1 hd2).1).2, ⟨hT, hTS, hA, hAne⟩, hH⟩
  · rw [sum_const, nsmul_eq_mul]
    exact le_of_eq (by ring)

end KSSS.Sec7
