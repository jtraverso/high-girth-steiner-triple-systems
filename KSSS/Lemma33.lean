/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.PathCover
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Lemma 3.3 (Kwan–Sah–Sawhney–Simkin): `L ∪ ∧X` decomposes into short cycles

Let `ls = [c_0, c_1, …]` be a decomposition of the even graph `L` into cycles
(`even_cycle_decomp`). The cycle `c_j = v :: q` uses the augmenting paths of indices `2j, 2j + 1`
of the pairs `(v, x)`, `x ∈ q` (its fan, `fanOf`); every other pair of augmenting paths
`(u, v, 2c), (u, v, 2c + 1)` (`unusedSet`) is a `4`-cycle.

* `lemma_3_3` — if `L` has even degrees and `|L| ≤ K`, then `L ∪ ∧X` is the edge-disjoint union of
  cycles of lengths `3, 4, 5`, with at least as many `4`-cycles as `5`-cycles;
* `card_pathCover` — `|∧X| = 4 (m² - m) K`, and `card_liftY_union_pathCover`.
-/

@[expose] public section

namespace KSSS

open Finset

variable {X : Type*} [DecidableEq X] {K : ℕ}

/-- The fan of the cycle of index `c`. -/
def fanOf (ls : List (List X)) (c : Fin K) : List (List (PY X K)) :=
  match ls[c.val]? with
  | some (v :: q) => fan v (ev c) (od c) q
  | _ => []

/-- The graph covered by the fan of the cycle of index `c`. -/
def fanG (ls : List (List X)) (c : Fin K) : Finset (Finset (PY X K)) :=
  match ls[c.val]? with
  | some (v :: q) => liftY (cycEdges (v :: q)) ∪ q.toFinset.biUnion (fun x => sq v x c)
  | _ => ∅

/-- The pairs of augmenting paths used by the fans. -/
def usedSet (ls : List (List X)) : Finset ((X × X) × Fin K) :=
  (univ : Finset (Fin K)).biUnion (fun c => match ls[c.val]? with
    | some (v :: q) => q.toFinset.image (fun x => ((v, x), c))
    | _ => ∅)

/-- The remaining pairs of augmenting paths (each forms a `4`-cycle). -/
def unusedSet [Fintype X] (ls : List (List X)) : Finset ((X × X) × Fin K) :=
  ((univ : Finset X).offDiag ×ˢ univ) \ usedSet (K := K) ls

/-- The cycle decomposition of `L ∪ ∧X`. -/
noncomputable def cycList [Fintype X] (ls : List (List X)) : List (List (PY X K)) :=
  (univ : Finset (Fin K)).toList.flatMap (fanOf ls) ++
    (unusedSet (K := K) ls).toList.flatMap (fun t => [sqCyc t.1.1 t.1.2 t.2])

theorem mem_usedSet {ls : List (List X)} {t : (X × X) × Fin K} :
    t ∈ usedSet (K := K) ls ↔ ∃ q, ls[t.2.val]? = some (t.1.1 :: q) ∧ t.1.2 ∈ q := by
  constructor
  · intro h
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 h
    split at hc
    · next v q heq =>
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hc
      exact ⟨q, heq, List.mem_toFinset.1 hx⟩
    · simp at hc
  · rintro ⟨q, hq, hx⟩
    refine mem_biUnion.2 ⟨t.2, mem_univ _, ?_⟩
    simp only [hq]
    exact mem_image.2 ⟨t.1.2, List.mem_toFinset.2 hx, rfl⟩

theorem mem_fanG {ls : List (List X)} {c : Fin K} {e : Finset (PY X K)} :
    e ∈ fanG ls c ↔ ∃ v q, ls[c.val]? = some (v :: q) ∧
      (e ∈ liftY (cycEdges (v :: q)) ∨ ∃ x ∈ q, e ∈ sq v x c) := by
  constructor
  · intro h
    unfold fanG at h
    split at h
    · next v q heq =>
      refine ⟨v, q, heq, ?_⟩
      rcases mem_union.1 h with h | h
      · exact Or.inl h
      · obtain ⟨x, hx, he⟩ := mem_biUnion.1 h
        exact Or.inr ⟨x, List.mem_toFinset.1 hx, he⟩
    · simp at h
  · rintro ⟨v, q, hq, h⟩
    unfold fanG
    simp only [hq]
    rcases h with h | ⟨x, hx, he⟩
    · exact mem_union_left _ h
    · exact mem_union_right _ (mem_biUnion.2 ⟨x, List.mem_toFinset.2 hx, he⟩)

theorem pw_getElem? {α : Type*} {R : α → α → Prop} (hR : ∀ a b, R a b → R b a) {l : List α}
    (h : l.Pairwise R) {i j : ℕ} {a b : α} (hi : l[i]? = some a) (hj : l[j]? = some b)
    (hij : i ≠ j) : R a b := by
  obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.1 hi
  obtain ⟨hj', rfl⟩ := List.getElem?_eq_some_iff.1 hj
  rcases Nat.lt_or_gt_of_ne hij with h' | h'
  · exact List.pairwise_iff_getElem.1 h _ _ hi' hj' h'
  · exact hR _ _ (List.pairwise_iff_getElem.1 h _ _ hj' hi' h')

theorem fanG_decomp {ls : List (List X)} (hls : ∀ c ∈ ls, c.Nodup ∧ 3 ≤ c.length) (c : Fin K) :
    IsCycDecomp (fanG ls c) (fanOf ls c) := by
  rcases h : ls[c.val]? with _ | cyc
  · simp only [fanG, fanOf, h]; exact isCycDecomp_nil
  · obtain ⟨hnd, hlen⟩ := hls cyc (List.mem_of_getElem? h)
    match cyc, hnd, hlen, h with
    | [], _, hlen, _ => simp at hlen
    | [_], _, hlen, _ => simp at hlen
    | [_, _], _, hlen, _ => simp at hlen
    | v :: w :: d :: rest, hnd, _, h =>
      simp only [fanG, fanOf, h]
      exact fan_decomp (ev_ne_od c) hnd (List.cons_ne_nil _ _)

theorem fanG_disjoint {ls : List (List X)}
    (hpw : ls.Pairwise (fun c c' => Disjoint (cycEdges c) (cycEdges c'))) {c c' : Fin K}
    (hcc : c ≠ c') : Disjoint (fanG ls c) (fanG ls c') := by
  rw [disjoint_left]
  intro e h h'
  obtain ⟨v, q, hq, hv⟩ := mem_fanG.1 h
  obtain ⟨v', q', hq', hv'⟩ := mem_fanG.1 h'
  rcases hv with hv | ⟨x, -, hx⟩ <;> rcases hv' with hv' | ⟨x', -, hx'⟩
  · have hd := pw_getElem? (fun a b h => h.symm) hpw hq hq' (fun h => hcc (Fin.ext h))
    have hd' : Disjoint (liftY (cycEdges (v :: q)) : Finset (Finset (PY X K)))
        (liftY (cycEdges (v' :: q'))) := by
      simp only [liftY]; exact (disjoint_map _).2 hd
    exact disjoint_left.1 hd' hv hv'
  · exact pv_not_mem_liftY' hv hx'
  · exact pv_not_mem_liftY' hv' hx
  · exact hcc (sq_eq_of_mem hx hx').2.2

variable [Fintype X]

theorem cycList_decomp {L : Finset (Finset X)} {ls : List (List X)} (hls : IsCycDecomp L ls)
    (hK : ls.length ≤ K) : IsCycDecomp (liftY L ∪ pathCover X K) (cycList ls) := by
  have h1 : IsCycDecomp ((univ : Finset (Fin K)).biUnion (fanG ls))
      ((univ : Finset (Fin K)).toList.flatMap (fanOf ls)) :=
    IsCycDecomp.finset _ _ _ (fun c _ => fanG_decomp hls.1 c)
      (fun c _ c' _ hcc => fanG_disjoint hls.2.1 hcc)
  have hoff : ∀ t ∈ unusedSet (K := K) ls, t.1.1 ≠ t.1.2 := by
    intro t ht
    simp only [unusedSet, mem_sdiff, mem_product, mem_offDiag] at ht
    exact ht.1.1.2.2
  have h2 : IsCycDecomp ((unusedSet (K := K) ls).biUnion (fun t => sq t.1.1 t.1.2 t.2))
      ((unusedSet (K := K) ls).toList.flatMap (fun t => [sqCyc t.1.1 t.1.2 t.2])) := by
    refine IsCycDecomp.finset _ _ _ (fun t ht => ?_) (fun t _ t' _ htt => ?_)
    · rw [← cycEdges_sqCyc]
      exact isCycDecomp_single (sqCyc_nodup (hoff t ht) _) (by simp [sqCyc])
    · rw [disjoint_left]
      intro e he he'
      obtain ⟨a, b, c⟩ := sq_eq_of_mem he he'
      exact htt (Prod.ext (Prod.ext a b) c)
  have h3 := h1.append h2 (by
    rw [disjoint_left]
    intro e he he'
    obtain ⟨c, -, hc⟩ := mem_biUnion.1 he
    obtain ⟨t, ht, ht'⟩ := mem_biUnion.1 he'
    obtain ⟨v, q, hq, hv⟩ := mem_fanG.1 hc
    rcases hv with hv | ⟨x, hx, hx'⟩
    · exact pv_not_mem_liftY' hv ht'
    · obtain ⟨a, b, c'⟩ := sq_eq_of_mem hx' ht'
      have : t ∈ usedSet (K := K) ls := mem_usedSet.2 ⟨q, by rw [← c', ← a]; exact hq, b ▸ hx⟩
      exact (mem_sdiff.1 ht).2 this)
  refine h3.congr ?_
  ext e
  simp only [mem_union]
  constructor
  · rintro (he | he)
    · obtain ⟨c, -, hc⟩ := mem_biUnion.1 he
      obtain ⟨v, q, hq, hv⟩ := mem_fanG.1 hc
      have hm := List.mem_of_getElem? hq
      rcases hv with hv | ⟨x, hx, hx'⟩
      · exact Or.inl (liftY_mono (hls.subset hm) hv)
      · right
        have hvx : v ≠ x := fun h => (List.nodup_cons.1 (hls.1 _ hm).1).1 (h ▸ hx)
        exact mem_biUnion.2 ⟨((v, x), c), by simp [mem_offDiag, hvx], hx'⟩
    · obtain ⟨t, ht, ht'⟩ := mem_biUnion.1 he
      exact Or.inr (mem_biUnion.2 ⟨t, (mem_sdiff.1 ht).1, ht'⟩)
  · rintro (he | he)
    · left
      obtain ⟨e₀, he₀, rfl⟩ := mem_liftY.1 he
      rw [← hls.2.2] at he₀
      obtain ⟨cyc, hcyc, he₀⟩ := mem_biUnion.1 he₀
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 (List.mem_toFinset.1 hcyc)
      have hil : i < K := lt_of_lt_of_le (List.getElem?_eq_some_iff.1 hi).1 hK
      refine mem_biUnion.2 ⟨⟨i, hil⟩, mem_univ _, ?_⟩
      match cyc, hi, he₀ with
      | [], _, he₀ => simp [cycEdges] at he₀
      | v :: q, hi, he₀ =>
        exact mem_fanG.2 ⟨v, q, hi, Or.inl (mem_liftY.2 ⟨e₀, he₀, rfl⟩)⟩
    · obtain ⟨t, ht, ht'⟩ := mem_biUnion.1 he
      by_cases hu : t ∈ usedSet (K := K) ls
      · left
        obtain ⟨q, hq, hx⟩ := mem_usedSet.1 hu
        exact mem_biUnion.2 ⟨t.2, mem_univ _, mem_fanG.2 ⟨t.1.1, q, hq, Or.inr ⟨t.1.2, hx, ht'⟩⟩⟩
      · right
        exact mem_biUnion.2 ⟨t, mem_sdiff.2 ⟨ht, hu⟩, ht'⟩

omit [Fintype X] in
theorem sum_range_getD_length (ls : List (List X)) :
    ∀ n, ls.length ≤ n → ∑ i ∈ range n, (ls[i]?.getD []).length = (ls.map List.length).sum := by
  induction ls with
  | nil => intro n _; simp
  | cons a ls ih =>
    intro n hn
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at hn; omega⟩
    rw [sum_range_succ']
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      List.map_cons, List.sum_cons]
    rw [ih n (by simpa using hn)]
    omega

omit [Fintype X] in
theorem length_le_sum (ls : List (List X)) (h : ∀ c ∈ ls, 1 ≤ c.length) :
    ls.length ≤ (ls.map List.length).sum := by
  induction ls with
  | nil => simp
  | cons a ls ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have := h a List.mem_cons_self
    have := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    omega

theorem card_L_le {L : Finset (Finset X)} (hL : IsGraph L) :
    2 * L.card ≤ Fintype.card X * Fintype.card X - Fintype.card X := by
  have h1 : L ⊆ (univ : Finset X).powersetCard 2 := fun e he =>
    mem_powersetCard.2 ⟨subset_univ _, hL e he⟩
  have h2 := card_le_card h1
  rw [card_powersetCard, card_univ, Nat.choose_two_right] at h2
  have h3 := Nat.mul_div_le (Fintype.card X * (Fintype.card X - 1)) 2
  have h4 : Fintype.card X * (Fintype.card X - 1) = Fintype.card X * Fintype.card X -
      Fintype.card X := Nat.mul_sub_one _ _
  omega

/-- **Lemma 3.3.** If `L` has even degrees and `|L| ≤ K`, then `L ∪ ∧X` decomposes into cycles of
lengths `3, 4, 5`, with at least as many cycles of length `4` as of length `5`. -/
theorem lemma_3_3 {L : Finset (Finset X)} (hL : IsGraph L) (hev : ∀ v, Even (gdeg L v))
    (hK : L.card ≤ K) :
    ∃ cs : List (List (PY X K)), IsCycDecomp (liftY L ∪ pathCover X K) cs ∧
      (∀ c ∈ cs, c.length = 3 ∨ c.length = 4 ∨ c.length = 5) ∧
      cs.countP (fun c => c.length = 5) ≤ cs.countP (fun c => c.length = 4) := by
  obtain ⟨ls, hls1, hls2, hls3⟩ := even_cycle_decomp L hL hev
  have hls : IsCycDecomp L ls := ⟨hls1, hls2, hls3⟩
  have hsum := hls.card_eq
  have hlen : ls.length ≤ K := by
    have := length_le_sum ls (fun c hc => by have := (hls1 c hc).2; omega)
    omega
  refine ⟨cycList ls, cycList_decomp hls hlen, ?_, ?_⟩
  · intro c hc
    simp only [cycList, List.mem_append, List.mem_flatMap, mem_toList, List.mem_singleton] at hc
    rcases hc with ⟨i, -, hi⟩ | ⟨t, -, rfl⟩
    · unfold fanOf at hi
      split at hi
      · rcases fan_lengths _ _ _ _ c hi with h | h <;> simp [h]
      · simp at hi
    · simp [sqCyc]
  · -- counting
    have hfan5 : ∀ i : Fin K, (fanOf ls i).countP (fun c => c.length = 5) ≤
        (ls[i.val]?.getD []).length := by
      intro i
      unfold fanOf
      split
      · next v q heq =>
        rw [heq]
        have := fan_count5 v (ev i) (od i) q
        simp only [Option.getD_some, List.length_cons]
        omega
      · simp
    have hfan4 : ∀ i : Fin K, (fanOf ls i).countP (fun c => c.length = 4) = 0 := by
      intro i
      unfold fanOf
      split
      · rw [List.countP_eq_zero]
        intro c hc
        rcases fan_lengths _ _ _ _ c hc with h | h <;> simp [h]
      · simp
    have hsumK : ∑ i : Fin K, (ls[i.val]?.getD []).length = L.card := by
      rw [Fin.sum_univ_eq_sum_range (fun i => (ls[i]?.getD []).length),
        sum_range_getD_length ls K hlen, hsum]
    -- the number of used pairs of paths
    have hused : (usedSet (K := K) ls).card ≤ L.card := by
      rw [← hsumK]
      refine (card_biUnion_le).trans (sum_le_sum fun i _ => ?_)
      split
      · next v q heq =>
        rw [heq]
        refine (card_image_le).trans ((List.toFinset_card_le _).trans ?_)
        simp
      · simp
    have hunused : (unusedSet (K := K) ls).card + L.card ≥
        (Fintype.card X * Fintype.card X - Fintype.card X) * K := by
      have := le_card_sdiff (usedSet (K := K) ls) ((univ : Finset X).offDiag ×ˢ (univ : Finset (Fin K)))
      rw [card_product, offDiag_card, card_univ, card_univ, Fintype.card_fin] at this
      simp only [unusedSet]
      omega
    have h2L := card_L_le hL
    simp only [cycList, List.countP_append, List.countP_flatMap, Function.comp_def,
      sum_map_toList]
    rw [sum_congr rfl (fun i _ => hfan4 i)]
    have h5sq : ∀ t ∈ unusedSet (K := K) ls,
        [sqCyc t.1.1 t.1.2 t.2].countP (fun c => c.length = 5) = 0 := by
      intro t _; simp [sqCyc]
    have h4sq : ∀ t ∈ unusedSet (K := K) ls,
        [sqCyc t.1.1 t.1.2 t.2].countP (fun c => c.length = 4) = 1 := by
      intro t _; simp [sqCyc]
    rw [sum_congr rfl h5sq, sum_congr rfl h4sq]
    have h5 := sum_le_sum (fun i (_ : i ∈ (univ : Finset (Fin K))) => hfan5 i)
    rw [hsumK] at h5
    simp only [sum_const_zero, sum_const, smul_eq_mul, mul_one, zero_add, add_zero]
    rcases Nat.eq_zero_or_pos K with hK0 | hK0
    · subst hK0
      have : L.card = 0 := by omega
      omega
    · have : Fintype.card X * Fintype.card X - Fintype.card X ≤
          (Fintype.card X * Fintype.card X - Fintype.card X) * K := Nat.le_mul_of_pos_right _ hK0
      omega

/-- `|∧X| = 4 (m² - m) K`. -/
theorem card_pathCover :
    (pathCover X K).card = 4 * ((Fintype.card X * Fintype.card X - Fintype.card X) * K) := by
  rw [pathCover, card_biUnion]
  · rw [sum_congr rfl (fun t ht => by
      have hne : t.1.1 ≠ t.1.2 := (mem_offDiag.1 (mem_product.1 ht).1).2.2
      rw [← cycEdges_sqCyc, card_cycEdges (sqCyc_nodup hne _) (by simp [sqCyc])])]
    simp [sqCyc, card_product, offDiag_card, mul_comm]
  · intro t _ t' _ htt
    rw [Function.onFun, disjoint_left]
    intro e he he'
    obtain ⟨a, b, c⟩ := sq_eq_of_mem he he'
    exact htt (Prod.ext (Prod.ext a b) c)

theorem card_liftY_union_pathCover (L : Finset (Finset X)) :
    (liftY L ∪ pathCover X K).card =
      L.card + 4 * ((Fintype.card X * Fintype.card X - Fintype.card X) * K) := by
  rw [card_union_of_disjoint, card_pathCover, liftY, card_map]
  rw [disjoint_left]
  intro e he he'
  obtain ⟨t, -, ht⟩ := mem_biUnion.1 he'
  exact pv_not_mem_liftY' he ht

end KSSS
