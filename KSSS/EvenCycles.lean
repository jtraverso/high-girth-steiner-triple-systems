/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Decomp
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.List.Infix
public import Mathlib.Algebra.Group.Nat.Even

/-!
# Even graphs decompose into cycles (Veblen)

The first step of the proof of Lemma 3.3 (Kwan–Sah–Sawhney–Simkin): a graph all of whose degrees
are even is an edge-disjoint union of cycles (the paper obtains them from Euler tours).

A path is a duplicate-free vertex list `p` with `pathEdges p ⊆ L`; a cycle is a duplicate-free
list `c` of length at least `3`, with edge set `cycEdges c` (consecutive pairs and the closing pair
`{last, first}`).

* `gdeg_cycEdges` — every vertex of a cycle has degree `2` in it, every other vertex degree `0`;
* `exists_cycle` — a nonempty even graph contains a cycle (longest path argument);
* `even_cycle_decomp` — an even graph is the edge-disjoint union of the edge sets of a list of
  cycles.
-/

@[expose] public section

namespace KSSS

open Finset

variable {X : Type*} [DecidableEq X]

/-- Edges of the path through the list. -/
def pathEdges : List X → Finset (Finset X)
  | a :: b :: l => insert {a, b} (pathEdges (b :: l))
  | _ => ∅

/-- Edges of the cycle through the list (consecutive pairs and the closing pair). -/
def cycEdges : List X → Finset (Finset X)
  | [] => ∅
  | a :: l => insert {(a :: l).getLast (List.cons_ne_nil a l), a} (pathEdges (a :: l))

/-- Degree of a vertex in a graph. -/
def gdeg (L : Finset (Finset X)) (v : X) : ℕ := (L.filter (fun e => v ∈ e)).card

theorem pathEdges_subset_list {p : List X} {e : Finset X} (he : e ∈ pathEdges p) :
    ∀ v ∈ e, v ∈ p := by
  induction p with
  | nil => simp [pathEdges] at he
  | cons a l ih =>
    match l, ih, he with
    | [], _, he => simp [pathEdges] at he
    | b :: l', ih, he =>
      simp only [pathEdges, mem_insert] at he
      rcases he with rfl | he
      · intro v hv; simp only [mem_insert, mem_singleton] at hv; rcases hv with rfl | rfl <;> simp
      · intro v hv; exact List.mem_cons_of_mem _ (ih he v hv)

theorem pathEdges_append_subset (q r : List X) : pathEdges q ⊆ pathEdges (q ++ r) := by
  induction q with
  | nil => simp [pathEdges]
  | cons a l ih =>
    match l, ih with
    | [], _ => simp [pathEdges]
    | b :: l', ih =>
      simp only [List.cons_append, pathEdges]
      exact insert_subset_insert _ ih

theorem gdeg_insert {E : Finset (Finset X)} {e : Finset X} (he : e ∉ E) (v : X) :
    gdeg (insert e E) v = gdeg E v + if v ∈ e then 1 else 0 := by
  unfold gdeg
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.1 h').1)]
  · rfl

/-- Degrees in a path: `deg + [v = first] + [v = last] = 2 [v ∈ p]`. -/
theorem gdeg_pathEdges (a : X) (l : List X) (hnd : (a :: l).Nodup) (v : X) :
    gdeg (pathEdges (a :: l)) v + (if v = a then 1 else 0) +
      (if v = (a :: l).getLast (List.cons_ne_nil a l) then 1 else 0) =
      if v ∈ a :: l then 2 else 0 := by
  induction l generalizing a with
  | nil =>
    by_cases h : v = a <;> simp [h, pathEdges, gdeg]
  | cons b l ih =>
    have hab : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    have hnd' : (b :: l).Nodup := (List.nodup_cons.1 hnd).2
    have hnot : ({a, b} : Finset X) ∉ pathEdges (b :: l) := fun h =>
      hab (pathEdges_subset_list h a (by simp))
    have h := ih b hnd'
    simp only [pathEdges]
    rw [gdeg_insert hnot, List.getLast_cons (List.cons_ne_nil b l)]
    have hab' : a ≠ b := fun h => hab (h ▸ List.mem_cons_self)
    by_cases hva : v = a
    · subst hva
      have h1 : v ∉ b :: l := hab
      have h2 : v ≠ (b :: l).getLast (List.cons_ne_nil b l) := fun h =>
        h1 (h ▸ List.getLast_mem _)
      rw [if_neg h1, if_neg hab', if_neg h2] at h
      simp only [mem_insert, mem_singleton, true_or, if_true, if_neg h2, List.mem_cons, true_or]
      omega
    · have hmem : v ∈ a :: b :: l ↔ v ∈ b :: l := by simp [hva]
      simp only [mem_insert, mem_singleton, hva, false_or, if_false]
      rw [if_congr hmem rfl rfl]
      by_cases hvb : v = b
      · rw [if_pos hvb] at h ⊢; omega
      · rw [if_neg hvb] at h ⊢; omega

/-- Every vertex of a cycle has degree `2` in its edge set; other vertices have degree `0`. -/
theorem gdeg_cycEdges {c : List X} (hnd : c.Nodup) (hlen : 3 ≤ c.length) (v : X) :
    gdeg (cycEdges c) v = if v ∈ c then 2 else 0 := by
  match c, hnd, hlen with
  | [], _, hlen => simp at hlen
  | a :: l, hnd, hlen =>
    have hl : l ≠ [] := by rintro rfl; simp at hlen
    have h := gdeg_pathEdges a l hnd v
    set z := (a :: l).getLast (List.cons_ne_nil a l) with hz
    have hza : z ≠ a := by
      intro h
      have hz' : z = l.getLast hl := List.getLast_cons hl
      have : a ∈ l := by rw [← h, hz']; exact List.getLast_mem _
      exact (List.nodup_cons.1 hnd).1 this
    have hnot : ({z, a} : Finset X) ∉ pathEdges (a :: l) := by
      match l, hl, hnd, hlen, hz with
      | [], hl, _, _, _ => exact absurd rfl hl
      | b :: l', _, hnd, hlen, hz =>
        simp only [pathEdges, mem_insert]
        rintro (h | h)
        · -- `{z, a} = {a, b}` forces `z = b`, so the list has length `2`
          have hab : a ≠ b := fun h' => (List.nodup_cons.1 hnd).1 (h' ▸ List.mem_cons_self)
          have hzb : z = b := by
            have : z ∈ ({a, b} : Finset X) := h ▸ mem_insert_self z {a}
            simp only [mem_insert, mem_singleton] at this
            exact this.resolve_left hza
          have hnd' : (b :: l').Nodup := (List.nodup_cons.1 hnd).2
          have hl' : l' = [] := by
            by_contra hne
            have hz2 : z = l'.getLast hne := by
              rw [hz, List.getLast_cons (List.cons_ne_nil b l'), List.getLast_cons hne]
            have : b ∈ l' := by rw [← hzb, hz2]; exact List.getLast_mem _
            exact (List.nodup_cons.1 hnd').1 this
          subst hl'
          simp at hlen
        · exact (List.nodup_cons.1 hnd).1 (pathEdges_subset_list h a (by simp))
    simp only [cycEdges]
    rw [gdeg_insert hnot]
    simp only [mem_insert, mem_singleton]
    by_cases hva : v = a
    · subst hva
      rw [if_pos rfl, if_neg (Ne.symm hza)] at h
      rw [if_pos (Or.inr rfl)]
      omega
    · by_cases hvz : v = z
      · rw [if_neg hva, if_pos hvz] at h
        rw [if_pos (Or.inl hvz)]
        omega
      · rw [if_neg hva, if_neg hvz] at h
        rw [if_neg (by tauto)]
        omega

theorem cycEdges_nonempty {c : List X} (hlen : 3 ≤ c.length) : (cycEdges c).Nonempty := by
  match c, hlen with
  | [], hlen => simp at hlen
  | a :: l, _ => exact ⟨_, mem_insert_self _ _⟩

theorem gdeg_le_of_subset {E L : Finset (Finset X)} (h : E ⊆ L) (v : X) : gdeg E v ≤ gdeg L v :=
  card_le_card (filter_subset_filter _ h)

theorem gdeg_sdiff {E L : Finset (Finset X)} (h : E ⊆ L) (v : X) :
    gdeg (L \ E) v + gdeg E v = gdeg L v := by
  unfold gdeg
  have hf : (L \ E).filter (fun e => v ∈ e) = L.filter (fun e => v ∈ e) \ E.filter (fun e => v ∈ e) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  rw [hf, card_sdiff_of_subset (filter_subset_filter _ h),
    Nat.sub_add_cancel (card_le_card (filter_subset_filter _ h))]

variable [Fintype X]

/-- A nonempty graph with all degrees even contains a cycle. -/
theorem exists_cycle {L : Finset (Finset X)} (hL : IsGraph L) (hev : ∀ v, Even (gdeg L v))
    (hne : L.Nonempty) : ∃ c : List X, c.Nodup ∧ 3 ≤ c.length ∧ cycEdges c ⊆ L := by
  classical
  -- paths of every length
  let P : ℕ → Prop := fun n => ∃ p : List X, p.Nodup ∧ pathEdges p ⊆ L ∧ p.length = n
  obtain ⟨e₀, he₀⟩ := hne
  obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 (hL _ he₀)
  have hP2 : P 2 := ⟨[u, w], by simp [huw], by simp [pathEdges, he₀], rfl⟩
  have hbound : ∀ n, P n → n ≤ Fintype.card X := by
    rintro n ⟨p, hnd, -, rfl⟩
    exact hnd.length_le_card
  set N := Nat.findGreatest P (Fintype.card X) with hN
  have hPN : P N := Nat.findGreatest_spec (hbound 2 hP2) hP2
  have hmax : ∀ p : List X, p.Nodup → pathEdges p ⊆ L → p.length ≤ N := fun p hnd hp =>
    Nat.le_findGreatest (hbound _ ⟨p, hnd, hp, rfl⟩) ⟨p, hnd, hp, rfl⟩
  obtain ⟨p, hnd, hpL, hpN⟩ := hPN
  have hN2 : 2 ≤ N := Nat.le_findGreatest (hbound 2 hP2) hP2
  match p, hnd, hpL, hpN with
  | [], _, _, hpN => exact absurd hpN (by simp only [List.length_nil]; omega)
  | [_], _, _, hpN => exact absurd hpN (by simp only [List.length_singleton]; omega)
  | a :: b :: rest, hnd, hpL, hpN =>
    have hab : a ≠ b := fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self)
    have heab : ({a, b} : Finset X) ∈ L := hpL (by simp [pathEdges])
    -- `a` has a second edge
    have hdeg : 2 ≤ gdeg L a := by
      have h1 : 1 ≤ gdeg L a := card_pos.2 ⟨_, mem_filter.2 ⟨heab, by simp⟩⟩
      obtain ⟨k, hk⟩ := hev a
      omega
    obtain ⟨e, he, hne'⟩ : ∃ e ∈ L.filter (fun e => a ∈ e), e ≠ {a, b} := by
      by_contra hall
      push Not at hall
      have : L.filter (fun e => a ∈ e) ⊆ {{a, b}} := fun e he => mem_singleton.2 (hall e he)
      have := card_le_card this
      unfold gdeg at hdeg
      rw [card_singleton] at this
      omega
    rw [mem_filter] at he
    obtain ⟨y, z, hyz, rfl⟩ := card_eq_two.1 (hL _ he.1)
    -- the other endpoint `x`
    obtain ⟨x, hxa, hex⟩ : ∃ x, x ≠ a ∧ ({y, z} : Finset X) = {a, x} := by
      simp only [mem_insert, mem_singleton] at he
      rcases he.2 with rfl | rfl
      · exact ⟨z, hyz.symm, rfl⟩
      · exact ⟨y, hyz, pair_comm _ _⟩
    rw [hex] at he hne'
    have hxb : x ≠ b := by rintro rfl; exact hne' rfl
    by_cases hxp : x ∈ a :: b :: rest
    · -- close a cycle at `x`
      have hxr : x ∈ b :: rest := (List.mem_cons.1 hxp).resolve_left hxa
      have hxr' : x ∈ rest := (List.mem_cons.1 hxr).resolve_left hxb
      obtain ⟨s, t, hst⟩ := List.append_of_mem hxr'
      refine ⟨a :: b :: (s ++ [x]), ?_, by simp, ?_⟩
      · have hpre : (a :: b :: (s ++ [x])) <+: a :: b :: rest := by
          rw [hst]
          exact ⟨t, by simp⟩
        exact hnd.sublist hpre.sublist
      · have hsub : pathEdges (a :: b :: (s ++ [x])) ⊆ pathEdges (a :: b :: rest) := by
          have := pathEdges_append_subset (a :: b :: (s ++ [x])) t
          rw [hst]
          simpa using this
        simp only [cycEdges]
        refine insert_subset ?_ (hsub.trans hpL)
        rw [List.getLast_cons (List.cons_ne_nil _ _), List.getLast_cons (by simp),
          List.getLast_append_singleton, pair_comm]
        exact he.1
    · -- extend the path at `x`: contradiction with maximality
      exfalso
      have hnd' : (x :: a :: b :: rest).Nodup := List.nodup_cons.2 ⟨hxp, hnd⟩
      have hp' : pathEdges (x :: a :: b :: rest) ⊆ L := by
        simp only [pathEdges] at hpL ⊢
        refine insert_subset ?_ hpL
        rw [pair_comm]; exact he.1
      have := hmax _ hnd' hp'
      simp only [List.length_cons] at this hpN
      omega

/-- **Even graphs are unions of edge-disjoint cycles.** -/
theorem even_cycle_decomp (L : Finset (Finset X)) (hL : IsGraph L) (hev : ∀ v, Even (gdeg L v)) :
    ∃ cs : List (List X), (∀ c ∈ cs, c.Nodup ∧ 3 ≤ c.length) ∧
      cs.Pairwise (fun c c' => Disjoint (cycEdges c) (cycEdges c')) ∧
      cs.toFinset.biUnion cycEdges = L := by
  classical
  induction h : L.card using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    rcases L.eq_empty_or_nonempty with rfl | hne
    · exact ⟨[], by simp, List.Pairwise.nil, by simp⟩
    obtain ⟨c, hnd, hlen, hcL⟩ := exists_cycle hL hev hne
    set L' := L \ cycEdges c with hL'
    have hlt : L'.card < n := by
      rw [← h, hL']
      exact card_lt_card (sdiff_ssubset hcL (cycEdges_nonempty hlen))
    have hL'g : IsGraph L' := fun e he => hL e (mem_sdiff.1 he).1
    have hev' : ∀ v, Even (gdeg L' v) := by
      intro v
      have h1 := gdeg_sdiff hcL v
      rw [gdeg_cycEdges hnd hlen] at h1
      have h2 := hev v
      rw [← h1] at h2
      split_ifs at h2
      · exact (Nat.even_add.1 h2).2 (by decide)
      · simpa using h2
    obtain ⟨cs, hcs, hpw, hU⟩ := ih _ hlt L' hL'g hev' rfl
    refine ⟨c :: cs, ?_, ?_, ?_⟩
    · intro c' hc'
      rcases List.mem_cons.1 hc' with rfl | hc'
      · exact ⟨hnd, hlen⟩
      · exact hcs c' hc'
    · refine List.Pairwise.cons (fun c' hc' => ?_) hpw
      have : cycEdges c' ⊆ L' := by
        rw [← hU]; exact subset_biUnion_of_mem _ (List.mem_toFinset.2 hc')
      exact disjoint_of_subset_right this (by rw [hL']; exact disjoint_sdiff)
    · rw [List.toFinset_cons, biUnion_insert, hU, hL', union_sdiff_of_subset hcL]

end KSSS
