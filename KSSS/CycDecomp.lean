/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.EvenCycles

/-!
# Decompositions of graphs into edge-disjoint cycles

`IsCycDecomp G cs`: the list `cs` of cycles (duplicate-free vertex lists of length `≥ 3`) has
pairwise edge-disjoint edge sets whose union is `G`. Gluing (`append`, `flatMap`), the number of
edges of a cycle (`card_cycEdges`), transport along injections (`cycEdges_map`), and the edge
count of a decomposition (`IsCycDecomp.card_eq`).
-/

@[expose] public section

namespace KSSS

open Finset

variable {Y : Type*} [DecidableEq Y]

/-- `cs` decomposes the graph `G` into edge-disjoint cycles. -/
def IsCycDecomp (G : Finset (Finset Y)) (cs : List (List Y)) : Prop :=
  (∀ c ∈ cs, c.Nodup ∧ 3 ≤ c.length) ∧
    cs.Pairwise (fun c c' => Disjoint (cycEdges c) (cycEdges c')) ∧
    cs.toFinset.biUnion cycEdges = G

theorem IsCycDecomp.subset {G : Finset (Finset Y)} {cs : List (List Y)} (h : IsCycDecomp G cs)
    {c : List Y} (hc : c ∈ cs) : cycEdges c ⊆ G := by
  rw [← h.2.2]; exact subset_biUnion_of_mem _ (List.mem_toFinset.2 hc)

theorem isCycDecomp_nil : IsCycDecomp (∅ : Finset (Finset Y)) [] :=
  ⟨by simp, List.Pairwise.nil, by simp⟩

theorem isCycDecomp_single {c : List Y} (hnd : c.Nodup) (hl : 3 ≤ c.length) :
    IsCycDecomp (cycEdges c) [c] :=
  ⟨by simp [hnd, hl], List.pairwise_singleton _ _, by simp⟩

theorem IsCycDecomp.append {G G' : Finset (Finset Y)} {cs cs' : List (List Y)}
    (h : IsCycDecomp G cs) (h' : IsCycDecomp G' cs') (hd : Disjoint G G') :
    IsCycDecomp (G ∪ G') (cs ++ cs') := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact h.1 c hc
    · exact h'.1 c hc
  · rw [List.pairwise_append]
    exact ⟨h.2.1, h'.2.1, fun c hc c' hc' =>
      disjoint_of_subset_left (h.subset hc) (disjoint_of_subset_right (h'.subset hc') hd)⟩
  · rw [List.toFinset_append, union_biUnion, h.2.2, h'.2.2]

theorem IsCycDecomp.cons {G : Finset (Finset Y)} {cs : List (List Y)} {c : List Y}
    (hnd : c.Nodup) (hl : 3 ≤ c.length) (h : IsCycDecomp G cs) (hd : Disjoint (cycEdges c) G) :
    IsCycDecomp (cycEdges c ∪ G) (c :: cs) :=
  (isCycDecomp_single hnd hl).append h hd

theorem IsCycDecomp.congr {G G' : Finset (Finset Y)} {cs : List (List Y)} (h : IsCycDecomp G cs)
    (hG : G = G') : IsCycDecomp G' cs := hG ▸ h

theorem IsCycDecomp.flatMap {ι : Type*} [DecidableEq ι] (l : List ι) (hnd : l.Nodup)
    (G : ι → Finset (Finset Y)) (cs : ι → List (List Y)) (h : ∀ i ∈ l, IsCycDecomp (G i) (cs i))
    (hd : ∀ i ∈ l, ∀ j ∈ l, i ≠ j → Disjoint (G i) (G j)) :
    IsCycDecomp (l.toFinset.biUnion G) (l.flatMap cs) := by
  induction l with
  | nil => simpa using (isCycDecomp_nil : IsCycDecomp (∅ : Finset (Finset Y)) [])
  | cons a l ih =>
    rw [List.flatMap_cons, List.toFinset_cons, biUnion_insert]
    have hnd' := List.nodup_cons.1 hnd
    refine (h a List.mem_cons_self).append (ih hnd'.2 (fun i hi => h i (List.mem_cons_of_mem _ hi))
      (fun i hi j hj hij => hd i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj) hij)) ?_
    rw [disjoint_biUnion_right]
    intro i hi
    have hi' := List.mem_toFinset.1 hi
    exact hd a List.mem_cons_self i (List.mem_cons_of_mem _ hi')
      (fun h' => hnd'.1 (h' ▸ hi'))

/-- Decompositions indexed by a finset. -/
theorem IsCycDecomp.finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (G : ι → Finset (Finset Y)) (cs : ι → List (List Y)) (h : ∀ i ∈ s, IsCycDecomp (G i) (cs i))
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (G i) (G j)) :
    IsCycDecomp (s.biUnion G) (s.toList.flatMap cs) := by
  have := IsCycDecomp.flatMap s.toList s.nodup_toList G cs (fun i hi => h i (mem_toList.1 hi))
    (fun i hi j hj hij => hd i (mem_toList.1 hi) j (mem_toList.1 hj) hij)
  rwa [toList_toFinset] at this

/-! ### Counting edges -/

theorem card_pathEdges : ∀ l : List Y, l.Nodup → (pathEdges l).card = l.length - 1
  | [], _ => by simp [pathEdges]
  | [_], _ => by simp [pathEdges]
  | a :: b :: l, hnd => by
    have ha : a ∉ b :: l := (List.nodup_cons.1 hnd).1
    rw [pathEdges, card_insert_of_notMem (fun h => ha (pathEdges_subset_list h a (by simp))),
      card_pathEdges (b :: l) (List.nodup_cons.1 hnd).2]
    simp

/-- A cycle with `ℓ` vertices has `ℓ` edges. -/
theorem card_cycEdges {c : List Y} (hnd : c.Nodup) (hlen : 3 ≤ c.length) :
    (cycEdges c).card = c.length := by
  match c, hnd, hlen with
  | [], _, h => simp at h
  | [_], _, h => simp at h
  | [_, _], _, h => simp at h
  | a :: b :: d :: l, hnd, _ =>
    have hz : (a :: b :: d :: l).getLast (List.cons_ne_nil _ _) = (d :: l).getLast
        (List.cons_ne_nil _ _) := by
      rw [List.getLast_cons_cons, List.getLast_cons_cons]
    have ha : a ∉ b :: d :: l := (List.nodup_cons.1 hnd).1
    have hb : b ∉ d :: l := (List.nodup_cons.1 (List.nodup_cons.1 hnd).2).1
    have hzl : (d :: l).getLast (List.cons_ne_nil _ _) ∈ d :: l := List.getLast_mem _
    rw [cycEdges, hz, card_insert_of_notMem, card_pathEdges _ hnd]
    · simp
    · intro h
      rw [pathEdges, mem_insert] at h
      rcases h with h | h
      · have : (d :: l).getLast (List.cons_ne_nil _ _) ∈ ({a, b} : Finset Y) :=
          h ▸ mem_insert_self _ _
        simp only [mem_insert, mem_singleton] at this
        rcases this with h1 | h1
        · exact ha (List.mem_cons_of_mem _ (h1 ▸ hzl))
        · exact hb (h1 ▸ hzl)
      · exact ha (pathEdges_subset_list h a (by simp))

theorem IsCycDecomp.card_eq {G : Finset (Finset Y)} {cs : List (List Y)} (h : IsCycDecomp G cs) :
    G.card = (cs.map List.length).sum := by
  obtain ⟨h1, h2, h3⟩ := h
  subst h3
  induction cs with
  | nil => simp
  | cons c cs ih =>
    have hc := h1 c List.mem_cons_self
    have h1' : ∀ c ∈ cs, c.Nodup ∧ 3 ≤ c.length := fun c' hc' => h1 c' (List.mem_cons_of_mem _ hc')
    have h2' := (List.pairwise_cons.1 h2)
    have hnot : c ∉ cs := by
      intro hm
      have := h2'.1 c hm
      rw [disjoint_self_iff_empty] at this
      have hne := cycEdges_nonempty hc.2
      rw [this] at hne
      exact not_nonempty_empty hne
    rw [List.toFinset_cons, biUnion_insert, card_union_of_disjoint, ih h1' h2'.2,
      card_cycEdges hc.1 hc.2]
    · simp
    · rw [disjoint_biUnion_right]
      intro c' hc'
      exact h2'.1 c' (List.mem_toFinset.1 hc')

/-! ### Transport -/

variable {W : Type*} [DecidableEq W]

theorem pathEdges_map (f : Y ↪ W) : ∀ l : List Y,
    pathEdges (l.map f) = (pathEdges l).map (mapEmbedding f).toEmbedding
  | [] => by simp [pathEdges]
  | [_] => by simp [pathEdges]
  | a :: b :: l => by
    have ih := pathEdges_map f (b :: l)
    simp only [List.map_cons] at ih ⊢
    rw [pathEdges, ih, pathEdges, map_insert]
    congr 1
    simp [mapEmbedding_apply]

theorem cycEdges_map (f : Y ↪ W) (l : List Y) :
    cycEdges (l.map f) = (cycEdges l).map (mapEmbedding f).toEmbedding := by
  match l with
  | [] => simp [cycEdges]
  | a :: l =>
    have h1 : pathEdges (f a :: l.map f) = (pathEdges (a :: l)).map (mapEmbedding f).toEmbedding := by
      rw [← pathEdges_map f (a :: l), List.map_cons]
    simp only [List.map_cons, cycEdges]
    rw [map_insert, h1]
    congr 1
    have h2 : (f a :: l.map f).getLast (List.cons_ne_nil _ _) =
        f ((a :: l).getLast (List.cons_ne_nil _ _)) := by
      exact List.getLast_map (f := f) (l := a :: l) (List.cons_ne_nil (f a) (l.map f))
    rw [h2]
    simp [mapEmbedding_apply]

end KSSS
