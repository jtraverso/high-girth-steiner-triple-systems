/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CycDecomp

/-!
# Grouping short cycles into the graphs of `ℋ` (Kwan–Sah–Sawhney–Simkin, proof of Lemma 3.5)

`ℋ` (Definition 3.4) consists of the triangles, the graphs whose edges decompose into a `4`-cycle
and a `5`-cycle, and the graphs whose edges decompose into three `4`-cycles (`IsH`).

* `group_cycles` — a decomposition of `G` into cycles of lengths `3, 4, 5` with at least as many
  `4`-cycles as `5`-cycles, where `3 ∣ |G|`, can be grouped into pairwise edge-disjoint members of
  `ℋ` covering `G` (triangles alone, each `5`-cycle with a `4`-cycle, the remaining `4`-cycles in
  triples: their number is divisible by `3`);
* `IsH.even_gdeg`, `IsH.three_dvd_card`, `IsH.card_le`, `IsH.isGraph` — the members of `ℋ` are
  triangle-divisible graphs with at most `12` edges.
-/

@[expose] public section

namespace KSSS

open Finset

variable {Y : Type*} [DecidableEq Y]

/-- The family `ℋ` of Definition 3.4. -/
def IsH (F : Finset (Finset Y)) : Prop :=
  (∃ a : List Y, a.Nodup ∧ a.length = 3 ∧ F = cycEdges a) ∨
  (∃ a b : List Y, a.Nodup ∧ a.length = 4 ∧ b.Nodup ∧ b.length = 5 ∧
    Disjoint (cycEdges a) (cycEdges b) ∧ F = cycEdges a ∪ cycEdges b) ∨
  (∃ a b c : List Y, a.Nodup ∧ a.length = 4 ∧ b.Nodup ∧ b.length = 4 ∧ c.Nodup ∧ c.length = 4 ∧
    Disjoint (cycEdges a) (cycEdges b) ∧ Disjoint (cycEdges a) (cycEdges c) ∧
    Disjoint (cycEdges b) (cycEdges c) ∧ F = cycEdges a ∪ cycEdges b ∪ cycEdges c)

/-! ### Properties of the members of `ℋ` -/

theorem isGraph_pathEdges : ∀ l : List Y, l.Nodup → IsGraph (pathEdges l)
  | [], _ => by simp [IsGraph, pathEdges]
  | [_], _ => by simp [IsGraph, pathEdges]
  | a :: b :: l, hnd => by
    intro e he
    rw [pathEdges, mem_insert] at he
    rcases he with rfl | he
    · exact card_pair (fun h => (List.nodup_cons.1 hnd).1 (h ▸ List.mem_cons_self))
    · exact isGraph_pathEdges (b :: l) (List.nodup_cons.1 hnd).2 e he

theorem isGraph_cycEdges {c : List Y} (hnd : c.Nodup) (hl : 2 ≤ c.length) :
    IsGraph (cycEdges c) := by
  match c, hnd, hl with
  | [], _, hl => simp at hl
  | [_], _, hl => simp at hl
  | a :: b :: l, hnd, _ =>
    intro e he
    rw [cycEdges, mem_insert] at he
    rcases he with rfl | he
    · refine card_pair (fun h => (List.nodup_cons.1 hnd).1 ?_)
      rw [← h, List.getLast_cons_cons]
      exact List.getLast_mem _
    · exact isGraph_pathEdges _ hnd e he

theorem gdeg_union {A B : Finset (Finset Y)} (h : Disjoint A B) (v : Y) :
    gdeg (A ∪ B) v = gdeg A v + gdeg B v := by
  unfold gdeg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem even_gdeg_cycEdges {c : List Y} (hnd : c.Nodup) (hl : 3 ≤ c.length) (v : Y) :
    Even (gdeg (cycEdges c) v) := by
  rw [gdeg_cycEdges hnd hl]; split_ifs <;> decide

theorem IsH.even_gdeg {F : Finset (Finset Y)} (hF : IsH F) (v : Y) : Even (gdeg F v) := by
  rcases hF with ⟨a, ha, hla, rfl⟩ | ⟨a, b, ha, hla, hb, hlb, hab, rfl⟩ |
    ⟨a, b, c, ha, hla, hb, hlb, hc, hlc, hab, hac, hbc, rfl⟩
  · exact even_gdeg_cycEdges ha (by omega) v
  · rw [gdeg_union hab]
    exact (even_gdeg_cycEdges ha (by omega) v).add (even_gdeg_cycEdges hb (by omega) v)
  · rw [gdeg_union (disjoint_union_left.2 ⟨hac, hbc⟩), gdeg_union hab]
    exact ((even_gdeg_cycEdges ha (by omega) v).add (even_gdeg_cycEdges hb (by omega) v)).add
      (even_gdeg_cycEdges hc (by omega) v)

theorem IsH.card {F : Finset (Finset Y)} (hF : IsH F) : F.card = 3 ∨ F.card = 9 ∨ F.card = 12 := by
  rcases hF with ⟨a, ha, hla, rfl⟩ | ⟨a, b, ha, hla, hb, hlb, hab, rfl⟩ |
    ⟨a, b, c, ha, hla, hb, hlb, hc, hlc, hab, hac, hbc, rfl⟩
  · left; rw [card_cycEdges ha (by omega), hla]
  · right; left
    rw [card_union_of_disjoint hab, card_cycEdges ha (by omega), card_cycEdges hb (by omega), hla,
      hlb]
  · right; right
    rw [card_union_of_disjoint (disjoint_union_left.2 ⟨hac, hbc⟩), card_union_of_disjoint hab,
      card_cycEdges ha (by omega), card_cycEdges hb (by omega), card_cycEdges hc (by omega), hla,
      hlb, hlc]

theorem IsH.three_dvd_card {F : Finset (Finset Y)} (hF : IsH F) : 3 ∣ F.card := by
  rcases hF.card with h | h | h <;> rw [h] <;> decide

theorem IsH.card_le {F : Finset (Finset Y)} (hF : IsH F) : F.card ≤ 12 := by
  rcases hF.card with h | h | h <;> omega

theorem IsH.isGraph {F : Finset (Finset Y)} (hF : IsH F) : IsGraph F := by
  rcases hF with ⟨a, ha, hla, rfl⟩ | ⟨a, b, ha, hla, hb, hlb, hab, rfl⟩ |
    ⟨a, b, c, ha, hla, hb, hlb, hc, hlc, hab, hac, hbc, rfl⟩
  · exact isGraph_cycEdges ha (by omega)
  · intro e he
    rcases mem_union.1 he with he | he
    · exact isGraph_cycEdges ha (by omega) e he
    · exact isGraph_cycEdges hb (by omega) e he
  · intro e he
    rcases mem_union.1 he with he | he
    · rcases mem_union.1 he with he | he
      · exact isGraph_cycEdges ha (by omega) e he
      · exact isGraph_cycEdges hb (by omega) e he
    · exact isGraph_cycEdges hc (by omega) e he

/-! ### Grouping -/

theorem IsCycDecomp.uncons {G : Finset (Finset Y)} {c : List Y} {cs : List (List Y)}
    (h : IsCycDecomp G (c :: cs)) :
    IsCycDecomp (cs.toFinset.biUnion cycEdges) cs ∧
      Disjoint (cycEdges c) (cs.toFinset.biUnion cycEdges) ∧
      G = cycEdges c ∪ cs.toFinset.biUnion cycEdges := by
  obtain ⟨h1, h2, h3⟩ := h
  have h2' := List.pairwise_cons.1 h2
  refine ⟨⟨fun c' hc' => h1 c' (List.mem_cons_of_mem _ hc'), h2'.2, rfl⟩, ?_, ?_⟩
  · rw [disjoint_biUnion_right]
    intro c' hc'
    exact h2'.1 c' (List.mem_toFinset.1 hc')
  · rw [← h3, List.toFinset_cons, biUnion_insert]

theorem IsCycDecomp.perm {G : Finset (Finset Y)} {cs cs' : List (List Y)} (h : IsCycDecomp G cs)
    (hp : cs.Perm cs') : IsCycDecomp G cs' := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun c hc => h1 c (hp.mem_iff.2 hc), (List.Perm.pairwise_iff (fun h => h.symm) hp).1 h2,
    ?_⟩
  rw [← h3, List.toFinset_eq_of_perm _ _ hp.symm]

/-- Inserting one more member of `ℋ` into a grouping. -/
theorem group_insert {G G' F : Finset (Finset Y)} {𝓖 : Finset (Finset (Finset Y))}
    (hF : IsH F) (hd : Disjoint F G') (hG : G = F ∪ G')
    (h𝓖 : (∀ F ∈ 𝓖, IsH F) ∧ (∀ F ∈ 𝓖, ∀ F' ∈ 𝓖, F ≠ F' → Disjoint F F') ∧ 𝓖.biUnion id = G') :
    ∃ 𝓖' : Finset (Finset (Finset Y)), (∀ F ∈ 𝓖', IsH F) ∧
      (∀ F ∈ 𝓖', ∀ F' ∈ 𝓖', F ≠ F' → Disjoint F F') ∧ 𝓖'.biUnion id = G := by
  obtain ⟨h1, h2, h3⟩ := h𝓖
  have hsub : ∀ F' ∈ 𝓖, F' ⊆ G' := fun F' hF' => h3 ▸ subset_biUnion_of_mem id hF'
  refine ⟨insert F 𝓖, ?_, ?_, ?_⟩
  · intro F' hF'
    rcases mem_insert.1 hF' with rfl | hF'
    · exact hF
    · exact h1 F' hF'
  · intro A hA B hB hAB
    rcases mem_insert.1 hA with hA' | hA' <;> rcases mem_insert.1 hB with hB' | hB'
    · exact absurd (hA'.trans hB'.symm) hAB
    · rw [hA']; exact disjoint_of_subset_right (hsub B hB') hd
    · rw [hB']; exact (disjoint_of_subset_right (hsub A hA') hd).symm
    · exact h2 A hA' B hB' hAB
  · rw [biUnion_insert, h3, hG, id]

/-- **Grouping** (proof of Lemma 3.5). -/
theorem group_cycles : ∀ (n : ℕ) (G : Finset (Finset Y)) (cs : List (List Y)), cs.length = n →
    IsCycDecomp G cs → (∀ c ∈ cs, c.length = 3 ∨ c.length = 4 ∨ c.length = 5) →
    cs.countP (fun c => c.length = 5) ≤ cs.countP (fun c => c.length = 4) →
    3 ∣ G.card →
    ∃ 𝓖 : Finset (Finset (Finset Y)), (∀ F ∈ 𝓖, IsH F) ∧
      (∀ F ∈ 𝓖, ∀ F' ∈ 𝓖, F ≠ F' → Disjoint F F') ∧ 𝓖.biUnion id = G := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro G cs hn hcs hlen hcount hdiv
  by_cases h3 : ∃ c ∈ cs, c.length = 3
  · -- a triangle
    obtain ⟨c, hc, hc3⟩ := h3
    have hp := List.perm_cons_erase hc
    obtain ⟨hd1, hd2, hd3⟩ := (hcs.perm hp).uncons
    have hcnd := (hcs.1 c hc).1
    set G' := (cs.erase c).toFinset.biUnion cycEdges
    have hcard : G.card = 3 + G'.card := by
      rw [hd3, card_union_of_disjoint hd2, card_cycEdges hcnd (by omega), hc3]
    have hlen' : (cs.erase c).length < n := by
      rw [List.length_erase_of_mem hc]; have := List.length_pos_of_mem hc; omega
    have hc5 := hp.countP_eq (fun c => c.length = 5)
    have hc4 := hp.countP_eq (fun c => c.length = 4)
    simp only [List.countP_cons, hc3] at hc5 hc4
    obtain ⟨𝓖, h𝓖⟩ := ih _ hlen' G' (cs.erase c) rfl hd1
      (fun c' hc' => hlen c' (List.mem_of_mem_erase hc')) (by simp at hc5 hc4; omega)
      (by omega)
    exact group_insert (Or.inl ⟨c, hcnd, hc3, rfl⟩) hd2 hd3 h𝓖
  push_neg at h3
  by_cases h5 : ∃ c ∈ cs, c.length = 5
  · -- a `5`-cycle together with a `4`-cycle
    obtain ⟨c, hc, hc5'⟩ := h5
    have hpos : 0 < cs.countP (fun c => c.length = 5) := List.countP_pos_iff.2 ⟨c, hc, by simpa⟩
    obtain ⟨d, hd, hd4⟩ := List.countP_pos_iff.1 (lt_of_lt_of_le hpos hcount)
    simp only [decide_eq_true_eq] at hd4
    have hdc : d ≠ c := by rintro rfl; omega
    have hd' : d ∈ cs.erase c := (List.mem_erase_of_ne hdc).2 hd
    have hp : cs.Perm (c :: d :: (cs.erase c).erase d) :=
      (List.perm_cons_erase hc).trans (List.Perm.cons _ (List.perm_cons_erase hd'))
    obtain ⟨hd1, hd2, hd3⟩ := (hcs.perm hp).uncons
    obtain ⟨he1, he2, he3⟩ := hd1.uncons
    have hcnd := (hcs.1 c hc).1
    have hdnd := (hcs.1 d hd).1
    set G' := ((cs.erase c).erase d).toFinset.biUnion cycEdges
    have hdisj : Disjoint (cycEdges d ∪ cycEdges c) G' := by
      rw [disjoint_union_left]
      refine ⟨he2, ?_⟩
      rw [he3] at hd2
      exact disjoint_of_subset_right subset_union_right hd2
    have hG : G = (cycEdges d ∪ cycEdges c) ∪ G' := by
      rw [hd3, he3, ← union_assoc, union_comm (cycEdges c) (cycEdges d)]
    have hcd : Disjoint (cycEdges d) (cycEdges c) := by
      rw [he3] at hd2
      exact (disjoint_of_subset_right subset_union_left hd2).symm
    have hcard : G.card = 9 + G'.card := by
      rw [hG, card_union_of_disjoint hdisj, card_union_of_disjoint hcd,
        card_cycEdges hcnd (by omega), card_cycEdges hdnd (by omega), hc5', hd4]
    have hlen' : ((cs.erase c).erase d).length < n := by
      rw [List.length_erase_of_mem hd', List.length_erase_of_mem hc]
      have := List.length_pos_of_mem hc
      have := List.length_pos_of_mem hd'
      omega
    have hk5 := hp.countP_eq (fun c => c.length = 5)
    have hk4 := hp.countP_eq (fun c => c.length = 4)
    simp only [List.countP_cons, hc5', hd4] at hk5 hk4
    obtain ⟨𝓖, h𝓖⟩ := ih _ hlen' G' _ rfl he1
      (fun c' hc' => hlen c' (List.mem_of_mem_erase (List.mem_of_mem_erase hc')))
      (by simp at hk5 hk4; omega) (by omega)
    exact group_insert (Or.inr (Or.inl ⟨d, c, hdnd, hd4, hcnd, hc5', hcd, rfl⟩)) hdisj hG h𝓖
  push_neg at h5
  -- only `4`-cycles are left
  have h4 : ∀ c ∈ cs, c.length = 4 := by
    intro c hc
    rcases hlen c hc with h | h | h
    · exact absurd h (h3 c hc)
    · exact h
    · exact absurd h (h5 c hc)
  have hsum := hcs.card_eq
  have hsum4 : (cs.map List.length).sum = 4 * cs.length := by
    clear hcs hlen hcount ih hsum h3 h5 hn
    induction cs with
    | nil => simp
    | cons c cs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      rw [h4 c List.mem_cons_self, ih (fun c' hc' => h4 c' (List.mem_cons_of_mem _ hc'))]
      omega
  match cs, hcs, h4, hn, hsum, hsum4 with
  | [], hcs, _, _, _, _ =>
    refine ⟨∅, by simp, by simp, ?_⟩
    rw [← hcs.2.2]; simp
  | [_], _, _, _, hsum, hsum4 => simp at hsum hsum4; omega
  | [_, _], _, _, _, hsum, hsum4 => simp at hsum hsum4; omega
  | a :: b :: c :: rest, hcs, h4, hn, hsum, hsum4 =>
    obtain ⟨hd1, hd2, hd3⟩ := hcs.uncons
    obtain ⟨he1, he2, he3⟩ := hd1.uncons
    obtain ⟨hf1, hf2, hf3⟩ := he1.uncons
    have ha := hcs.1 a (by simp)
    have hb := hcs.1 b (by simp)
    have hc := hcs.1 c (by simp)
    have ha4 := h4 a (by simp)
    have hb4 := h4 b (by simp)
    have hc4 := h4 c (by simp)
    set G' := rest.toFinset.biUnion cycEdges
    rw [he3, hf3] at hd2
    rw [hf3] at he2
    have hab : Disjoint (cycEdges a) (cycEdges b) := disjoint_of_subset_right subset_union_left hd2
    have hac : Disjoint (cycEdges a) (cycEdges c) :=
      disjoint_of_subset_right (subset_union_left.trans subset_union_right) hd2
    have hbc : Disjoint (cycEdges b) (cycEdges c) := disjoint_of_subset_right subset_union_left he2
    have haG : Disjoint (cycEdges a) G' :=
      disjoint_of_subset_right (subset_union_right.trans subset_union_right) hd2
    have hbG : Disjoint (cycEdges b) G' := disjoint_of_subset_right subset_union_right he2
    have hdisj : Disjoint (cycEdges a ∪ cycEdges b ∪ cycEdges c) G' :=
      disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨haG, hbG⟩, hf2⟩
    have hG : G = (cycEdges a ∪ cycEdges b ∪ cycEdges c) ∪ G' := by
      rw [hd3, he3, hf3]; simp only [union_assoc]
    have hcard : G.card = 12 + G'.card := by
      rw [hG, card_union_of_disjoint hdisj,
        card_union_of_disjoint (disjoint_union_left.2 ⟨hac, hbc⟩), card_union_of_disjoint hab,
        card_cycEdges ha.1 (by omega), card_cycEdges hb.1 (by omega),
        card_cycEdges hc.1 (by omega), ha4, hb4, hc4]
    obtain ⟨𝓖, h𝓖⟩ := ih rest.length (by simp at hn; omega) G' rest rfl hf1
      (fun c' hc' => Or.inr (Or.inl (h4 c' (by simp [hc']))))
      (by
        rw [List.countP_eq_zero.2 (fun c' hc' => by simp [h4 c' (by simp [hc'])])]
        exact Nat.zero_le _)
      (by omega)
    exact group_insert (Or.inr (Or.inr ⟨a, b, c, ha.1, ha4, hb.1, hb4, hc.1, hc4, hab, hac, hbc,
      rfl⟩)) hdisj hG h𝓖

end KSSS
