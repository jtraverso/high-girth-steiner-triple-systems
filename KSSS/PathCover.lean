/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CycDecomp
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# The path-cover and Lemma 3.3 (Kwan–Sah–Sawhney–Simkin)

For a vertex type `X` and `K : ℕ`, the path-cover `∧X` lives on `PY X K = X ⊕ ((X × X) × Fin (2K))`:
for every ordered pair `(u, v)` of distinct vertices and every `k < 2K` there is an augmenting path
`u — (u, v, k) — v` (so `4K` augmenting paths per unordered pair; the paper uses `6|X|²`, any
number `≥ 2` per pair of indices works). The paths of indices `2c, 2c + 1` of a pair form the
`4`-cycle `sq u v c`.

**Lemma 3.3.** If `L` (a graph on `X`) has even degrees and `|L| ≤ K`, then `L ∪ ∧X` decomposes
into cycles of lengths `3, 4, 5`, with at least as many `4`-cycles as `5`-cycles (`lemma_3_3`).
The proof follows the paper: decompose `L` into cycles `c_0, c_1, …` (`even_cycle_decomp`); the
cycle `c_j = v w_1 … w_s` absorbs the augmenting paths of indices `2j, 2j + 1` of the pairs
`(v, w_i)` into the fan `v w_1 a_1`, `v b_i w_i w_{i+1} a_{i+1}`, `v b_s w_s` (lengths
`3, 5, …, 5, 3`; this is the index range `2 ≤ i ≤ ℓ` of the paper's proof, see issue 2 in
`PAPER_NOTES.md`), and all remaining pairs of paths form `4`-cycles.
-/

@[expose] public section

namespace KSSS

open Finset

/-- Vertices of `L ∪ ∧X`. -/
abbrev PY (X : Type*) (K : ℕ) := X ⊕ ((X × X) × Fin (2 * K))

variable {X : Type*} [DecidableEq X] {K : ℕ}

/-- Middle vertex of the augmenting path of index `k` of the ordered pair `(u, v)`. -/
def pv (u v : X) (k : Fin (2 * K)) : PY X K := .inr ((u, v), k)

/-- The two edges of an augmenting path. -/
def sp (u v : X) (k : Fin (2 * K)) : Finset (Finset (PY X K)) :=
  {{.inl u, pv u v k}, {pv u v k, .inl v}}

/-- Even index `2c`. -/
def ev (c : Fin K) : Fin (2 * K) := ⟨2 * c.val, by omega⟩
/-- Odd index `2c + 1`. -/
def od (c : Fin K) : Fin (2 * K) := ⟨2 * c.val + 1, by omega⟩

/-- The `4`-cycle formed by the augmenting paths of indices `2c, 2c + 1` of `(u, v)`. -/
def sq (u v : X) (c : Fin K) : Finset (Finset (PY X K)) := sp u v (ev c) ∪ sp u v (od c)

/-- The `4`-cycle `sq u v c` as a vertex list. -/
def sqCyc (u v : X) (c : Fin K) : List (PY X K) := [.inl u, pv u v (ev c), .inl v, pv u v (od c)]

/-- A graph on `X`, viewed on `PY X K`. -/
def liftY (L : Finset (Finset X)) : Finset (Finset (PY X K)) :=
  L.map (mapEmbedding (Function.Embedding.inl : X ↪ PY X K)).toEmbedding

/-- The path-cover `∧X`. -/
def pathCover (X : Type*) [DecidableEq X] [Fintype X] (K : ℕ) : Finset (Finset (PY X K)) :=
  ((univ : Finset X).offDiag ×ˢ (univ : Finset (Fin K))).biUnion (fun t => sq t.1.1 t.1.2 t.2)

/-! ### Basic facts -/

theorem mem_sp {u v : X} {k : Fin (2 * K)} {e : Finset (PY X K)} :
    e ∈ sp u v k ↔ e = {.inl u, pv u v k} ∨ e = {pv u v k, .inl v} := by
  simp [sp]

theorem pv_mem_of_mem_sp {u v : X} {k : Fin (2 * K)} {e : Finset (PY X K)} (he : e ∈ sp u v k) :
    pv u v k ∈ e := by
  rcases mem_sp.1 he with rfl | rfl <;> simp

theorem pv_mem_sp {u v a b : X} {k k' : Fin (2 * K)} {e : Finset (PY X K)} (he : e ∈ sp u v k)
    (h : pv a b k' ∈ e) : a = u ∧ b = v ∧ k' = k := by
  rcases mem_sp.1 he with rfl | rfl <;> (simp [pv] at h; tauto)

theorem inl_mem_sp {u v a : X} {k : Fin (2 * K)} {e : Finset (PY X K)} (he : e ∈ sp u v k)
    (h : (Sum.inl a : PY X K) ∈ e) : a = u ∨ a = v := by
  rcases mem_sp.1 he with rfl | rfl <;> (simp [pv] at h; tauto)

theorem mem_liftY {L : Finset (Finset X)} {e : Finset (PY X K)} :
    e ∈ liftY L ↔ ∃ e₀ ∈ L, e₀.map Function.Embedding.inl = e := by
  simp [liftY, mapEmbedding_apply]

theorem pv_not_mem_liftY {L : Finset (Finset X)} {e : Finset (PY X K)} (he : e ∈ liftY L)
    {a b : X} {k : Fin (2 * K)} : pv a b k ∉ e := by
  obtain ⟨e₀, -, rfl⟩ := mem_liftY.1 he
  simp [pv]

theorem liftY_mono {L L' : Finset (Finset X)} (h : L ⊆ L') : (liftY L : Finset (Finset (PY X K))) ⊆ liftY L' :=
  map_subset_map.2 h

theorem idx_eq {c c' : Fin K} {k : Fin (2 * K)} (hk : k = ev c ∨ k = od c)
    (hk' : k = ev c' ∨ k = od c') : c = c' := by
  rcases hk with rfl | rfl <;> rcases hk' with h | h <;>
    simp only [ev, od, Fin.ext_iff] at h <;> exact Fin.ext (by omega)

theorem ev_ne_od (c : Fin K) : ev c ≠ od c := by
  simp [ev, od, Fin.ext_iff]

theorem mem_sq {u v : X} {c : Fin K} {e : Finset (PY X K)} :
    e ∈ sq u v c ↔ ∃ k, (k = ev c ∨ k = od c) ∧ e ∈ sp u v k := by
  simp only [sq, mem_union]
  constructor
  · rintro (h | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr rfl, h⟩
  · rintro ⟨k, rfl | rfl, h⟩
    · exact Or.inl h
    · exact Or.inr h

theorem sq_eq_of_mem {u v u' v' : X} {c c' : Fin K} {e : Finset (PY X K)} (h : e ∈ sq u v c)
    (h' : e ∈ sq u' v' c') : u = u' ∧ v = v' ∧ c = c' := by
  obtain ⟨k, hk, he⟩ := mem_sq.1 h
  obtain ⟨k', hk', he'⟩ := mem_sq.1 h'
  obtain ⟨h1, h2, h3⟩ := pv_mem_sp he' (pv_mem_of_mem_sp he)
  subst h3
  exact ⟨h1, h2, idx_eq hk hk'⟩

theorem pv_not_mem_liftY' {L : Finset (Finset X)} {e : Finset (PY X K)} (he : e ∈ liftY L)
    {u v : X} {c : Fin K} : e ∉ sq u v c := fun h => by
  obtain ⟨k, -, hk⟩ := mem_sq.1 h
  exact pv_not_mem_liftY he (pv_mem_of_mem_sp hk)

theorem cycEdges_sqCyc (u v : X) (c : Fin K) : cycEdges (sqCyc u v c) = sq u v c := by
  ext e
  simp [sqCyc, sq, sp, cycEdges, pathEdges, pair_comm]
  tauto

theorem sqCyc_nodup {u v : X} (huv : u ≠ v) (c : Fin K) : (sqCyc u v c).Nodup := by
  have := ev_ne_od c
  simp [sqCyc, pv, huv, this]

theorem cycEdges_eq_insert (a : X) (l : List X) {z : X}
    (hz : (a :: l).getLast (List.cons_ne_nil _ _) = z) :
    cycEdges (a :: l) = insert {z, a} (pathEdges (a :: l)) := by
  rw [cycEdges, hz]

/-! ### The fan of a cycle -/

/-- The `5`-cycles `v b_i w_i w_{i+1} a_{i+1}` and the final triangle `v b_s w_s`. -/
def fanRest (v : X) (k0 k1 : Fin (2 * K)) : List X → List (List (PY X K))
  | [] => []
  | [w] => [[.inl v, pv v w k1, .inl w]]
  | w :: w' :: rest =>
      [.inl v, pv v w k1, .inl w, .inl w', pv v w' k0] :: fanRest v k0 k1 (w' :: rest)

/-- The fan of the cycle `v :: q`: the triangle `v w_1 a_1` and `fanRest`. -/
def fan (v : X) (k0 k1 : Fin (2 * K)) : List X → List (List (PY X K))
  | [] => []
  | w :: rest => [.inl v, .inl w, pv v w k0] :: fanRest v k0 k1 (w :: rest)

/-- The graph covered by `fanRest v k0 k1 (w :: rest)`, where `z` is the last vertex. -/
def restG (v : X) (k0 k1 : Fin (2 * K)) (w : X) (rest : List X) (z : X) :
    Finset (Finset (PY X K)) :=
  insert {.inl z, .inl v} (pathEdges ((w :: rest).map (Sum.inl : X → PY X K))) ∪ sp v w k1 ∪
    rest.toFinset.biUnion (fun x => sp v x k0 ∪ sp v x k1)

theorem restG_pv {v w a b z : X} {rest : List X} {k0 k1 k : Fin (2 * K)} {e : Finset (PY X K)}
    (he : e ∈ restG v k0 k1 w rest z) (h : pv a b k ∈ e) :
    a = v ∧ ((b = w ∧ k = k1) ∨ (b ∈ rest ∧ (k = k0 ∨ k = k1))) := by
  simp only [restG, mem_union, mem_insert, mem_biUnion, List.mem_toFinset] at he
  rcases he with ((rfl | he) | he) | ⟨x, hx, he | he⟩
  · simp [pv] at h
  · have := pathEdges_subset_list he _ h
    simp [pv] at this
  · obtain ⟨h1, h2, h3⟩ := pv_mem_sp he h
    exact ⟨h1, Or.inl ⟨h2, h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := pv_mem_sp he h
    exact ⟨h1, Or.inr ⟨h2 ▸ hx, Or.inl h3⟩⟩
  · obtain ⟨h1, h2, h3⟩ := pv_mem_sp he h
    exact ⟨h1, Or.inr ⟨h2 ▸ hx, Or.inr h3⟩⟩

theorem restG_inl {v w a z : X} {rest : List X} {k0 k1 : Fin (2 * K)} {e : Finset (PY X K)}
    (hz : z ∈ w :: rest) (he : e ∈ restG v k0 k1 w rest z) (h : (Sum.inl a : PY X K) ∈ e) :
    a = v ∨ a ∈ w :: rest := by
  simp only [restG, mem_union, mem_insert, mem_biUnion, List.mem_toFinset] at he
  rcases he with ((rfl | he) | he) | ⟨x, hx, he | he⟩
  · simp only [mem_insert, mem_singleton, Sum.inl.injEq] at h
    rcases h with rfl | rfl
    · exact Or.inr hz
    · exact Or.inl rfl
  · have := pathEdges_subset_list he _ h
    simp only [List.mem_map, Sum.inl.injEq] at this
    obtain ⟨x, hx, rfl⟩ := this
    exact Or.inr hx
  · rcases inl_mem_sp he h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr List.mem_cons_self
  · rcases inl_mem_sp he h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ hx)
  · rcases inl_mem_sp he h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem _ hx)

theorem fanRest_decomp {v : X} {k0 k1 : Fin (2 * K)} (hk : k0 ≠ k1) (z : X) (rest : List X) :
    ∀ (w : X), (v :: w :: rest).Nodup →
      (w :: rest).getLast (List.cons_ne_nil _ _) = z →
      IsCycDecomp (restG v k0 k1 w rest z) (fanRest v k0 k1 (w :: rest)) := by
  induction rest with
  | nil =>
    intro w hnd hz
    have hvw : v ≠ w := by simpa using hnd
    simp only [List.getLast_singleton] at hz
    subst hz
    have hG : restG v k0 k1 w [] w = cycEdges [.inl v, pv v w k1, .inl w] := by
      ext e
      simp only [restG, cycEdges, pathEdges, List.map_cons, List.map_nil, sp, mem_union,
        mem_insert, mem_singleton, List.toFinset_nil, biUnion_empty, notMem_empty, or_false,
        List.getLast_cons_cons, List.getLast_singleton, pair_comm]
      tauto
    rw [hG]
    exact isCycDecomp_single (by simp [pv, hvw]) (by simp)
  | cons w rest ih =>
    intro w0 hnd hz
    have h1 := List.nodup_cons.1 hnd
    have h2 := List.nodup_cons.1 h1.2
    have h3 := List.nodup_cons.1 h2.2
    have hvw0 : v ≠ w0 := fun h => h1.1 (h ▸ List.mem_cons_self)
    have hvw : v ≠ w := fun h => h1.1 (h ▸ List.mem_cons_of_mem _ List.mem_cons_self)
    have hw0w : w0 ≠ w := fun h => h2.1 (h ▸ List.mem_cons_self)
    have hnd' : (v :: w :: rest).Nodup :=
      List.nodup_cons.2 ⟨fun h => h1.1 (List.mem_cons_of_mem _ h), h2.2⟩
    have hz' : (w :: rest).getLast (List.cons_ne_nil _ _) = z := hz
    have hzm : z ∈ w :: rest := hz' ▸ List.getLast_mem _
    have ih' := ih w hnd' hz'
    have hG : restG v k0 k1 w0 (w :: rest) z =
        cycEdges [.inl v, pv v w0 k1, .inl w0, .inl w, pv v w k0] ∪ restG v k0 k1 w rest z := by
      ext e
      simp only [restG, cycEdges, pathEdges, List.map_cons, sp, mem_union,
        mem_insert, mem_singleton, List.toFinset_cons, biUnion_insert, notMem_empty, or_false,
        List.getLast_cons_cons, List.getLast_singleton, pair_comm]
      tauto
    rw [hG, fanRest]
    refine IsCycDecomp.cons (by simp [pv, hvw0, hvw, hw0w]) (by simp) ih' ?_
    rw [disjoint_left]
    intro e he1 he2
    simp only [cycEdges, pathEdges, List.getLast_cons_cons, List.getLast_singleton, mem_insert,
      mem_singleton, notMem_empty, or_false] at he1
    rcases he1 with rfl | rfl | rfl | rfl | rfl
    · rcases (restG_pv (a := v) (b := w) (k := k0) he2 (by simp)).2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hk h
      · exact h3.1 h
    · rcases (restG_pv (a := v) (b := w0) (k := k1) he2 (by simp)).2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hw0w h
      · exact h2.1 (List.mem_cons_of_mem _ h)
    · rcases (restG_pv (a := v) (b := w0) (k := k1) he2 (by simp)).2 with ⟨h, -⟩ | ⟨h, -⟩
      · exact hw0w h
      · exact h2.1 (List.mem_cons_of_mem _ h)
    · rcases restG_inl hzm he2 (mem_insert_self _ _) with h | h
      · exact hvw0 h.symm
      · exact h2.1 h
    · rcases (restG_pv (a := v) (b := w) (k := k0) he2 (by simp)).2 with ⟨-, h⟩ | ⟨h, -⟩
      · exact hk h
      · exact h3.1 h

/-- **The fan.** For a cycle `v w … ` (length `≥ 3`) and two distinct indices, the cycle together
with the augmenting paths of indices `k0, k1` of the pairs `(v, x)`, `x ≠ v` on the cycle,
decomposes into the fan: two triangles and `ℓ - 2` five-cycles. -/
theorem fan_decomp {v w : X} {rest : List X} {k0 k1 : Fin (2 * K)} (hk : k0 ≠ k1)
    (hnd : (v :: w :: rest).Nodup) (hr : rest ≠ []) :
    IsCycDecomp (liftY (cycEdges (v :: w :: rest)) ∪
      (w :: rest).toFinset.biUnion (fun x => sp v x k0 ∪ sp v x k1)) (fan v k0 k1 (w :: rest)) := by
  set z := (w :: rest).getLast (List.cons_ne_nil _ _) with hz
  have h1 := List.nodup_cons.1 hnd
  have h2 := List.nodup_cons.1 h1.2
  have hvw : v ≠ w := fun h => h1.1 (h ▸ List.mem_cons_self)
  have hzr : z ∈ rest := by
    rw [hz, List.getLast_cons hr]; exact List.getLast_mem _
  have hzm : z ∈ w :: rest := List.mem_cons_of_mem _ hzr
  have hzw : z ≠ w := fun h => h2.1 (h ▸ hzr)
  have e1 : liftY (cycEdges (v :: w :: rest)) = insert ({Sum.inl z, Sum.inl v} : Finset (PY X K))
      (pathEdges ((v :: w :: rest).map (Sum.inl : X → PY X K))) := by
    rw [cycEdges_eq_insert v (w :: rest) hz.symm, liftY, map_insert, ← pathEdges_map]
    congr 1
    simp [mapEmbedding_apply]
  have hG : liftY (cycEdges (v :: w :: rest)) ∪
      (w :: rest).toFinset.biUnion (fun x => sp v x k0 ∪ sp v x k1) =
      cycEdges [.inl v, .inl w, pv v w k0] ∪ restG v k0 k1 w rest z := by
    rw [e1]
    ext e
    simp only [restG, cycEdges, pathEdges, List.map_cons, sp, mem_union,
      mem_insert, mem_singleton, List.toFinset_cons, biUnion_insert, notMem_empty, or_false,
      List.getLast_cons_cons, List.getLast_singleton, pair_comm]
    tauto
  rw [hG, fan]
  refine IsCycDecomp.cons (by simp [pv, hvw]) (by simp)
    (fanRest_decomp hk z rest w hnd hz.symm) ?_
  rw [disjoint_left]
  intro e he1 he2
  simp only [cycEdges, pathEdges, List.getLast_cons_cons, List.getLast_singleton, mem_insert,
    mem_singleton, notMem_empty, or_false] at he1
  rcases he1 with rfl | rfl | rfl
  · rcases (restG_pv (a := v) (b := w) (k := k0) he2 (by simp)).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact hk h
    · exact h2.1 h
  · -- the edge `v w`
    simp only [restG, mem_union, mem_insert, mem_biUnion, List.mem_toFinset] at he2
    rcases he2 with ((h | he) | he) | ⟨x, -, he | he⟩
    · have : (Sum.inl w : PY X K) ∈ ({.inl z, .inl v} : Finset (PY X K)) :=
        h ▸ by simp
      simp only [mem_insert, mem_singleton, Sum.inl.injEq] at this
      rcases this with h' | h'
      · exact hzw h'.symm
      · exact hvw h'.symm
    · have := pathEdges_subset_list he (Sum.inl v) (by simp)
      simp only [List.mem_map, Sum.inl.injEq] at this
      obtain ⟨x, hx, rfl⟩ := this
      exact h1.1 hx
    all_goals
      have := pv_mem_of_mem_sp he
      simp [pv] at this
  · rcases (restG_pv (a := v) (b := w) (k := k0) he2 (by simp)).2 with ⟨-, h⟩ | ⟨h, -⟩
    · exact hk h
    · exact h2.1 h
theorem fan_lengths (v : X) (k0 k1 : Fin (2 * K)) :
    ∀ (q : List X), ∀ c ∈ fan v k0 k1 q, c.length = 3 ∨ c.length = 5
  | [] => by simp [fan]
  | w :: rest => by
    intro c hc
    rw [fan, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact fanRest_lengths w rest c hc
where
  fanRest_lengths : ∀ (w : X) (rest : List X), ∀ c ∈ fanRest v k0 k1 (w :: rest),
      c.length = 3 ∨ c.length = 5
  | w, [] => by simp [fanRest]
  | w, w' :: rest => by
    intro c hc
    rw [fanRest, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · exact fanRest_lengths w' rest c hc

theorem fan_count5 (v : X) (k0 k1 : Fin (2 * K)) :
    ∀ (q : List X), (fan v k0 k1 q).countP (fun c => c.length = 5) ≤ q.length
  | [] => by simp [fan]
  | w :: rest => by
    rw [fan, List.countP_cons]
    have := count w rest
    simp only [List.length_cons, decide_eq_true_eq] at this ⊢
    split_ifs with h
    · simp at h
    · omega
where
  count : ∀ (w : X) (rest : List X),
      (fanRest v k0 k1 (w :: rest)).countP (fun c => c.length = 5) ≤ rest.length
  | w, [] => by simp [fanRest]
  | w, w' :: rest => by
    rw [fanRest, List.countP_cons]
    have := count w' rest
    simp only [List.length_cons] at this ⊢
    split_ifs <;> omega

end KSSS
