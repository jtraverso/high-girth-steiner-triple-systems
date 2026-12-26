/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9GreedyB

/-!
# §9.2: the greedy procedure of the paper (B1, B3, B4, deterministic half of B2)

The instance of `grun` used in §9.2. The leftover internal edges `L` (edges of `G` inside
`U_k ∖ U_{k+1}` not covered by `𝓜*`, `leftE`) are enumerated as `f_0, …, f_{m−1}` (`fL`, through
`Finset.equivFin`). At step `i`, with chosen set `M`, the candidates (`candG`) are the triangles
`T ∈ 𝒜` containing `f_i` whose two other edges lie in `R` and are not used by `M` (the paper's
"two edges of `R ∖ E(T_1 ∪ ⋯ ∪ T_{i−1})`"; requiring all three edges unused would make every
candidate set of a covered `f_i` empty at the final `M`, see `mdag_B2_det`), and such that
`𝓑 ∪ M ∪ {T}` avoids `⋃_j 𝔉_j` (`𝓑 = 𝓘 ∪ 𝓓 ∪ 𝓜*`). The coins are `Fin m → Fin N!`
(`N = |V|`): every candidate set has at most `N` elements, so `N!` makes `pick` exactly uniform.
The label `σ T` (`sigL`) of a triangle is the least `i` with `f_i ⊆ T`.

* `candG_sig`: a candidate of step `i` has label `i`;
* **`mdag_B1`**: every chosen triangle is in `𝒜`, consists of some `f_i` and two edges of `R`,
  and the chosen triangles are pairwise edge-disjoint;
* **`mdag_B3`**: if `𝓑` avoids the configurations, so does `𝓑 ∪ 𝓜†`;
* **`mdag_B4`**: `Pr[S ⊆ 𝓜†] ≤ (1/c)^{|S|}` for every set `S` of triangles;
* **`mdag_B2_det`**: if, at the final `𝓜†`, every `f_i` has at least `c > 0` candidates and the
  run has at least `|L|` steps, all edges of `L` are covered by `𝓜†`.

(The paper's `c` is `n^{1−ρ−2θ} p² q/2`; here `c` is any positive natural number, e.g. its
ceiling.)
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The leftover internal edges: edges of `G` inside `U_k ∖ U_{k+1}` not covered by `𝓜*`. -/
def leftE (U : ℕ → Finset V) (k : ℕ) (G Ms : Finset (Finset V)) : Finset (Finset V) :=
  (G.filter (fun e => e ⊆ U k \ U (k + 1))) \ edgesOf Ms

/-- The enumeration `f_0, …, f_{|L|−1}` of `L` (`∅` beyond). -/
noncomputable def fL (L : Finset (Finset V)) (i : ℕ) : Finset V :=
  if h : i < L.card then (L.equivFin.symm ⟨i, h⟩ : Finset V) else ∅

open Classical in
/-- The candidates for `T_i` given the chosen set `M`. -/
noncomputable def candG (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (A R B L : Finset (Finset V))
    (i : ℕ) (M : Finset (Finset V)) : Finset (Finset V) :=
  if i < L.card then A.filter (fun T => fL L i ⊆ T ∧ (tEdges T).erase (fL L i) ⊆ R ∧
    Disjoint ((tEdges T).erase (fL L i)) (edgesOf M) ∧ AvoidsF g F (insert T (B ∪ M))) else ∅

open Classical in
/-- The label of a triangle: the least `i < |L|` with `f_i ⊆ T`. -/
noncomputable def sigL (L : Finset (Finset V)) (T : Finset V) : ℕ :=
  if h : ∃ i, i < L.card ∧ fL L i ⊆ T then Nat.find h else L.card

/-- The output `𝓜†` of the greedy procedure run for `m` steps with coins `ω`. -/
noncomputable def Mdag (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (A R B L : Finset (Finset V))
    (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial) : Finset (Finset V) :=
  (grun (candG g F A R B L) c (Fintype.card V).factorial 0 m (∅, false) ω).1

/-- The ambient conditions of §9.2: the edges of `L` are internal pairs, the edges of `R` are
crossing, the triangles of `𝒜` are `3`-sets. -/
def GrAmb (U : ℕ → Finset V) (k : ℕ) (A R L : Finset (Finset V)) : Prop :=
  (∀ e ∈ L, e.card = 2 ∧ e ⊆ U k \ U (k + 1)) ∧ (∀ e ∈ R, IsCross U k e) ∧
    ∀ T ∈ A, T.card = 3

variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {A R B L : Finset (Finset V)}

theorem fL_mem {i : ℕ} (hi : i < L.card) : fL L i ∈ L := by
  unfold fL; rw [dif_pos hi]; exact coe_mem _

theorem fL_inj {i j : ℕ} (hi : i < L.card) (hj : j < L.card) (h : fL L i = fL L j) : i = j := by
  unfold fL at h
  rw [dif_pos hi, dif_pos hj] at h
  have := L.equivFin.symm.injective (Subtype.ext h)
  exact congrArg Fin.val this

theorem fL_surj {e : Finset V} (he : e ∈ L) : ∃ i, i < L.card ∧ fL L i = e := by
  refine ⟨L.equivFin ⟨e, he⟩, (L.equivFin ⟨e, he⟩).2, ?_⟩
  unfold fL
  rw [dif_pos (L.equivFin ⟨e, he⟩).2]
  simp

theorem mem_candG {i : ℕ} {M : Finset (Finset V)} {T : Finset V} :
    T ∈ candG g F A R B L i M ↔ i < L.card ∧ T ∈ A ∧ fL L i ⊆ T ∧
      (tEdges T).erase (fL L i) ⊆ R ∧ Disjoint ((tEdges T).erase (fL L i)) (edgesOf M) ∧
        AvoidsF g F (insert T (B ∪ M)) := by
  classical
  unfold candG
  split_ifs with h
  · rw [mem_filter]; tauto
  · simp [h]

theorem AvoidsF.anti {S S' : Finset (Finset V)} (h : AvoidsF g F S') (hS : S ⊆ S') :
    AvoidsF g F S := fun j hj X hX hXS => h j hj X hX (hXS.trans hS)

/-- The candidate sets are antitone in the chosen set. -/
theorem candG_anti (i : ℕ) {M M' : Finset (Finset V)} (hM : M ⊆ M') :
    candG g F A R B L i M' ⊆ candG g F A R B L i M := by
  intro T hT
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := mem_candG.1 hT
  refine mem_candG.2 ⟨h1, h2, h3, h4, h5.mono_right (edgesOf_mono hM), h6.anti ?_⟩
  exact insert_subset_insert _ (union_subset_union (subset_refl _) hM)

theorem cross_not_internal {e : Finset V} (he : IsCross U k e) (he' : e ⊆ U k \ U (k + 1)) :
    False := by
  obtain ⟨x, -, y, hy, rfl⟩ := he
  have := he' (by simp : y ∈ ({x, y} : Finset V))
  exact (mem_sdiff.1 this).2 hy

/-- A candidate of step `i` has label `i`. -/
theorem candG_sig (hamb : GrAmb U k A R L) {i : ℕ} {M : Finset (Finset V)} {T : Finset V}
    (hT : T ∈ candG g F A R B L i M) : sigL L T = i := by
  classical
  obtain ⟨hi, hTA, hfT, hR, -, -⟩ := mem_candG.1 hT
  have hex : ∃ i, i < L.card ∧ fL L i ⊆ T := ⟨i, hi, hfT⟩
  unfold sigL
  rw [dif_pos hex, Nat.find_eq_iff]
  refine ⟨⟨hi, hfT⟩, fun j hj ⟨hjL, hfj⟩ => ?_⟩
  obtain ⟨hc2, hsub⟩ := hamb.1 _ (fL_mem hjL)
  by_cases heq : fL L j = fL L i
  · exact absurd (fL_inj hjL hi heq) (by omega)
  · have hmem : fL L j ∈ (tEdges T).erase (fL L i) := mem_erase.2 ⟨heq, mem_tEdges.2 ⟨hfj, hc2⟩⟩
    exact cross_not_internal (hamb.2.1 _ (hR hmem)) hsub

theorem candG_card_le (hamb : GrAmb U k A R L) (i : ℕ) (M : Finset (Finset V)) :
    (candG g F A R B L i M).card ≤ Fintype.card V := by
  by_cases hi : i < L.card
  · have hsub : candG g F A R B L i M ⊆
        univ.filter (fun T : Finset V => T.card = 3 ∧ fL L i ⊆ T ∧ T ⊆ univ) := by
      intro T hT
      obtain ⟨-, hTA, hfT, -⟩ := mem_candG.1 hT
      exact mem_filter.2 ⟨mem_univ _, hamb.2.2 T hTA, hfT, subset_univ _⟩
    exact (card_le_card hsub).trans (KSSS.Sec7.card_tri_edge_le _ _ (hamb.1 _ (fL_mem hi)).1)
  · unfold candG; rw [if_neg hi]; simp

theorem candG_dvd (hamb : GrAmb U k A R L) {c : ℕ} (hc : 0 < c) (i : ℕ) (M : Finset (Finset V))
    (h : c ≤ (candG g F A R B L i M).card) :
    (candG g F A R B L i M).card ∣ (Fintype.card V).factorial :=
  Nat.dvd_factorial (lt_of_lt_of_le hc h) (candG_card_le hamb i M)

/-- A step-indexed invariant (holding before step `st`) preserved by every step. -/
theorem grun_inv_st {β : Type*} [DecidableEq β] {cand : ℕ → Finset β → Finset β} {c K : ℕ}
    (J : ℕ → Finset β → Prop) (hJ : ∀ i M T, J i M → T ∈ cand i M → J (i + 1) (insert T M))
    (hJ' : ∀ i M, J i M → J (i + 1) M) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K), J st s.1 →
      J (st + m) (grun cand c K st m s ω).1 := by
  intro m
  induction m with
  | zero => intro st s ω h; exact h
  | succ m ih =>
    intro st s ω h
    have hres : grun cand c K st (m + 1) s ω =
        grun cand c K (st + 1) m (gupd cand c st s (ω 0)) (Fin.tail ω) := rfl
    rw [hres, show st + (m + 1) = st + 1 + m by omega]
    refine ih (st + 1) _ (Fin.tail ω) ?_
    rcases gupd_fst (cand := cand) (c := c) st s (ω 0) with h' | ⟨T, hT, h', -⟩
    · rw [h']; exact hJ' st s.1 h
    · rw [h']; exact hJ st s.1 T h hT

/-- **B1**: chosen triangles are in `𝒜`, consist of some `f_i` and two edges of `R`, and are
pairwise edge-disjoint. -/
theorem mdag_B1 (hamb : GrAmb U k A R L) (c m : ℕ)
    (ω : Fin m → Fin (Fintype.card V).factorial) :
    (∀ T ∈ Mdag g F A R B L c m ω, T ∈ A ∧ ∃ i, i < L.card ∧ fL L i ⊆ T ∧
      (tEdges T).erase (fL L i) ⊆ R) ∧
    ∀ T ∈ Mdag g F A R B L c m ω, ∀ T' ∈ Mdag g F A R B L c m ω, T ≠ T' →
      Disjoint (tEdges T) (tEdges T') := by
  set J : ℕ → Finset (Finset V) → Prop := fun st M => (∀ T ∈ M, T ∈ A ∧ ∃ i, i < st ∧
    i < L.card ∧ fL L i ⊆ T ∧ (tEdges T).erase (fL L i) ⊆ R) ∧ ∀ T ∈ M, ∀ T' ∈ M, T ≠ T' →
      Disjoint (tEdges T) (tEdges T') with hJdef
  have hJ' : ∀ i M, J i M → J (i + 1) M := by
    intro i M h
    exact ⟨fun T hT => by
      obtain ⟨hA, j, hj, hj', h'⟩ := h.1 T hT
      exact ⟨hA, j, by omega, hj', h'⟩, h.2⟩
  suffices hJ : ∀ i M T, J i M → T ∈ candG g F A R B L i M → J (i + 1) (insert T M) by
    have key := grun_inv_st (cand := candG g F A R B L) (c := c)
      (K := (Fintype.card V).factorial) J hJ hJ' m 0 (∅, false) ω ⟨by simp, by simp⟩
    refine ⟨fun T hT => ?_, key.2⟩
    obtain ⟨hA, i, -, hi, h⟩ := key.1 T hT
    exact ⟨hA, i, hi, h⟩
  intro i M T ⟨h1, h2⟩ hT
  obtain ⟨hi, hTA, hfT, hR, hdis, -⟩ := mem_candG.1 hT
  obtain ⟨hc2, hsubi⟩ := hamb.1 _ (fL_mem hi)
  have hmem : fL L i ∈ tEdges T := mem_tEdges.2 ⟨hfT, hc2⟩
  have hdis' : ∀ T' ∈ M, Disjoint (tEdges T) (tEdges T') := by
    intro T' hT'
    rw [← insert_erase hmem, disjoint_insert_left]
    refine ⟨fun hf => ?_, hdis.mono_right (fun e he => mem_biUnion.2 ⟨T', hT', he⟩)⟩
    obtain ⟨-, j, hj, hjL, hfj, hRj⟩ := h1 T' hT'
    by_cases heq : fL L i = fL L j
    · exact absurd (fL_inj hi hjL heq) (by omega)
    · exact cross_not_internal (hamb.2.1 _ (hRj (mem_erase.2 ⟨heq, hf⟩))) hsubi
  refine ⟨fun T' hT' => ?_, fun T1 hT1 T2 hT2 hne => ?_⟩
  · rcases mem_insert.1 hT' with rfl | hT'
    · exact ⟨hTA, i, lt_add_one i, hi, hfT, hR⟩
    · obtain ⟨hA, j, hj, h'⟩ := h1 T' hT'
      exact ⟨hA, j, by omega, h'⟩
  · rcases mem_insert.1 hT1 with h1' | hT1 <;> rcases mem_insert.1 hT2 with h2' | hT2
    · exact absurd (h1'.trans h2'.symm) hne
    · rw [h1']; exact hdis' T2 hT2
    · rw [h2']; exact (hdis' T1 hT1).symm
    · exact h2 T1 hT1 T2 hT2 hne

/-- **B3**: if `𝓑` avoids `⋃_j 𝔉_j`, so does `𝓑 ∪ 𝓜†`. -/
theorem mdag_B3 (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial) (hB : AvoidsF g F B) :
    AvoidsF g F (B ∪ Mdag g F A R B L c m ω) := by
  refine grun_inv (cand := candG g F A R B L) (fun M => AvoidsF g F (B ∪ M)) ?_ m 0 (∅, false) ω
    (by simpa using hB)
  intro i M T _ hT
  obtain ⟨-, -, -, -, -, h⟩ := mem_candG.1 hT
  have he : B ∪ insert T M = insert T (B ∪ M) := by
    ext x; simp only [mem_union, mem_insert]; tauto
  rw [he]; exact h

open Classical in
/-- **B4**: `Pr[S ⊆ 𝓜†] ≤ (1/c)^{|S|}` for every set `S` of triangles. -/
theorem mdag_B4 (hamb : GrAmb U k A R L) {c : ℕ} (hc : 0 < c) (m : ℕ) (S : Finset (Finset V)) :
    ∑ ω : Fin m → Fin (Fintype.card V).factorial, pw (unifP m (Fintype.card V).factorial) ω *
        (if S ⊆ Mdag g F A R B L c m ω then 1 else 0) ≤ (1 / (c : ℝ)) ^ S.card :=
  grun_B4_all (σ := sigL L) (fun i M T hT => candG_sig hamb hT) hc
    (fun i M h => candG_dvd hamb hc i M h) m S

/-- **B2, deterministic half**: if at the final `𝓜†` every `f_i` has at least `c > 0`
candidates and the run has at least `|L|` steps, every edge of `L` is covered by `𝓜†`. -/
theorem mdag_B2_det (hamb : GrAmb U k A R L) {c m : ℕ} (hc : 0 < c) (hm : L.card ≤ m)
    (ω : Fin m → Fin (Fintype.card V).factorial)
    (hcand : ∀ i, i < L.card → c ≤ (candG g F A R B L i (Mdag g F A R B L c m ω)).card) :
    L ⊆ edgesOf (Mdag g F A R B L c m ω) := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := fL_surj he
  have h := grun_cover (cand := candG g F A R B L) (fun i M M' h => candG_anti i h) hc m 0
    (∅, false) ω L.card rfl (fun i _ hi => hcand i hi) i (Nat.zero_le _) hi (by omega)
  obtain ⟨T, hT, M, hTM⟩ := h
  obtain ⟨-, -, hfT, -⟩ := mem_candG.1 hTM
  exact mem_edgesOf.2 ⟨(hamb.1 _ (fL_mem hi)).1, T, hT, hfT⟩

end KSSS.Sec9
