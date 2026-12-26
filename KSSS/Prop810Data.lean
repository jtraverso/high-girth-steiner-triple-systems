/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Count
public import KSSS.Decomp

/-!
# Prop. 8.10 (a): the data of the initial sparsification and its degrees

The absorber `H` is embedded in `K_N` (`N = |V|`), with edge set `EH`, vertex set `VH ⊇ e` for
`e ∈ EH`, and absorber triangles `𝓑` with `V(𝓑) ⊆ VH`. The data of Prop. 8.10:

* `Gab EH`: the edges of `K_N` not in `H`;
* `Aab EH 𝓑`: the triangles of `G`, not in `𝓑`, which do not create an Erdős configuration when
  added to `𝓑` (issue 44: the triangles of `𝓑` are excluded explicitly);
* `Jpr g EH 𝓑 j`: the configurations of `𝔉_j^𝓑` all of whose triangles lie in `𝒜` (`𝔍_j'`);
* `Jab g EH 𝓑 j`: `𝔍_j`, i.e. `𝔍_j'` with the configurations fully including some
  `𝓢' ∈ 𝔍_{j'}'`, `4 ≤ j' < j`, removed.

Degrees:

* `deg_edge_lower`, `deg_edge_upper`: every `e ∈ E(G)` is in between `N − 2 − |VH|` and `N − 2`
  triangles of `𝒜`;
* `mem_Jab_of_erdos`: an Erdős `j`-configuration `𝓔 ∋ T` (`T ∈ 𝒜`, `j ≤ g`) meeting `VH` only
  inside `T` belongs to `𝔍_j`;
* **`deg_lower`**, **`deg_upper`**: for `T ∈ 𝒜`, the number `d_j(T)` of `𝓢 ∈ 𝔍_j` containing `T`
  satisfies `c_j(T) − |VH| 2^{C(g,3)} N^{j−4} ≤ d_j(T) ≤ c_j(T) + (|𝓑|+1)^g 2^{C(g,3)} N^{j−4}`,
  where `c_j(T)` is the number of Erdős `j`-configurations of `K_N` through `T`;
* `sum_deg_edge`, `sum_deg_cfg`: the double counts `Σ_e d(e) = 3|𝒜|`, `Σ_T d_j(T) = (j−2)|𝔍_j|`;
* `Jab_antichain`.
-/

@[expose] public section

namespace KSSS.P810

open Finset KSSS

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `E(G)`: the edges of `K_N` which are not edges of `H`. -/
def Gab (EH : Finset (Finset V)) : Finset (Finset V) := (univ : Finset V).powersetCard 2 \ EH

theorem mem_Gab {EH : Finset (Finset V)} {e : Finset V} : e ∈ Gab EH ↔ e.card = 2 ∧ e ∉ EH := by
  unfold Gab
  rw [mem_sdiff, mem_powersetCard]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨subset_univ _, h1⟩, h2⟩⟩

open Classical in
/-- `𝒜`: the triangles of `G`, not in `𝓑`, which do not create an Erdős configuration when added
to `𝓑`. -/
noncomputable def Aab (EH 𝓑 : Finset (Finset V)) : Finset (Finset V) :=
  @Finset.filter _ (fun T => tEdges T ⊆ Gab EH ∧ T ∉ 𝓑 ∧
    ∀ j, ∀ 𝓔 ⊆ insert T 𝓑, T ∈ 𝓔 → ¬ IsErdos j 𝓔) (Classical.decPred _)
    ((univ : Finset V).powersetCard 3)

theorem mem_Aab {EH 𝓑 : Finset (Finset V)} {T : Finset V} : T ∈ Aab EH 𝓑 ↔
    T.card = 3 ∧ tEdges T ⊆ Gab EH ∧ T ∉ 𝓑 ∧ ∀ j, ∀ 𝓔 ⊆ insert T 𝓑, T ∈ 𝓔 → ¬ IsErdos j 𝓔 := by
  unfold Aab
  rw [@mem_filter _ _ (Classical.decPred _), mem_powersetCard]
  exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => ⟨h1, h2⟩, fun ⟨h1, h2⟩ => ⟨⟨subset_univ _, h1⟩, h2⟩⟩

open Classical in
/-- `𝔍_j'`: the configurations of `𝔉_j^𝓑` consisting of triangles of `𝒜`. -/
noncomputable def Jpr (g : ℕ) (EH 𝓑 : Finset (Finset V)) (j : ℕ) : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun 𝓢 => IsAbsConfig g j 𝓑 𝓢 ∧ 𝓢 ⊆ Aab EH 𝓑) (Classical.decPred _) univ

theorem mem_Jpr {g j : ℕ} {EH 𝓑 𝓢 : Finset (Finset V)} :
    𝓢 ∈ Jpr g EH 𝓑 j ↔ IsAbsConfig g j 𝓑 𝓢 ∧ 𝓢 ⊆ Aab EH 𝓑 := by
  unfold Jpr
  rw [@mem_filter _ _ (Classical.decPred _)]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

/-- `𝔍_j`: `𝔍_j'` with redundancies removed (configurations fully including some configuration of
`𝔍_{j'}'`, `4 ≤ j' < j`). -/
noncomputable def Jab (g : ℕ) (EH 𝓑 : Finset (Finset V)) (j : ℕ) : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun 𝓢 => ∀ j' ∈ Ico 4 j, ∀ 𝓢' ∈ Jpr g EH 𝓑 j', ¬ 𝓢' ⊆ 𝓢)
    (Classical.decPred _) (Jpr g EH 𝓑 j)

theorem mem_Jab {g j : ℕ} {EH 𝓑 𝓢 : Finset (Finset V)} :
    𝓢 ∈ Jab g EH 𝓑 j ↔ 𝓢 ∈ Jpr g EH 𝓑 j ∧ ∀ j' ∈ Ico 4 j, ∀ 𝓢' ∈ Jpr g EH 𝓑 j', ¬ 𝓢' ⊆ 𝓢 := by
  unfold Jab
  rw [@mem_filter _ _ (Classical.decPred _)]

variable {EH 𝓑 : Finset (Finset V)} {VH : Finset V}

/-- A triangle of `G` with a vertex outside `V(H)` is available. -/
theorem mem_Aab_of_out (hB : ∀ K ∈ 𝓑, K ⊆ VH) {T : Finset V} (hT : T.card = 3)
    (hE : tEdges T ⊆ Gab EH) (hout : ¬ T ⊆ VH) : T ∈ Aab EH 𝓑 := by
  obtain ⟨v, hvT, hvH⟩ := not_subset.1 hout
  refine mem_Aab.2 ⟨hT, hE, fun hTB => hout (hB T hTB), fun j 𝓔 hsub hT𝓔 hErd => ?_⟩
  refine hErd.not_unique hT𝓔 hvT fun T' hT' hvT' => ?_
  rcases mem_insert.1 (hsub hT') with h | h
  · exact h
  · exact absurd (hB T' h hvT') hvH

theorem Jab_sub {g j : ℕ} {𝓢 : Finset (Finset V)} (h : 𝓢 ∈ Jab g EH 𝓑 j) :
    𝓢 ⊆ Aab EH 𝓑 ∧ 𝓢.card + 2 = j :=
  ⟨(mem_Jpr.1 (mem_Jab.1 h).1).2, (mem_Jpr.1 (mem_Jab.1 h).1).1.1⟩

/-- No configuration of `⋃_j 𝔍_j` contains another. -/
theorem Jab_antichain {g a b : ℕ} {𝓢 𝓢' : Finset (Finset V)}
    (hS : 𝓢 ∈ Jab g EH 𝓑 a) (hS' : 𝓢' ∈ Jab g EH 𝓑 b) (hb : 4 ≤ b) (hsub : 𝓢' ⊆ 𝓢) :
    𝓢' = 𝓢 := by
  by_contra hne
  have hlt : 𝓢'.card < 𝓢.card := card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, hne⟩)
  have h1 := (Jab_sub hS).2
  have h2 := (Jab_sub hS').2
  exact (mem_Jab.1 hS).2 b (mem_Ico.2 ⟨hb, by omega⟩) 𝓢' (mem_Jab.1 hS').1 hsub

/-! ### Edge degrees -/

theorem deg_edge_lower (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH) {e : Finset V}
    (he : e ∈ Gab EH) :
    Fintype.card V ≤ ((Aab EH 𝓑).filter (fun T => e ⊆ T)).card + 2 + VH.card := by
  obtain ⟨he2, heH⟩ := mem_Gab.1 he
  have hW : Fintype.card V ≤ (univ \ (VH ∪ e)).card + 2 + VH.card := by
    rw [card_univ_sdiff]
    have := card_union_le VH e
    have := card_le_univ (VH ∪ e)
    omega
  refine hW.trans (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
  refine card_le_card_of_injOn (fun w => insert w e) (fun w hw => ?_) (fun w hw w' hw' h => ?_)
  · have hw' := mem_sdiff.1 hw
    have hwH : w ∉ VH := fun h => hw'.2 (mem_union_left _ h)
    have hwe : w ∉ e := fun h => hw'.2 (mem_union_right _ h)
    refine mem_filter.2 ⟨mem_Aab_of_out hB (by rw [card_insert_of_notMem hwe, he2])
      (fun f hf => ?_) (fun hsub => hwH (hsub (mem_insert_self w e))), subset_insert w e⟩
    obtain ⟨hfs, hf2⟩ := mem_tEdges.1 hf
    refine mem_Gab.2 ⟨hf2, fun hfH => ?_⟩
    by_cases hwf : w ∈ f
    · exact hwH (hEH f hfH hwf)
    · have hfe : f ⊆ e := fun x hx => by
        rcases mem_insert.1 (hfs hx) with rfl | h
        · exact absurd hx hwf
        · exact h
      have : f = e := eq_of_subset_of_card_le hfe (by rw [he2, hf2])
      exact heH (this ▸ hfH)
  · have hwe : w ∉ e := fun h => (mem_sdiff.1 hw).2 (mem_union_right _ h)
    have hmem : w ∈ insert w' e := (show insert w e = insert w' e from h) ▸ mem_insert_self w e
    rcases mem_insert.1 hmem with h1 | h1
    · exact h1
    · exact absurd h1 hwe

theorem deg_edge_upper {e : Finset V} (he : e ∈ Gab EH) :
    ((Aab EH 𝓑).filter (fun T => e ⊆ T)).card + 2 ≤ Fintype.card V := by
  obtain ⟨he2, -⟩ := mem_Gab.1 he
  have hsub : (Aab EH 𝓑).filter (fun T => e ⊆ T) ⊆ (univ \ e).image (fun w => insert w e) := by
    intro T hT
    obtain ⟨hTA, heT⟩ := mem_filter.1 hT
    have hT3 := (mem_Aab.1 hTA).1
    have hc : (T \ e).card = 1 := by rw [card_sdiff_of_subset heT, hT3, he2]
    obtain ⟨w, hw⟩ := card_eq_one.1 hc
    have hwT : w ∈ T \ e := hw ▸ mem_singleton_self w
    refine mem_image.2 ⟨w, mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hwT).2⟩, ?_⟩
    rw [← insert_eq_of_mem (mem_sdiff.1 hwT).1]
    ext x
    simp only [mem_insert]
    constructor
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · exact Or.inr (heT hx)
    · rintro (rfl | hx)
      · exact Or.inl rfl
      · by_cases hxe : x ∈ e
        · exact Or.inr hxe
        · have : x ∈ T \ e := mem_sdiff.2 ⟨hx, hxe⟩
          rw [hw, mem_singleton] at this
          exact Or.inl this
  have h1 := (card_le_card hsub).trans card_image_le
  rw [card_univ_sdiff, he2] at h1
  have h2 : 2 ≤ Fintype.card V := he2 ▸ card_le_univ e
  omega

omit [Fintype V] in
/-- `Σ_{e ∈ E} #{T ∈ 𝒜 : e ⊆ T} = 3|𝒜|`. -/
theorem sum_deg_edge (E A : Finset (Finset V)) (hE : ∀ e ∈ E, e.card = 2)
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ E) :
    ∑ e ∈ E, (A.filter (fun T => e ⊆ T)).card = 3 * A.card := by
  have hswap : ∑ e ∈ E, (A.filter (fun T => e ⊆ T)).card =
      ∑ T ∈ A, (E.filter (fun e => e ⊆ T)).card := by
    simp_rw [card_filter]
    exact sum_comm
  rw [hswap, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  have : E.filter (fun e => e ⊆ T) = tEdges T := by
    ext e
    rw [mem_filter, mem_tEdges]
    exact ⟨fun h => ⟨h.2, hE e h.1⟩, fun h => ⟨(hA T hT).2 (mem_tEdges.2 h), h.1⟩⟩
  rw [this, card_tEdges_three' (hA T hT).1]
where
  card_tEdges_three' {T : Finset V} (hT : T.card = 3) : (tEdges T).card = 3 := by
    unfold tEdges; rw [card_powersetCard, hT]; rfl

omit [Fintype V] in
/-- `Σ_{T ∈ 𝒜} #{𝓢 ∈ 𝔍 : T ∈ 𝓢} = m |𝔍|` when every `𝓢 ∈ 𝔍` is an `m`-subset of `𝒜`. -/
theorem sum_deg_cfg (A : Finset (Finset V)) (J : Finset (Finset (Finset V))) (m : ℕ)
    (hJ : ∀ 𝓢 ∈ J, 𝓢 ⊆ A ∧ 𝓢.card = m) :
    ∑ T ∈ A, (J.filter (fun 𝓢 => T ∈ 𝓢)).card = m * J.card := by
  have hswap : ∑ T ∈ A, (J.filter (fun 𝓢 => T ∈ 𝓢)).card =
      ∑ 𝓢 ∈ J, (A.filter (fun T => T ∈ 𝓢)).card := by
    simp_rw [card_filter]
    exact sum_comm
  rw [hswap, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun 𝓢 h𝓢 => ?_
  rw [filter_mem_eq_inter, inter_eq_right.2 (hJ 𝓢 h𝓢).1, (hJ 𝓢 h𝓢).2]

/-! ### Configuration degrees -/

/-- An Erdős `j`-configuration through `T ∈ 𝒜` meeting `V(H)` only inside `T` lies in `𝔍_j`. -/
theorem mem_Jab_of_erdos (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH) {g j : ℕ}
    (hjg : j ≤ g) {T : Finset V} (hTA : T ∈ Aab EH 𝓑) {𝓔 : Finset (Finset V)}
    (hE : IsErdos j 𝓔) (hT : T ∈ 𝓔) (hloc : ∀ u ∈ VH, u ∈ vset 𝓔 → u ∈ T) :
    𝓔 ∈ Jab g EH 𝓑 j := by
  have hlin := hE.isLinear
  have hT3 := (mem_Aab.1 hTA).1
  have hTB := (mem_Aab.1 hTA).2.2.1
  have hsubA : 𝓔 ⊆ Aab EH 𝓑 := by
    intro T' hT'
    by_cases heq : T' = T
    · rw [heq]; exact hTA
    have hT'3 := hE.2.1 T' hT'
    have hTT' := hlin T' hT' T hT heq
    refine mem_Aab_of_out hB hT'3 (fun f hf => ?_) (fun hsub => ?_)
    · obtain ⟨hfT', hf2⟩ := mem_tEdges.1 hf
      refine mem_Gab.2 ⟨hf2, fun hfH => ?_⟩
      have hfT : f ⊆ T := fun x hx => hloc x (hEH f hfH hx) (mem_vset.2 ⟨T', hT', hfT' hx⟩)
      have := card_le_card (subset_inter hfT' hfT)
      omega
    · have hT'T : T' ⊆ T := fun x hx => hloc x (hsub hx) (mem_vset.2 ⟨T', hT', hx⟩)
      exact heq (eq_of_subset_of_card_le hT'T (by rw [hT3, hT'3]))
  have habs : IsAbsConfig g j 𝓑 𝓔 :=
    ⟨hE.2.2.1, ∅, empty_subset _, disjoint_empty_left _, by simpa using hjg, by simpa using hE⟩
  refine mem_Jab.2 ⟨mem_Jpr.2 ⟨habs, hsubA⟩, fun j' hj' 𝓢' h𝓢' hsub => ?_⟩
  obtain ⟨⟨hc', 𝓚, hK𝓑, hdisj, hle, hE'⟩, -⟩ := mem_Jpr.1 h𝓢'
  have hj'4 := (mem_Ico.1 hj').1
  have hj'j := (mem_Ico.1 hj').2
  have hlt : 𝓢'.card < 𝓔.card := by have := hE.2.2.1; omega
  rcases 𝓚.eq_empty_or_nonempty with hK0 | hK
  · subst hK0
    rw [union_empty, card_empty, add_zero] at hE'
    exact not_isErdos_of_ssub hE hsub hlt hE'
  · obtain ⟨h3, h4⟩ := absorb_touch hdisj hE' (by omega) hK
    have hin : vset 𝓚 ∩ vset 𝓢' ⊆ T := fun x hx => by
      obtain ⟨hxK, hxS⟩ := mem_inter.1 hx
      obtain ⟨K, hK', hxK'⟩ := mem_vset.1 hxK
      exact hloc x (hB K (hK𝓑 hK') hxK') (vset_mono hsub hxS)
    have hc3 := card_le_card hin
    rw [hT3] at hc3
    have hK1 : 𝓚.card = 1 := by
      have := card_pos.2 hK
      by_contra hne
      have := h4 (by omega)
      omega
    obtain ⟨K, rfl⟩ := card_eq_one.1 hK1
    have hvK : vset ({K} : Finset (Finset V)) = K := by simp [vset]
    rw [hvK] at hin h3
    have hK3 : K.card = 3 := hE'.2.1 K (mem_union_right _ (mem_singleton_self K))
    have hKT : K ∩ vset 𝓢' = T := eq_of_subset_of_card_le hin (by omega)
    have hTK : T ⊆ K := hKT ▸ inter_subset_left
    have hKeq : T = K := eq_of_subset_of_card_le hTK (by omega)
    exact hTB (by rw [hKeq]; exact hK𝓑 (mem_singleton_self K))

/-- **Lower bound for `d_j(T)`.** -/
theorem deg_lower (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH) {g j : ℕ} (hjg : j ≤ g)
    {T : Finset V} (hTA : T ∈ Aab EH 𝓑) :
    (erdosContaining j {T}).card ≤ ((Jab g EH 𝓑 j).filter (fun 𝓢 => T ∈ 𝓢)).card +
      VH.card * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) := by
  have hsub : erdosContaining j {T} ⊆ (Jab g EH 𝓑 j).filter (fun 𝓢 => T ∈ 𝓢) ∪
      (VH \ T).biUnion (fun u => erdosThrough j (insert u T)) := by
    intro 𝓔 h𝓔
    obtain ⟨hE, hT⟩ := mem_erdosContaining.1 h𝓔
    rw [singleton_subset_iff] at hT
    by_cases hloc : ∀ u ∈ VH, u ∈ vset 𝓔 → u ∈ T
    · exact mem_union_left _ (mem_filter.2 ⟨mem_Jab_of_erdos hB hEH hjg hTA hE hT hloc, hT⟩)
    · push Not at hloc
      obtain ⟨u, huH, huE, huT⟩ := hloc
      refine mem_union_right _ (mem_biUnion.2 ⟨u, mem_sdiff.2 ⟨huH, huT⟩,
        mem_erdosThrough.2 ⟨hE, ?_⟩⟩)
      exact insert_subset huE (subset_vset hT)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  have hT3 := (mem_Aab.1 hTA).1
  calc ∑ u ∈ VH \ T, (erdosThrough j (insert u T)).card
      ≤ ∑ _u ∈ VH \ T, 2 ^ (g.choose 3) * Fintype.card V ^ (j - 4) := by
        refine sum_le_sum fun u hu => (card_erdosThrough_le j _).trans ?_
        rw [card_insert_of_notMem (mem_sdiff.1 hu).2, hT3]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 3 hjg))
          le_rfl
    _ = (VH \ T).card * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ VH.card * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) :=
        Nat.mul_le_mul_right _ (card_le_card sdiff_subset)

/-- **Upper bound for `d_j(T)`.** -/
theorem deg_upper {g j : ℕ} (hj4 : 4 ≤ j) {T : Finset V} (hTA : T ∈ Aab EH 𝓑) :
    ((Jab g EH 𝓑 j).filter (fun 𝓢 => T ∈ 𝓢)).card ≤ (erdosContaining j {T}).card +
      (𝓑.card + 1) ^ g * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) := by
  set Ks := (𝓑.powerset.filter (fun 𝓚 => 𝓚.card ≤ g)).filter
    (fun 𝓚 => 𝓚.Nonempty ∧ j + 𝓚.card ≤ g) with hKs
  have hTB := (mem_Aab.1 hTA).2.2.1
  have hsub : (Jab g EH 𝓑 j).filter (fun 𝓢 => T ∈ 𝓢) ⊆ erdosContaining j {T} ∪
      Ks.biUnion (fun 𝓚 =>
        (erdosContaining (j + 𝓚.card) (insert T 𝓚)).image (fun 𝓔 => 𝓔 \ 𝓚)) := by
    intro S hS
    obtain ⟨hSJ, hTS⟩ := mem_filter.1 hS
    obtain ⟨⟨hc, 𝓚, hK𝓑, hdisj, hle, hE⟩, -⟩ := mem_Jpr.1 (mem_Jab.1 hSJ).1
    rcases 𝓚.eq_empty_or_nonempty with hK0 | hK
    · subst hK0
      rw [union_empty, card_empty, add_zero] at hE
      exact mem_union_left _ (mem_erdosContaining.2 ⟨hE, singleton_subset_iff.2 hTS⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨𝓚, mem_filter.2 ⟨mem_filter.2
        ⟨mem_powerset.2 hK𝓑, by omega⟩, hK, hle⟩, mem_image.2 ⟨S ∪ 𝓚, mem_erdosContaining.2
        ⟨hE, insert_subset (mem_union_left _ hTS) subset_union_right⟩,
        union_sdiff_cancel_right hdisj.symm⟩⟩)
  refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  refine card_biUnion_le.trans ?_
  calc ∑ 𝓚 ∈ Ks, ((erdosContaining (j + 𝓚.card) (insert T 𝓚)).image (fun 𝓔 => 𝓔 \ 𝓚)).card
      ≤ ∑ _𝓚 ∈ Ks, 2 ^ (g.choose 3) * Fintype.card V ^ (j - 4) := by
        refine sum_le_sum fun 𝓚 h𝓚 => card_image_le.trans ?_
        obtain ⟨h1, hK, hle⟩ := mem_filter.1 h𝓚
        have hTK : T ∉ 𝓚 := fun h => hTB (mem_powerset.1 (mem_filter.1 h1).1 h)
        refine (card_erdosContaining_le _ (insert_nonempty _ _)).trans ?_
        have hK1 := card_pos.2 hK
        have hvj : vj (j + 𝓚.card) (insert T 𝓚) = 𝓚.card + 4 := by
          unfold vj
          rw [card_insert_of_notMem hTK]
          split_ifs with h <;> omega
        rw [hvj]
        exact Nat.mul_le_mul (Nat.pow_le_pow_right (by norm_num) (Nat.choose_le_choose 3 hle))
          (le_of_eq (by congr 1; omega))
    _ = Ks.card * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) := by rw [sum_const, smul_eq_mul]
    _ ≤ (𝓑.card + 1) ^ g * (2 ^ (g.choose 3) * Fintype.card V ^ (j - 4)) :=
        Nat.mul_le_mul_right _ ((card_filter_le _ _).trans (card_small_subsets 𝓑 g))

/-- Deviation from the average: if `c − r₂ ≤ d(T) ≤ c + r₁` on `A ≠ ∅`, then
`|d(T) − Σ d / |A|| ≤ r₁ + r₂`. -/
theorem abs_sub_avg_le {ι : Type*} (A : Finset ι) (d : ι → ℝ) (c r1 r2 : ℝ)
    (hd : ∀ T ∈ A, c - r2 ≤ d T ∧ d T ≤ c + r1) {T : ι} (hT : T ∈ A) :
    |d T - (∑ T' ∈ A, d T') / A.card| ≤ r1 + r2 := by
  have hpos : (0 : ℝ) < A.card := by exact_mod_cast card_pos.2 ⟨T, hT⟩
  have hs1 : ∑ T' ∈ A, d T' ≤ A.card * (c + r1) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun T' h => (hd T' h).2
  have hs2 : (A.card : ℝ) * (c - r2) ≤ ∑ T' ∈ A, d T' := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum fun T' h => (hd T' h).1
  have h1 : (∑ T' ∈ A, d T') / A.card ≤ c + r1 := by
    rw [div_le_iff₀ hpos]; linarith
  have h2 : c - r2 ≤ (∑ T' ∈ A, d T') / A.card := by
    rw [le_div_iff₀ hpos]; linarith
  obtain ⟨h3, h4⟩ := hd T hT
  rw [abs_le]
  constructor <;> linarith

end KSSS.P810
