/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810

/-!
# §8.4: the extension statistic of Prop. 8.10(2), combinatorics

For a set of edges `Q` and a set of vertices `U`,
`Y_Q(t) = {u ∈ U : xyu ∈ 𝒜(t) for every xy ∈ Q}` (`YQ`). The statistic is frozen as soon as an
edge of `Q` is covered (issue 47): the steps that count are those with `T* ∉ 𝒳_Q` (`XQ`).

* `YQ_stepT`: `u` survives the choice of `T*` iff `T* ∉ K_u = ⋃_{e ∈ Q} ({eu} ∪ 𝒯_{eu})` (`KQ`);
* **`sum_YQ_drop`**: `Σ_{T* ∈ 𝒜 ∖ 𝒳_Q} (|Y| − |Y(after T*)|) = Σ_{u ∈ Y} |(𝒜 ∖ 𝒳_Q) ∩ K_u|` (exact Step 1);
* **`rate_le`**, **`rate_ge`**: `|(𝒜 ∖ 𝒳_Q) ∩ K_u| = Σ_{x ∈ V(Q)} |𝒳_{xu}| + Σ_{e ∈ Q} |cfgThr(eu)|` up to the
  overlap error `ovQ = m² + q²W + mqh + mq + q²h` (`m = |V(Q)|`, `q = |Q|`), where `h` bounds `|𝒳_f ∩ 𝒯_T|`
  (Theorem 8.4) and `W` bounds `|cfgThr T ∩ cfgThr T'|` for all distinct `T, T'` (issue 48: the pairs
  sharing an edge `xu` are covered by `W`, a crude count of Lemma 8.6 type);
* `card_cfgThr_eq`: `|cfgThr T| = |𝒯_T| − Σ_{f ⊆ T}|𝒳_f| + 3` for linear forbidden configurations;
* **`YQ_drop_le`**: one step removes at most `3 + Σ_{e∈Q} #{u ∈ Y : T* ∈ 𝒯_{eu}}` vertices;
* **`genQ_exit`**: Freedman at a fixed exit time for a statistic frozen by a good event and by the
  covering of `Q`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- `Y_Q`: the vertices `u ∈ U` with `eu ∈ 𝒜` for every `e ∈ Q`. -/
def YQ (Q : Finset (Finset V)) (U : Finset V) (S : PState V) : Finset V :=
  U.filter (fun u => ∀ e ∈ Q, insert u e ∈ S.A)

/-- `𝒳_Q`: the available triangles containing an edge of `Q`. -/
def XQ (Q : Finset (Finset V)) (S : PState V) : Finset (Finset V) :=
  S.A.filter (fun T => ∃ e ∈ Q, e ⊆ T)

/-- `K_u`: the choices `T*` that remove `u` from `Y_Q`. -/
def KQ (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (S : PState V) (u : V) :
    Finset (Finset V) :=
  Q.biUnion (fun e => insert (insert u e) (threats 𝔍 S (insert u e)))

/-- The overlap error. -/
noncomputable def ovQ (m q h W : ℝ) : ℝ := m ^ 2 + q ^ 2 * W + m * q * h + m * q + q ^ 2 * h

/-! ### Basic facts -/

theorem mem_YQ {Q : Finset (Finset V)} {U : Finset V} {S : PState V} {u : V} :
    u ∈ YQ Q U S ↔ u ∈ U ∧ ∀ e ∈ Q, insert u e ∈ S.A := mem_filter

/-- A vertex of `Y_Q` is not a vertex of `Q` (the triangles have three vertices). -/
theorem not_mem_vset_of_YQ {Q : Finset (Finset V)} {U : Finset V} {S : PState V}
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2) {u : V} (hu : u ∈ YQ Q U S) :
    u ∉ vset Q := by
  intro hv
  obtain ⟨e, he, hue⟩ := mem_biUnion.1 hv
  have h1 := hA3 _ ((mem_YQ.1 hu).2 e he)
  rw [insert_eq_of_mem (by simpa using hue), hQ2 e he] at h1
  omega

theorem not_mem_edge_of_YQ {Q : Finset (Finset V)} {U : Finset V} {S : PState V}
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2) {u : V} (hu : u ∈ YQ Q U S)
    {e : Finset V} (he : e ∈ Q) : u ∉ e := fun h =>
  not_mem_vset_of_YQ hA3 hQ2 hu (mem_biUnion.2 ⟨e, he, by simpa using h⟩)

theorem card_insert_edge {e : Finset V} {u : V} (he : e.card = 2) (hu : u ∉ e) :
    (insert u e).card = 3 := by
  rw [card_insert_of_notMem hu, he]

/-- Edges of available triangles are uncovered. -/
theorem mem_uncov_of_A {𝔍 : Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)}
    {S : PState V} (hI : Inv 𝔍 S) (hAA : S.A ⊆ A0) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    {T f : Finset V} (hT : T ∈ S.A) (hf : f ⊆ T) (hf2 : f.card = 2) : f ∈ uncov E0 S := by
  refine mem_sdiff.2 ⟨hA0E T (hAA hT) (mem_tEdges.2 ⟨hf, hf2⟩), fun hc => ?_⟩
  obtain ⟨-, T', hT', hfT'⟩ := mem_edgesOf.1 hc
  have h1 := hI.1 T hT T' hT'
  have h2 := card_le_card (subset_inter hf hfT')
  omega

/-- At most one triangle contains a set of at least three vertices. -/
theorem card_tri_sup_le {A : Finset (Finset V)} (hA3 : ∀ T ∈ A, T.card = 3) {Z : Finset V}
    (hZ : 3 ≤ Z.card) : (A.filter (fun T => Z ⊆ T)).card ≤ 1 := by
  refine card_le_one.2 fun T hT T' hT' => ?_
  obtain ⟨hTA, hZT⟩ := mem_filter.1 hT
  obtain ⟨hT'A, hZT'⟩ := mem_filter.1 hT'
  have e1 : Z = T := eq_of_subset_of_card_le hZT (by rw [hA3 T hTA]; exact hZ)
  have e2 : Z = T' := eq_of_subset_of_card_le hZT' (by rw [hA3 T' hT'A]; exact hZ)
  rw [← e1, ← e2]

/-- Threats are symmetric. -/
theorem mem_threats_comm (𝔍 : Finset (Finset (Finset V))) {S : PState V} {T T' : Finset V}
    (hT : T ∈ S.A) (hT' : T' ∈ S.A) : T' ∈ threats 𝔍 S T ↔ T ∈ threats 𝔍 S T' := by
  unfold threats
  simp only [mem_filter]
  constructor
  · rintro ⟨-, hne, h⟩
    refine ⟨hT, Ne.symm hne, ?_⟩
    rw [inter_comm, insert_comm]; exact h
  · rintro ⟨-, hne, h⟩
    refine ⟨hT', Ne.symm hne, ?_⟩
    rw [inter_comm, insert_comm]; exact h

/-- Members of `cfgThr T` meet `T` in at most one vertex when the configurations are linear. -/
theorem card_inter_of_cfgThr {𝔍 : Finset (Finset (Finset V))} {S : PState V}
    (hlin : ∀ 𝓔 ∈ 𝔍, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1) {T Ts : Finset V}
    (h : Ts ∈ cfgThr 𝔍 S T) : (T ∩ Ts).card ≤ 1 := by
  obtain ⟨E, hE, hTs⟩ := mem_biUnion.1 h
  obtain ⟨hne, hf⟩ := mem_erase.1 hTs
  obtain ⟨hE𝔍, hTE, -, -⟩ := mem_filter.1 hE
  exact hlin E hE𝔍 T hTE Ts (mem_freeA.1 hf).1 (Ne.symm hne)

theorem cfgThr_subset_threats {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) {T : Finset V} (hT : T ∈ S.A) : cfgThr 𝔍 S T ⊆ threats 𝔍 S T := by
  rw [threats_eq hI hCA hT]; exact subset_union_right

theorem cfgThr_subset_A {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) {T : Finset V} (hT : T ∈ S.A) : cfgThr 𝔍 S T ⊆ S.A := fun Ts h =>
  (mem_filter.1 (cfgThr_subset_threats hI hCA hT h)).1

/-- `|cfgThr T| = |𝒯_T| − Σ_{f ⊆ T} |𝒳_f| + 3` for linear configurations. -/
theorem card_cfgThr_eq {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hlin : ∀ 𝓔 ∈ 𝔍, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1) {T : Finset V}
    (hT : T ∈ S.A) :
    ((cfgThr 𝔍 S T).card : ℝ) = (threats 𝔍 S T).card - ∑ f ∈ tEdges T, ((Xe S f).card : ℝ) + 3 := by
  have hdisj : Disjoint (edgeThr S T) (cfgThr 𝔍 S T) := by
    rw [Finset.disjoint_left]
    intro Ts h1 h2
    obtain ⟨f, hf, hTs⟩ := mem_biUnion.1 h1
    obtain ⟨-, hX⟩ := mem_erase.1 hTs
    obtain ⟨hfT, hf2⟩ := mem_tEdges.1 hf
    have h3 := card_le_card (subset_inter hfT (mem_filter.1 hX).2)
    have h4 := card_inter_of_cfgThr hlin h2
    omega
  have hc := card_union_of_disjoint hdisj
  rw [← threats_eq hI hCA hT] at hc
  have he := card_edgeThr hA3 hT
  have he' : ((edgeThr S T).card : ℝ) + 3 = ∑ f ∈ tEdges T, ((Xe S f).card : ℝ) := by
    exact_mod_cast he
  have hc' : ((threats 𝔍 S T).card : ℝ) = (edgeThr S T).card + (cfgThr 𝔍 S T).card := by
    exact_mod_cast hc
  linarith

/-! ### Step 1 -/

theorem YQ_stepT (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (U : Finset V)
    {S : PState V} (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) {Ts : Finset V} (hTs : Ts ∈ S.A) :
    YQ Q U (stepT 𝔍 S Ts) = (YQ Q U S).filter (fun u => Ts ∉ KQ 𝔍 Q S u) := by
  ext u
  simp only [YQ, mem_filter, KQ, mem_biUnion, mem_insert, not_exists, not_and]
  constructor
  · rintro ⟨hu, hall⟩
    have hA : ∀ e ∈ Q, insert u e ∈ S.A := fun e he => stepT_A_subset 𝔍 S Ts (hall e he)
    refine ⟨⟨hu, hA⟩, fun e he hor => ?_⟩
    have := (mem_stepT_iff 𝔍 S (hA e he) hTs (hA2 _ (hA e he))).1 (hall e he)
    rcases hor with h | h
    · exact this.1 h
    · exact this.2 h
  · rintro ⟨⟨hu, hA⟩, hK⟩
    refine ⟨hu, fun e he => (mem_stepT_iff 𝔍 S (hA e he) hTs (hA2 _ (hA e he))).2
      ⟨fun h => hK e he (Or.inl h), fun h => hK e he (Or.inr h)⟩⟩

theorem card_YQ_drop (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (U : Finset V)
    {S : PState V} (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) {Ts : Finset V} (hTs : Ts ∈ S.A) :
    ((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S Ts)).card =
      ((YQ Q U S).filter (fun u => Ts ∈ KQ 𝔍 Q S u)).card := by
  rw [YQ_stepT 𝔍 Q U hA2 hTs]
  have h := card_filter_add_card_filter_not (s := YQ Q U S) (fun u => Ts ∈ KQ 𝔍 Q S u)
  have h' : (((YQ Q U S).filter (fun u => Ts ∈ KQ 𝔍 Q S u)).card : ℝ) +
      ((YQ Q U S).filter (fun u => Ts ∉ KQ 𝔍 Q S u)).card = (YQ Q U S).card := by
    exact_mod_cast h
  linarith

/-- **Step 1 for `Y_Q`**: the total decrease over the choices `T* ∈ 𝒜 ∖ 𝒳_Q`. -/
theorem sum_YQ_drop (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (U : Finset V)
    {S : PState V} (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) :
    ∑ Ts ∈ S.A \ XQ Q S, (((YQ Q U S).card : ℝ) - (YQ Q U (stepT 𝔍 S Ts)).card) =
      ∑ u ∈ YQ Q U S, (((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card : ℝ) := by
  rw [sum_congr rfl fun Ts hTs => card_YQ_drop 𝔍 Q U hA2 (mem_sdiff.1 hTs).1]
  have hN : ∑ Ts ∈ S.A \ XQ Q S, ((YQ Q U S).filter (fun u => Ts ∈ KQ 𝔍 Q S u)).card =
      ∑ u ∈ YQ Q U S, ((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card := by
    simp only [card_filter]
    exact sum_comm
  exact_mod_cast hN

/-- One step removes at most `3 + Σ_{e∈Q} #{u ∈ Y : T* ∈ 𝒯_{eu}}` vertices. -/
theorem YQ_drop_le (𝔍 : Finset (Finset (Finset V))) (Q : Finset (Finset V)) (U : Finset V)
    (S : PState V) {Ts : Finset V} (hTs3 : Ts.card = 3) :
    ((YQ Q U S).filter (fun u => Ts ∈ KQ 𝔍 Q S u)).card ≤
      3 + ∑ e ∈ Q, ((YQ Q U S).filter (fun u => Ts ∈ threats 𝔍 S (insert u e))).card := by
  have hsub : (YQ Q U S).filter (fun u => Ts ∈ KQ 𝔍 Q S u) ⊆
      Ts ∪ Q.biUnion (fun e => (YQ Q U S).filter (fun u => Ts ∈ threats 𝔍 S (insert u e))) := by
    intro u hu
    obtain ⟨huY, hK⟩ := mem_filter.1 hu
    obtain ⟨e, he, hTs⟩ := mem_biUnion.1 hK
    rcases mem_insert.1 hTs with h | h
    · exact mem_union_left _ (h ▸ mem_insert_self u e)
    · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_filter.2 ⟨huY, h⟩⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ Ts.card + (Q.biUnion (fun e =>
          (YQ Q U S).filter (fun u => Ts ∈ threats 𝔍 S (insert u e)))).card := card_union_le _ _
    _ ≤ _ := by rw [hTs3]; exact Nat.add_le_add_left card_biUnion_le _

/-! ### Inclusion–exclusion -/

/-- `Σ_i |A_i| ≤ |⋃_i A_i| + Σ_i Σ_{j ≠ i} |A_i ∩ A_j|`. -/
theorem sum_card_le_biUnion {ι α : Type*} [DecidableEq ι] [DecidableEq α] (I : Finset ι)
    (A : ι → Finset α) :
    ∑ i ∈ I, (A i).card ≤ (I.biUnion A).card + ∑ i ∈ I, ∑ j ∈ I.erase i, (A i ∩ A j).card := by
  induction I using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, biUnion_insert, sum_insert ha, erase_insert ha]
    have h1 := card_union_add_card_inter (A a) (s.biUnion A)
    have h2 : (A a ∩ s.biUnion A).card ≤ ∑ j ∈ s, (A a ∩ A j).card := by
      rw [inter_biUnion]; exact card_biUnion_le
    have h3 : ∑ i ∈ s, ∑ j ∈ s.erase i, (A i ∩ A j).card ≤
        ∑ i ∈ s, ∑ j ∈ (insert a s).erase i, (A i ∩ A j).card := by
      refine sum_le_sum fun i hi => sum_le_sum_of_subset ?_
      intro j hj
      obtain ⟨hji, hjs⟩ := mem_erase.1 hj
      exact mem_erase.2 ⟨hji, mem_insert_of_mem hjs⟩
    omega

/-! ### The rate `|(𝒜 ∖ 𝒳_Q) ∩ K_u|` -/

section Rate

variable {𝔍 : Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {Q : Finset (Finset V)}
  {U : Finset V} {S : PState V}

/-- **Upper bound for the rate.** -/
theorem rate_le (hI : Inv 𝔍 S) (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2)
    {u : V} (hu : u ∈ YQ Q U S) :
    ((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card ≤
      ∑ x ∈ vset Q, (Xe S {x, u}).card + ∑ e ∈ Q, (cfgThr 𝔍 S (insert u e)).card := by
  have hCA : CADisj S := cADisj_of_inv hI fun T hT => by rw [hA3 T hT]; omega
  have hsub : (S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u) ⊆
      (vset Q).biUnion (fun x => Xe S {x, u}) ∪ Q.biUnion (fun e => cfgThr 𝔍 S (insert u e)) := by
    intro Ts hTs
    obtain ⟨hTsA', hK⟩ := mem_filter.1 hTs
    obtain ⟨hTsA, hTsX⟩ := mem_sdiff.1 hTsA'
    have hnX : ∀ f ∈ Q, ¬ f ⊆ Ts := fun f hf hfT => hTsX (mem_filter.2 ⟨hTsA, f, hf, hfT⟩)
    obtain ⟨e, he, hTsK⟩ := mem_biUnion.1 hK
    have heuA := (mem_YQ.1 hu).2 e he
    rcases mem_insert.1 hTsK with h | h
    · exact absurd (h ▸ subset_insert u e) (hnX e he)
    · rw [threats_eq hI hCA heuA] at h
      rcases mem_union.1 h with h1 | h1
      · obtain ⟨f, hf, hTs'⟩ := mem_biUnion.1 h1
        obtain ⟨-, hX⟩ := mem_erase.1 hTs'
        obtain ⟨hfT, hf2⟩ := mem_tEdges.1 hf
        have hfTs := (mem_filter.1 hX).2
        by_cases huf : u ∈ f
        · -- `f = {x, u}` with `x ∈ e`
          obtain ⟨x, hxf, hxu⟩ : ∃ x ∈ f, x ≠ u := by
            by_contra hc
            push_neg at hc
            have : f ⊆ {u} := fun y hy => mem_singleton.2 (hc y hy)
            have := card_le_card this
            rw [card_singleton] at this
            omega
          have hxe : x ∈ e := by
            rcases mem_insert.1 (hfT hxf) with h' | h'
            · exact absurd h' hxu
            · exact h'
          refine mem_union_left _ (mem_biUnion.2 ⟨x, mem_biUnion.2 ⟨e, he, by simpa using hxe⟩, ?_⟩)
          refine mem_filter.2 ⟨hTsA, ?_⟩
          intro y hy
          rcases mem_insert.1 hy with rfl | hy'
          · exact hfTs hxf
          · rw [mem_singleton.1 hy']; exact hfTs huf
        · have hfe : f ⊆ e := fun y hy => by
            rcases mem_insert.1 (hfT hy) with h' | h'
            · exact absurd (h' ▸ hy) huf
            · exact h'
          have : f = e := eq_of_subset_of_card_le hfe (by rw [hQ2 e he, hf2])
          exact absurd (this ▸ hfTs) (hnX e he)
      · exact mem_union_right _ (mem_biUnion.2 ⟨e, he, h1⟩)
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ((vset Q).biUnion (fun x => Xe S {x, u})).card +
        (Q.biUnion (fun e => cfgThr 𝔍 S (insert u e))).card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add card_biUnion_le card_biUnion_le

theorem double_sum_le {ι : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ι → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → a i j ≤ c) :
    ∑ i ∈ I, ∑ j ∈ I.erase i, a i j ≤ (I.card : ℝ) ^ 2 * c := by
  calc ∑ i ∈ I, ∑ j ∈ I.erase i, a i j ≤ ∑ i ∈ I, ∑ _j ∈ I.erase i, c :=
        sum_le_sum fun i hi => sum_le_sum fun j hj =>
          h i hi j (mem_erase.1 hj).2 (Ne.symm (mem_erase.1 hj).1)
    _ ≤ ∑ _i ∈ I, ∑ _j ∈ I, c := sum_le_sum fun i _ =>
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun _ _ _ => hc
    _ = (I.card : ℝ) ^ 2 * c := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring

theorem card_pair_three {x x' u : V} (h1 : x ≠ x') (h2 : x ≠ u) (h3 : x' ≠ u) :
    (insert x (insert x' {u}) : Finset V).card = 3 := by
  rw [card_insert_of_notMem (by simp [h1, h2]), card_pair h3]

/-- (a) Two edges `xu, x'u` lie in at most one common triangle. -/
theorem card_Xe_pair_le {S : PState V} (hA3 : ∀ T ∈ S.A, T.card = 3) {x x' u : V} (h1 : x ≠ x')
    (h2 : x ≠ u) (h3 : x' ≠ u) : (Xe S {x, u} ∩ Xe S {x', u}).card ≤ 1 := by
  refine le_trans (card_le_card fun T hT => ?_) (card_tri_sup_le hA3 (Z := insert x (insert x' {u}))
    (by rw [card_pair_three h1 h2 h3]))
  obtain ⟨h1', h2'⟩ := mem_inter.1 hT
  obtain ⟨hTA, hxu⟩ := mem_filter.1 h1'
  have hx'u := (mem_filter.1 h2').2
  refine mem_filter.2 ⟨hTA, insert_subset (hxu (mem_insert_self _ _)) (insert_subset
    (hx'u (mem_insert_self _ _)) (singleton_subset_iff.2 (hxu (by simp))))⟩

/-- (d) An edge `xu` and an edge `f ∌ u` lie in at most one common triangle. -/
theorem card_Xe_inter_Xe_le {S : PState V} (hA3 : ∀ T ∈ S.A, T.card = 3) {x u : V} {f : Finset V}
    (hf : f.card = 2) (huf : u ∉ f) : (Xe S {x, u} ∩ Xe S f).card ≤ 1 := by
  refine le_trans (card_le_card fun T hT => ?_) (card_tri_sup_le hA3 (Z := insert u f)
    (by rw [card_insert_of_notMem huf, hf]))
  obtain ⟨h1', h2'⟩ := mem_inter.1 hT
  obtain ⟨hTA, hxu⟩ := mem_filter.1 h1'
  exact mem_filter.2 ⟨hTA, insert_subset (hxu (by simp)) (mem_filter.1 h2').2⟩

theorem XQ_subset (Q : Finset (Finset V)) (S : PState V) : XQ Q S ⊆ Q.biUnion (fun f => Xe S f) := by
  intro T hT
  obtain ⟨hTA, f, hf, hfT⟩ := mem_filter.1 hT
  exact mem_biUnion.2 ⟨f, hf, mem_filter.2 ⟨hTA, hfT⟩⟩

theorem insert_inj_of_notMem {u : V} {e e' : Finset V} (he : u ∉ e) (he' : u ∉ e')
    (h : insert u e = insert u e') : e = e' := by
  rw [← erase_insert he, ← erase_insert he', h]

/-- **Lower bound for the rate**: the overlaps are bounded by `ovQ`. -/
theorem rate_ge (hI : Inv 𝔍 S) (hAA : S.A ⊆ A0) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2) (hQE : Q ⊆ uncov E0 S)
    (hlin : ∀ 𝓔 ∈ 𝔍, ∀ T ∈ 𝓔, ∀ T' ∈ 𝓔, T ≠ T' → (T ∩ T').card ≤ 1) {h W : ℝ}
    (h0 : 0 ≤ h) (hW0 : 0 ≤ W)
    (hh : ∀ f ∈ uncov E0 S, ∀ T ∈ S.A, ¬ f ⊆ T → ((Xe S f ∩ threats 𝔍 S T).card : ℝ) ≤ h)
    (hW : ∀ T ∈ S.A, ∀ T' ∈ S.A, T ≠ T' → ((cfgThr 𝔍 S T ∩ cfgThr 𝔍 S T').card : ℝ) ≤ W)
    {u : V} (hu : u ∈ YQ Q U S) :
    ∑ x ∈ vset Q, ((Xe S {x, u}).card : ℝ) + ∑ e ∈ Q, ((cfgThr 𝔍 S (insert u e)).card : ℝ) -
        ovQ (vset Q).card Q.card h W ≤
      ((S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)).card := by
  classical
  have hCA : CADisj S := cADisj_of_inv hI fun T hT => by rw [hA3 T hT]; omega
  have huQ := not_mem_vset_of_YQ hA3 hQ2 hu
  have hue : ∀ e ∈ Q, u ∉ e := fun e he => not_mem_edge_of_YQ hA3 hQ2 hu he
  have heuA : ∀ e ∈ Q, insert u e ∈ S.A := (mem_YQ.1 hu).2
  have hxu : ∀ x ∈ vset Q, x ≠ u := fun x hx h => huQ (h ▸ hx)
  have hxQ : ∀ x ∈ vset Q, ∃ e ∈ Q, x ∈ e := fun x hx => by
    obtain ⟨e, he, hxe⟩ := mem_biUnion.1 hx
    exact ⟨e, he, by simpa using hxe⟩
  set A : V → Finset (Finset V) := fun x => Xe S {x, u} with hAdef
  set C : Finset V → Finset (Finset V) := fun e => cfgThr 𝔍 S (insert u e) with hCdef
  set X1 := (vset Q).biUnion A
  set X2 := Q.biUnion C
  set tgt := (S.A \ XQ Q S).filter (fun Ts => Ts ∈ KQ 𝔍 Q S u)
  -- the union minus `𝒳_Q` lies in the target
  have hsub : X1 ∪ X2 ⊆ tgt ∪ ((X1 ∪ X2) ∩ XQ Q S) := by
    intro T hT
    by_cases hTX : T ∈ XQ Q S
    · exact mem_union_right _ (mem_inter.2 ⟨hT, hTX⟩)
    refine mem_union_left _ (mem_filter.2 ⟨?_, ?_⟩)
    · rcases mem_union.1 hT with h1 | h1
      · obtain ⟨x, -, hTx⟩ := mem_biUnion.1 h1
        exact mem_sdiff.2 ⟨(mem_filter.1 hTx).1, hTX⟩
      · obtain ⟨e, he, hTe⟩ := mem_biUnion.1 h1
        exact mem_sdiff.2 ⟨cfgThr_subset_A hI hCA (heuA e he) hTe, hTX⟩
    · rcases mem_union.1 hT with h1 | h1
      · obtain ⟨x, hx, hTx⟩ := mem_biUnion.1 h1
        obtain ⟨hTA, hxuT⟩ := mem_filter.1 hTx
        obtain ⟨e, he, hxe⟩ := hxQ x hx
        refine mem_biUnion.2 ⟨e, he, ?_⟩
        by_cases hTeq : T = insert u e
        · exact hTeq ▸ mem_insert_self _ _
        · refine mem_insert_of_mem (mem_filter.2 ⟨hTA, hTeq, Or.inl ?_⟩)
          have hsub2 : ({x, u} : Finset V) ⊆ insert u e ∩ T :=
            subset_inter (insert_subset (mem_insert_of_mem hxe)
              (singleton_subset_iff.2 (mem_insert_self _ _))) hxuT
          have := card_le_card hsub2
          rwa [card_pair (hxu x hx)] at this
      · obtain ⟨e, he, hTe⟩ := mem_biUnion.1 h1
        exact mem_biUnion.2 ⟨e, he, mem_insert_of_mem
          (cfgThr_subset_threats hI hCA (heuA e he) hTe)⟩
  -- (a) pairs `xu, x'u`
  have hX1 : ∑ x ∈ vset Q, ((A x).card : ℝ) ≤ X1.card + ((vset Q).card : ℝ) ^ 2 * 1 := by
    have h1 := sum_card_le_biUnion (vset Q) A
    have h2 := double_sum_le (vset Q) (fun x x' => ((A x ∩ A x').card : ℝ)) zero_le_one
      (fun x hx x' hx' hne => by exact_mod_cast card_Xe_pair_le hA3 hne (hxu x hx) (hxu x' hx'))
    have h1' : ∑ x ∈ vset Q, ((A x).card : ℝ) ≤ X1.card +
        ∑ x ∈ vset Q, ∑ x' ∈ (vset Q).erase x, ((A x ∩ A x').card : ℝ) := by exact_mod_cast h1
    linarith
  -- (c) pairs `eu, e'u`
  have hX2 : ∑ e ∈ Q, ((C e).card : ℝ) ≤ X2.card + (Q.card : ℝ) ^ 2 * W := by
    have h1 := sum_card_le_biUnion Q C
    have h2 := double_sum_le Q (fun e e' => ((C e ∩ C e').card : ℝ)) hW0
      (fun e he e' he' hne => hW _ (heuA e he) _ (heuA e' he')
        (fun h' => hne (insert_inj_of_notMem (hue e he) (hue e' he') h')))
    have h1' : ∑ e ∈ Q, ((C e).card : ℝ) ≤ X2.card +
        ∑ e ∈ Q, ∑ e' ∈ Q.erase e, ((C e ∩ C e').card : ℝ) := by exact_mod_cast h1
    linarith
  -- (b) `xu` against `cfgThr(eu)`
  have hb : ∀ x ∈ vset Q, ∀ e ∈ Q, ((A x ∩ C e).card : ℝ) ≤ h := by
    intro x hx e he
    by_cases hxe : x ∈ e
    · have : A x ∩ C e = ∅ := by
        refine eq_empty_of_forall_notMem fun T hT => ?_
        obtain ⟨h1, h2⟩ := mem_inter.1 hT
        have h3 := card_inter_of_cfgThr hlin h2
        have h4 : ({x, u} : Finset V) ⊆ insert u e ∩ T :=
          subset_inter (insert_subset (mem_insert_of_mem hxe)
            (singleton_subset_iff.2 (mem_insert_self _ _))) (mem_filter.1 h1).2
        have := card_le_card h4
        rw [card_pair (hxu x hx)] at this
        omega
      rw [this, card_empty, Nat.cast_zero]; exact h0
    · by_cases hne : (A x).Nonempty
      · obtain ⟨T, hT⟩ := hne
        obtain ⟨hTA, hxuT⟩ := mem_filter.1 hT
        have hun := mem_uncov_of_A hI hAA hA0E hTA hxuT (card_pair (hxu x hx))
        have hns : ¬ ({x, u} : Finset V) ⊆ insert u e := fun hs => by
          rcases mem_insert.1 (hs (mem_insert_self _ _)) with h' | h'
          · exact hxu x hx h'
          · exact hxe h'
        refine le_trans ?_ (hh _ hun _ (heuA e he) hns)
        exact_mod_cast card_le_card (inter_subset_inter_left
          (cfgThr_subset_threats hI hCA (heuA e he)))
      · rw [not_nonempty_iff_eq_empty.1 hne, empty_inter, card_empty, Nat.cast_zero]; exact h0
  have hX12 : ((X1 ∩ X2).card : ℝ) ≤ ((vset Q).card : ℝ) * Q.card * h := by
    have hs : X1 ∩ X2 ⊆ (vset Q).biUnion (fun x => Q.biUnion (fun e => A x ∩ C e)) := by
      intro T hT
      obtain ⟨h1, h2⟩ := mem_inter.1 hT
      obtain ⟨x, hx, hTx⟩ := mem_biUnion.1 h1
      obtain ⟨e, he, hTe⟩ := mem_biUnion.1 h2
      exact mem_biUnion.2 ⟨x, hx, mem_biUnion.2 ⟨e, he, mem_inter.2 ⟨hTx, hTe⟩⟩⟩
    have c1 : ((X1 ∩ X2).card : ℝ) ≤ ∑ x ∈ vset Q, ∑ e ∈ Q, ((A x ∩ C e).card : ℝ) := by
      have := (card_le_card hs).trans (card_biUnion_le.trans (sum_le_sum fun x _ => card_biUnion_le))
      exact_mod_cast this
    calc ((X1 ∩ X2).card : ℝ) ≤ ∑ x ∈ vset Q, ∑ e ∈ Q, ((A x ∩ C e).card : ℝ) := c1
      _ ≤ ∑ _x ∈ vset Q, ∑ _e ∈ Q, h := sum_le_sum fun x hx => sum_le_sum fun e he => hb x hx e he
      _ = _ := by rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]; ring
  -- (d), (e) the overlaps with `𝒳_Q`
  have hd : ∀ x ∈ vset Q, ((A x ∩ XQ Q S).card : ℝ) ≤ Q.card := by
    intro x hx
    have hs : A x ∩ XQ Q S ⊆ Q.biUnion (fun f => A x ∩ Xe S f) := by
      intro T hT
      obtain ⟨h1, h2⟩ := mem_inter.1 hT
      obtain ⟨f, hf, hTf⟩ := mem_biUnion.1 (XQ_subset Q S h2)
      exact mem_biUnion.2 ⟨f, hf, mem_inter.2 ⟨h1, hTf⟩⟩
    have : (A x ∩ XQ Q S).card ≤ Q.card := by
      calc _ ≤ _ := card_le_card hs
        _ ≤ ∑ f ∈ Q, (A x ∩ Xe S f).card := card_biUnion_le
        _ ≤ ∑ _f ∈ Q, 1 := sum_le_sum fun f hf => card_Xe_inter_Xe_le hA3 (hQ2 f hf) (hue f hf)
        _ = Q.card := by rw [sum_const, smul_eq_mul, mul_one]
    exact_mod_cast this
  have he : ∀ e ∈ Q, ((C e ∩ XQ Q S).card : ℝ) ≤ Q.card * h := by
    intro e he
    have hs : C e ∩ XQ Q S ⊆ Q.biUnion (fun f => C e ∩ Xe S f) := by
      intro T hT
      obtain ⟨h1, h2⟩ := mem_inter.1 hT
      obtain ⟨f, hf, hTf⟩ := mem_biUnion.1 (XQ_subset Q S h2)
      exact mem_biUnion.2 ⟨f, hf, mem_inter.2 ⟨h1, hTf⟩⟩
    have hf : ∀ f ∈ Q, ((C e ∩ Xe S f).card : ℝ) ≤ h := by
      intro f hfQ
      by_cases hfe : f = e
      · subst hfe
        have : C f ∩ Xe S f = ∅ := by
          refine eq_empty_of_forall_notMem fun T hT => ?_
          obtain ⟨h1, h2⟩ := mem_inter.1 hT
          have h3 := card_inter_of_cfgThr hlin h1
          have h4 := card_le_card (subset_inter (subset_insert u f) (mem_filter.1 h2).2)
          rw [hQ2 f hfQ] at h4
          omega
        rw [this, card_empty, Nat.cast_zero]; exact h0
      · have hns : ¬ f ⊆ insert u e := fun hs => by
          have hfe' : f ⊆ e := fun y hy => by
            rcases mem_insert.1 (hs hy) with h' | h'
            · exact absurd (h' ▸ hy) (hue f hfQ)
            · exact h'
          exact hfe (eq_of_subset_of_card_le hfe' (by rw [hQ2 e he, hQ2 f hfQ]))
        refine le_trans ?_ (hh f (hQE hfQ) _ (heuA e he) hns)
        rw [inter_comm (Xe S f)]
        exact_mod_cast card_le_card (inter_subset_inter_right
          (cfgThr_subset_threats hI hCA (heuA e he)))
    have c1 : ((C e ∩ XQ Q S).card : ℝ) ≤ ∑ f ∈ Q, ((C e ∩ Xe S f).card : ℝ) := by
      exact_mod_cast (card_le_card hs).trans card_biUnion_le
    calc _ ≤ _ := c1
      _ ≤ ∑ _f ∈ Q, h := sum_le_sum hf
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  have hXQ : (((X1 ∪ X2) ∩ XQ Q S).card : ℝ) ≤
      ((vset Q).card : ℝ) * Q.card + (Q.card : ℝ) ^ 2 * h := by
    have hs : (X1 ∪ X2) ∩ XQ Q S ⊆ (vset Q).biUnion (fun x => A x ∩ XQ Q S) ∪
        Q.biUnion (fun e => C e ∩ XQ Q S) := by
      intro T hT
      obtain ⟨h1, h2⟩ := mem_inter.1 hT
      rcases mem_union.1 h1 with h3 | h3
      · obtain ⟨x, hx, hTx⟩ := mem_biUnion.1 h3
        exact mem_union_left _ (mem_biUnion.2 ⟨x, hx, mem_inter.2 ⟨hTx, h2⟩⟩)
      · obtain ⟨e, he, hTe⟩ := mem_biUnion.1 h3
        exact mem_union_right _ (mem_biUnion.2 ⟨e, he, mem_inter.2 ⟨hTe, h2⟩⟩)
    have c1 : (((X1 ∪ X2) ∩ XQ Q S).card : ℝ) ≤ ∑ x ∈ vset Q, ((A x ∩ XQ Q S).card : ℝ) +
        ∑ e ∈ Q, ((C e ∩ XQ Q S).card : ℝ) := by
      exact_mod_cast (card_le_card hs).trans ((card_union_le _ _).trans
        (Nat.add_le_add card_biUnion_le card_biUnion_le))
    have c2 : ∑ x ∈ vset Q, ((A x ∩ XQ Q S).card : ℝ) ≤ ((vset Q).card : ℝ) * Q.card := by
      calc _ ≤ ∑ _x ∈ vset Q, (Q.card : ℝ) := sum_le_sum hd
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have c3 : ∑ e ∈ Q, ((C e ∩ XQ Q S).card : ℝ) ≤ (Q.card : ℝ) ^ 2 * h := by
      calc _ ≤ ∑ _e ∈ Q, (Q.card : ℝ) * h := sum_le_sum he
        _ = _ := by rw [sum_const, nsmul_eq_mul]; ring
    linarith
  -- assemble
  have hU := card_union_add_card_inter X1 X2
  have hU' : ((X1 ∪ X2).card : ℝ) + (X1 ∩ X2).card = X1.card + X2.card := by exact_mod_cast hU
  have hT : ((X1 ∪ X2).card : ℝ) ≤ tgt.card + ((X1 ∪ X2) ∩ XQ Q S).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  unfold ovQ
  linarith

end Rate

end KSSS.Process
