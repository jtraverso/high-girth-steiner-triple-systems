/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Process
public import KSSS.Decomp
public import Mathlib.Data.Nat.Factorial.Basic

/-!
# §8: the generalized high-girth triple process (Definition 8.3) on a product space

The initial data are fixed: a set `A0` of triangles (`𝒜(0)`) and a family `𝔍` of forbidden
configurations (the union `⋃_j 𝔍_j`). A state is a pair `(𝒞(t), 𝒜(t))` (`PState`). Choosing the
triangle `T` (`stepT`) adds `T` to `𝒞` and keeps the triangles `T'` of `𝒜` that share no edge with
`T` and complete no `𝓔 ∈ 𝔍` together with `𝒞 ∪ {T}` (`Survives`).

The process is driven by `ω : Fin L → Fin M` (independent uniform coordinates, revealed one per
step): at step `t` it chooses `pick 𝒜(t) (ω t)` (`step`, `run`). It freezes once `𝒜(t) = ∅`.

* `run_adapted`: the state at time `t` depends only on the first `t` coordinates;
* `sum_step_eq`, `cond_exp_run`: if `|𝒜(t)|` divides `M`, the conditional expectation given the
  first `t` coordinates of any function of the next state is the *uniform average over
  `T* ∈ 𝒜(t)`* — exactly Definition 8.3, step 1; `M = |𝒜(0)|!` works for every `t`
  (`card_A_dvd`);
* invariants (`inv_run`): the chosen triangles are pairwise edge-disjoint, every available
  triangle is edge-disjoint from them and completes no forbidden configuration with them, and no
  forbidden configuration is ever fully chosen; `|𝒞(t)| = t` while the process is alive
  (`card_C_run`) and `|E(t)| = |E(0)| − 3t` (`card_uncov_run`, the remark after Definition 8.3).
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

/-- The state of the process: chosen triangles `𝒞(t)` and available triangles `𝒜(t)`. -/
structure PState (V : Type*) where
  /-- The chosen triangles `𝒞(t)`. -/
  C : Finset (Finset V)
  /-- The available triangles `𝒜(t)`. -/
  A : Finset (Finset V)

/-- `T'` survives the choice of `T` when `C` was chosen before: it shares no edge with `T` and
completes no forbidden configuration together with `C ∪ {T}`. -/
def Survives (𝔍 : Finset (Finset (Finset V))) (C : Finset (Finset V)) (T T' : Finset V) : Prop :=
  (T ∩ T').card < 2 ∧ ∀ 𝓔 ∈ 𝔍, ¬ 𝓔 ⊆ insert T' (insert T C)

instance (𝔍 : Finset (Finset (Finset V))) (C : Finset (Finset V)) (T : Finset V) :
    DecidablePred (Survives 𝔍 C T) := fun T' => by unfold Survives; infer_instance

/-- The state after choosing `T`. -/
def stepT (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) : PState V :=
  ⟨insert T S.C, S.A.filter (Survives 𝔍 S.C T)⟩

/-- One step driven by the value `a` of a uniform coordinate (frozen if `𝒜 = ∅`). -/
noncomputable def step (𝔍 : Finset (Finset (Finset V))) (S : PState V) (a : ℕ) : PState V :=
  (pick S.A a).elim S (stepT 𝔍 S)

/-- The process driven by `ω : Fin L → Fin M`, started from `(∅, A0)`. -/
noncomputable def run (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ} :
    ℕ → (Fin L → Fin M) → PState V
  | 0, _ => ⟨∅, A0⟩
  | t + 1, ω => if h : t < L then step 𝔍 (run 𝔍 A0 t ω) ((ω ⟨t, h⟩ : Fin M) : ℕ)
      else run 𝔍 A0 t ω

/-- The uniform distribution on every coordinate. -/
noncomputable def unifP (L M : ℕ) : Fin L → Fin M → ℝ := fun _ _ => 1 / (M : ℝ)

theorem isPMF_unifP {L M : ℕ} (hM : 0 < M) : IsPMF (unifP L M) := by
  refine ⟨fun _ _ => by unfold unifP; positivity, fun _ => ?_⟩
  unfold unifP
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-! ### `pick` -/

theorem pick_mem {β : Type*} {A : Finset β} {a : ℕ} {T : β} (h : pick A a = some T) : T ∈ A := by
  unfold pick at h
  split_ifs at h with hA
  · rw [← Option.some.inj h]; exact Subtype.property _

theorem pick_some {β : Type*} {A : Finset β} (hA : 0 < A.card) (a : ℕ) :
    ∃ T ∈ A, pick A a = some T := by
  refine ⟨_, Subtype.property (A.equivFin.symm ⟨a % A.card, Nat.mod_lt _ hA⟩), ?_⟩
  unfold pick
  rw [dif_pos hA]

theorem pick_none {β : Type*} {A : Finset β} (hA : A.card = 0) (a : ℕ) : pick A a = none := by
  unfold pick
  rw [dif_neg (by omega)]

theorem step_of_pick {𝔍 : Finset (Finset (Finset V))} {S : PState V} {a : ℕ} {T : Finset V}
    (h : pick S.A a = some T) : step 𝔍 S a = stepT 𝔍 S T := by
  unfold step; rw [h]; rfl

theorem step_of_empty {𝔍 : Finset (Finset (Finset V))} {S : PState V} (h : S.A.card = 0) (a : ℕ) :
    step 𝔍 S a = S := by
  unfold step; rw [pick_none h]; rfl

/-! ### Exact uniformity of one step -/

/-- **The step is uniform on `𝒜`.** If `|𝒜| ∣ M`, summing a function of the next state over the
`M` values of the coordinate gives `M/|𝒜|` times the sum over the chosen triangle `T* ∈ 𝒜`. -/
theorem sum_step_eq (𝔍 : Finset (Finset (Finset V))) {S : PState V} {M : ℕ} (hA : 0 < S.A.card)
    (hdvd : S.A.card ∣ M) (F : PState V → ℝ) :
    ∑ a : Fin M, F (step 𝔍 S a) = ((M / S.A.card : ℕ) : ℝ) * ∑ T ∈ S.A, F (stepT 𝔍 S T) := by
  have h1 : ∀ a : Fin M, F (step 𝔍 S a) =
      ∑ T ∈ S.A, if pick S.A (a : ℕ) = some T then F (stepT 𝔍 S T) else 0 := by
    intro a
    obtain ⟨T0, hT0, hp⟩ := pick_some hA (a : ℕ)
    rw [sum_eq_single_of_mem T0 hT0 (fun T _ hne => if_neg (by rw [hp]; simpa using hne.symm)),
      if_pos hp, step_of_pick hp]
  simp_rw [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun T hT => ?_
  rw [sum_ite, sum_const_zero, add_zero, sum_const, card_pick hdvd hT, nsmul_eq_mul]

theorem run_succ_update (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (i : Fin L) (a : Fin M) :
    run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a) = step 𝔍 (run 𝔍 A0 i ω) a := by
  have hA : run 𝔍 A0 (i : ℕ) (Function.update ω i a) = run 𝔍 A0 (i : ℕ) ω := by
    have key : ∀ t : ℕ, t ≤ i → run 𝔍 A0 t (Function.update ω i a) = run 𝔍 A0 t ω := by
      intro t
      induction t with
      | zero => intro _; rfl
      | succ t ih =>
        intro ht
        simp only [run]
        rw [ih (by omega)]
        split_ifs with h
        · congr 2
          rw [Function.update_of_ne]
          intro he
          rw [← he] at ht
          simp at ht
        · rfl
    exact key i le_rfl
  simp only [run, dif_pos i.2, hA, Fin.eta, Function.update_self]

theorem run_adapted (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (t : ℕ) : Adapted t (run (L := L) (M := M) 𝔍 A0 t) := by
  induction t with
  | zero => intro ω ω' _; rfl
  | succ t ih =>
    intro ω ω' h
    simp only [run]
    rw [ih ω ω' fun i hi => h i (by omega)]
    split_ifs with ht
    · rw [h ⟨t, ht⟩ (by simp)]
    · rfl

/-- **Conditional expectation of the next state** (uniform coordinates): the average over the
current coordinate of `F(state at t+1)` is the uniform average of `F(stepT · T*)` over
`T* ∈ 𝒜(t)`. -/
theorem cond_exp_run (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (hM : 0 < M) (ω : Fin L → Fin M) (i : Fin L) (F : PState V → ℝ)
    (hA : 0 < (run 𝔍 A0 i ω).A.card) (hdvd : (run 𝔍 A0 i ω).A.card ∣ M) :
    ∑ a : Fin M, unifP L M i a * F (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) =
      (1 / ((run 𝔍 A0 i ω).A.card : ℝ)) *
        ∑ T ∈ (run 𝔍 A0 i ω).A, F (stepT 𝔍 (run 𝔍 A0 i ω) T) := by
  simp_rw [run_succ_update]
  unfold unifP
  rw [← mul_sum, sum_step_eq 𝔍 hA hdvd, Nat.cast_div hdvd (by positivity), ← mul_assoc]
  congr 1
  have hM' : (M : ℝ) ≠ 0 := by positivity
  field_simp

theorem cond_exp_run_empty (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (hM : 0 < M) (ω : Fin L → Fin M) (i : Fin L) (F : PState V → ℝ)
    (hA : (run 𝔍 A0 i ω).A.card = 0) :
    ∑ a : Fin M, unifP L M i a * F (run 𝔍 A0 ((i : ℕ) + 1) (Function.update ω i a)) =
      F (run 𝔍 A0 i ω) := by
  simp_rw [run_succ_update, step_of_empty hA]
  unfold unifP
  rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hM' : (M : ℝ) ≠ 0 := by positivity
  field_simp

/-! ### Invariants -/

theorem stepT_A_subset (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) :
    (stepT 𝔍 S T).A ⊆ S.A := filter_subset _ _

theorem step_A_subset (𝔍 : Finset (Finset (Finset V))) (S : PState V) (a : ℕ) :
    (step 𝔍 S a).A ⊆ S.A := by
  unfold step
  rcases h : pick S.A a with _ | T
  · exact Subset.rfl
  · exact stepT_A_subset 𝔍 S T

theorem run_A_subset (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) : ∀ t, (run 𝔍 A0 t ω).A ⊆ A0
  | 0 => Subset.rfl
  | t + 1 => by
    simp only [run]
    split_ifs
    · exact (step_A_subset 𝔍 _ _).trans (run_A_subset 𝔍 A0 ω t)
    · exact run_A_subset 𝔍 A0 ω t

/-- `M = |𝒜(0)|!` is a multiple of every nonzero `|𝒜(t)|`. -/
theorem card_A_dvd (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (t : ℕ) (h : 0 < (run 𝔍 A0 t ω).A.card) :
    (run 𝔍 A0 t ω).A.card ∣ A0.card.factorial :=
  Nat.dvd_factorial h (card_le_card (run_A_subset 𝔍 A0 ω t))

/-- The invariant of the process. -/
def Inv (𝔍 : Finset (Finset (Finset V))) (S : PState V) : Prop :=
  (∀ T ∈ S.A, ∀ T' ∈ S.C, (T ∩ T').card < 2) ∧
  (∀ T ∈ S.A, ∀ 𝓔 ∈ 𝔍, ¬ 𝓔 ⊆ insert T S.C) ∧
  (∀ T ∈ S.C, ∀ T' ∈ S.C, T ≠ T' → (T ∩ T').card < 2) ∧
  (∀ 𝓔 ∈ 𝔍, ¬ 𝓔 ⊆ S.C)

theorem not_mem_C_of_inv {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S)
    {T : Finset V} (hT : T ∈ S.A) (hT2 : 2 ≤ T.card) : T ∉ S.C := fun hC => by
  have := hI.1 T hT T hC
  rw [inter_self] at this
  omega

theorem inv_stepT {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S) {T : Finset V}
    (hT : T ∈ S.A) : Inv 𝔍 (stepT 𝔍 S T) := by
  obtain ⟨h1, h2, h3, h4⟩ := hI
  refine ⟨fun T' hT' T'' hT'' => ?_, fun T' hT' 𝓔 h𝓔 => ?_, fun T' hT' T'' hT'' hne => ?_,
    fun 𝓔 h𝓔 => h2 T hT 𝓔 h𝓔⟩
  · obtain ⟨hA, hs⟩ := mem_filter.1 hT'
    rcases mem_insert.1 hT'' with rfl | hC
    · rw [inter_comm]; exact hs.1
    · exact h1 T' hA T'' hC
  · exact (mem_filter.1 hT').2.2 𝓔 h𝓔
  · rcases mem_insert.1 hT' with rfl | hC'
    · rcases mem_insert.1 hT'' with rfl | hC''
      · exact absurd rfl hne
      · exact h1 _ hT T'' hC''
    · rcases mem_insert.1 hT'' with rfl | hC''
      · rw [inter_comm]; exact h1 _ hT T' hC'
      · exact h3 T' hC' T'' hC'' hne

theorem inv_step {𝔍 : Finset (Finset (Finset V))} {S : PState V} (hI : Inv 𝔍 S) (a : ℕ) :
    Inv 𝔍 (step 𝔍 S a) := by
  unfold step
  rcases h : pick S.A a with _ | T
  · exact hI
  · exact inv_stepT hI (pick_mem h)

theorem inv_init (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V))
    (hJ : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card) : Inv 𝔍 ⟨∅, A0⟩ := by
  refine ⟨fun _ _ _ h => absurd h (notMem_empty _), fun T _ 𝓔 h𝓔 hsub => ?_,
    fun _ h => absurd h (notMem_empty _), fun 𝓔 h𝓔 hsub => ?_⟩
  · have := (card_le_card hsub).trans (card_insert_le T ∅)
    rw [card_empty] at this
    have := hJ 𝓔 h𝓔
    omega
  · have := card_le_card hsub
    rw [card_empty] at this
    have := hJ 𝓔 h𝓔
    omega

theorem inv_run (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (hJ : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card) (ω : Fin L → Fin M) : ∀ t, Inv 𝔍 (run 𝔍 A0 t ω)
  | 0 => inv_init 𝔍 A0 hJ
  | t + 1 => by
    simp only [run]
    split_ifs
    · exact inv_step (inv_run 𝔍 A0 hJ ω t) _
    · exact inv_run 𝔍 A0 hJ ω t

/-- The chosen triangles lie in `𝒜(0)`. -/
theorem run_C_subset (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) : ∀ t, (run 𝔍 A0 t ω).C ⊆ A0
  | 0 => empty_subset _
  | t + 1 => by
    simp only [run]
    split_ifs
    · unfold step
      rcases h : pick (run 𝔍 A0 t ω).A _ with _ | T
      · exact run_C_subset 𝔍 A0 ω t
      · exact insert_subset (run_A_subset 𝔍 A0 ω t (pick_mem h)) (run_C_subset 𝔍 A0 ω t)
    · exact run_C_subset 𝔍 A0 ω t

/-- The process is alive up to time `t`: `𝒜(s) ≠ ∅` for all `s < t`, and `t ≤ L`. -/
def AliveTo (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (t : ℕ) : Prop :=
  t ≤ L ∧ ∀ s < t, 0 < (run 𝔍 A0 s ω).A.card

/-- While alive, one triangle is chosen per step: `|𝒞(t)| = t`. -/
theorem card_C_run (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (hA0 : ∀ T ∈ A0, T.card = 3) (hJ : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card) (ω : Fin L → Fin M) :
    ∀ t, AliveTo 𝔍 A0 ω t → (run 𝔍 A0 t ω).C.card = t
  | 0, _ => rfl
  | t + 1, ⟨hL, hal⟩ => by
    have ih := card_C_run 𝔍 A0 hA0 hJ ω t ⟨by omega, fun s hs => hal s (by omega)⟩
    simp only [run, dif_pos (show t < L by omega)]
    obtain ⟨T, hT, hp⟩ := pick_some (hal t (by omega)) ((ω ⟨t, by omega⟩ : Fin M) : ℕ)
    rw [step_of_pick hp]
    show (insert T (run 𝔍 A0 t ω).C).card = t + 1
    rw [card_insert_of_notMem (not_mem_C_of_inv (inv_run 𝔍 A0 hJ ω t) hT
      (by rw [hA0 T (run_A_subset 𝔍 A0 ω t hT)]; omega)), ih]

/-- The uncovered edges `E(t) = E(0) ∖ E(𝒞(t))`. -/
def uncov (E0 : Finset (Finset V)) (S : PState V) : Finset (Finset V) := E0 \ edgesOf S.C

omit [DecidableEq V] in
theorem card_tEdges_three {T : Finset V} (hT : T.card = 3) : (tEdges T).card = 3 := by
  unfold tEdges; rw [card_powersetCard, hT]; rfl

/-- Edge-disjoint triangles cover `3|𝒞|` edges. -/
theorem card_edgesOf_eq {𝓒 : Finset (Finset V)} (htri : ∀ T ∈ 𝓒, T.card = 3)
    (hdisj : ∀ T ∈ 𝓒, ∀ T' ∈ 𝓒, T ≠ T' → (T ∩ T').card < 2) :
    (edgesOf 𝓒).card = 3 * 𝓒.card := by
  unfold edgesOf
  rw [card_biUnion (fun T hT T' hT' hne => ?_)]
  · rw [sum_congr rfl fun T hT => card_tEdges_three (htri T hT), sum_const, smul_eq_mul, mul_comm]
  · show Disjoint (tEdges T) (tEdges T')
    rw [Finset.disjoint_left]
    intro e he he'
    rw [mem_tEdges] at he he'
    have := card_le_card (subset_inter he.1 he'.1)
    have := hdisj T hT T' hT' hne
    omega

/-- **`|E(t)| = |E(0)| − 3t`** while the process is alive (if the triangles of `𝒜(0)` are
triangles of the graph `E(0)`). -/
theorem card_uncov_run (𝔍 : Finset (Finset (Finset V))) (A0 E0 : Finset (Finset V)) {L M : ℕ}
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hJ : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card)
    (ω : Fin L → Fin M) (t : ℕ) (ht : AliveTo 𝔍 A0 ω t) :
    (uncov E0 (run 𝔍 A0 t ω)).card + 3 * t = E0.card := by
  have hsub : edgesOf (run 𝔍 A0 t ω).C ⊆ E0 := by
    intro e he
    unfold edgesOf at he
    obtain ⟨T, hT, he⟩ := mem_biUnion.1 he
    exact hAE T (run_C_subset 𝔍 A0 ω t hT) he
  unfold uncov
  rw [card_sdiff_of_subset hsub, card_edgesOf_eq (fun T hT => hA0 T (run_C_subset 𝔍 A0 ω t hT))
    (inv_run 𝔍 A0 hJ ω t).2.2.1, card_C_run 𝔍 A0 hA0 hJ ω t ht]
  have := card_le_card hsub
  rw [card_edgesOf_eq (fun T hT => hA0 T (run_C_subset 𝔍 A0 ω t hT))
    (inv_run 𝔍 A0 hJ ω t).2.2.1, card_C_run 𝔍 A0 hA0 hJ ω t ht] at this
  omega

end KSSS.Process
