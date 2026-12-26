/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Thm81Step

/-!
# §8, proof of Theorem 8.1: the product formula (8.1) in the coordinate model

Fix triangles `Ds` and edges `Es`, a stopping time `τ ≤ L` and an assignment `f : Ds → [0, τ)` of
picking times. On the event "`Ds ⊆ 𝒞(τ)`, no edge of `Es` is covered by `𝒞(τ)` and the
conclusion of Theorem 8.4 holds", every step `t < τ` is

* *good*: the four claims hold at `t`, `|E(t)| = |E(0)| − 3t`, every `D` with `t ≤ f(D)` is still
  available, every `e ∈ Es` is uncovered (and the static facts: `Ds` pairwise edge-disjoint, no
  `e ∈ Es` inside some `D ∈ Ds`);
* *allowed*: the triangle chosen at `t` is `D` if `f(D) = t`, and it is never a threat of a `D` with
  `f(D) > t` nor a triangle through some `e ∈ Es`.

* `cover81`: the event is covered by the union over `f` of these step events;
* `step81`: given the history, step `t` is good and allowed with probability at most
  `q81 f t = (1/((1 − δ)A(t)))^{|f⁻¹(t)|} · exp(−κ(r₂ + 3c_t)/(m − t) + κ|f⁻¹(t)|(r₂ + 3r₁)/(m − τ + 1))`
  with `m = |E(0)|/3`, `A(t) = (m − t) f_edge(t)`, `κ = (1 − 2δ)/(1 + δ)`, `c_t = |{D : t < f(D)}|`;
* **`prob81`**: `P(Ds ⊆ 𝒞(τ), Es uncovered, Concl84) ≤ Σ_f ∏_{t < τ} q81 f t` (this is (8.1)).
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

section Defs

variable {Ds : Finset (Finset V)} {τ : ℕ}

/-- `|f⁻¹(t)|`. -/
def fibN (f : Ds → Fin τ) (t : ℕ) : ℕ := (univ.filter (fun D : Ds => (f D : ℕ) = t)).card

/-- `|{D : t < f(D)}|`. -/
def laterN (f : Ds → Fin τ) (t : ℕ) : ℕ := (univ.filter (fun D : Ds => t < (f D : ℕ))).card

/-- The factor of step `t` in (8.1). -/
noncomputable def q81 (κ δ m : ℝ) (fe : ℕ → ℝ) (r1 r2 : ℕ) (f : Ds → Fin τ) (t : ℕ) : ℝ :=
  (1 / ((1 - δ) * ((m - t) * fe t))) ^ fibN f t *
    Real.exp (-(κ * ((r2 : ℝ) + 3 * laterN f t) / (m - t)) +
      κ * fibN f t * ((r2 : ℝ) + 3 * r1) / (m - τ + 1))

/-- The triangles that must not be chosen at step `t`. -/
def bad81 (𝔍 : Finset (Finset (Finset V))) (Es : Finset (Finset V)) (f : Ds → Fin τ) (t : ℕ)
    (S : PState V) : Finset (Finset V) :=
  (univ.filter (fun D : Ds => t < (f D : ℕ))).biUnion (fun D => threats 𝔍 S D.1) ∪
    Es.biUnion (Xe S)

/-- Step `t` is good. -/
def good81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ) (δ h : ℝ)
    (Es : Finset (Finset V)) (f : Ds → Fin τ) (t : ℕ) (S : PState V) : Prop :=
  ConclAt Jf E0 A0 g δ h t S ∧ (uncov E0 S).card + 3 * t = E0.card ∧
    (∀ D : Ds, t ≤ (f D : ℕ) → D.1 ∈ S.A) ∧ Es ⊆ uncov E0 S ∧
    (∀ D ∈ Ds, ∀ D' ∈ Ds, D ≠ D' → (D ∩ D').card ≤ 1) ∧ (∀ D ∈ Ds, ∀ e ∈ Es, ¬ e ⊆ D)

/-- The choice `a` at step `t` is allowed. -/
def allowed81 (𝔍 : Finset (Finset (Finset V))) (Es : Finset (Finset V)) (f : Ds → Fin τ) (t : ℕ)
    (S : PState V) (a : ℕ) : Prop :=
  (∀ D : Ds, (f D : ℕ) = t → pick S.A a = some D.1) ∧
    ∀ T, pick S.A a = some T → T ∉ bad81 𝔍 Es f t S

end Defs

variable [Fintype V]

omit [Fintype V] in
/-- The state after the step `i`. -/
theorem run_succ_fin (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (i : Fin L) :
    run 𝔍 A0 ((i : ℕ) + 1) ω = step 𝔍 (run 𝔍 A0 i ω) (ω i : ℕ) := by
  simp only [run, dif_pos i.2, Fin.eta]

omit [Fintype V] in
/-- **Covering by picking times.** -/
theorem cover81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    (δ h : ℝ) (Ds Es : Finset (Finset V)) {L M τ : ℕ} (_hτL : τ ≤ L)
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card) (hEs : Es ⊆ E0)
    (ω : Fin L → Fin M) (hD : Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C)
    (hE : Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C))
    (hC : Concl84 Jf E0 A0 g δ h ω) :
    ∃ f : Ds → Fin τ, ∀ i : Fin L, (i : ℕ) < τ →
      good81 Jf E0 A0 g δ h Es f i (run ((Icc 4 g).biUnion Jf) A0 i ω) ∧
      allowed81 ((Icc 4 g).biUnion Jf) Es f i (run ((Icc 4 g).biUnion Jf) A0 i ω) (ω i : ℕ) := by
  set 𝔍 := (Icc 4 g).biUnion Jf
  have hpk : ∀ D : Ds, ∃ i : Fin L, (i : ℕ) < τ ∧
      pick (run 𝔍 A0 i ω).A ((ω i : Fin M) : ℕ) = some D.1 :=
    fun D => mem_C_run 𝔍 A0 ω τ D.1 (hD D.2)
  choose fi hfi using hpk
  have hinvτ := inv_run 𝔍 A0 hJ2 ω τ
  -- an uncovered edge of `Es` is never inside a chosen triangle
  have hnot : ∀ e ∈ Es, ∀ T ∈ (run 𝔍 A0 τ ω).C, ¬ e ⊆ T := by
    intro e he T hT hsub
    exact Finset.disjoint_left.1 hE he (mem_edgesOf.2 ⟨hE2 e (hEs he), T, hT, hsub⟩)
  refine ⟨fun D => ⟨fi D, (hfi D).1⟩, fun i hi => ?_⟩
  set S := run 𝔍 A0 i ω with hS
  have hDA : ∀ D : Ds, (i : ℕ) ≤ fi D → D.1 ∈ S.A := fun D hle =>
    run_A_anti 𝔍 A0 ω hle (pick_mem (hfi D).2)
  refine ⟨⟨hC.2 i i.2.le, card_uncov_run 𝔍 A0 E0 hA0 hAE hJ2 ω i ⟨i.2.le, fun s hs =>
    card_pos.2 (hC.1 s (by omega))⟩, fun D hle => hDA D hle, fun e he => ?_,
    fun D hD1 D' hD2 hne => ?_, fun D hD1 e he => hnot e he D (hD hD1)⟩, fun D hfD => ?_,
    fun T hT => ?_⟩
  · refine mem_sdiff.2 ⟨hEs he, fun hc => ?_⟩
    have := edgesOf_mono (run_C_mono 𝔍 A0 ω (show (i : ℕ) ≤ τ by omega)) hc
    exact Finset.disjoint_left.1 hE he this
  · have := hinvτ.2.2.1 D (hD hD1) D' (hD hD2) hne
    omega
  · have : fi D = i := Fin.ext hfD
    show pick (run 𝔍 A0 i ω).A _ = _
    rw [← this]; exact (hfi D).2
  · -- the chosen triangle
    have hTA : T ∈ S.A := pick_mem hT
    have hstep : run 𝔍 A0 ((i : ℕ) + 1) ω = stepT 𝔍 S T := by
      rw [run_succ_fin, step_of_pick hT]
    have hTC : T ∈ (run 𝔍 A0 τ ω).C := by
      have h1 : T ∈ (run 𝔍 A0 ((i : ℕ) + 1) ω).C := by
        rw [hstep]; exact mem_insert_self _ _
      exact run_C_mono 𝔍 A0 ω (show (i : ℕ) + 1 ≤ τ by omega) h1
    unfold bad81
    rw [mem_union, not_or]
    constructor
    · intro hm
      obtain ⟨D, hDf, hTD⟩ := mem_biUnion.1 hm
      have hlt : (i : ℕ) < fi D := (mem_filter.1 hDf).2
      have hD1 : D.1 ∈ (stepT 𝔍 S T).A := by
        rw [← hstep]; exact run_A_anti 𝔍 A0 ω (show (i : ℕ) + 1 ≤ fi D by omega)
          (pick_mem (hfi D).2)
      have h2 : 2 ≤ D.1.card := by
        rw [hA0 D.1 (run_A_subset 𝔍 A0 ω i (hDA D hlt.le))]; omega
      exact ((mem_stepT_iff 𝔍 S (hDA D hlt.le) hTA h2).1 hD1).2 hTD
    · intro hm
      obtain ⟨e, he, hTe⟩ := mem_biUnion.1 hm
      exact hnot e he T hTC (mem_filter.1 hTe).2

omit [DecidableEq V] [Fintype V] in
/-- The step factor is nonnegative. -/
theorem q81_nonneg {κ δ m : ℝ} {fe : ℕ → ℝ} {r1 r2 : ℕ} {Ds : Finset (Finset V)} {τ : ℕ}
    (f : Ds → Fin τ) {t : ℕ} (hδ : δ < 1) (hm : (t : ℝ) < m) (hfe : 0 < fe t) :
    0 ≤ q81 κ δ m fe r1 r2 f t := by
  unfold q81
  have : 0 < (1 - δ) * ((m - t) * fe t) := by
    have : 0 < m - t := by linarith
    positivity
  positivity

set_option maxHeartbeats 800000 in
open Classical in
/-- **One step of (8.1).** -/
theorem step81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    {δ h : ℝ} (Ds Es : Finset (Finset V)) {L τ : ℕ} (f : Ds → Fin τ)
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card) (hEs : Es ⊆ E0)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hh : 1 ≤ h) (hτE : (τ : ℝ) < (E0.card : ℝ) / 3)
    (hfe : ∀ t < τ, 0 < fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t)
    (hft : ∀ t < τ, 3 * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t ≤
      fthreat g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t)
    (hpair : ∀ t < τ, ((Ds.card : ℝ) + Es.card) ^ 2 * h ≤
      δ * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t)
    (i : Fin L) (hi : (i : ℕ) < τ) (ω : Fin L → Fin A0.card.factorial) :
    ∑ b, unifP L A0.card.factorial i b *
      (if good81 Jf E0 A0 g δ h Es f i (run ((Icc 4 g).biUnion Jf) A0 i (Function.update ω i b)) ∧
          allowed81 ((Icc 4 g).biUnion Jf) Es f i
            (run ((Icc 4 g).biUnion Jf) A0 i (Function.update ω i b))
            ((Function.update ω i b i : Fin A0.card.factorial) : ℕ) then 1 else 0) ≤
      q81 ((1 - 2 * δ) / (1 + δ)) δ ((E0.card : ℝ) / 3)
        (fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) Ds.card Es.card f i := by
  set 𝔍 := (Icc 4 g).biUnion Jf
  set fe : ℕ → ℝ := fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t with hfedef
  set m : ℝ := (E0.card : ℝ) / 3 with hm
  set κ := (1 - 2 * δ) / (1 + δ) with hκ
  have hK : 0 < A0.card.factorial := Nat.factorial_pos _
  have hit : (i : ℝ) < τ := by exact_mod_cast hi
  have hmi : 0 < m - i := by linarith
  have hfi : 0 < fe i := hfe i hi
  have hrun : ∀ b : Fin A0.card.factorial, run 𝔍 A0 i (Function.update ω i b) = run 𝔍 A0 i ω := by
    intro b
    refine run_adapted 𝔍 A0 i _ _ fun j hj => ?_
    have : j ≠ i := by intro h; subst h; omega
    exact Function.update_of_ne this b ω
  have hsumeq : ∀ b : Fin A0.card.factorial, unifP L A0.card.factorial i b *
      (if good81 Jf E0 A0 g δ h Es f i (run 𝔍 A0 i (Function.update ω i b)) ∧
          allowed81 𝔍 Es f i (run 𝔍 A0 i (Function.update ω i b))
            ((Function.update ω i b i : Fin A0.card.factorial) : ℕ) then (1 : ℝ) else 0) =
      1 / (A0.card.factorial : ℝ) * (if good81 Jf E0 A0 g δ h Es f i (run 𝔍 A0 i ω) ∧
          allowed81 𝔍 Es f i (run 𝔍 A0 i ω) (b : ℕ) then 1 else 0) := by
    intro b
    rw [hrun b, Function.update_self]
    rfl
  rw [sum_congr rfl fun b _ => hsumeq b]
  set S := run 𝔍 A0 i ω with hS
  have hq0 : 0 ≤ q81 κ δ m fe Ds.card Es.card f i :=
    q81_nonneg f (by linarith) (by linarith) hfi
  by_cases hG : good81 Jf E0 A0 g δ h Es f i S
  · obtain ⟨hcl, hU, hDA, hEsU, hDD, hDE⟩ := hG
    have hinv := inv_run 𝔍 A0 hJ2 ω i
    have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => hA0 T (run_A_subset 𝔍 A0 ω i hT)
    have h3 := three_card_A_eq E0 hE2 hA3 (fun T hT => hAE T (run_A_subset 𝔍 A0 ω i hT)) hinv.1
    obtain ⟨hAlo, hAhi⟩ := card_A_near h3 hU hcl.1
    have hAv : 0 < (m - i) * fe i := mul_pos hmi hfi
    have hAvl : 0 < (1 - δ) * ((m - i) * fe i) := mul_pos (by linarith) hAv
    have hApos' : (0 : ℝ) < S.A.card := lt_of_lt_of_le hAvl hAlo
    have hApos : 0 < S.A.card := by exact_mod_cast hApos'
    have hdvd := card_A_dvd 𝔍 A0 ω i hApos
    by_cases hfib : ∃ D : Ds, (f D : ℕ) = i
    · obtain ⟨D0, hD0⟩ := hfib
      by_cases h2 : ∃ D1 : Ds, (f D1 : ℕ) = i ∧ D1 ≠ D0
      · obtain ⟨D1, hD1, hne⟩ := h2
        refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) hq0
        rw [if_neg, mul_zero]
        rintro ⟨_, hal, _⟩
        have e0 := hal D0 hD0
        have e1 := hal D1 hD1
        rw [e0] at e1
        exact hne (Subtype.ext (Option.some.inj e1).symm)
      · push_neg at h2
        have hfib1 : fibN f i = 1 := by
          unfold fibN
          rw [card_eq_one]
          refine ⟨D0, ?_⟩
          ext D
          simp only [mem_filter, mem_univ, true_and, mem_singleton]
          exact ⟨fun h => by_contra fun h' => h' (h2 D h), fun h => h ▸ hD0⟩
        have hE0 : 0 ≤ -(κ * ((Es.card : ℝ) + 3 * laterN f i) / (m - i)) +
            κ * (fibN f i : ℝ) * ((Es.card : ℝ) + 3 * Ds.card) / (m - τ + 1) := by
          rw [hfib1, Nat.cast_one, mul_one]
          have hκ0 : 0 ≤ κ := div_nonneg (by linarith) (by linarith)
          have hlat : (laterN f i : ℝ) ≤ Ds.card := by
            have : laterN f i ≤ Ds.card := by
              unfold laterN
              exact (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_coe])
            exact_mod_cast this
          have hτ1 : 0 < m - τ + 1 := by linarith
          have hle : m - τ + 1 ≤ m - i := by
            have : (i : ℝ) + 1 ≤ τ := by exact_mod_cast hi
            linarith
          have hX0 : 0 ≤ (Es.card : ℝ) + 3 * laterN f i := by positivity
          have : ((Es.card : ℝ) + 3 * laterN f i) / (m - i) ≤
              ((Es.card : ℝ) + 3 * Ds.card) / (m - τ + 1) :=
            div_le_div₀ (by positivity) (by linarith) hτ1 hle
          have := mul_le_mul_of_nonneg_left this hκ0
          rw [mul_div_assoc, mul_div_assoc]
          linarith
        calc ∑ b : Fin A0.card.factorial, 1 / (A0.card.factorial : ℝ) * (if good81 Jf E0 A0 g δ h Es f i S ∧
              allowed81 𝔍 Es f i S (b : ℕ) then 1 else 0)
            ≤ ∑ b : Fin A0.card.factorial, 1 / (A0.card.factorial : ℝ) * (if pick S.A (b : ℕ) = some D0.1 then 1 else 0) := by
              refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
              by_cases hF : good81 Jf E0 A0 g δ h Es f i S ∧ allowed81 𝔍 Es f i S (b : ℕ)
              · rw [if_pos hF, if_pos (hF.2.1 D0 hD0)]
              · rw [if_neg hF]; split_ifs <;> norm_num
          _ ≤ 1 / (S.A.card : ℝ) := sum_pick_le hApos hdvd D0.1
          _ ≤ 1 / ((1 - δ) * ((m - i) * fe i)) := one_div_le_one_div_of_le hAvl hAlo
          _ = 1 / ((1 - δ) * ((m - i) * fe i)) * 1 := (mul_one _).symm
          _ ≤ q81 κ δ m fe Ds.card Es.card f i := by
              unfold q81
              rw [hfib1, pow_one]
              refine mul_le_mul_of_nonneg_left ?_ (one_div_pos.2 hAvl).le
              rw [hfib1] at hE0
              exact Real.one_le_exp hE0
    · push_neg at hfib
      have hfib0 : fibN f i = 0 := by
        unfold fibN
        rw [card_eq_zero, filter_eq_empty_iff]
        intro D _; exact hfib D
      set Dl := univ.filter (fun D : Ds => (i : ℕ) < (f D : ℕ)) with hDl
      have hBad : bad81 𝔍 Es f i S ⊆ S.A := by
        intro T hT
        rcases mem_union.1 hT with hT | hT
        · obtain ⟨D, -, hTD⟩ := mem_biUnion.1 hT
          exact (mem_erase.1 (threats_subset 𝔍 S D.1 hTD)).2
        · obtain ⟨e, -, hTe⟩ := mem_biUnion.1 hT
          exact (mem_filter.1 hTe).1
      have hsum : ∑ b : Fin A0.card.factorial, 1 / (A0.card.factorial : ℝ) * (if good81 Jf E0 A0 g δ h Es f i S ∧
          allowed81 𝔍 Es f i S (b : ℕ) then 1 else 0) ≤
          1 - ((bad81 𝔍 Es f i S).card : ℝ) / S.A.card := by
        rw [← sum_avoid_le hK hApos hdvd hBad]
        refine sum_le_sum fun b _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
        by_cases hF : good81 Jf E0 A0 g δ h Es f i S ∧ allowed81 𝔍 Es f i S (b : ℕ)
        · rw [if_pos hF, if_pos hF.2.2]
        · rw [if_neg hF]; split_ifs <;> norm_num
      refine hsum.trans ?_
      unfold q81
      rw [hfib0, pow_zero, one_mul, Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
      set X : ℝ := (Es.card : ℝ) + 3 * laterN f i with hX
      have hX0 : 0 ≤ X := by rw [hX]; positivity
      by_cases hXz : X = 0
      · rw [hXz, mul_zero, zero_div, neg_zero, Real.exp_zero]
        have : 0 ≤ ((bad81 𝔍 Es f i S).card : ℝ) / S.A.card :=
          div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      · have hX1 : 1 ≤ X := by
          have hn : (Es.card + 3 * laterN f i : ℕ) ≠ 0 := by
            intro h0; apply hXz; rw [hX]; exact_mod_cast h0
          have : 1 ≤ Es.card + 3 * laterN f i := Nat.one_le_iff_ne_zero.2 hn
          rw [hX]; exact_mod_cast this
        -- the lower bound on the forbidden set
        have hEs2 : ∀ e ∈ Es, e.card = 2 := fun e he => hE2 e (hEs he)
        have hbad : (1 - δ) * ((Es.card : ℝ) + 3 * Dl.card) * fe i -
            ((Dl.card : ℝ) + Es.card) ^ 2 * h ≤ ((bad81 𝔍 Es f i S).card : ℝ) :=
          card_bad_ge 𝔍 (S := S) Dl Subtype.val Es (δ := δ) (h := h) (fe := fe i)
          (ft := fthreat g E0.card A0.card (fun j => ((Jf j).card : ℝ)) i) hh (by linarith) hA3 hEs2
          (fun D hD => by
            have h1 := (abs_le.1 (hcl.2.1 D.1 (hDA D (mem_filter.1 hD).2.le))).1
            linarith)
          (hft i hi)
          (fun e he => by
            have h1 := (abs_le.1 (hcl.1 e (hEsU he))).1
            simp only [hfedef]
            linarith)
          (fun D hD D' hD' hne => hcl.2.2.1 D.1 (hDA D (mem_filter.1 hD).2.le) D'.1
            (hDA D' (mem_filter.1 hD').2.le) (hDD D.1 D.2 D'.1 D'.2 (fun h => hne (Subtype.ext h))))
          (fun D hD e he => hcl.2.2.2 e (hEsU he) D.1 (hDA D (mem_filter.1 hD).2.le)
            (hDE D.1 D.2 e he))
        have hlat : (Dl.card : ℝ) = laterN f i := rfl
        have hDlc : (Dl.card : ℝ) ≤ Ds.card := by
          have : Dl.card ≤ Ds.card :=
            (card_filter_le _ _).trans (by rw [card_univ, Fintype.card_coe])
          exact_mod_cast this
        have hsq : ((Dl.card : ℝ) + Es.card) ^ 2 * h ≤ ((Ds.card : ℝ) + Es.card) ^ 2 * h := by
          have h0 : (0 : ℝ) ≤ Dl.card + Es.card :=
            add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 (by linarith) 2) (by linarith)
        have hp := hpair i hi
        have hB : (1 - 2 * δ) * X * fe i ≤ ((bad81 𝔍 Es f i S).card : ℝ) := by
          have e1 : (1 - δ) * ((Es.card : ℝ) + 3 * Dl.card) * fe i = (1 - δ) * X * fe i := by
            rw [hlat]
          have h4 : δ * fe i ≤ δ * X * fe i := by
            have h5 := mul_le_mul_of_nonneg_left hX1 (mul_nonneg hδ0 hfi.le)
            linarith
          rw [e1] at hbad
          linarith
        have hB0 : 0 ≤ (1 - 2 * δ) * X * fe i := by
          have : 0 ≤ 1 - 2 * δ := by linarith
          exact mul_nonneg (mul_nonneg this hX0) hfi.le
        -- `κX/(m − i) ≤ |Bad|/|𝒜|`
        have hratio : κ * X / (m - i) ≤ ((bad81 𝔍 Es f i S).card : ℝ) / S.A.card := by
          have e1 : κ * X / (m - i) = (1 - 2 * δ) * X * fe i / ((1 + δ) * ((m - i) * fe i)) := by
            have n1 : m - i ≠ 0 := hmi.ne'
            have n2 : fe i ≠ 0 := hfi.ne'
            have n3 : 1 + δ ≠ 0 := by linarith
            rw [hκ]; field_simp
          rw [e1]
          calc (1 - 2 * δ) * X * fe i / ((1 + δ) * ((m - i) * fe i))
              ≤ ((bad81 𝔍 Es f i S).card : ℝ) / ((1 + δ) * ((m - i) * fe i)) :=
                div_le_div_of_nonneg_right hB (mul_pos (by linarith) hAv).le
            _ ≤ ((bad81 𝔍 Es f i S).card : ℝ) / S.A.card :=
                div_le_div_of_nonneg_left (Nat.cast_nonneg _) hApos' hAhi
        have hexp := Real.add_one_le_exp (-(κ * X / (m - i)))
        linarith only [hexp, hratio]
  · refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) hq0
    rw [if_neg (fun h => hG h.1), mul_zero]

open Classical in
/-- **The product formula (8.1).** -/
theorem prob81 (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V)) (g : ℕ)
    {δ h : ℝ} (Ds Es : Finset (Finset V)) {L τ : ℕ} (hτL : τ ≤ L)
    (hA0 : ∀ T ∈ A0, T.card = 3) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card) (hEs : Es ⊆ E0)
    (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 2) (hh : 1 ≤ h) (hτE : (τ : ℝ) < (E0.card : ℝ) / 3)
    (hfe : ∀ t < τ, 0 < fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t)
    (hft : ∀ t < τ, 3 * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t ≤
      fthreat g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t)
    (hpair : ∀ t < τ, ((Ds.card : ℝ) + Es.card) ^ 2 * h ≤
      δ * fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) :
    pProb (unifP L A0.card.factorial) (fun ω =>
        Ds ⊆ (run ((Icc 4 g).biUnion Jf) A0 τ ω).C ∧
        Disjoint Es (edgesOf (run ((Icc 4 g).biUnion Jf) A0 τ ω).C) ∧
        Concl84 Jf E0 A0 g δ h ω) ≤
      ∑ f : Ds → Fin τ, ∏ t ∈ range τ, q81 ((1 - 2 * δ) / (1 + δ)) δ ((E0.card : ℝ) / 3)
        (fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) Ds.card Es.card f t := by
  set 𝔍 := (Icc 4 g).biUnion Jf
  set K := A0.card.factorial
  have hK : 0 < K := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hK
  set s : Finset (Fin L) := univ.filter (fun i : Fin L => (i : ℕ) < τ) with hs
  set F : (Ds → Fin τ) → Fin L → (Fin L → Fin K) → Prop := fun f i ω =>
    good81 Jf E0 A0 g δ h Es f i (run 𝔍 A0 i ω) ∧ allowed81 𝔍 Es f i (run 𝔍 A0 i ω) (ω i : ℕ)
    with hFdef
  have hcov : ∀ ω : Fin L → Fin K, (Ds ⊆ (run 𝔍 A0 τ ω).C ∧
      Disjoint Es (edgesOf (run 𝔍 A0 τ ω).C) ∧ Concl84 Jf E0 A0 g δ h ω) →
      ∃ f ∈ (univ : Finset (Ds → Fin τ)), ∀ i ∈ s, F f i ω := by
    rintro ω ⟨hD, hE, hC⟩
    obtain ⟨f, hf⟩ := cover81 Jf E0 A0 g δ h Ds Es hτL hA0 hAE hE2 hJ2 hEs ω hD hE hC
    exact ⟨f, mem_univ _, fun i hi => hf i (mem_filter.1 hi).2⟩
  have hprod : ∀ f : Ds → Fin τ, ∏ i ∈ s, q81 ((1 - 2 * δ) / (1 + δ)) δ ((E0.card : ℝ) / 3)
      (fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) Ds.card Es.card f i =
      ∏ t ∈ range τ, q81 ((1 - 2 * δ) / (1 + δ)) δ ((E0.card : ℝ) / 3)
      (fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) Ds.card Es.card f t := by
    intro f
    have hmap : s.map Fin.valEmbedding = range τ := by
      ext t
      simp only [hs, mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro ht; exact ⟨⟨t, by omega⟩, ht, rfl⟩
    rw [← hmap, prod_map]
    rfl
  have hone : ∀ f : Ds → Fin τ, pProb (unifP L K) (fun ω => ∀ i ∈ s, F f i ω) ≤
      ∏ t ∈ range τ, q81 ((1 - 2 * δ) / (1 + δ)) δ ((E0.card : ℝ) / 3)
      (fun t => fedge g E0.card A0.card (fun j => ((Jf j).card : ℝ)) t) Ds.card Es.card f t := by
    intro f
    rw [← hprod f]
    have hτE' : ∀ i ∈ s, ((i : ℕ) : ℝ) < (E0.card : ℝ) / 3 := fun i hi => by
      have : ((i : ℕ) : ℝ) < τ := by exact_mod_cast (mem_filter.1 hi).2
      linarith
    refine pProb_forall_le hP (F f) _ s (fun i _ ω ω' hω => ?_)
      (fun i hi => q81_nonneg f (by linarith) (hτE' i hi) (hfe i (mem_filter.1 hi).2))
      (fun i hi ω => ?_)
    · have h1 : run 𝔍 A0 i ω = run 𝔍 A0 i ω' :=
        run_adapted 𝔍 A0 i ω ω' fun j hj => hω j (by omega)
      have h2 : ω i = ω' i := hω i (by omega)
      simp only [hFdef, h1, h2]
    · have := step81 Jf E0 A0 g Ds Es f hA0 hAE hE2 hJ2 hEs hδ0 hδ hh hτE hfe hft hpair i
        (mem_filter.1 hi).2 ω
      convert this using 4
  calc pProb (unifP L K) (fun ω => Ds ⊆ (run 𝔍 A0 τ ω).C ∧
        Disjoint Es (edgesOf (run 𝔍 A0 τ ω).C) ∧ Concl84 Jf E0 A0 g δ h ω)
      ≤ pProb (unifP L K) (fun ω => ∃ f ∈ (univ : Finset (Ds → Fin τ)), ∀ i ∈ s, F f i ω) :=
        pProb_mono hP hcov
    _ ≤ ∑ f : Ds → Fin τ, pProb (unifP L K) (fun ω => ∀ i ∈ s, F f i ω) :=
        pProb_exists_le hP _ _
    _ ≤ _ := sum_le_sum fun f _ => hone f

end KSSS.Process
