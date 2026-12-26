/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessFreedman
public import KSSS.ProcessStep

/-!
# §8: Freedman's inequality for the edge statistics `X_e^±`

`statE s t S = s(|𝒳_e(S)| − f(t)) − ε(t)` (`s = ±1`, `f, ε` arbitrary sequences standing for
`f_edge, e_edge`), frozen when the good event `Good t S` (standing for `t < τ_stop`) fails or the
step covers `e` (`condE`). This is the paper's `X_e^±(t ∧ τ_e^freeze)`.

* `mem_uncov_stepT`: for `e ∈ E(t)` and `T* ∈ 𝒜`, `e ∈ E(t+1)` iff `e ⊄ T*`;
* `card_Xe_stepT_le`: `𝒳_e` only shrinks;
* `sum_Xe_drop`: `Σ_{T* ∈ 𝒜 ∖ 𝒳_e} (|𝒳_e| − |𝒳_e(after T*)|) = Σ_{T ∈ 𝒳_e} |𝒯_T ∖ 𝒳_e|` (state-level (B));
* **`edge_freedman`**: under (A) at good states, the crude increment bound
  `|𝒳_e| − |𝒳_e(after T*)| ≤ W` (state-level (C)), the expected-decrease bound
  `Σ_{T ∈ 𝒳_e} |𝒯_T ∖ 𝒳_e| ≤ s_x |𝒜|` and `|Δf| + |Δε| ≤ Δ`:
  `P(Y_L − Y_0 ≥ λ) ≤ exp(−λ²/(4(W+Δ)(λ + 2L(s_x+Δ))))`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

/-- The edge statistic `s(|𝒳_e| − f(t)) − ε(t)`. -/
noncomputable def statE (f eps : ℕ → ℝ) (s : ℝ) (e : Finset V) (t : ℕ) (S : PState V) : ℝ :=
  s * (((Xe S e).card : ℝ) - f t) - eps t

/-- Activity of an edge statistic: good before the step, `e` still uncovered after it. -/
def condE (Good : ℕ → PState V → Prop) (E0 : Finset (Finset V)) (e : Finset V) (i : ℕ)
    (S S' : PState V) : Prop :=
  Good i S ∧ e ∈ uncov E0 S'

theorem mem_uncov_stepT (𝔍 : Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (S : PState V)
    {e T : Finset V} (he2 : e.card = 2) (he : e ∈ uncov E0 S) :
    e ∈ uncov E0 (stepT 𝔍 S T) ↔ ¬ e ⊆ T := by
  have hE0 := (mem_sdiff.1 he).1
  have hC := (mem_sdiff.1 he).2
  show e ∈ E0 \ edgesOf (insert T S.C) ↔ _
  rw [mem_sdiff, mem_edgesOf]
  constructor
  · rintro ⟨_, h⟩ heT
    exact h ⟨he2, T, mem_insert_self _ _, heT⟩
  · intro h
    refine ⟨hE0, ?_⟩
    rintro ⟨_, T', hT', heT'⟩
    rcases mem_insert.1 hT' with rfl | hT'C
    · exact h heT'
    · exact hC (mem_edgesOf.2 ⟨he2, T', hT'C, heT'⟩)

theorem card_Xe_stepT_le (𝔍 : Finset (Finset (Finset V))) (S : PState V) (e T : Finset V) :
    (Xe (stepT 𝔍 S T) e).card ≤ (Xe S e).card := by
  rw [Xe_stepT]; exact card_filter_le _ _

/-- **State-level (B) for edges**: the total decrease of `|𝒳_e|` over the non-covering choices. -/
theorem sum_Xe_drop (𝔍 : Finset (Finset (Finset V))) (S : PState V) (e : Finset V)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) :
    ∑ Ts ∈ S.A \ Xe S e, (((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S Ts) e).card) =
      ∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ) := by
  have h := sum_Xe_frozen 𝔍 S e hS
  have e1 : ∑ Ts ∈ S.A \ Xe S e, (((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S Ts) e).card) =
      -∑ Ts ∈ S.A \ Xe S e, (((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, h, neg_neg]

open Classical in
/-- The active increments of an edge statistic are those of the non-covering choices. -/
theorem sum_actInc_condE (𝔍 : Finset (Finset (Finset V))) (E0 : Finset (Finset V))
    (Good : ℕ → PState V → Prop) {e : Finset V} (he2 : e.card = 2)
    (i : ℕ) (S : PState V) (hG : Good i S) (he : e ∈ uncov E0 S) (h : PState V → ℝ) :
    ∑ T ∈ S.A, (if condE Good E0 e i S (stepT 𝔍 S T) then h (stepT 𝔍 S T) else 0) =
      ∑ T ∈ S.A \ Xe S e, h (stepT 𝔍 S T) := by
  have hX : Xe S e ⊆ S.A := filter_subset _ _
  rw [← sum_sdiff hX]
  have h1 : ∑ T ∈ Xe S e,
      (if condE Good E0 e i S (stepT 𝔍 S T) then h (stepT 𝔍 S T) else 0) = 0 :=
    sum_eq_zero fun T hT =>
      if_neg fun hc => ((mem_uncov_stepT 𝔍 E0 S he2 he).1 hc.2) (mem_filter.1 hT).2
  rw [h1, add_zero]
  refine sum_congr rfl fun T hT => if_pos ⟨hG, (mem_uncov_stepT 𝔍 E0 S he2 he).2 fun hs => ?_⟩
  exact (mem_sdiff.1 hT).2 (mem_filter.2 ⟨(mem_sdiff.1 hT).1, hs⟩)

/-- **Freedman's inequality for `X_e^±`.** -/
theorem edge_freedman (𝔍 : Finset (Finset (Finset V))) (A0 E0 : Finset (Finset V)) {L : ℕ}
    (hL : 0 < L) (Good : ℕ → PState V → Prop) {e : Finset V} (he2 : e.card = 2)
    (f eps : ℕ → ℝ) {s W sx Dt lam : ℝ} (hs : s = 1 ∨ s = -1) (hW : 0 ≤ W) (hsx : 0 ≤ sx)
    (hDt : 0 < Dt) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S → 0 < S.A.card ∧ e ∈ uncov E0 S ∧ ∀ T ∈ S.A, 2 ≤ T.card)
    (hdrift : ∀ i S, Good i S →
      ∑ T ∈ S.A \ Xe S e, (statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S) ≤ 0)
    (hinc : ∀ i S, Good i S → ∀ T ∈ S.A \ Xe S e,
      ((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S T) e).card ≤ W)
    (hexp : ∀ i S, Good i S →
      ∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ) ≤ sx * S.A.card)
    (htraj : ∀ i < L, |f (i + 1) - f i| + |eps (i + 1) - eps i| ≤ Dt) :
    pProb (unifP L A0.card.factorial)
        (fun ω => lam ≤ frozenY 𝔍 A0 (statE f eps s e) (condE Good E0 e) L ω -
          frozenY 𝔍 A0 (statE f eps s e) (condE Good E0 e) 0 ω) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * (W + Dt)) * (lam + 2 * ((L : ℝ) * (sx + Dt)))))) := by
  classical
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  -- the increment of the statistic for a non-covering choice
  have hstep : ∀ i S T, |statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S| ≤
      (((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S T) e).card) +
        (|f (i + 1) - f i| + |eps (i + 1) - eps i|) := by
    intro i S T
    have hle : ((Xe (stepT 𝔍 S T) e).card : ℝ) ≤ (Xe S e).card := by
      exact_mod_cast card_Xe_stepT_le 𝔍 S e T
    have e1 : statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S =
        s * (((Xe (stepT 𝔍 S T) e).card : ℝ) - (Xe S e).card) +
          (-(s * (f (i + 1) - f i)) - (eps (i + 1) - eps i)) := by
      unfold statE; ring
    rw [e1]
    calc |s * (((Xe (stepT 𝔍 S T) e).card : ℝ) - (Xe S e).card) +
          (-(s * (f (i + 1) - f i)) - (eps (i + 1) - eps i))|
        ≤ |s * (((Xe (stepT 𝔍 S T) e).card : ℝ) - (Xe S e).card)| +
          (|s * (f (i + 1) - f i)| + |eps (i + 1) - eps i|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_neg]
      _ = _ := by
          rw [abs_mul, abs_mul, habs, one_mul, one_mul, abs_sub_comm,
            abs_of_nonneg (by linarith)]
  refine frozen_freedman 𝔍 A0 hL (statE f eps s e) (condE Good E0 e) (by linarith)
    (by linarith) hlam (fun i S S' h => (hGood i S h.1).1) ?_ ?_ ?_
  · -- (A)
    intro i ω _
    set S := run 𝔍 A0 i ω
    by_cases hG : Good i S
    · obtain ⟨_, heS, hS2⟩ := hGood i S hG
      unfold actInc
      exact le_trans (le_of_eq (sum_actInc_condE 𝔍 E0 Good he2 i S hG heS
        (fun S' => statE f eps s e (i + 1) S' - statE f eps s e i S))) (hdrift i S hG)
    · refine le_of_eq (sum_eq_zero fun T _ => ?_)
      unfold actInc
      rw [if_neg fun h => hG h.1]
  · -- (B)
    intro i ω hpos
    set S := run 𝔍 A0 i ω
    have hA : (0 : ℝ) < S.A.card := by exact_mod_cast hpos
    by_cases hG : Good i S
    · obtain ⟨_, heS, hS2⟩ := hGood i S hG
      have e1 : ∑ T ∈ S.A, |actInc (statE f eps s e) (condE Good E0 e) i S (stepT 𝔍 S T)| =
          ∑ T ∈ S.A \ Xe S e,
            |statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S| := by
        have : ∀ T ∈ S.A, |actInc (statE f eps s e) (condE Good E0 e) i S (stepT 𝔍 S T)| =
            if condE Good E0 e i S (stepT 𝔍 S T) then
              |statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S| else 0 := by
          intro T _; unfold actInc; split_ifs <;> simp
        rw [sum_congr rfl this]
        exact sum_actInc_condE 𝔍 E0 Good he2 i S hG heS
          (fun S' => |statE f eps s e (i + 1) S' - statE f eps s e i S|)
      rw [e1]
      have hi : i < L := i.2
      have hsum : ∑ T ∈ S.A \ Xe S e,
          |statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S| ≤
          sx * S.A.card + S.A.card * Dt := by
        calc _ ≤ ∑ T ∈ S.A \ Xe S e, ((((Xe S e).card : ℝ) - (Xe (stepT 𝔍 S T) e).card) + Dt) :=
              sum_le_sum fun T _ => (hstep i S T).trans (by linarith [htraj i hi])
          _ = ∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ) +
                ((S.A \ Xe S e).card : ℝ) * Dt := by
              rw [sum_add_distrib, sum_Xe_drop 𝔍 S e hS2, sum_const, nsmul_eq_mul]
          _ ≤ sx * S.A.card + S.A.card * Dt := by
              have h1 : ((S.A \ Xe S e).card : ℝ) ≤ S.A.card := by
                exact_mod_cast card_le_card sdiff_subset
              have h2 := mul_le_mul_of_nonneg_right h1 hDt.le
              linarith [hexp i S hG]
      calc 1 / (S.A.card : ℝ) * ∑ T ∈ S.A \ Xe S e,
            |statE f eps s e (i + 1) (stepT 𝔍 S T) - statE f eps s e i S|
          ≤ 1 / (S.A.card : ℝ) * (sx * S.A.card + S.A.card * Dt) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = sx + Dt := by field_simp
    · have : ∑ T ∈ S.A, |actInc (statE f eps s e) (condE Good E0 e) i S (stepT 𝔍 S T)| = 0 :=
        sum_eq_zero fun T _ => by unfold actInc; rw [if_neg fun h => hG h.1, abs_zero]
      rw [this, mul_zero]; linarith
  · -- (C)
    intro i ω T hT
    set S := run 𝔍 A0 i ω
    unfold actInc
    split_ifs with hc
    · obtain ⟨_, heS, _⟩ := hGood i S hc.1
      have hT' : T ∈ S.A \ Xe S e := by
        refine mem_sdiff.2 ⟨hT, fun hX => ?_⟩
        exact (mem_uncov_stepT 𝔍 E0 S he2 heS).1 hc.2 (mem_filter.1 hX).2
      have hi : i < L := i.2
      have := hinc i S hc.1 T hT'
      linarith [hstep i S T, htraj i hi]
    · rw [abs_zero]; linarith

end KSSS.Process
