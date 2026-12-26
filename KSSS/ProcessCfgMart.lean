/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessFreedman
public import KSSS.ProcessDriftState

/-!
# §8: Freedman's inequality for the configuration statistics `X_{T,j,c}^±`

`statC s T c t S = s(|𝔛_{T,c}(S)| − f(t)) − ε(t)` (`s = ±1`, `f, ε` arbitrary sequences standing for
`f_{j,c}, e_{j,c}`), frozen when the good event `Good t S` fails or the step makes `T` unavailable
(`condC`). This is the paper's `X_{T,j,c}^±(t ∧ τ_T^freeze)`.

* `mem_keepT_iff`: for available `T, T*`, `T` stays available iff `T* ∈ keepT T`;
* `sum_actInc_condC`: the active increments are those of the choices in `keepT T`;
* `card_XT_stepT_ge`: `|𝔛_{T,c}(after T*)| ≥ |𝔛_{T,c}| − lossCnt T*` (only losses decrease it);
* `sum_lossCnt`: `Σ_{T* ∈ keepT} lossCnt T* = Σ_{𝓔 ∈ 𝔛_{T,c}} |lossSet 𝓔|`;
* `sum_abs_XT_le`: state-level (B): `Σ_{T* ∈ keepT} |Δ|𝔛_{T,c}|| ≤ gain + loss`
  (`gainTot`, `lossTot`, the two terms of `sum_XT_frozen`);
* **`cfg_freedman`**: under (A) at good states, the crude increment bound `|Δ|𝔛_{T,c}|| ≤ W`
  (state-level (C)), `gain + loss ≤ s_x |𝒜|` and `|Δf| + |Δε| ≤ Δ`:
  `P(Y_L − Y_0 ≥ λ) ≤ exp(−λ²/(4(W+Δ)(λ + 2L(s_x+Δ))))`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

variable {V : Type*} [DecidableEq V]

/-- The configuration statistic `s(|𝔛_{T,c}| − f(t)) − ε(t)`. -/
noncomputable def statC (F : Finset (Finset (Finset V))) (f eps : ℕ → ℝ) (s : ℝ) (T : Finset V)
    (c : ℕ) (t : ℕ) (S : PState V) : ℝ :=
  s * (((XT F S T c).card : ℝ) - f t) - eps t

/-- Activity of a configuration statistic: good before the step, `T` still available after it. -/
def condC (Good : ℕ → PState V → Prop) (T : Finset V) (i : ℕ) (S S' : PState V) : Prop :=
  Good i S ∧ T ∈ S'.A

/-- The gain term of `sum_XT_frozen`. -/
noncomputable def gainTot (𝔍 F : Finset (Finset (Finset V))) (S : PState V) (T : Finset V)
    (c : ℕ) : ℝ :=
  if 1 ≤ c then ∑ E ∈ XT F S T (c - 1),
    (((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card) else 0

/-- The loss term of `sum_XT_frozen`. -/
noncomputable def lossTot (𝔍 F : Finset (Finset (Finset V))) (S : PState V) (T : Finset V)
    (c : ℕ) : ℝ :=
  ∑ E ∈ XT F S T c, ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ)

/-- The number of configurations of `𝔛_{T,c}` lost by the choice `T*`. -/
def lossCnt (𝔍 F : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) (c : ℕ)
    (Ts : Finset V) : ℕ :=
  ((XT F S T c).filter (fun E => ¬ (Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A))).card

theorem mem_keepT_iff (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T Ts : Finset V}
    (hT : T ∈ S.A) (hTs : Ts ∈ S.A) (hT2 : 2 ≤ T.card) :
    T ∈ (stepT 𝔍 S Ts).A ↔ Ts ∈ keepT 𝔍 S T := by
  rw [mem_stepT_iff 𝔍 S hT hTs hT2, keepT, mem_sdiff, mem_insert]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨hTs, fun h => h.elim h1 h2⟩
  · rintro ⟨_, h⟩
    exact ⟨fun h' => h (Or.inl h'), fun h' => h (Or.inr h')⟩

theorem keepT_subset (𝔍 : Finset (Finset (Finset V))) (S : PState V) (T : Finset V) :
    keepT 𝔍 S T ⊆ S.A := sdiff_subset

open Classical in
/-- The active increments of a configuration statistic are those of the choices keeping `T`. -/
theorem sum_actInc_condC (𝔍 : Finset (Finset (Finset V))) (Good : ℕ → PState V → Prop)
    {T : Finset V} (i : ℕ) (S : PState V) (hG : Good i S) (hT : T ∈ S.A) (hT2 : 2 ≤ T.card)
    (h : PState V → ℝ) :
    ∑ Ts ∈ S.A, (if condC Good T i S (stepT 𝔍 S Ts) then h (stepT 𝔍 S Ts) else 0) =
      ∑ Ts ∈ keepT 𝔍 S T, h (stepT 𝔍 S Ts) := by
  have hk : keepT 𝔍 S T = S.A.filter (fun Ts => condC Good T i S (stepT 𝔍 S Ts)) := by
    ext Ts
    rw [mem_filter]
    constructor
    · intro hTs
      have hA := keepT_subset 𝔍 S T hTs
      exact ⟨hA, hG, (mem_keepT_iff 𝔍 S hT hA hT2).2 hTs⟩
    · rintro ⟨hA, -, h'⟩
      exact (mem_keepT_iff 𝔍 S hT hA hT2).1 h'
  rw [hk, sum_filter]

/-- Only losses decrease `|𝔛_{T,c}|`. -/
theorem card_XT_stepT_ge (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T Ts : Finset V} (hTs : Ts ∈ S.A) (c : ℕ) :
    ((XT F S T c).card : ℝ) - lossCnt 𝔍 F S T c Ts ≤ (XT F (stepT 𝔍 S Ts) T c).card := by
  have h1 := card_XT_stepT 𝔍 F hCA hTs c (T := T)
  have h2 := card_filter_add_card_filter_not (s := XT F S T c)
    (fun E => Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)
  unfold lossCnt
  have : (XT F S T c).card ≤ (XT F (stepT 𝔍 S Ts) T c).card +
      ((XT F S T c).filter (fun E => ¬ (Ts ∉ E ∧
        ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A))).card := by omega
  have : ((XT F S T c).card : ℝ) ≤ (XT F (stepT 𝔍 S Ts) T c).card +
      ((XT F S T c).filter (fun E => ¬ (Ts ∉ E ∧
        ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A))).card := by exact_mod_cast this
  linarith

/-- The total number of lost configurations over the choices keeping `T`. -/
theorem sum_lossCnt (𝔍 F : Finset (Finset (Finset V))) {S : PState V}
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) (T : Finset V) (c : ℕ) :
    ∑ Ts ∈ keepT 𝔍 S T, (lossCnt 𝔍 F S T c Ts : ℝ) = lossTot 𝔍 F S T c := by
  unfold lossCnt lossTot
  rw [← Nat.cast_sum, sum_card_filter_swap, Nat.cast_sum]
  refine sum_congr rfl fun E _ => ?_
  have h1 := loss_complement 𝔍 hS (keepT_subset 𝔍 S T) E
  have h2 := card_filter_add_card_filter_not (s := keepT 𝔍 S T)
    (fun Ts => Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)
  congr 1
  omega

/-- **State-level (B) for configurations**: `Σ_{T* ∈ keepT} |Δ|𝔛_{T,c}|| ≤ gain + loss`. -/
theorem sum_abs_XT_le (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {T : Finset V} (hTA : T ∈ S.A) (c : ℕ) :
    ∑ Ts ∈ keepT 𝔍 S T, |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| ≤
      gainTot 𝔍 F S T c + lossTot 𝔍 F S T c := by
  have hsum := sum_XT_frozen 𝔍 F hCA hS hTA c
  have hl := sum_lossCnt 𝔍 F hS T c
  have hpt : ∀ Ts ∈ keepT 𝔍 S T, |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| ≤
      (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card) +
        2 * (lossCnt 𝔍 F S T c Ts : ℝ) := by
    intro Ts hTs
    have h := card_XT_stepT_ge 𝔍 F hCA (keepT_subset 𝔍 S T hTs) c (T := T)
    have h0 : (0 : ℝ) ≤ lossCnt 𝔍 F S T c Ts := Nat.cast_nonneg _
    rw [abs_le']
    constructor <;> linarith
  refine (sum_le_sum hpt).trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, hl, hsum]
  unfold gainTot lossTot
  ring

/-- **Freedman's inequality for `X_{T,j,c}^±`.** -/
theorem cfg_freedman (𝔍 F : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L : ℕ}
    (hL : 0 < L) (Good : ℕ → PState V → Prop) {T : Finset V} {c : ℕ}
    (f eps : ℕ → ℝ) {s W sx Dt lam : ℝ} (hs : s = 1 ∨ s = -1) (hW : 0 ≤ W) (hsx : 0 ≤ sx)
    (hDt : 0 < Dt) (hlam : 0 < lam)
    (hGood : ∀ i S, Good i S →
      0 < S.A.card ∧ T ∈ S.A ∧ CADisj S ∧ ∀ T' ∈ S.A, 2 ≤ T'.card)
    (hdrift : ∀ i S, Good i S →
      ∑ Ts ∈ keepT 𝔍 S T,
        (statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S) ≤ 0)
    (hinc : ∀ i S, Good i S → ∀ Ts ∈ keepT 𝔍 S T,
      |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| ≤ W)
    (hexp : ∀ i S, Good i S → gainTot 𝔍 F S T c + lossTot 𝔍 F S T c ≤ sx * S.A.card)
    (htraj : ∀ i < L, |f (i + 1) - f i| + |eps (i + 1) - eps i| ≤ Dt) :
    pProb (unifP L A0.card.factorial)
        (fun ω => lam ≤ frozenY 𝔍 A0 (statC F f eps s T c) (condC Good T) L ω -
          frozenY 𝔍 A0 (statC F f eps s T c) (condC Good T) 0 ω) ≤
      Real.exp (-(lam ^ 2 / (2 * (2 * (W + Dt)) * (lam + 2 * ((L : ℝ) * (sx + Dt)))))) := by
  classical
  have habs : |s| = 1 := by rcases hs with rfl | rfl <;> simp
  have hstep : ∀ i S Ts, |statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S| ≤
      |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| +
        (|f (i + 1) - f i| + |eps (i + 1) - eps i|) := by
    intro i S Ts
    have e1 : statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S =
        s * (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card) +
          (-(s * (f (i + 1) - f i)) - (eps (i + 1) - eps i)) := by
      unfold statC; ring
    rw [e1]
    calc |s * (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card) +
          (-(s * (f (i + 1) - f i)) - (eps (i + 1) - eps i))|
        ≤ |s * (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card)| +
          (|s * (f (i + 1) - f i)| + |eps (i + 1) - eps i|) := by
          refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
          refine (abs_sub _ _).trans (le_of_eq ?_)
          rw [abs_neg]
      _ = _ := by rw [abs_mul, abs_mul, habs, one_mul, one_mul]
  refine frozen_freedman 𝔍 A0 hL (statC F f eps s T c) (condC Good T) (by linarith)
    (by linarith) hlam (fun i S S' h => (hGood i S h.1).1) ?_ ?_ ?_
  · -- (A)
    intro i ω _
    set S := run 𝔍 A0 i ω
    by_cases hG : Good i S
    · obtain ⟨_, hTS, _, hS2⟩ := hGood i S hG
      unfold actInc
      exact le_trans (le_of_eq (sum_actInc_condC 𝔍 Good i S hG hTS (hS2 T hTS)
        (fun S' => statC F f eps s T c (i + 1) S' - statC F f eps s T c i S))) (hdrift i S hG)
    · refine le_of_eq (sum_eq_zero fun Ts _ => ?_)
      unfold actInc
      rw [if_neg fun h => hG h.1]
  · -- (B)
    intro i ω hpos
    set S := run 𝔍 A0 i ω
    have hA : (0 : ℝ) < S.A.card := by exact_mod_cast hpos
    by_cases hG : Good i S
    · obtain ⟨_, hTS, hCA, hS2⟩ := hGood i S hG
      have e1 : ∑ Ts ∈ S.A, |actInc (statC F f eps s T c) (condC Good T) i S (stepT 𝔍 S Ts)| =
          ∑ Ts ∈ keepT 𝔍 S T,
            |statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S| := by
        have : ∀ Ts ∈ S.A, |actInc (statC F f eps s T c) (condC Good T) i S (stepT 𝔍 S Ts)| =
            if condC Good T i S (stepT 𝔍 S Ts) then
              |statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S| else 0 := by
          intro Ts _; unfold actInc; split_ifs <;> simp
        rw [sum_congr rfl this]
        exact sum_actInc_condC 𝔍 Good i S hG hTS (hS2 T hTS)
          (fun S' => |statC F f eps s T c (i + 1) S' - statC F f eps s T c i S|)
      rw [e1]
      have hi : i < L := i.2
      have hsum : ∑ Ts ∈ keepT 𝔍 S T,
          |statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S| ≤
          sx * S.A.card + S.A.card * Dt := by
        calc _ ≤ ∑ Ts ∈ keepT 𝔍 S T,
              (|((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| + Dt) :=
              sum_le_sum fun Ts _ => (hstep i S Ts).trans (by linarith [htraj i hi])
          _ = ∑ Ts ∈ keepT 𝔍 S T, |((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card| +
                ((keepT 𝔍 S T).card : ℝ) * Dt := by
              rw [sum_add_distrib, sum_const, nsmul_eq_mul]
          _ ≤ sx * S.A.card + S.A.card * Dt := by
              have h1 : ((keepT 𝔍 S T).card : ℝ) ≤ S.A.card := by
                exact_mod_cast card_le_card (keepT_subset 𝔍 S T)
              have h2 := mul_le_mul_of_nonneg_right h1 hDt.le
              linarith [hexp i S hG, sum_abs_XT_le 𝔍 F hCA hS2 hTS c]
      calc 1 / (S.A.card : ℝ) * ∑ Ts ∈ keepT 𝔍 S T,
            |statC F f eps s T c (i + 1) (stepT 𝔍 S Ts) - statC F f eps s T c i S|
          ≤ 1 / (S.A.card : ℝ) * (sx * S.A.card + S.A.card * Dt) :=
            mul_le_mul_of_nonneg_left hsum (by positivity)
        _ = sx + Dt := by field_simp
    · have : ∑ Ts ∈ S.A, |actInc (statC F f eps s T c) (condC Good T) i S (stepT 𝔍 S Ts)| = 0 :=
        sum_eq_zero fun Ts _ => by unfold actInc; rw [if_neg fun h => hG h.1, abs_zero]
      rw [this, mul_zero]; linarith
  · -- (C)
    intro i ω Ts hTs
    set S := run 𝔍 A0 i ω
    unfold actInc
    split_ifs with hc
    · obtain ⟨_, hTS, _, hS2⟩ := hGood i S hc.1
      have hTs' : Ts ∈ keepT 𝔍 S T := (mem_keepT_iff 𝔍 S hTS hTs (hS2 T hTS)).1 hc.2
      have hi : i < L := i.2
      have := hinc i S hc.1 Ts hTs'
      linarith [hstep i S Ts, htraj i hi]
    · rw [abs_zero]; linarith

end KSSS.Process
