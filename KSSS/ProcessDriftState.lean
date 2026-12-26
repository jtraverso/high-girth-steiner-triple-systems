/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessDrift

/-!
# §8, condition (A) at the level of a process state

* `tEdges_subset_uncov`, `three_card_A`, `three_a_bound`: `Σ_{e ∈ E(t)} |𝒳_e| = 3|𝒜(t)|`, hence
  `|3|𝒜| − |E(t)| f| ≤ |E(t)| e` if every `|𝒳_e| = f ± e`;
* `card_keepT`: `|𝒜 ∖ ({T} ∪ 𝒯_T)| + |𝒯_T| + 1 = |𝒜|`;
* `card_threats_sdiff_Xe`: `|𝒯_T ∖ 𝒳_e| + |𝒳_e| = |𝒯_T| + 1` for `T ∈ 𝒳_e`;
* **`edge_drift`**: for `X_e^± = ±(|𝒳_e| − f_edge) − e_edge`, the sums over the non-freezing choices
  `T* ∈ 𝒜 ∖ 𝒳_e` of the one-step changes are `≤ 0` (condition (A), Step 1 + Step 2 of the paper);
* **`cfg_drift`**: the same for `X_{T,j,c}^± = ±(|𝔛_{T,j,c}| − f_{j,c}) − e_{j,c}` over the choices
  `T* ∈ 𝒜 ∖ ({T} ∪ 𝒯_T)`.

The hypotheses are the on-trajectory estimates available before `τ_stop` (`|𝒳_e| = f_edge ± e_edge`,
`|𝒯_{T'}| = f_threat ± K e_edge`, `|𝔛_{T,j,c}| = f_{j,c} ± e_{j,c}`, the crude bounds on the
redundancy terms), the Taylor bounds of `TrajectoryTaylor`/`TrajectoryJC` and the growth of the
error thresholds (`eedge_step_ge`, `ejc_step_ge`), all with explicit constants.
-/

@[expose] public section

namespace KSSS.Process

open Finset

variable {V : Type*} [DecidableEq V]

theorem tEdges_subset_uncov {𝔍 : Finset (Finset (Finset V))} {E0 : Finset (Finset V)}
    {S : PState V} (hI : Inv 𝔍 S) (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) :
    ∀ T ∈ S.A, tEdges T ⊆ uncov E0 S := by
  intro T hT e he
  refine mem_sdiff.2 ⟨hAE T hT he, fun hC => ?_⟩
  obtain ⟨he2, T', hT', heT'⟩ := mem_edgesOf.1 hC
  have h1 := hI.1 T hT T' hT'
  have heT := (mem_tEdges.1 he).1
  have := card_le_card (subset_inter heT heT')
  omega

/-- **`Σ_{e ∈ E(t)} |𝒳_e| = 3|𝒜(t)|`.** -/
theorem three_card_A (E0 : Finset (Finset V)) (S : PState V) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hAU : ∀ T ∈ S.A, tEdges T ⊆ uncov E0 S) :
    ∑ e ∈ uncov E0 S, (Xe S e).card = 3 * S.A.card := by
  unfold Xe
  have h := sum_card_filter_swap (uncov E0 S) S.A (fun e T => e ⊆ T)
  rw [h]
  have h3 : ∀ T ∈ S.A, ((uncov E0 S).filter (fun e => e ⊆ T)).card = 3 := by
    intro T hT
    have : (uncov E0 S).filter (fun e => e ⊆ T) = tEdges T := by
      ext e
      rw [mem_filter, mem_tEdges]
      constructor
      · rintro ⟨hU, hs⟩
        exact ⟨hs, hE0 e (mem_sdiff.1 hU).1⟩
      · rintro ⟨hs, h2⟩
        exact ⟨hAU T hT (mem_tEdges.2 ⟨hs, h2⟩), hs⟩
    rw [this, card_tEdges_three (hA3 T hT)]
  rw [sum_congr rfl h3, sum_const, smul_eq_mul, mul_comm]

theorem three_a_bound (E0 : Finset (Finset V)) (S : PState V) (hE0 : ∀ e ∈ E0, e.card = 2)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hAU : ∀ T ∈ S.A, tEdges T ⊆ uncov E0 S) {f ee : ℝ}
    (hX : ∀ e ∈ uncov E0 S, |((Xe S e).card : ℝ) - f| ≤ ee) :
    |3 * (S.A.card : ℝ) - (uncov E0 S).card * f| ≤ (uncov E0 S).card * ee := by
  have h := three_card_A E0 S hE0 hA3 hAU
  have e1 : 3 * (S.A.card : ℝ) - (uncov E0 S).card * f =
      ∑ e ∈ uncov E0 S, (((Xe S e).card : ℝ) - f) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, ← Nat.cast_sum, h]
    push_cast
    ring
  rw [e1]
  calc |∑ e ∈ uncov E0 S, (((Xe S e).card : ℝ) - f)|
      ≤ ∑ e ∈ uncov E0 S, |((Xe S e).card : ℝ) - f| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ uncov E0 S, ee := sum_le_sum hX
    _ = (uncov E0 S).card * ee := by rw [sum_const, nsmul_eq_mul]

theorem card_keepT (𝔍 : Finset (Finset (Finset V))) (S : PState V) {T : Finset V}
    (hT : T ∈ S.A) : (keepT 𝔍 S T).card + (threats 𝔍 S T).card + 1 = S.A.card := by
  have hsub : insert T (threats 𝔍 S T) ⊆ S.A :=
    insert_subset hT (fun x hx => (mem_filter.1 hx).1)
  have hnot : T ∉ threats 𝔍 S T := fun h => (mem_filter.1 h).2.1 rfl
  unfold keepT
  rw [card_sdiff_of_subset hsub, card_insert_of_notMem hnot]
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  omega

theorem card_threats_sdiff_Xe (𝔍 : Finset (Finset (Finset V))) (S : PState V)
    {e T : Finset V} (he : e.card = 2) (hT : T ∈ Xe S e) :
    (threats 𝔍 S T \ Xe S e).card + (Xe S e).card = (threats 𝔍 S T).card + 1 := by
  have hint : threats 𝔍 S T ∩ Xe S e = (Xe S e).erase T := by
    ext T'
    rw [mem_inter, mem_erase]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨(mem_filter.1 h1).2.1, h2⟩
    · rintro ⟨hne, h2⟩
      refine ⟨mem_filter.2 ⟨(mem_filter.1 h2).1, hne, Or.inl ?_⟩, h2⟩
      have := card_le_card (subset_inter (mem_filter.1 hT).2 (mem_filter.1 h2).2)
      omega
  have h1 := card_sdiff_add_card_inter (threats 𝔍 S T) (Xe S e)
  rw [hint, card_erase_of_mem hT] at h1
  have : 1 ≤ (Xe S e).card := card_pos.2 ⟨T, hT⟩
  omega

/-- **Condition (A) for the edge statistics `X_e^±`.** `f0, f1` are `f_edge(t), f_edge(t+1)`,
`e0, e1` are `e_edge(t), e_edge(t+1)`, `Fth = f_threat(t)`, `D = |E(t)| = |E(0)| p(t)`. -/
theorem edge_drift (𝔍 : Finset (Finset (Finset V))) (S : PState V) {e : Finset V}
    (he2 : e.card = 2) (hS : ∀ T ∈ S.A, 2 ≤ T.card)
    {f0 f1 e0 e1 Fth D R B K K' : ℝ}
    (hx : |((Xe S e).card : ℝ) - f0| ≤ e0) (he1 : 1 ≤ e0) (hef : 2 * e0 ≤ f0)
    (hthr : ∀ T ∈ Xe S e, |((threats 𝔍 S T).card : ℝ) - Fth| ≤ K * e0)
    (ha : |3 * (S.A.card : ℝ) - D * f0| ≤ D * e0) (hD : 18 ≤ D)
    (hu : f0 ≤ Fth) (hu' : Fth - f0 ≤ K' * f0)
    (hdf : |f1 - f0 + 3 * (Fth - f0) / D| ≤ R) (hR : D * R ≤ e0) (hfe : f0 ≤ D * e0)
    (hde : 3 * B * e0 / D ≤ e1 - e0) (hB : 26 * K' + 6 * (K + 2) + 2 ≤ B) (hK : 0 ≤ K)
    (hK' : 0 ≤ K') :
    ∑ Ts ∈ S.A \ Xe S e, ((((Xe (stepT 𝔍 S Ts) e).card : ℝ) - f1 - e1) -
        (((Xe S e).card : ℝ) - f0 - e0)) ≤ 0 ∧
    ∑ Ts ∈ S.A \ Xe S e, ((-((Xe (stepT 𝔍 S Ts) e).card : ℝ) + f1 - e1) -
        (-((Xe S e).card : ℝ) + f0 - e0)) ≤ 0 := by
  have hsum := sum_Xe_frozen 𝔍 S e hS
  have hXA : Xe S e ⊆ S.A := filter_subset _ _
  have hcard : ((S.A \ Xe S e).card : ℝ) = S.A.card - (Xe S e).card := by
    rw [card_sdiff_of_subset hXA, Nat.cast_sub (card_le_card hXA)]
  have hper : ∀ T ∈ Xe S e,
      |((threats 𝔍 S T \ Xe S e).card : ℝ) - (Fth - f0)| ≤ (K + 2) * e0 := by
    intro T hT
    have h := card_threats_sdiff_Xe 𝔍 S he2 hT
    have h' : ((threats 𝔍 S T \ Xe S e).card : ℝ) =
        (threats 𝔍 S T).card + 1 - (Xe S e).card := by
      have := congrArg (fun n : ℕ => (n : ℝ)) h
      push_cast at this
      linarith
    rw [h']
    have h1 := hthr T hT
    have e2 : ((threats 𝔍 S T).card : ℝ) + 1 - (Xe S e).card - (Fth - f0) =
        ((((threats 𝔍 S T).card : ℝ) - Fth) - (((Xe S e).card : ℝ) - f0)) + 1 := by ring
    rw [e2]
    have a1 := abs_add_le ((((threats 𝔍 S T).card : ℝ) - Fth) - (((Xe S e).card : ℝ) - f0)) 1
    have a2 := abs_sub (((threats 𝔍 S T).card : ℝ) - Fth) (((Xe S e).card : ℝ) - f0)
    rw [abs_one] at a1
    linarith
  have hsx : |(∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ)) -
      ((Xe S e).card : ℝ) * (Fth - f0)| ≤ ((Xe S e).card : ℝ) * ((K + 2) * e0) := by
    have e3 : (∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ)) -
        ((Xe S e).card : ℝ) * (Fth - f0) =
        ∑ T ∈ Xe S e, (((threats 𝔍 S T \ Xe S e).card : ℝ) - (Fth - f0)) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    rw [e3]
    calc |∑ T ∈ Xe S e, (((threats 𝔍 S T \ Xe S e).card : ℝ) - (Fth - f0))|
        ≤ ∑ T ∈ Xe S e, |((threats 𝔍 S T \ Xe S e).card : ℝ) - (Fth - f0)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ _T ∈ Xe S e, (K + 2) * e0 := sum_le_sum hper
      _ = ((Xe S e).card : ℝ) * ((K + 2) * e0) := by rw [sum_const, nsmul_eq_mul]
  obtain ⟨hs1, hs2⟩ := abs_le.1 hsx
  have harith := edge_arith (x := ((Xe S e).card : ℝ)) (a := (S.A.card : ℝ))
    (s := ∑ T ∈ Xe S e, ((threats 𝔍 S T \ Xe S e).card : ℝ)) (f := f0) (u := Fth - f0)
    (e := e0) (D := D) (df := f1 - f0) (de := e1 - e0) (R := R) (B := B) (K := K + 2)
    (K' := K') hx (by linarith) hef (by linarith) (by linarith) ha hD (by linarith) hu' hdf hR
    hfe hde hB (by linarith) hK'
  have r1 : ∀ Ts ∈ S.A \ Xe S e, ((((Xe (stepT 𝔍 S Ts) e).card : ℝ) - f1 - e1) -
      (((Xe S e).card : ℝ) - f0 - e0)) = (((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card) -
        ((f1 - f0) + (e1 - e0)) := fun _ _ => by ring
  have r2 : ∀ Ts ∈ S.A \ Xe S e, ((-((Xe (stepT 𝔍 S Ts) e).card : ℝ) + f1 - e1) -
      (-((Xe S e).card : ℝ) + f0 - e0)) = -((((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card)) +
        ((f1 - f0) - (e1 - e0)) := fun _ _ => by ring
  have L1 : ∑ Ts ∈ S.A \ Xe S e, ((((Xe (stepT 𝔍 S Ts) e).card : ℝ) - f1 - e1) -
      (((Xe S e).card : ℝ) - f0 - e0)) = (∑ Ts ∈ S.A \ Xe S e,
        (((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card)) -
        ((S.A \ Xe S e).card : ℝ) * ((f1 - f0) + (e1 - e0)) := by
    rw [sum_congr rfl r1, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have L2 : ∑ Ts ∈ S.A \ Xe S e, ((-((Xe (stepT 𝔍 S Ts) e).card : ℝ) + f1 - e1) -
      (-((Xe S e).card : ℝ) + f0 - e0)) = -(∑ Ts ∈ S.A \ Xe S e,
        (((Xe (stepT 𝔍 S Ts) e).card : ℝ) - (Xe S e).card)) +
        ((S.A \ Xe S e).card : ℝ) * ((f1 - f0) - (e1 - e0)) := by
    rw [sum_congr rfl r2, sum_add_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul]
  rw [L1, L2, hsum, hcard]
  constructor
  · linarith [harith.1]
  · linarith [harith.2]

set_option maxHeartbeats 1600000 in
/-- **Condition (A) for the configuration statistics `X_{T,j,c}^±`** (`F = 𝔍_j`, `c + 4 ≤ j`,
configurations of `F` of size `j − 2`). `fy0, fy1` are `f_{j,c}(t), f_{j,c}(t+1)`, `ey0, ey1` are
`e_{j,c}(t), e_{j,c}(t+1)`; `z` is `|𝔛_{T,j,c−1}|` (`0` for `c = 0`) with trajectory `fz ± ez`;
`Wn` bounds the pair-overlap error of each configuration (`pairErr`, i.e. the paper's
`Σ X_{T',T''}`), `Zb` the failed gains (the paper's `Z_{T,j,c−1}`). -/
theorem cfg_drift (𝔍 F : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    (hS : ∀ T ∈ S.A, 2 ≤ T.card) {T : Finset V} (hTA : T ∈ S.A) {j c : ℕ} (hcj : c + 4 ≤ j)
    (hF : ∀ E ∈ F, E.card = j - 2)
    {z f Fth e fy0 fy1 ey0 ey1 fz ez D R B K K' Wn Zb Q1 Q3 Q4 Q5 Q6 : ℝ}
    (hzdef : z = if 1 ≤ c then ((XT F S T (c - 1)).card : ℝ) else 0)
    (hy : |((XT F S T c).card : ℝ) - fy0| ≤ ey0) (hz : |z - fz| ≤ ez)
    (hthr : ∀ T' ∈ S.A, |((threats 𝔍 S T').card : ℝ) - Fth| ≤ K * e)
    (herr : ∀ E ∈ XT F S T c, ((pairErr 𝔍 S E + 3 * (freeA S E).card ^ 2 : ℕ) : ℝ) ≤ Wn)
    (hbad : 1 ≤ c → (∑ E ∈ XT F S T (c - 1), ((badSet 𝔍 S T E).card : ℝ)) ≤ Zb)
    (hZb : 0 ≤ Zb)
    (ha : |3 * (S.A.card : ℝ) - D * f| ≤ D * e)
    (hdf : |fy1 - fy0 - 3 * (((j - 2 - c : ℕ) : ℝ) * fz - ((j - 3 - c : ℕ) : ℝ) * fy0 * Fth) /
      (D * f)| ≤ R)
    (hde : 3 * B * ey0 / D ≤ ey1 - ey0)
    (hD : 0 < D) (hf : 0 < f) (he0 : 0 ≤ e) (hef : 2 * e ≤ f) (hK : 0 ≤ K)
    (hFth : 0 ≤ Fth) (hfy : 0 ≤ fy0) (hfz : 0 ≤ fz) (hWn : 0 ≤ Wn) (hB0 : 0 ≤ B)
    (hk3 : 3 * (1 + Fth + K * e) ≤ D * f / 4)
    (h1 : ez ≤ Q1 * f * ey0) (h2 : Fth ≤ K' * f)
    (h3 : (((j - 3 - c : ℕ) : ℝ) * (K * e + 1) + Wn) * (fy0 + ey0) ≤ Q3 * f * ey0)
    (h4 : (((j - 2 - c : ℕ) : ℝ) * fz + ((j - 3 - c : ℕ) : ℝ) * fy0 * Fth) *
      (D * e + 3 * (1 + Fth + K * e)) ≤ Q4 * D * f ^ 2 * ey0)
    (h5 : D * R ≤ Q5 * ey0) (h6 : Zb ≤ Q6 * f * ey0)
    (hB : 4 * (((j - 2 - c : ℕ) : ℝ) * Q1 + ((j - 3 - c : ℕ) : ℝ) * K' + Q3 + Q4 + Q5 + Q6) ≤ B) :
    ∑ Ts ∈ keepT 𝔍 S T, ((((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - fy1 - ey1) -
        (((XT F S T c).card : ℝ) - fy0 - ey0)) ≤ 0 ∧
    ∑ Ts ∈ keepT 𝔍 S T, ((-((XT F (stepT 𝔍 S Ts) T c).card : ℝ) + fy1 - ey1) -
        (-((XT F S T c).card : ℝ) + fy0 - ey0)) ≤ 0 := by
  have hsum := sum_XT_frozen 𝔍 F hCA hS hTA c
  generalize hG : (if 1 ≤ c then ∑ E ∈ XT F S T (c - 1),
      (((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card) else 0) = G at hsum
  generalize hLo : ∑ E ∈ XT F S T c, ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) = Lo at hsum
  have hβ : (0 : ℝ) ≤ ((j - 3 - c : ℕ) : ℝ) := Nat.cast_nonneg _
  have hα : (0 : ℝ) ≤ ((j - 2 - c : ℕ) : ℝ) := Nat.cast_nonneg _
  -- the number of non-freezing choices
  have hk : ((keepT 𝔍 S T).card : ℝ) = (S.A.card : ℝ) - 1 - (threats 𝔍 S T).card := by
    have h' := congrArg (fun n : ℕ => (n : ℝ)) (card_keepT 𝔍 S hTA)
    push_cast at h'
    linarith
  -- the gain
  have hGb : G ≤ ((j - 2 - c : ℕ) : ℝ) * z ∧ ((j - 2 - c : ℕ) : ℝ) * z - Zb ≤ G := by
    by_cases hc : 1 ≤ c
    · rw [if_pos hc] at hG
      rw [if_pos hc] at hzdef
      have hterm : ∀ E ∈ XT F S T (c - 1),
          (((freeA S E).card : ℝ) - 1 - (badSet 𝔍 S T E).card) =
            ((j - 2 - c : ℕ) : ℝ) - (badSet 𝔍 S T E).card := by
        intro E hE
        have h1' := card_freeA F hCA hE
        rw [hF E (mem_filter.1 hE).1] at h1'
        have h2' : (freeA S E).card = (j - 2 - c) + 1 := by omega
        rw [h2', Nat.cast_add, Nat.cast_one]
        ring
      rw [sum_congr rfl hterm, sum_sub_distrib, sum_const, nsmul_eq_mul] at hG
      have hb0 : 0 ≤ ∑ E ∈ XT F S T (c - 1), ((badSet 𝔍 S T E).card : ℝ) :=
        sum_nonneg fun _ _ => Nat.cast_nonneg _
      have := hbad hc
      rw [hzdef]
      constructor <;> linarith
    · rw [if_neg hc] at hG hzdef
      rw [← hG, hzdef, mul_zero]
      constructor <;> linarith
  -- the loss, per configuration
  have hLe : ∀ E ∈ XT F S T c, |((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) -
      ((j - 3 - c : ℕ) : ℝ) * Fth| ≤ ((j - 3 - c : ℕ) : ℝ) * (K * e + 1) + Wn := by
    intro E hE
    have hTE : T ∈ E := (mem_filter.1 hE).2.1
    have hTf : T ∈ freeA S E := mem_freeA.2 ⟨hTE, hTA⟩
    have h1' := card_freeA F hCA hE
    rw [hF E (mem_filter.1 hE).1] at h1'
    have hW : ((freeA S E).erase T).card = j - 3 - c := by
      rw [card_erase_of_mem hTf]; omega
    have hup := loss_le 𝔍 S T E
    have hlo := le_loss 𝔍 S E hTf
    have hsth : |(∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card : ℝ)) -
        ((j - 3 - c : ℕ) : ℝ) * Fth| ≤ ((j - 3 - c : ℕ) : ℝ) * (K * e) := by
      have e4 : (∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card : ℝ)) -
          ((j - 3 - c : ℕ) : ℝ) * Fth =
          ∑ T' ∈ (freeA S E).erase T, (((threats 𝔍 S T').card : ℝ) - Fth) := by
        rw [sum_sub_distrib, sum_const, nsmul_eq_mul, hW]
      rw [e4]
      calc |∑ T' ∈ (freeA S E).erase T, (((threats 𝔍 S T').card : ℝ) - Fth)|
          ≤ ∑ T' ∈ (freeA S E).erase T, |((threats 𝔍 S T').card : ℝ) - Fth| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _T' ∈ (freeA S E).erase T, K * e :=
            sum_le_sum fun T' hT' => hthr T' (mem_freeA.1 (mem_erase.1 hT').2).2
        _ = ((j - 3 - c : ℕ) : ℝ) * (K * e) := by rw [sum_const, nsmul_eq_mul, hW]
    have hup' : ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) ≤
        (∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card : ℝ)) + ((j - 3 - c : ℕ) : ℝ) := by
      have h' : ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) ≤
          ((∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card + 1) : ℕ) : ℝ) := by
        exact_mod_cast hup
      push_cast at h'
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, hW, mul_one] at h'
      exact h'
    have hlo' : (∑ T' ∈ (freeA S E).erase T, ((threats 𝔍 S T').card : ℝ)) ≤
        ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) + Wn := by
      have h' : ((∑ T' ∈ (freeA S E).erase T, (threats 𝔍 S T').card : ℕ) : ℝ) ≤
          (((lossSet 𝔍 S (keepT 𝔍 S T) E).card + pairErr 𝔍 S E +
            3 * (freeA S E).card ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hlo
      have h2' := herr E hE
      push_cast at h' h2'
      linarith
    obtain ⟨a1, a2⟩ := abs_le.1 hsth
    rw [abs_le]
    constructor <;> linarith
  have hLo2 : |Lo - ((j - 3 - c : ℕ) : ℝ) * ((XT F S T c).card : ℝ) * Fth| ≤
      ((XT F S T c).card : ℝ) * (((j - 3 - c : ℕ) : ℝ) * (K * e + 1) + Wn) := by
    rw [← hLo]
    have e5 : (∑ E ∈ XT F S T c, ((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ)) -
        ((j - 3 - c : ℕ) : ℝ) * ((XT F S T c).card : ℝ) * Fth =
        ∑ E ∈ XT F S T c, (((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) -
          ((j - 3 - c : ℕ) : ℝ) * Fth) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul]; ring
    rw [e5]
    calc _ ≤ ∑ E ∈ XT F S T c, |((lossSet 𝔍 S (keepT 𝔍 S T) E).card : ℝ) -
          ((j - 3 - c : ℕ) : ℝ) * Fth| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ _E ∈ XT F S T c, (((j - 3 - c : ℕ) : ℝ) * (K * e + 1) + Wn) := sum_le_sum hLe
      _ = _ := by rw [sum_const, nsmul_eq_mul]
  obtain ⟨hL1, hL2⟩ := abs_le.1 hLo2
  have harith := cfg_arith (y := ((XT F S T c).card : ℝ)) (z := z) (G := G) (Lo := Lo)
    (k := ((keepT 𝔍 S T).card : ℝ)) (a := (S.A.card : ℝ)) (th := ((threats 𝔍 S T).card : ℝ))
    (f := f) (Fth := Fth) (e := e) (fy := fy0) (ey := ey0) (fz := fz) (ez := ez) (D := D)
    (df := fy1 - fy0) (de := ey1 - ey0) (R := R) (B := B) (K := K) (K' := K')
    (α := ((j - 2 - c : ℕ) : ℝ)) (β := ((j - 3 - c : ℕ) : ℝ))
    (W := ((j - 3 - c : ℕ) : ℝ) * (K * e + 1) + Wn) (Zb := Zb) (Q1 := Q1) (Q3 := Q3) (Q4 := Q4)
    (Q5 := Q5) (Q6 := Q6) hα hβ hGb.1 hGb.2 (by linarith) (by linarith) hy hz hk ha
    (hthr T hTA) (Nat.cast_nonneg _) hdf hde hD hf he0 hef hK hFth hfy hfz
    (by positivity) hB0 hk3 h1 h2 h3 h4 h5 h6 hB
  have r1 : ∀ Ts ∈ keepT 𝔍 S T, ((((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - fy1 - ey1) -
      (((XT F S T c).card : ℝ) - fy0 - ey0)) =
      (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card) - ((fy1 - fy0) + (ey1 - ey0)) :=
    fun _ _ => by ring
  have r2 : ∀ Ts ∈ keepT 𝔍 S T, ((-((XT F (stepT 𝔍 S Ts) T c).card : ℝ) + fy1 - ey1) -
      (-((XT F S T c).card : ℝ) + fy0 - ey0)) =
      -((((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card)) +
        ((fy1 - fy0) - (ey1 - ey0)) := fun _ _ => by ring
  have L1 : ∑ Ts ∈ keepT 𝔍 S T, ((((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - fy1 - ey1) -
      (((XT F S T c).card : ℝ) - fy0 - ey0)) = (∑ Ts ∈ keepT 𝔍 S T,
        (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card)) -
        ((keepT 𝔍 S T).card : ℝ) * ((fy1 - fy0) + (ey1 - ey0)) := by
    rw [sum_congr rfl r1, sum_sub_distrib, sum_const, nsmul_eq_mul]
  have L2 : ∑ Ts ∈ keepT 𝔍 S T, ((-((XT F (stepT 𝔍 S Ts) T c).card : ℝ) + fy1 - ey1) -
      (-((XT F S T c).card : ℝ) + fy0 - ey0)) = -(∑ Ts ∈ keepT 𝔍 S T,
        (((XT F (stepT 𝔍 S Ts) T c).card : ℝ) - (XT F S T c).card)) +
        ((keepT 𝔍 S T).card : ℝ) * ((fy1 - fy0) - (ey1 - ey0)) := by
    rw [sum_congr rfl r2, sum_add_distrib, sum_neg_distrib, sum_const, nsmul_eq_mul]
  rw [L1, L2, hsum]
  constructor
  · linarith [harith.1]
  · linarith [harith.2]

end KSSS.Process
