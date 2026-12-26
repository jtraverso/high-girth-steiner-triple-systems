/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Prop810Ext2a

/-!
# Prop. 8.10(2): sizes and the crude bounds in the frame of Prop. 8.10

* `sizes8102`: `|E|`, `|𝒜|` and the length `L` of the process in terms of `x = N^{1/(24P)}`;
* `pow_thr`, `th2_le`, `thK_le`, `th3_le`: the thresholds as powers of `w` and `x`;
* **`crude8102`**: `CrudeQ` with high probability, in case (i) (`|U| ≥ N^{1/2}`, domination by
  `𝔎^{(2)}`) and in case (ii) (`|U| < N^{1/2}`, domination by the multiset of Lemma 7.3).
-/

@[expose] public section

namespace KSSS.P810

open Finset Pseudorandom KSSS KSSS.Regime KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

theorem sizes8102 {x N E A VH L w : ℝ} {P : ℕ} (hx32 : 32 ≤ x) (hP : 4 ≤ P)
    (hxN : x ^ (24 * P) = N) (hVH0 : 0 ≤ VH) (hVH : VH ≤ x ^ 12)
    (hE1 : N * (N - 1) / 2 ≤ E + VH ^ 2) (hE2 : E ≤ N * (N - 1) / 2) (hA : (N - 2 - VH) * E ≤ 3 * A)
    (hLlo : (1 - (x ^ 24)⁻¹) * E / 3 ≤ L) (hLhi : L < (1 - (x ^ 24)⁻¹) * E / 3 + 1)
    (hw1 : 1 ≤ w) (hwx : w ≤ x) :
    32 * x ^ 12 ≤ N ∧ N ^ 2 / 4 ≤ E ∧ N ≤ E ∧ N / 2 ≤ 3 * A / E ∧ 0 < A ∧ 0 < L ∧
      L ≤ E / 2 ∧ 2 * (L + 1) ≤ N ^ 2 ∧ (1 - w⁻¹) * E ≤ 3 * L ∧ L * N ≤ 3 * A := by
  have hx1 : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hx12 : 32 ≤ x ^ 12 := hx32.trans (le_self_pow₀ hx1 (by norm_num))
  have hx24N : x ^ 24 ≤ N := by rw [← hxN]; exact pow_le_pow_right₀ hx1 (by omega)
  have h24 : x ^ 24 = x ^ 12 * x ^ 12 := by ring
  have hN1 : 32 * x ^ 12 ≤ N := by
    have := mul_le_mul_of_nonneg_right hx12 (show (0 : ℝ) ≤ x ^ 12 by positivity)
    linarith
  have hN32 : 32 ≤ N := by linarith
  have hVH2 : VH ^ 2 ≤ N := by
    have := pow_le_pow_left₀ hVH0 hVH 2
    nlinarith only [this, hx24N, h24]
  have hEge : N ^ 2 / 4 ≤ E := by nlinarith only [hE1, hVH2, hN32]
  have hEle : E ≤ N ^ 2 / 2 := by nlinarith only [hE2, hN32]
  have hE : 0 < E := by nlinarith only [hEge, hN32]
  have hEN : N ≤ E := by nlinarith only [hEge, hN32]
  have hNV : N / 3 + 1 ≤ N - 2 - VH := by linarith only [hN1, hVH, hx12]
  have hA3' : (N / 3 + 1) * E ≤ 3 * A := le_trans (mul_le_mul_of_nonneg_right hNV hE.le) hA
  have hA3 : N / 2 ≤ 3 * A / E := by
    rw [le_div_iff₀ hE]
    have : N / 2 ≤ N - 2 - VH := by linarith only [hN1, hVH, hx12]
    linarith only [mul_le_mul_of_nonneg_right this hE.le, hA]
  have hA0 : 0 < A := by nlinarith only [hA3', hE, hN32]
  have hxi : (x ^ 24)⁻¹ ≤ 1 / 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (32 : ℝ) ≤ x ^ 24 := hx32.trans (le_self_pow₀ hx1 (by norm_num))
    linarith
  have hxi0 : 0 ≤ (x ^ 24)⁻¹ := by positivity
  have hL0 : 0 < L := by
    have : 0 < (1 - (x ^ 24)⁻¹) * E / 3 := by
      have : 0 < 1 - (x ^ 24)⁻¹ := by linarith
      positivity
    linarith
  have hLE3 : L ≤ E / 3 + 1 := by nlinarith only [hLhi, hxi0, hE]
  have hLE : L ≤ E / 2 := by linarith
  have hLN : 2 * (L + 1) ≤ N ^ 2 := by nlinarith only [hLE, hEle, hN32]
  have hLt : (1 - w⁻¹) * E ≤ 3 * L := by
    have h1 : (x ^ 24)⁻¹ ≤ w⁻¹ := by
      rw [inv_le_inv₀ (by positivity) (by linarith)]
      exact hwx.trans (le_self_pow₀ hx1 (by norm_num))
    nlinarith only [h1, hLlo, hE]
  have hLNA : L * N ≤ 3 * A := by
    have h1 : L * N ≤ (E / 3 + 1) * N := mul_le_mul_of_nonneg_right hLE3 (by linarith)
    have h2 : (E / 3 + 1) * N ≤ (N / 3 + 1) * E := by nlinarith only [hEN, hN32]
    linarith
  exact ⟨hN1, hEge, hEN, hA3, hA0, hL0, hLE, hLN, hLt, hLNA⟩

/-! ### The thresholds -/

theorem pow_thr {w rl : ℝ} (n : ℕ) : (2 * (4 * w ^ 3 / rl)) ^ n = (8 / rl) ^ n * w ^ (3 * n) := by
  rw [show 2 * (4 * w ^ 3 / rl) = (8 / rl) * w ^ 3 by ring, mul_pow, ← pow_mul]

theorem th2_le {g a : ℕ} {x w rl : ℝ} (hw : 1 ≤ w) (hrl : 0 < rl) (hz : x ^ 24 ≤ w ^ (48 * a)) :
    th2 g 0 (x ^ 24) (4 * w ^ 3 / rl) w ≤
      2 * (8 / rl) ^ g * ((g : ℝ) * 2 ^ g) * w ^ (48 * a + 3 * g + 1) := by
  unfold th2
  rw [pow_thr, pow_zero, mul_one]
  have hw0 : 0 < w := by linarith
  have e : w ^ (48 * a + 3 * g + 1) = w ^ (48 * a) * w ^ (3 * g) * w := by
    rw [pow_add, pow_add, pow_one]
  rw [e]
  have h1 : (0 : ℝ) ≤ 2 * w * ((g : ℝ) * 2 ^ g) * (8 / rl) ^ g * w ^ (3 * g) := by positivity
  calc 2 * w * ((g : ℝ) * 2 ^ g * x ^ 24 * ((8 / rl) ^ g * w ^ (3 * g))) =
      (2 * w * ((g : ℝ) * 2 ^ g) * (8 / rl) ^ g * w ^ (3 * g)) * x ^ 24 := by ring
    _ ≤ (2 * w * ((g : ℝ) * 2 ^ g) * (8 / rl) ^ g * w ^ (3 * g)) * w ^ (48 * a) :=
        mul_le_mul_of_nonneg_left hz h1
    _ = _ := by ring

theorem thK_le {g a : ℕ} {w rl Kv Kt' : ℝ} (hw : 1 ≤ w) (hrl : 0 < rl) (hKv0 : 0 ≤ Kv)
    (hKv : Kv ≤ Kt') :
    2 * w * ((2 * (4 * w ^ 3 / rl)) ^ g * Kv) ≤ 2 * (8 / rl) ^ g * Kt' * w ^ (48 * a + 3 * g + 1) := by
  rw [pow_thr]
  have hw0 : 0 < w := by linarith
  have e : w ^ (48 * a + 3 * g + 1) = w ^ (48 * a) * (w ^ (3 * g) * w) := by
    rw [pow_add, pow_add, pow_one]; ring
  rw [e]
  have h1 : 1 ≤ w ^ (48 * a) := one_le_pow₀ hw
  have h2 : (0 : ℝ) ≤ 2 * (8 / rl) ^ g * Kt' * (w ^ (3 * g) * w) := by
    have : 0 ≤ Kt' := hKv0.trans hKv
    positivity
  calc 2 * w * ((8 / rl) ^ g * w ^ (3 * g) * Kv) = 2 * (8 / rl) ^ g * Kv * (w ^ (3 * g) * w) := by ring
    _ ≤ 2 * (8 / rl) ^ g * Kt' * (w ^ (3 * g) * w) := by gcongr
    _ = 1 * (2 * (8 / rl) ^ g * Kt' * (w ^ (3 * g) * w)) := (one_mul _).symm
    _ ≤ w ^ (48 * a) * (2 * (8 / rl) ^ g * Kt' * (w ^ (3 * g) * w)) :=
        mul_le_mul_of_nonneg_right h1 h2
    _ = _ := by ring

theorem th3_le {g : ℕ} {x w rl : ℝ} (hw : 1 ≤ w) (hwx : w ≤ x) (hrl : 0 < rl) :
    th3 g 0 (x ^ 24) (4 * w ^ 3 / rl) w ≤
      2 * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4)) * (8 / rl) ^ (2 * g) * x ^ (49 + 6 * g) := by
  unfold th3
  rw [pow_thr, mul_zero, pow_zero, mul_one]
  have hw0 : 0 < w := by linarith
  have hx0 : 0 ≤ x := le_trans hw0.le hwx
  have h1 : w ^ (3 * (2 * g)) ≤ x ^ (6 * g) := by
    rw [show 3 * (2 * g) = 6 * g by ring]; exact pow_le_pow_left₀ hw0.le hwx _
  have e : x ^ (49 + 6 * g) = x * (x ^ 24) ^ 2 * x ^ (6 * g) := by
    rw [← pow_mul, show 49 + 6 * g = 1 + 24 * 2 + 6 * g by ring, pow_add, pow_add, pow_one]
  rw [e]
  have hc : (0 : ℝ) ≤ 2 * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4)) * (8 / rl) ^ (2 * g) := by positivity
  calc 2 * w * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4) * (x ^ 24) ^ 2 * ((8 / rl) ^ (2 * g) * w ^ (3 * (2 * g))))
      = (2 * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4)) * (8 / rl) ^ (2 * g)) * (x ^ 24) ^ 2 *
          (w * w ^ (3 * (2 * g))) := by ring
    _ ≤ (2 * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4)) * (8 / rl) ^ (2 * g)) * (x ^ 24) ^ 2 *
          (x * x ^ (6 * g)) := by gcongr
    _ = _ := by ring

set_option maxHeartbeats 4000000 in
/-- **`CrudeQ` with high probability in the frame of Prop. 8.10(2)**, with a threshold
`θ ≤ K_z w^{48a + 3g + 1}`. -/
theorem crude8102 {V : Type*} [Fintype V] [DecidableEq V] (g : ℕ) (hg : 4 ≤ g) (M : ℕ)
    (𝓑 EH : Finset (Finset V)) (X₀ : Finset V) (hAb : AbHyp g M 𝓑 X₀) {P a L : ℕ}
    (hsize : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (Fintype.card V : ℝ) ^ ((2 * P : ℕ) : ℝ)⁻¹)
    (hb0 : 0 < ((2 * P : ℕ) : ℝ)⁻¹) (hb04 : ((2 * P : ℕ) : ℝ)⁻¹ ≤ 1 / 4) (hP : 1 ≤ P)
    (Q : Finset (Finset V)) (U : Finset V) {x w : ℝ}
    (hx : (Fintype.card V : ℝ) ^ (((24 * P : ℕ) : ℝ)⁻¹) = x)
    (hxN : x ^ (24 * P) = (Fintype.card V : ℝ)) (hwu : w ^ (24 * P * a) = (U.card : ℝ))
    (hx1 : 1 ≤ x) (hw1 : 1 ≤ w) (hx32 : 32 ≤ x)
    (hcase : x ^ (12 * P) ≤ (U.card : ℝ) ∨
      (Disjoint U X₀ ∧ ∀ e ∈ Q, Disjoint e X₀))
    (hind : Induced (fun _ => (univ : Finset V)) 0 g (Jab g EH 𝓑) ∅ (Aab EH 𝓑)
      ((Icc 4 g).biUnion (Jab g EH 𝓑)) (fun E => E.card + 2) id)
    (hFw' : ∀ j, 4 ≤ j → j ≤ g →
      IsWellSpread (fun _ => (univ : Finset V)) 0 j (x ^ 24) (x ^ 24) (Jab g EH 𝓑 j))
    (hE2 : ∀ e ∈ Gab EH, e.card = 2) (hA03 : ∀ T ∈ Aab EH 𝓑, T.card = 3)
    (hA0E : ∀ T ∈ Aab EH 𝓑, tEdges T ⊆ Gab EH)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), 2 ≤ 𝓔.card) (hQ2 : ∀ e ∈ Q, e.card = 2)
    (h𝔍abs : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jab g EH 𝓑), ∃ j ∈ Icc 4 g, IsAbsConfig g j 𝓑 𝓔)
    (hEpos : 0 < (Gab EH).card) (hApos : 0 < (Aab EH 𝓑).card)
    (hJsz : ∀ j ∈ Icc 4 g, ((Jab g EH 𝓑 j).card : ℝ) ≤
      Cg g * ((Aab EH 𝓑).card : ℝ) ^ (j - 2) / ((Gab EH).card : ℝ) ^ (j - 3))
    (hwL : (L : ℝ) * (Fintype.card V : ℝ) ≤
      (4 * w ^ 3 / rlg g) * (3 / 4 * ((Aab EH 𝓑).card : ℝ) * w⁻¹ ^ 3 * rlow g (Cg g)))
    (hidx3 : (idx3 (fun _ => (univ : Finset V)) 0).card ≤ Fintype.card V ^ 6)
    (hidx2 : (idx2 (fun _ => (univ : Finset V)) 0).card ≤ Fintype.card V ^ 6)
    (hidxQ : ((Q ×ˢ triU (fun _ => (univ : Finset V)) 0).filter (fun p => ¬ p.1 ⊆ p.2)).card ≤
      Fintype.card V ^ 6)
    (s : ℕ) :
    ∃ th : ℝ, 0 ≤ th ∧ th ≤ Kz g M * w ^ (48 * a + 3 * g + 1) ∧
      pProb (unifP L (Aab EH 𝓑).card.factorial) (fun ω =>
        Concl84 (Jab g EH 𝓑) (Gab EH) (Aab EH 𝓑) g (x ^ 12)⁻¹ (x ^ (12 * P)) ω ∧
        ∃ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - w⁻¹) * (Gab EH).card ∧
          ¬ CrudeQ ((Icc 4 g).biUnion (Jab g EH 𝓑)) Q U
            (th3 g 0 (x ^ 24) (4 * w ^ 3 / rlg g) w) (3 + th)
            (run ((Icc 4 g).biUnion (Jab g EH 𝓑)) (Aab EH 𝓑) t ω)) ≤
        2 * (Fintype.card V : ℝ) ^ 6 * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / w ^ s) := by
  classical
  set rl := rlg g with hrl
  set w' : ℝ := 4 * w ^ 3 / rl with hw'
  set Bnd : ℝ := 2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / w ^ s with hBnd
  have hrl0 : 0 < rl := rlg_pos g
  have hw0 : 0 < w := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hNr0 : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  have hCg0 : (0 : ℝ) ≤ Cg g := by unfold Cg; positivity
  have hz1 : (1 : ℝ) ≤ x ^ 24 := one_le_pow₀ hx1
  have hpmin : (0 : ℝ) < w⁻¹ := by positivity
  have hδ14 : (x ^ 12)⁻¹ ≤ 1 / 4 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    have : (32 : ℝ) ≤ x ^ 12 := hx32.trans (le_self_pow₀ hx1 (by norm_num))
    linarith
  have hw'1 : 1 ≤ 2 * w' := by
    rw [hw', ← mul_div_assoc, le_div_iff₀ hrl0]
    have : (1 : ℝ) ≤ w ^ 3 := one_le_pow₀ hw1
    linarith [rlg_le_one g]
  have hN1 : 1 ≤ ((fun _ : ℕ => (univ : Finset V)) 0).card := by
    show 1 ≤ (univ : Finset V).card
    rw [card_univ]
    have : (1 : ℝ) ≤ Fintype.card V := by rw [← hxN]; exact one_le_pow₀ hx1
    exact_mod_cast this
  have hNpos : (0 : ℝ) < Fintype.card V := by rw [← hxN]; positivity
  by_cases hr : x ^ (12 * P) ≤ (U.card : ℝ)
  · -- `|U| ≥ N^{1/2}`: domination by `𝔎^{(2)}`
    have hxw : x ^ 24 ≤ w ^ (48 * a) := by
      have h1 : x ^ (12 * P) ≤ (w ^ (2 * a)) ^ (12 * P) := by
        rw [← pow_mul, show 2 * a * (12 * P) = 24 * P * a by ring, hwu]; exact hr
      have h2 : x ≤ w ^ (2 * a) := le_of_pow_le_pow_left₀ (by omega) (by positivity) h1
      have h3 := pow_le_pow_left₀ hx0 h2 24
      rwa [← pow_mul, show 2 * a * 24 = 48 * a by ring] at h3
    refine ⟨th2 g 0 (x ^ 24) w' w, by unfold th2; positivity, ?_, ?_⟩
    · refine (th2_le hw1 hrl0 hxw).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      unfold Kz
      rw [← hrl]
      have := Kt_nonneg g M
      have : (0 : ℝ) ≤ 2 * (8 / rl) ^ g := by positivity
      nlinarith
    · have hc := crudeQ_whp (Jf := Jab g EH 𝓑) (E0 := Gab EH) (A0 := Aab EH 𝓑) (δ := (x ^ 12)⁻¹)
        (h := x ^ (12 * P)) (pmin := w⁻¹) (C := Cg g) (L := L) Q U hind hg hz1 hFw' hE2 hA0E hJ2
        hEpos hApos hCg0 hδ14 hpmin hJsz hw'1 hw0 hwL (idx2 (fun _ => (univ : Finset V)) 0)
        (fun i => K2 (fun _ => (univ : Finset V)) 0 g (Jab g EH 𝓑) i.1 i.2)
        (th := th2 g 0 (x ^ 24) w' w) (by unfold th2; positivity)
        (fun i _ S hS => by
          by_contra hne
          have := (K2_supp (wellSpread_tri hFw') hne).2
          omega)
        (fun i hi => by
          obtain ⟨h1, heT⟩ := mem_filter.1 hi
          exact kappa_K2_le isVortex_univ hN1 hw'1 hw0 (by positivity) hFw'
            (mem_powersetCard.1 (mem_product.1 h1).1).2 heT)
        (fun S R hI hAA hCR e he T hT heT => by
          refine ⟨(e, T), mem_filter.2 ⟨mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _,
            hQ2 e he⟩, mem_powersetCard.2 ⟨subset_univ _, hA03 T (hAA hT)⟩⟩, heT⟩, ?_⟩
          have h1 := card_YQ_threats_le ((Icc 4 g).biUnion (Jab g EH 𝓑)) (U := U)
            (fun T' hT' => hA03 T' (hAA hT')) hQ2 he hT
          have h2 := card_Xe_inter_threats_le hind hI hAA (empty_subset R) hCR (hQ2 e he) hT heT
          have h1' : (((YQ Q U S).filter (fun u => T ∈ threats ((Icc 4 g).biUnion (Jab g EH 𝓑)) S
              (insert u e))).card : ℝ) ≤
              ((Xe S e ∩ threats ((Icc 4 g).biUnion (Jab g EH 𝓑)) S T).card : ℝ) := by
            exact_mod_cast h1
          exact h1'.trans h2) s
      refine hc.trans ?_
      have hcnt : (((idx3 (fun _ => (univ : Finset V)) 0).card +
          (idx2 (fun _ => (univ : Finset V)) 0).card : ℕ) : ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 6 := by
        have : (idx3 (fun _ => (univ : Finset V)) 0).card +
            (idx2 (fun _ => (univ : Finset V)) 0).card ≤ 2 * Fintype.card V ^ 6 := by omega
        exact_mod_cast this
      rw [hBnd]
      exact mul_le_mul_of_nonneg_right hcnt (by positivity)
  · -- `|U| < N^{1/2}`: case (ii), domination by the multiset of Lemma 7.3
    rcases hcase with h | ⟨hUX, hQX⟩
    · exact absurd h hr
    have hr' : (U.card : ℝ) ≤ x ^ (12 * P) := le_of_lt (lt_of_not_ge hr)
    set Kv : ℝ := (g : ℝ) * (3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) *
      (Fintype.card V : ℝ) ^ ((2 * P : ℕ) : ℝ)⁻¹ * U.card / Fintype.card V) with hKv
    have hKv0 : 0 ≤ Kv := by rw [hKv]; positivity
    have hKvt : Kv ≤ Kt g M := by
      rw [hKv, rpow_eq_pow_of hNr0 hx 12 (by push_cast; field_simp; ring)]
      unfold Kt
      have hq : x ^ 12 * (U.card : ℝ) / (Fintype.card V : ℝ) ≤ 1 := by
        rw [div_le_one (by linarith)]
        calc x ^ 12 * (U.card : ℝ) ≤ x ^ 12 * x ^ (12 * P) :=
              mul_le_mul_of_nonneg_left hr' (by positivity)
          _ = x ^ (12 + 12 * P) := by rw [pow_add]
          _ ≤ x ^ (24 * P) := pow_le_pow_right₀ hx1 (by omega)
          _ = (Fintype.card V : ℝ) := hxN
      have hc0 : (0 : ℝ) ≤ 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) := by positivity
      have e : 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) * x ^ 12 * (U.card : ℝ) / (Fintype.card V : ℝ) =
          2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)) * (x ^ 12 * (U.card : ℝ) / (Fintype.card V : ℝ)) := by ring
      rw [e]
      have := mul_le_mul_of_nonneg_left hq hc0
      have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
      nlinarith
    refine ⟨2 * w * ((2 * w') ^ g * Kv), by positivity, ?_, ?_⟩
    · refine (thK_le (a := a) hw1 hrl0 hKv0 hKvt).trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
      unfold Kz
      rw [← hrl]
      have := Kt_nonneg g M
      have : (0 : ℝ) ≤ 2 * (8 / rl) ^ g := by positivity
      have : (0 : ℝ) ≤ (g : ℝ) * 2 ^ g := by positivity
      nlinarith
    · have hlamN : (fun T => 2 * w' * lamU (fun _ => (univ : Finset V)) 0 T) =
          fun T => (2 * w') * (fun _ : Finset V => 1 / (Fintype.card V : ℝ)) T := by
        funext T; rw [lamU_of_sub (subset_univ T), card_univ]
      have hc := crudeQ_whp (Jf := Jab g EH 𝓑) (E0 := Gab EH) (A0 := Aab EH 𝓑) (δ := (x ^ 12)⁻¹)
        (h := x ^ (12 * P)) (pmin := w⁻¹) (C := Cg g) (L := L) Q U hind hg hz1 hFw' hE2 hA0E hJ2
        hEpos hApos hCg0 hδ14 hpmin hJsz hw'1 hw0 hwL
        ((Q ×ˢ triU (fun _ => (univ : Finset V)) 0).filter (fun p => ¬ p.1 ⊆ p.2))
        (fun i => Ktil g 𝓑 i.1 i.2 U) (th := 2 * w * ((2 * w') ^ g * Kv)) (by positivity)
        (fun i _ S hS => Ktil_size g 𝓑 i.1 i.2 U S (by omega))
        (fun i hi => by
          obtain ⟨h1, heT⟩ := mem_filter.1 hi
          obtain ⟨he, -⟩ := mem_product.1 h1
          rw [hlamN]
          have hs := kappa_scale_le (d := g) (Ktil_size g 𝓑 i.1 i.2 U) hw'1
            (π := fun _ : Finset V => 1 / (Fintype.card V : ℝ)) (fun _ => by positivity)
          have h7 := lemma_7_3 g M 𝓑 X₀ hAb ((2 * P : ℕ) : ℝ)⁻¹ hb0.le (by linarith) hsize
            (hQ2 _ he) (hQX _ he) hUX (T := i.2)
          have h8 : kappa (Ktil g 𝓑 i.1 i.2 U) (fun T => (2 * w') * (fun _ : Finset V =>
              1 / (Fintype.card V : ℝ)) T) ≤ (2 * w') ^ g * Kv :=
            hs.trans (mul_le_mul_of_nonneg_left h7 (by positivity))
          exact mul_le_mul_of_nonneg_left h8 (by positivity))
        (fun S R hI hAA hCR e he T hT heT =>
          ⟨(e, T), mem_filter.2 ⟨mem_product.2 ⟨he, mem_powersetCard.2 ⟨subset_univ _,
            hA03 T (hAA hT)⟩⟩, heT⟩,
            card_YQ_threats_le_Ktil g 𝓑 _ h𝔍abs hI (fun T' hT' => hA03 T' (hAA hT')) hQ2 he hT
              heT hCR⟩) s
      refine hc.trans ?_
      have hcnt : (((idx3 (fun _ => (univ : Finset V)) 0).card +
          ((Q ×ˢ triU (fun _ => (univ : Finset V)) 0).filter (fun p => ¬ p.1 ⊆ p.2)).card : ℕ) :
            ℝ) ≤ 2 * (Fintype.card V : ℝ) ^ 6 := by
        have : (idx3 (fun _ => (univ : Finset V)) 0).card +
            ((Q ×ˢ triU (fun _ => (univ : Finset V)) 0).filter (fun p => ¬ p.1 ⊆ p.2)).card ≤
              2 * Fintype.card V ^ 6 := by omega
        exact_mod_cast this
      rw [hBnd]
      exact mul_le_mul_of_nonneg_right hcnt (by positivity)

end KSSS.P810
