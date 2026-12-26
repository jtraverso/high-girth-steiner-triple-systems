/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Regime84c

/-!
# §8: the `n^β` regime of Theorem 8.4, counting facts, `τ_cut`, the number of moments `s`

* `card_idx_le`: the index sets of Lemma 8.6 and of `crude34_whp` have `≤ (2g² + 4)n⁶` elements;
  `card_edgeIdx`, `card_cfgIdx_le`; `card_E0_le` (`|E| ≤ n²`), `card_A0_le` (`|𝒜| ≤ n|E|`);
* `tcut_facts`: `τ_cut = ⌈(1 − 1/x)|E|/3⌉` is positive, `≤ |E|`, `p(t) ≥ 1/(2x)` for `t ≤ τ_cut`,
  `3(t + 1) < |E|` for `t < τ_cut`;
* `sSel`: `s = max {m ≤ ⌊x⌋ : b X^{2gm} ≤ 1}`; `sSel_spec`, `sSel_max`, `hbe_of_sSel` (the
  hypothesis `(2w)^m b ≤ ε^m`, `m ≤ 2gs`, of Lemma 8.6); `pow_le_rpow_of_lt` (`(1/x)^{s+1} ≤ b^α`
  in the regime `s < ⌊x⌋`); `Xb_le` (`X = 2x⁵(T+1)^{2g} ≤ x^{6gPM+6}` and `≤ N^{8g}`);
  `s_lower` (`s ≥ P/(16g²)` in the regime `s < ⌊x⌋`).
-/

@[expose] public section

namespace KSSS.Regime

open Finset KSSS.Process KSSS.Traj KSSS.Crude

variable {V : Type*} [DecidableEq V]

/-! ### Cardinalities -/

omit [DecidableEq V] in
theorem card_triU_le (U : ℕ → Finset V) (k : ℕ) : (triU U k).card ≤ (U k).card ^ 3 := by
  unfold triU; rw [card_powersetCard]; exact Nat.choose_le_pow _ _

omit [DecidableEq V] in
theorem card_edgU_le (U : ℕ → Finset V) (k : ℕ) : (edgU U k).card ≤ (U k).card ^ 2 := by
  unfold edgU; rw [card_powersetCard]; exact Nat.choose_le_pow _ _

theorem card_jc_le (g : ℕ) : ((Icc 4 g ×ˢ range g).card : ℕ) ≤ g ^ 2 := by
  rw [card_product, Nat.card_Icc, card_range, sq]
  exact Nat.mul_le_mul_right _ (by omega)

section
variable [Fintype V]

/-- **The index sets of Lemma 8.6 and of `crude34_whp`**: `≤ (2g² + 4) n⁶`. -/
theorem card_idx_le (U : ℕ → Finset V) (k g : ℕ) :
    (idx1 U k g).card + (idx2 U k).card + (idx3 U k).card + (idx4 U k g).card +
      ((idx2 U k).card + (idx3 U k).card) ≤ (2 * g ^ 2 + 4) * (U k).card ^ 6 := by
  set n := (U k).card
  have hT := card_triU_le U k
  have hE := card_edgU_le U k
  have hjc := card_jc_le g
  have h1 : (idx1 U k g).card ≤ g ^ 2 * n ^ 6 := by
    unfold idx1
    rw [card_product]
    calc _ ≤ (triU U k ×ˢ triU U k).card * (Icc 4 g ×ˢ range g).card :=
          Nat.mul_le_mul (card_filter_le _ _) (card_filter_le _ _)
      _ ≤ (n ^ 3 * n ^ 3) * g ^ 2 := by
          rw [card_product]; exact Nat.mul_le_mul (Nat.mul_le_mul hT hT) hjc
      _ = g ^ 2 * n ^ 6 := by ring
  have h2 : (idx2 U k).card ≤ n ^ 6 := by
    unfold idx2
    calc _ ≤ (edgU U k ×ˢ triU U k).card := card_filter_le _ _
      _ ≤ n ^ 2 * n ^ 3 := by rw [card_product]; exact Nat.mul_le_mul hE hT
      _ ≤ n ^ 6 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · simp [h]
          · rw [← pow_add]; exact Nat.pow_le_pow_right h (by norm_num)
  have h3 : (idx3 U k).card ≤ n ^ 6 := by
    unfold idx3
    rw [card_product]
    calc _ ≤ n ^ 3 * n ^ 3 := Nat.mul_le_mul hT hT
      _ = n ^ 6 := by ring
  have h4 : (idx4 U k g).card ≤ g ^ 2 * n ^ 6 := by
    unfold idx4
    rw [card_product]
    calc _ ≤ n ^ 3 * g ^ 2 := Nat.mul_le_mul hT ((card_filter_le _ _).trans hjc)
      _ ≤ n ^ 6 * g ^ 2 := by
          rcases Nat.eq_zero_or_pos n with h | h
          · simp [h]
          · exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right h (by norm_num))
      _ = g ^ 2 * n ^ 6 := by ring
  nlinarith

end

omit [DecidableEq V] in
theorem card_edgeIdx (E0 : Finset (Finset V)) : (edgeIdx E0).card = 2 * E0.card := by
  unfold edgeIdx; rw [card_product, card_univ, Fintype.card_bool]; ring

omit [DecidableEq V] in
theorem card_cfgIdx_le (A0 : Finset (Finset V)) (g : ℕ) :
    (cfgIdx A0 g).card ≤ 2 * g ^ 2 * A0.card := by
  unfold cfgIdx
  rw [card_product, card_product, card_univ, Fintype.card_bool]
  have : (jcSet g).card ≤ g ^ 2 := (card_filter_le _ _).trans (card_jc_le g)
  calc A0.card * (jcSet g).card * 2 ≤ A0.card * g ^ 2 * 2 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    _ = 2 * g ^ 2 * A0.card := by ring

/-- `|E| ≤ n²` for a set of edges inside `U_k`. -/
theorem card_E0_le {U : ℕ → Finset V} {k : ℕ} {E0 : Finset (Finset V)}
    (hE0 : ∀ e ∈ E0, e.card = 2) (hE0U : ∀ e ∈ E0, e ⊆ U k) : E0.card ≤ (U k).card ^ 2 :=
  (card_le_card fun e he => mem_powersetCard.2 ⟨hE0U e he, hE0 e he⟩).trans (card_edgU_le U k)

/-- `|𝒜| ≤ n|E|` for triangles of `E` inside `U_k`. -/
theorem card_A0_le {U : ℕ → Finset V} {k : ℕ} {E0 A0 : Finset (Finset V)}
    (hA : ∀ T ∈ A0, T.card = 3 ∧ T ⊆ U k) (hAE : ∀ T ∈ A0, tEdges T ⊆ E0) :
    A0.card ≤ (U k).card * E0.card := by
  have hsub : A0 ⊆ (E0 ×ˢ U k).image (fun p => insert p.2 p.1) := by
    intro T hT
    obtain ⟨h3, hU⟩ := hA T hT
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 h3
    refine mem_image.2 ⟨({b, c}, a), mem_product.2 ⟨hAE _ hT ?_, hU (by simp)⟩, rfl⟩
    unfold tEdges
    rw [mem_powersetCard]
    refine ⟨by intro v hv; simp at hv ⊢; tauto, card_pair hbc⟩
  calc A0.card ≤ ((E0 ×ˢ U k).image (fun p => insert p.2 p.1)).card := card_le_card hsub
    _ ≤ (E0 ×ˢ U k).card := card_image_le
    _ = (U k).card * E0.card := by rw [card_product, mul_comm]

/-! ### `τ_cut` -/

/-- `τ_cut = ⌈(1 − 1/x)|E|/3⌉`. -/
noncomputable def tcut (x E : ℝ) : ℕ := ⌈(1 - 1 / x) * E / 3⌉₊

theorem tcut_facts {x E : ℝ} (hx : 2 ≤ x) (hE : 6 * x ≤ E) :
    0 < tcut x E ∧ (tcut x E : ℝ) ≤ E ∧ (∀ t ≤ tcut x E, 1 / (2 * x) ≤ pt E t) ∧
      ∀ t < tcut x E, 3 * ((t : ℝ) + 1) < E := by
  have hx0 : 0 < x := by linarith
  have hE0 : 0 < E := by linarith
  have hpos : 0 < (1 - 1 / x) * E / 3 := by
    have : 1 / x < 1 := by rw [div_lt_one hx0]; linarith
    have : 0 < 1 - 1 / x := by linarith
    positivity
  have hlt : (tcut x E : ℝ) < (1 - 1 / x) * E / 3 + 1 := Nat.ceil_lt_add_one hpos.le
  have hEx : 6 ≤ E / x := by rw [le_div_iff₀ hx0]; linarith
  have e1 : (1 - 1 / x) * E = E - E / x := by ring
  refine ⟨Nat.ceil_pos.2 hpos, by linarith [show 0 ≤ E / x by positivity], fun t ht => ?_,
    fun t ht => ?_⟩
  · have ht' : (t : ℝ) ≤ tcut x E := by exact_mod_cast ht
    unfold pt
    rw [le_div_iff₀ hE0]
    have h3 : 3 * (t : ℝ) < E - E / x + 3 := by linarith
    have h4 : 1 / (2 * x) * E = E / x / 2 := by field_simp
    rw [h4]; linarith
  · have ht' : (t : ℝ) + 1 ≤ tcut x E := by exact_mod_cast ht
    linarith

/-! ### The number of moments `s` -/

/-- `s = max {m ≤ ⌊x⌋ : b X^{2gm} ≤ 1}`. -/
noncomputable def sSel (g : ℕ) (b X x : ℝ) : ℕ :=
  Nat.findGreatest (fun m => b * X ^ (2 * g * m) ≤ 1) ⌊x⌋₊

theorem sSel_le (g : ℕ) (b X x : ℝ) : sSel g b X x ≤ ⌊x⌋₊ := Nat.findGreatest_le _

theorem sSel_spec {g : ℕ} {b X x : ℝ} (hb : b ≤ 1) : b * X ^ (2 * g * sSel g b X x) ≤ 1 := by
  unfold sSel
  exact Nat.findGreatest_spec (P := fun m => b * X ^ (2 * g * m) ≤ 1) (Nat.zero_le _)
    (by simpa using hb)

theorem sSel_max {g : ℕ} {b X x : ℝ} (h : sSel g b X x < ⌊x⌋₊) :
    1 < b * X ^ (2 * g * (sSel g b X x + 1)) := by
  have := Nat.findGreatest_is_greatest (P := fun m => b * X ^ (2 * g * m) ≤ 1)
    (Nat.lt_succ_self (sSel g b X x)) (by unfold sSel at h ⊢; omega)
  push_neg at this
  exact this

/-- The hypothesis `(2w)^m b ≤ ε^m` (`m ≤ 2gs`) of Lemma 8.6 with `X = 2w/ε`. -/
theorem hbe_of_sSel {g : ℕ} {b w ε x : ℝ} (hb0 : 0 ≤ b) (hb : b ≤ 1) (hε : 0 < ε)
    (hX : 1 ≤ 2 * w / ε) :
    ∀ m ≤ 2 * g * sSel g b (2 * w / ε) x, (2 * w) ^ m * b ≤ ε ^ m := by
  intro m hm
  have hs := sSel_spec (g := g) (X := 2 * w / ε) (x := x) hb
  have h1 : (2 * w / ε) ^ m ≤ (2 * w / ε) ^ (2 * g * sSel g b (2 * w / ε) x) :=
    pow_le_pow_right₀ hX hm
  have e : (2 * w) ^ m = (2 * w / ε) ^ m * ε ^ m := by
    rw [← mul_pow, div_mul_cancel₀ _ hε.ne']
  rw [e]
  have hεm : 0 < ε ^ m := by positivity
  calc (2 * w / ε) ^ m * ε ^ m * b = ε ^ m * ((2 * w / ε) ^ m * b) := by ring
    _ ≤ ε ^ m * ((2 * w / ε) ^ (2 * g * sSel g b (2 * w / ε) x) * b) := by gcongr
    _ ≤ ε ^ m * 1 := by gcongr; linarith
    _ = ε ^ m := mul_one _

/-- `(1/x)^{r} ≤ b^{1/(Dc)}` from `1 < b X^{D r}` and `X ≤ x^c`. -/
theorem pow_le_rpow_of_lt {x X b : ℝ} {D c r : ℕ} (hx : 1 ≤ x) (hX0 : 0 ≤ X) (hXc : X ≤ x ^ c)
    (hDc : 0 < D * c) (h : 1 < b * X ^ (D * r)) :
    (1 / x) ^ r ≤ b ^ (((D * c : ℕ) : ℝ)⁻¹) := by
  have hx0 : 0 < x := by linarith
  have hXp : X ^ (D * r) ≤ x ^ (c * (D * r)) := by
    rw [pow_mul x c]; exact pow_le_pow_left₀ hX0 hXc _
  have hb0 : 0 < b := by
    by_contra hb
    push_neg at hb
    have : b * X ^ (D * r) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hb (by positivity)
    linarith
  have h1 : ((1 / x) ^ r) ^ (D * c) ≤ b := by
    have e : ((1 / x) ^ r) ^ (D * c) = 1 / x ^ (c * (D * r)) := by
      rw [← pow_mul, one_div_pow]; ring_nf
    rw [e, div_le_iff₀ (by positivity)]
    calc (1 : ℝ) ≤ b * X ^ (D * r) := h.le
      _ ≤ b * x ^ (c * (D * r)) := by gcongr
  have h2 := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 (Nat.cast_nonneg (D * c)))
  rwa [Real.pow_rpow_inv_natCast (by positivity) hDc.ne'] at h2

/-- `X = 2x⁵(T + 1)^{2g}` is `≤ x^{6gPM+6}` and `≤ N^{8g}`. -/
theorem Xb_le {x N : ℝ} {T g P M : ℕ} (hx : 2 ^ (2 * g + 1) ≤ x) (hg : 3 ≤ g) (hxN : x ≤ N)
    (hN : N ≤ x ^ (P * M)) (hT : (T : ℝ) ≤ N ^ 3) :
    2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ x ^ (6 * g * P * M + 6) ∧
      2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ N ^ (8 * g) := by
  have h2 : (1 : ℝ) ≤ 2 ^ (2 * g + 1) := one_le_pow₀ (by norm_num)
  have hx1 : 1 ≤ x := le_trans h2 hx
  have hN1 : 1 ≤ N := le_trans hx1 hxN
  have hT1 : (T : ℝ) + 1 ≤ 2 * N ^ 3 := by
    have : (1 : ℝ) ≤ N ^ 3 := one_le_pow₀ hN1
    linarith
  have hT0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have hpow : ((T : ℝ) + 1) ^ (2 * g) ≤ 2 ^ (2 * g) * N ^ (6 * g) := by
    calc ((T : ℝ) + 1) ^ (2 * g) ≤ (2 * N ^ 3) ^ (2 * g) := pow_le_pow_left₀ hT0 hT1 _
      _ = 2 ^ (2 * g) * N ^ (6 * g) := by rw [mul_pow, ← pow_mul]; ring_nf
  have hX : 2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ 2 ^ (2 * g + 1) * (x ^ 5 * N ^ (6 * g)) := by
    calc 2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ 2 * x ^ 5 * (2 ^ (2 * g) * N ^ (6 * g)) := by
          gcongr
      _ = 2 ^ (2 * g + 1) * (x ^ 5 * N ^ (6 * g)) := by ring
  constructor
  · have hN6 : N ^ (6 * g) ≤ x ^ (6 * g * P * M) := by
      calc N ^ (6 * g) ≤ (x ^ (P * M)) ^ (6 * g) := pow_le_pow_left₀ (by linarith) hN _
        _ = x ^ (6 * g * P * M) := by rw [← pow_mul]; ring_nf
    calc 2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ 2 ^ (2 * g + 1) * (x ^ 5 * N ^ (6 * g)) := hX
      _ ≤ x * (x ^ 5 * x ^ (6 * g * P * M)) := by gcongr
      _ = x ^ (6 * g * P * M + 6) := by ring
  · have hx5 : x ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ (by linarith) hxN _
    have hN2 : 2 ^ (2 * g + 1) ≤ N ^ (2 * g - 5) :=
      le_trans hx (le_trans hxN (by
        calc N = N ^ 1 := (pow_one N).symm
          _ ≤ N ^ (2 * g - 5) := pow_le_pow_right₀ hN1 (by omega)))
    calc 2 * x ^ 5 * ((T : ℝ) + 1) ^ (2 * g) ≤ 2 ^ (2 * g + 1) * (x ^ 5 * N ^ (6 * g)) := hX
      _ ≤ N ^ (2 * g - 5) * (N ^ 5 * N ^ (6 * g)) := by gcongr
      _ = N ^ (8 * g) := by
          rw [← pow_add, ← pow_add]; congr 1; omega

/-- In the regime `s < ⌊x⌋`: `P < 16 g² (s + 1)` (from `b N^P ≤ 1` and `X ≤ N^{8g}`). -/
theorem s_lower {N X b : ℝ} {g P s : ℕ} (hN : 1 ≤ N) (hX0 : 0 ≤ X) (hX : X ≤ N ^ (8 * g))
    (hb0 : 0 ≤ b) (hbN : b * N ^ P ≤ 1) (h : 1 < b * X ^ (2 * g * (s + 1))) :
    P < 16 * g ^ 2 * (s + 1) := by
  by_contra hc
  push_neg at hc
  have h1 : X ^ (2 * g * (s + 1)) ≤ N ^ P := by
    calc X ^ (2 * g * (s + 1)) ≤ (N ^ (8 * g)) ^ (2 * g * (s + 1)) := pow_le_pow_left₀ hX0 hX _
      _ = N ^ (16 * g ^ 2 * (s + 1)) := by rw [← pow_mul]; ring_nf
      _ ≤ N ^ P := pow_le_pow_right₀ hN hc
  have : b * X ^ (2 * g * (s + 1)) ≤ b * N ^ P := mul_le_mul_of_nonneg_left h1 hb0
  linarith

/-- The moment condition `s + 6P + 2 ≤ d s` of `crude_tail_B`, `d = Γ − (2g + 1)`. -/
theorem hds_of {g P s : ℕ} (hg : 4 ≤ g) (hP : 2 ≤ P) (hdiv : 16 * g ^ 2 ∣ P)
    (h : P < 16 * g ^ 2 * (s + 1)) : s + 6 * P + 2 ≤ (Gam g - (2 * g + 1)) * s := by
  obtain ⟨q, rfl⟩ := hdiv
  have hq : q ≤ s := by
    by_contra hc; push_neg at hc
    have : 16 * g ^ 2 * (s + 1) ≤ 16 * g ^ 2 * q := Nat.mul_le_mul_left _ hc
    omega
  have hg2 : 16 ≤ g ^ 2 := by nlinarith
  have hq1 : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h0 | h0
    · subst h0; omega
    · exact h0
  have hd : 112 * g ^ 2 + 1 ≤ Gam g - (2 * g + 1) := by
    unfold Gam
    have : 2 * g + 2 ≤ 16 * g ^ 2 := by nlinarith
    omega
  have h1 : (112 * g ^ 2 + 1) * s ≤ (Gam g - (2 * g + 1)) * s := Nat.mul_le_mul_right _ hd
  have h2 : 112 * g ^ 2 * q ≤ 112 * g ^ 2 * s := Nat.mul_le_mul_left _ hq
  have h3 : 6 * (16 * g ^ 2 * q) + 2 ≤ 112 * g ^ 2 * q := by nlinarith
  nlinarith

end KSSS.Regime
