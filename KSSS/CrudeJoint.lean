/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessWD
public import KSSS.MomentsSupp

/-!
# §8, proof of Lemma 8.6: `𝒟 ∪ 𝒞(τ)` is well-distributed, and Lemma 2.5 applies to it

The initial data are random: an outcome `θ` of a finite type `Θ` with probability weights `ν θ`
determines the "already chosen" set `𝒟(θ)` and the data of the process (`𝔍(θ)`, `𝒜(θ)`, the
cut-off `L(θ)`, the good event `Good θ`). Given `θ`, the process runs with fresh randomness on
`Fin L(θ) → Fin |𝒜(θ)|!`. The random set of the proof of Lemma 8.6 is
`ℛ = 𝒟 ∪ 𝒞(τ_traj ∧ τ_cut)`, with law
`P(ℛ = R) = Σ_θ ν θ · P_θ(𝒟(θ) ∪ cStop = R)`.

* `pProb_eq_sum`, `sum_filter_pProb`: the law of a random finset of a product space;
* **`union_wd`**: if `𝒟` is `(w, b)`-well-distributed, `Pr[𝒰 ⊆ 𝒟] ≤ w^{|𝒰|}(∏ λ + b)`, and given the
  data every `𝒰` lies in the process part with probability `≤ ∏_{T ∈ 𝒰} r_T`, `r_T ≤ w λ_T`, then
  `Pr[𝒰 ⊆ ℛ] ≤ (2w)^{|𝒰|}(∏ λ + b)` (the paper: "sum over all `2^s` ways to designate those
  triangles as appearing in `𝒟` or in `𝒞(τ)`");
* `wd_shift`: `(2w)^{|𝒰|}(∏ λ + b) ≤ 2 ∏ (2wλ + ε)` when `(2w)^{|𝒰|} b ≤ ε^{|𝒰|}`;
* **`joint_tail`**: Lemma 2.5 (Corollary 2.6, support version) for `ℛ`: for every multiset `𝔎` of
  configurations of size `≤ d` supported on `𝒲_s` with `ε(|𝒲_s|+1)^d ≤ 1`,
  `Pr[X(𝔎)(ℛ) ≥ 2γ κ(𝔎)] ≤ 2 (ds)^{ds}/γ^s` with the weights `π_T = 2wλ_T`.
-/

@[expose] public section

namespace KSSS.Crude

open Finset Pseudorandom KSSS.Weight KSSS.Process

/-! ### Laws of random finsets of a product space -/

section Law

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] {W : Type*} [Fintype W]
  [DecidableEq W]

open Classical in
/-- `Σ_R P(X = R) [p R] = P(p X)`. -/
theorem sum_pProb_eq (P : ι → α → ℝ) (X : (ι → α) → Finset W) (p : Finset W → Prop) :
    ∑ R, pProb P (fun ω => X ω = R) * (if p R then 1 else 0) = pProb P (fun ω => p (X ω)) := by
  unfold pProb pE
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun ω _ => ?_
  rw [sum_eq_single (X ω)]
  · simp
  · intro R _ hR
    rw [if_neg (Ne.symm hR)]; simp
  · simp

open Classical in
theorem sum_filter_pProb_eq (P : ι → α → ℝ) (X : (ι → α) → Finset W) (p : Finset W → Prop) :
    ∑ R ∈ univ.filter p, pProb P (fun ω => X ω = R) = pProb P (fun ω => p (X ω)) := by
  rw [← sum_pProb_eq P X p, sum_filter]
  refine sum_congr rfl fun R _ => ?_
  split_ifs <;> simp

end Law

variable {W : Type*} [Fintype W] [DecidableEq W]

/-! ### The union of two well-distributed sets -/

open Classical in
/-- **`𝒟 ∪ 𝒞` is well-distributed.** -/
theorem union_wd {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ) (D : Θ → Finset W)
    (Q : Θ → Finset W → ℝ) (r : Θ → W → ℝ) (lam : W → ℝ) {w b : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b)
    (hlam0 : ∀ T, 0 ≤ lam T) (hlam1 : ∀ T, lam T ≤ 1)
    (hr0 : ∀ θ T, 0 ≤ r θ T) (hr : ∀ θ T, r θ T ≤ w * lam T)
    (hQ : ∀ θ U, Q θ U ≤ ∏ T ∈ U \ D θ, r θ T)
    (hD : ∀ U : Finset W, ∑ θ, ν θ * (if U ⊆ D θ then 1 else 0) ≤
      w ^ U.card * (∏ T ∈ U, lam T + b))
    (U : Finset W) :
    ∑ θ, ν θ * Q θ U ≤ (2 * w) ^ U.card * (∏ T ∈ U, lam T + b) := by
  -- first replace `r` by `w λ`
  have h1 : ∀ θ, ν θ * Q θ U ≤ ν θ * ∏ T ∈ U \ D θ, (w * lam T) := fun θ =>
    mul_le_mul_of_nonneg_left ((hQ θ U).trans
      (prod_le_prod₀ (fun T _ => hr0 θ T) fun T _ => hr θ T)) (hν θ)
  -- split according to `𝒬 = 𝒰 ∩ 𝒟`
  have h2 : ∀ θ, ν θ * ∏ T ∈ U \ D θ, (w * lam T) =
      ∑ Qs ∈ U.powerset, (∏ T ∈ U \ Qs, (w * lam T)) *
        (ν θ * (if U ∩ D θ = Qs then 1 else 0)) := by
    intro θ
    rw [sum_eq_single (U ∩ D θ)]
    · rw [if_pos rfl, mul_one, sdiff_inter_self_left, mul_comm]
    · intro Qs _ hne
      rw [if_neg (Ne.symm hne)]; simp
    · intro h; exact absurd (mem_powerset.2 inter_subset_left) h
  have hprod_nn : ∀ Qs : Finset W, 0 ≤ ∏ T ∈ U \ Qs, (w * lam T) := fun Qs =>
    prod_nonneg fun T _ => mul_nonneg hw (hlam0 T)
  calc ∑ θ, ν θ * Q θ U
      ≤ ∑ θ, ν θ * ∏ T ∈ U \ D θ, (w * lam T) := sum_le_sum fun θ _ => h1 θ
    _ = ∑ Qs ∈ U.powerset, (∏ T ∈ U \ Qs, (w * lam T)) *
          ∑ θ, ν θ * (if U ∩ D θ = Qs then 1 else 0) := by
        simp_rw [h2, mul_sum]
        rw [sum_comm]
    _ ≤ ∑ Qs ∈ U.powerset, (∏ T ∈ U \ Qs, (w * lam T)) *
          ∑ θ, ν θ * (if Qs ⊆ D θ then 1 else 0) := by
        refine sum_le_sum fun Qs _ => mul_le_mul_of_nonneg_left
          (sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left ?_ (hν θ)) (hprod_nn Qs)
        by_cases h : U ∩ D θ = Qs
        · rw [if_pos h, if_pos (h ▸ inter_subset_right)]
        · rw [if_neg h]; split_ifs <;> norm_num
    _ ≤ ∑ Qs ∈ U.powerset, (∏ T ∈ U \ Qs, (w * lam T)) *
          (w ^ Qs.card * (∏ T ∈ Qs, lam T + b)) :=
        sum_le_sum fun Qs _ => mul_le_mul_of_nonneg_left (hD Qs) (hprod_nn Qs)
    _ ≤ ∑ _Qs ∈ U.powerset, w ^ U.card * (∏ T ∈ U, lam T + b) := by
        refine sum_le_sum fun Qs hQs => ?_
        have hsub := mem_powerset.1 hQs
        have hc : (U \ Qs).card + Qs.card = U.card := card_sdiff_add_card_eq_card hsub
        have hsplit : ∏ T ∈ U, lam T = (∏ T ∈ U \ Qs, lam T) * ∏ T ∈ Qs, lam T :=
          (prod_sdiff hsub).symm
        have hle1 : ∏ T ∈ U \ Qs, lam T ≤ 1 :=
          prod_le_one₀ (fun T _ => hlam0 T) fun T _ => hlam1 T
        have hnn : 0 ≤ ∏ T ∈ U \ Qs, lam T := prod_nonneg fun T _ => hlam0 T
        rw [prod_mul_distrib, prod_const, hsplit, ← hc, pow_add]
        have hw1 : 0 ≤ w ^ (U \ Qs).card := pow_nonneg hw _
        have hw2 : 0 ≤ w ^ Qs.card := pow_nonneg hw _
        have hQn : 0 ≤ ∏ T ∈ Qs, lam T := prod_nonneg fun T _ => hlam0 T
        have : (∏ T ∈ U \ Qs, lam T) * b ≤ b := by nlinarith
        calc w ^ (U \ Qs).card * (∏ T ∈ U \ Qs, lam T) * (w ^ Qs.card * (∏ T ∈ Qs, lam T + b))
            = w ^ (U \ Qs).card * w ^ Qs.card *
                ((∏ T ∈ U \ Qs, lam T) * ∏ T ∈ Qs, lam T + (∏ T ∈ U \ Qs, lam T) * b) := by ring
          _ ≤ w ^ (U \ Qs).card * w ^ Qs.card *
                ((∏ T ∈ U \ Qs, lam T) * ∏ T ∈ Qs, lam T + b) :=
              mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hw1 hw2)
    _ = (2 * w) ^ U.card * (∏ T ∈ U, lam T + b) := by
        rw [sum_const, card_powerset, nsmul_eq_mul, mul_pow]; push_cast; ring

/-- From the well-distributedness bound to the shifted product form of Corollary 2.6. -/
theorem wd_shift {lam : W → ℝ} {w b ε : ℝ} (hw : 0 ≤ w) (hlam0 : ∀ T, 0 ≤ lam T)
    (hε : 0 ≤ ε) (U : Finset W) (hbε : (2 * w) ^ U.card * b ≤ ε ^ U.card) :
    (2 * w) ^ U.card * (∏ T ∈ U, lam T + b) ≤ 2 * ∏ T ∈ U, (2 * w * lam T + ε) := by
  have h1 : (2 * w) ^ U.card * ∏ T ∈ U, lam T ≤ ∏ T ∈ U, (2 * w * lam T + ε) := by
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_le_prod₀ (fun T _ => mul_nonneg (by linarith) (hlam0 T)) fun T _ => by linarith
  have h2 : ε ^ U.card ≤ ∏ T ∈ U, (2 * w * lam T + ε) := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun T _ => hε) fun T _ => by
      have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hw) (hlam0 T); linarith
  nlinarith

/-! ### Lemma 2.5 for `𝒟 ∪ 𝒞(τ)` -/

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- **Lemma 2.5 for `ℛ = 𝒟 ∪ 𝒞(τ)`** (the probabilistic step of Lemma 8.6).

For each outcome `θ` of the initial data the process `Good θ` forces `|𝒜(t)| ≥ a θ > 0`, and
`L θ / a θ ≤ w λ_T` for the triangles `T ∈ 𝒜(θ)`; `𝒟` is `(w, b)`-well-distributed. Then for every
multiset `𝔎` (`x`) of configurations of size `≤ d`, supported on `𝒲_s`,
`Pr[X(𝔎)(𝒟 ∪ 𝒞(τ)) ≥ 2γ κ(𝔎, 2wλ)] ≤ 2 (ds)^{ds}/γ^s` (provided `ε(|𝒲_s|+1)^d ≤ 1` and
`(2w)^m b ≤ ε^m` for `m ≤ ds`). -/
theorem joint_tail {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    (D : Θ → Finset (Finset V)) (𝔍 : Θ → Finset (Finset (Finset V))) (A0 : Θ → Finset (Finset V))
    (L : Θ → ℕ) (Good : Θ → ℕ → PState V → Prop) (a : Θ → ℝ) (ha : ∀ θ, 0 < a θ)
    (hgood : ∀ θ (t : ℕ) (ω : Fin (L θ) → Fin (A0 θ).card.factorial),
      Good θ t (run (𝔍 θ) (A0 θ) t ω) → a θ ≤ (run (𝔍 θ) (A0 θ) t ω).A.card)
    (lam : Finset V → ℝ) {w b ε : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hlam0 : ∀ T, 0 ≤ lam T) (hlam1 : ∀ T, lam T ≤ 1)
    (hLa : ∀ θ, ∀ T ∈ A0 θ, (L θ : ℝ) / a θ ≤ w * lam T)
    (hD : ∀ U : Finset (Finset V), ∑ θ, ν θ * (if U ⊆ D θ then 1 else 0) ≤
      w ^ U.card * (∏ T ∈ U, lam T + b))
    {x : Finset (Finset V) → ℕ} {d s : ℕ} {Ws : Finset (Finset V)}
    (hsupp : ∀ S, x S ≠ 0 → S ⊆ Ws) (hd : 1 ≤ d) (hx : ∀ S, d < S.card → x S = 0)
    (hne : ∃ S, x S ≠ 0) (hε : ε * ((Ws.card + 1 : ℕ) : ℝ) ^ d ≤ 1)
    (hbε : ∀ m ≤ d * s, (2 * w) ^ m * b ≤ ε ^ m) {γ : ℝ} (hγ : 0 < γ) :
    ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial)
        (fun ω => 2 * γ * kappa x (fun T => 2 * w * lam T) ≤
          Xc x (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ≤
      2 * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s := by
  -- the law of `ℛ`
  set P : Finset (Finset V) → ℝ := fun R => ∑ θ, ν θ *
    pProb (unifP (L θ) (A0 θ).card.factorial) (fun ω => D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω = R)
    with hPdef
  have hP0 : ∀ R, 0 ≤ P R := fun R => sum_nonneg fun θ _ => mul_nonneg (hν θ)
    (pProb_nonneg (isPMF_unifP (Nat.factorial_pos _)) _)
  -- `Pr[𝒰 ⊆ ℛ]`
  have hprSub : ∀ U, prSub P U = ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial)
      (fun ω => U ⊆ D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω) := by
    intro U
    unfold prSub
    simp only [hPdef, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun θ _ => ?_
    rw [← sum_pProb_eq _ _ (fun R => U ⊆ R), mul_sum]
    refine sum_congr rfl fun R _ => by ring
  have hwd : ∀ U : Finset (Finset V), prSub P U ≤ (2 * w) ^ U.card * (∏ T ∈ U, lam T + b) := by
    intro U
    rw [hprSub]
    refine union_wd ν hν D (fun θ U => pProb (unifP (L θ) (A0 θ).card.factorial)
        (fun ω => U ⊆ D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω))
      (fun θ T => if T ∈ A0 θ then (L θ : ℝ) / a θ else 0) lam hw hb hlam0 hlam1
      (fun θ T => by split_ifs <;> first | exact le_rfl | exact div_nonneg (Nat.cast_nonneg _) (ha θ).le)
      (fun θ T => by
        split_ifs with h
        · exact hLa θ T h
        · exact mul_nonneg hw (hlam0 T))
      (fun θ U => ?_) hD U
    refine le_trans (pProb_mono (isPMF_unifP (Nat.factorial_pos _)) fun ω hω => ?_)
      (cStop_wd (𝔍 θ) (A0 θ) (Good θ) (ha θ) (hgood θ) (U \ D θ))
    intro T hT
    rcases mem_union.1 (hω (mem_sdiff.1 hT).1) with h | h
    · exact absurd h (mem_sdiff.1 hT).2
    · exact h
  have hpr : ∀ U : Finset (Finset V), U.card ≤ d * s →
      prSub P U ≤ 2 * ∏ T ∈ U, (2 * w * lam T + ε) := fun U hU =>
    (hwd U).trans (wd_shift hw hlam0 hε0 U (hbε U.card hU))
  have ht := tail_shift_le_supp (π := fun T => 2 * w * lam T) hP0 (by norm_num : (0 : ℝ) < 2)
    hsupp hd hx (fun T => mul_nonneg (mul_nonneg (by norm_num) hw) (hlam0 T)) hne hε0 hε hpr hγ
  refine le_trans (le_of_eq ?_) ht
  simp only [hPdef]
  rw [sum_comm]
  refine sum_congr rfl fun θ _ => ?_
  rw [← mul_sum, sum_filter_pProb_eq]

end KSSS.Crude
