/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.WellSpread
public import KSSS.Moments

/-!
# §7: bounds for weight systems — the level weights and Lemma 7.1 (1), (3)

The weight system of Lemmas 7.1, 7.2, 7.6 is `π_T = w / |U_{lev T}|` (`piLev`). Writing
`λ(T) = 1/|U_{lev T}|` and `n = |U_k|`, a triangle at level `k` has `n λ(T) = 1`, and for a set `𝓢`
of triangles with level profile `t` (`t_i` triangles at level `i < k`)
`Π_{T ∈ 𝓢} n λ(T) = n^{t₀ + ⋯ + t_{k−1}} / Π_{i<k} |U_i|^{t_i}` (`prod_nlam_profile`). So the
well-spreadness bounds WS1, WS2, WS4 (stated profile by profile) are exactly bounds for sums of
`Π n λ` over configurations, after summing over the `≤ (j + 1)^k` profiles (`sum_profile_le`):

* `ws1_sum`: `Σ_{𝓔 ∈ 𝔉, 𝓔 ⊇ 𝓡} Π_{T ∈ 𝓔∖𝓡} n λ(T) · n^{v^j(𝓡)} ≤ (j+1)^k z n^j`;
* `ws4_sum`: the same with `𝓡 = {T}`, `y` and `n³`;
* `ws2_sum`: the pairs of WS2, `≤ (j+1)^k z n^j / n⁴`.

Multisets of configurations are represented by their multiplicity functions, of the form
"number of data `d ∈ D` with `P d 𝓕`" (`psi_count` computes their weights).

* **Lemma 7.1(1)** (`lemma_7_1_one`, `lemma_7_1_one_y`):
  `ψ(𝔄^{(1)}_{𝓠,j,f}) ≤ 2^j (j+1)^k z w^f n^{j − v^j(𝓠) − f}` (and with `y` when `|𝓠| = 1`);
* **Lemma 7.1(3)** (`lemma_7_1_three`): `ψ(𝔄^{(3)}_{T,T',j,f}) ≤ 2^j (j+1)^k z w^f n^{j − 4 − f}`.

The bounds are stated multiplied out (`ψ · n^{v + f} ≤ … · n^j`), so that no negative powers occur.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- The level weight `λ(T) = 1 / |U_{lev T}|`. -/
noncomputable def lam (U : ℕ → Finset V) (k : ℕ) (T : Finset V) : ℝ :=
  1 / ((U (lev U k T)).card : ℝ)

/-- The weight system `π_T = w / |U_{lev T}|` of Lemmas 7.1, 7.2 and 7.6. -/
noncomputable def piLev (U : ℕ → Finset V) (k : ℕ) (w : ℝ) (T : Finset V) : ℝ :=
  w / ((U (lev U k T)).card : ℝ)

/-! ### Levels -/

theorem lev_eq_k {T : Finset V} (h : T ⊆ U k) : lev U k T = k :=
  le_antisymm (lev_le T) (le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_self k), h⟩))

theorem subset_U_lev (hU : IsVortex U k) (T : Finset V) : T ⊆ U (lev U k T) := by
  have hne : ((range (k + 1)).filter (fun i => T ⊆ U i)).Nonempty :=
    ⟨0, mem_filter.2 ⟨mem_range.2 (by omega), by rw [hU.1]; exact subset_univ T⟩⟩
  obtain ⟨i, hi, he⟩ := exists_mem_eq_sup _ hne id
  unfold lev; rw [he]; exact (mem_filter.1 hi).2

theorem lev_eq_k_iff (hU : IsVortex U k) {T : Finset V} : lev U k T = k ↔ T ⊆ U k := by
  refine ⟨fun h => ?_, lev_eq_k⟩
  have := subset_U_lev hU T
  rwa [h] at this

theorem card_U_le_lev (hU : IsVortex U k) (T : Finset V) :
    (U k).card ≤ (U (lev U k T)).card :=
  card_le_card (hU.anti (lev_le T) le_rfl)

theorem card_U_le (hU : IsVortex U k) {i : ℕ} (hi : i ≤ k) : (U k).card ≤ (U i).card :=
  card_le_card (hU.anti hi le_rfl)

/-! ### The normalized level weights `n λ(T) ∈ (0, 1]` -/

theorem nlam_pos (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (T : Finset V) :
    0 < ((U k).card : ℝ) * lam U k T := by
  have h1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have h2 : ((U k).card : ℝ) ≤ (U (lev U k T)).card := by exact_mod_cast card_U_le_lev hU T
  unfold lam; rw [mul_one_div]; exact div_pos (by linarith) (by linarith)

theorem nlam_le_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (T : Finset V) :
    ((U k).card : ℝ) * lam U k T ≤ 1 := by
  have h1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have h2 : ((U k).card : ℝ) ≤ (U (lev U k T)).card := by exact_mod_cast card_U_le_lev hU T
  unfold lam; rw [mul_one_div]; exact (div_le_one (by linarith)).2 h2

theorem nlam_eq_one (hn : 1 ≤ (U k).card) {T : Finset V} (hT : T ⊆ U k) :
    ((U k).card : ℝ) * lam U k T = 1 := by
  have h1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  unfold lam; rw [lev_eq_k hT, mul_one_div, div_self (by linarith)]

theorem prod_nlam_nonneg (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (S : Finset (Finset V)) :
    0 ≤ ∏ T ∈ S, ((U k).card : ℝ) * lam U k T :=
  prod_nonneg fun T _ => (nlam_pos hU hn T).le

theorem prod_nlam_le_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (S : Finset (Finset V)) :
    ∏ T ∈ S, ((U k).card : ℝ) * lam U k T ≤ 1 :=
  prod_le_one₀ (fun T _ => (nlam_pos hU hn T).le) fun T _ => nlam_le_one hU hn T

/-- Adding triangles inside `U_k` does not change `Π n λ`. -/
theorem prod_nlam_of_subset (hn : 1 ≤ (U k).card) {A B : Finset (Finset V)} (hAB : A ⊆ B)
    (hk : ∀ T ∈ B \ A, T ⊆ U k) :
    ∏ T ∈ B, ((U k).card : ℝ) * lam U k T = ∏ T ∈ A, ((U k).card : ℝ) * lam U k T := by
  rw [← prod_sdiff hAB, prod_eq_one (fun T hT => nlam_eq_one hn (hk T hT)), one_mul]

/-- `Π_{T ∈ 𝓕} π_T · n^{|𝓕|} = w^{|𝓕|} Π_{T ∈ 𝓕} n λ(T)`. -/
theorem prod_piLev_mul (w : ℝ) (F : Finset (Finset V)) :
    (∏ T ∈ F, piLev U k w T) * ((U k).card : ℝ) ^ F.card =
      w ^ F.card * ∏ T ∈ F, ((U k).card : ℝ) * lam U k T := by
  have h : ∀ T, piLev U k w T = w * lam U k T := fun T => by
    unfold piLev lam; rw [mul_one_div]
  simp_rw [h, prod_mul_distrib, prod_const]
  ring

theorem prod_piLev_nonneg {w : ℝ} (hw : 0 ≤ w) (F : Finset (Finset V)) :
    0 ≤ ∏ T ∈ F, piLev U k w T :=
  prod_nonneg fun T _ => by unfold piLev; positivity

/-- A set `𝓕 ⊆ 𝓢` whose complement lies in `U_k`:
`Π_{T ∈ 𝓕} π_T · n^{|𝓕|} = w^{|𝓕|} Π_{T ∈ 𝓢} n λ(T)`. -/
theorem prod_piLev_of_subset (hn : 1 ≤ (U k).card) (w : ℝ) {F S : Finset (Finset V)} (hFS : F ⊆ S)
    (hk : ∀ T ∈ S \ F, T ⊆ U k) :
    (∏ T ∈ F, piLev U k w T) * ((U k).card : ℝ) ^ F.card =
      w ^ F.card * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T := by
  rw [prod_piLev_mul, prod_nlam_of_subset hn hFS hk]

/-- The profile identity `Π_{T ∈ 𝓢} n λ(T) = Π_{i<k} (n / |U_i|)^{t_i}`. -/
theorem prod_nlam_profile (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (S : Finset (Finset V)) :
    ∏ T ∈ S, ((U k).card : ℝ) * lam U k T =
      ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ (S.filter (fun T => lev U k T = i)).card := by
  rw [← prod_fiberwise_of_maps_to (g := lev U k) (t := range (k + 1))
    (fun T _ => mem_range.2 (Nat.lt_succ_of_le (lev_le T))), prod_range_succ]
  have hk : ∏ T ∈ S.filter (fun T => lev U k T = k), ((U k).card : ℝ) * lam U k T = 1 :=
    prod_eq_one fun T hT => nlam_eq_one hn ((lev_eq_k_iff hU).1 (mem_filter.1 hT).2)
  rw [hk, mul_one]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const]
  refine prod_congr rfl fun T hT => ?_
  unfold lam; rw [(mem_filter.1 hT).2, mul_one_div]

/-! ### Summing over level profiles -/

/-- `Π_{i<k} (n / |U_i|)^{t_i} = n^{Σ t} / Π |U_i|^{t_i}`. -/
theorem prod_ratio_eq (t : ℕ → ℕ) :
    ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i =
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) / ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  rw [prod_congr rfl fun i _ => div_pow _ _ _, prod_div_distrib, prod_pow_eq_pow_sum]

/-- One profile: `#{d : profile t} · Π (n/|U_i|)^{t_i} ≤ B`. -/
theorem profile_term_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (t : ℕ → ℕ) {c B : ℝ}
    (hc : 0 ≤ c)
    (h : c * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ B * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :
    c * ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i ≤ B := by
  have hpos : 0 < ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
    refine prod_pos fun i hi => pow_pos ?_ _
    have := card_U_le hU (Nat.le_of_lt (mem_range.1 hi))
    have : 1 ≤ (U i).card := by omega
    exact_mod_cast this
  rw [prod_ratio_eq, ← mul_div_assoc, div_le_iff₀ hpos]
  exact h

/-- If, profile by profile, `#{d : σ(d) has profile t} · n^{Σ t} ≤ B Π |U_i|^{t_i}`, then
`Σ_d Π_{T ∈ σ(d)} n λ(T) ≤ (m + 1)^k B` (`|σ(d)| ≤ m`). -/
theorem sum_profile_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {ι : Type*} (D : Finset ι)
    (σ : ι → Finset (Finset V)) (m : ℕ) (hm : ∀ d ∈ D, (σ d).card ≤ m) {B : ℝ} (hB : 0 ≤ B)
    (hcount : ∀ t : ℕ → ℕ, ((D.filter (fun d => ∀ i < k,
        ((σ d).filter (fun T => lev U k T = i)).card = t i)).card : ℝ) *
        ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤ B * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i) :
    ∑ d ∈ D, ∏ T ∈ σ d, ((U k).card : ℝ) * lam U k T ≤ ((m : ℝ) + 1) ^ k * B := by
  classical
  obtain ⟨pf, hpf⟩ : ∃ pf : ι → ℕ → ℕ, ∀ d i,
      pf d i = if i < k then ((σ d).filter (fun T => lev U k T = i)).card else 0 :=
    ⟨fun d i => if i < k then ((σ d).filter (fun T => lev U k T = i)).card else 0,
      fun _ _ => rfl⟩
  obtain ⟨emb, hemb⟩ : ∃ emb : (Fin k → ℕ) → ℕ → ℕ, ∀ τ i,
      emb τ i = if h : i < k then τ ⟨i, h⟩ else 0 :=
    ⟨fun τ i => if h : i < k then τ ⟨i, h⟩ else 0, fun _ _ => rfl⟩
  have hIP : D.image pf ⊆ (Fintype.piFinset (fun _ : Fin k => range (m + 1))).image emb := by
    intro t ht
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ht
    refine mem_image.2 ⟨fun i => ((σ d).filter (fun T => lev U k T = i)).card,
      Fintype.mem_piFinset.2 fun i => mem_range.2 ?_, ?_⟩
    · exact Nat.lt_succ_of_le ((card_filter_le _ _).trans (hm d hd))
    · funext i
      rw [hemb, hpf]
      split_ifs <;> rfl
  have hIcard : ((D.image pf).card : ℝ) ≤ ((m : ℝ) + 1) ^ k := by
    have h1 : (D.image pf).card ≤ (m + 1) ^ k := by
      refine (card_le_card hIP).trans (card_image_le.trans ?_)
      rw [Fintype.card_piFinset, prod_const, card_range, card_univ, Fintype.card_fin]
    exact_mod_cast h1
  have hterm : ∀ t ∈ D.image pf, ((D.filter (fun d => pf d = t)).card : ℝ) *
      ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i ≤ B := by
    intro t _
    have hsub : D.filter (fun d => pf d = t) ⊆
        D.filter (fun d => ∀ i < k, ((σ d).filter (fun T => lev U k T = i)).card = t i) := by
      intro d hd
      obtain ⟨hd1, hd2⟩ := mem_filter.1 hd
      refine mem_filter.2 ⟨hd1, fun i hi => ?_⟩
      have := congrFun hd2 i
      rw [hpf, if_pos hi] at this
      exact this
    have hG0 : 0 ≤ ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i :=
      prod_nonneg fun i _ => by positivity
    calc ((D.filter (fun d => pf d = t)).card : ℝ) *
          ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i
        ≤ ((D.filter (fun d => ∀ i < k,
            ((σ d).filter (fun T => lev U k T = i)).card = t i)).card : ℝ) *
            ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hsub) hG0
      _ ≤ B := profile_term_le hU hn t (Nat.cast_nonneg _) (hcount t)
  calc ∑ d ∈ D, ∏ T ∈ σ d, ((U k).card : ℝ) * lam U k T
      = ∑ d ∈ D, ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ pf d i := by
        refine sum_congr rfl fun d _ => ?_
        rw [prod_nlam_profile hU hn]
        refine prod_congr rfl fun i hi => ?_
        rw [hpf, if_pos (mem_range.1 hi)]
    _ = ∑ t ∈ D.image pf, ∑ d ∈ D.filter (fun d => pf d = t),
          ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ pf d i :=
        (sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem pf hd) _).symm
    _ = ∑ t ∈ D.image pf, ((D.filter (fun d => pf d = t)).card : ℝ) *
          ∏ i ∈ range k, (((U k).card : ℝ) / (U i).card) ^ t i := by
        refine sum_congr rfl fun t _ => ?_
        rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
    _ ≤ ∑ _t ∈ D.image pf, B := sum_le_sum hterm
    _ = ((D.image pf).card : ℝ) * B := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ((m : ℝ) + 1) ^ k * B := mul_le_mul_of_nonneg_right hIcard hB

/-! ### WS1, WS2, WS4 as weighted sums -/

/-- A nonempty subset of a configuration of `j − 2` triangles has `v^j(𝓡) ≤ j`. -/
theorem vj_le_of_subset {j : ℕ} {R E : Finset (Finset V)} (hR : R.Nonempty) (hRE : R ⊆ E)
    (hE : E.card + 2 = j) : vj j R ≤ j := by
  have h1 := card_le_card hRE
  have h2 := hR.card_pos
  unfold vj; split_ifs with h <;> omega

variable {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}

/-- WS1 summed over profiles: `Σ_{𝓔 ⊇ 𝓡} Π_{𝓔∖𝓡} n λ ≤ (j+1)^k z n^{j − v^j(𝓡)}`. -/
theorem ws1_sum_raw (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (h : IsWellSpread U k j y z 𝔉)
    (hz : 0 ≤ z) {R : Finset (Finset V)} (hR : R.Nonempty) :
    ∑ E ∈ 𝔉.filter (fun E => R ⊆ E), ∏ T ∈ E \ R, ((U k).card : ℝ) * lam U k T ≤
      ((j : ℝ) + 1) ^ k * (z * ((U k).card : ℝ) ^ (j - vj j R)) := by
  refine sum_profile_le hU hn (𝔉.filter (fun E => R ⊆ E)) (fun E => E \ R) j (fun E hE => ?_) (by positivity) fun t => ?_
  · have := (h.1 E (mem_filter.1 hE).1).1
    exact (card_le_card sdiff_subset).trans (by omega)
  · rw [filter_filter]
    exact h.2.1 R hR t

/-- WS1 summed over profiles, multiplied out: `Σ_{𝓔 ⊇ 𝓡} Π_{𝓔∖𝓡} n λ · n^{v^j(𝓡)} ≤ (j+1)^k z n^j`. -/
theorem ws1_sum (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (h : IsWellSpread U k j y z 𝔉)
    (hz : 0 ≤ z) {R : Finset (Finset V)} (hR : R.Nonempty) :
    (∑ E ∈ 𝔉.filter (fun E => R ⊆ E), ∏ T ∈ E \ R, ((U k).card : ℝ) * lam U k T) *
      ((U k).card : ℝ) ^ vj j R ≤ ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
  rcases (𝔉.filter (fun E => R ⊆ E)).eq_empty_or_nonempty with he | ⟨E, hE⟩
  · rw [he, sum_empty, zero_mul]; positivity
  · have hv := vj_le_of_subset hR (mem_filter.1 hE).2 (h.1 E (mem_filter.1 hE).1).1
    calc (∑ E ∈ 𝔉.filter (fun E => R ⊆ E), ∏ T ∈ E \ R, ((U k).card : ℝ) * lam U k T) *
          ((U k).card : ℝ) ^ vj j R
        ≤ ((j : ℝ) + 1) ^ k * (z * ((U k).card : ℝ) ^ (j - vj j R)) * ((U k).card : ℝ) ^ vj j R :=
          mul_le_mul_of_nonneg_right (ws1_sum_raw hU hn h hz hR) (by positivity)
      _ = ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
          rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hv, mul_assoc]

/-- WS4 summed over profiles, multiplied out: `Σ_{𝓔 ∋ T} Π_{𝓔∖{T}} n λ · n³ ≤ (j+1)^k y n^j`. -/
theorem ws4_sum (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (h : IsWellSpread U k j y z 𝔉)
    (hy : 0 ≤ y) (T : Finset V) :
    (∑ E ∈ 𝔉.filter (fun E => T ∈ E), ∏ T' ∈ E \ {T}, ((U k).card : ℝ) * lam U k T') *
      ((U k).card : ℝ) ^ 3 ≤ ((j : ℝ) + 1) ^ k * y * ((U k).card : ℝ) ^ j := by
  rcases (𝔉.filter (fun E => T ∈ E)).eq_empty_or_nonempty with he | ⟨E, hE⟩
  · rw [he, sum_empty, zero_mul]; positivity
  · have hj : 3 ≤ j := by
      have h1 := (h.1 E (mem_filter.1 hE).1).1
      have h2 := card_pos.2 ⟨T, (mem_filter.1 hE).2⟩
      omega
    have hraw : ∑ E ∈ 𝔉.filter (fun E => T ∈ E), ∏ T' ∈ E \ {T}, ((U k).card : ℝ) * lam U k T' ≤
        ((j : ℝ) + 1) ^ k * (y * ((U k).card : ℝ) ^ (j - 3)) := by
      refine sum_profile_le hU hn (𝔉.filter (fun E => T ∈ E)) (fun E => E \ {T}) j (fun E hE => ?_) (by positivity)
        fun t => ?_
      · have := (h.1 E (mem_filter.1 hE).1).1
        exact (card_le_card sdiff_subset).trans (by omega)
      · rw [filter_filter]
        exact h.2.2.2.2 T t
    calc (∑ E ∈ 𝔉.filter (fun E => T ∈ E), ∏ T' ∈ E \ {T}, ((U k).card : ℝ) * lam U k T') *
          ((U k).card : ℝ) ^ 3
        ≤ ((j : ℝ) + 1) ^ k * (y * ((U k).card : ℝ) ^ (j - 3)) * ((U k).card : ℝ) ^ 3 :=
          mul_le_mul_of_nonneg_right hraw (by positivity)
      _ = ((j : ℝ) + 1) ^ k * y * ((U k).card : ℝ) ^ j := by
          rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_assoc]

/-- The pairs of WS2 for `(T, T')`. -/
def ws2Pairs (𝔉 : Finset (Finset (Finset V))) (T T' : Finset V) :
    Finset (Finset (Finset V) × Finset (Finset V)) :=
  (𝔉 ×ˢ 𝔉).filter (fun p => p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'})

/-- WS2 summed over profiles, multiplied out: `Σ_{(𝓔,𝓔')} Π_{𝓔∖{T}} n λ · n⁴ ≤ (j+1)^k z n^j`. -/
theorem ws2_sum (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (h : IsWellSpread U k j y z 𝔉)
    (hz : 0 ≤ z) (hj : 4 ≤ j) (T T' : Finset V) :
    (∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T}, ((U k).card : ℝ) * lam U k T'') *
      ((U k).card : ℝ) ^ 4 ≤ ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
  have hraw : ∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T}, ((U k).card : ℝ) * lam U k T'' ≤
      ((j : ℝ) + 1) ^ k * (z * ((U k).card : ℝ) ^ (j - 4)) := by
    refine sum_profile_le hU hn (ws2Pairs 𝔉 T T') (fun p => p.1 \ {T}) j (fun p hp => ?_) (by positivity)
      fun t => ?_
    · have := (h.1 p.1 (mem_product.1 (mem_filter.1 hp).1).1).1
      exact (card_le_card sdiff_subset).trans (by omega)
    · have heq : (ws2Pairs 𝔉 T T').filter (fun p => ∀ i < k,
          ((p.1 \ {T}).filter (fun T'' => lev U k T'' = i)).card = t i) =
          (𝔉 ×ˢ 𝔉).filter (fun p => p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧
            ∀ i < k, ((p.1 \ {T}).filter (fun T'' => lev U k T'' = i)).card = t i) := by
        unfold ws2Pairs; rw [filter_filter]
        refine filter_congr fun p _ => ?_
        tauto
      rw [heq]
      exact h.2.2.1 T T' t
  calc (∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T}, ((U k).card : ℝ) * lam U k T'') *
        ((U k).card : ℝ) ^ 4
      ≤ ((j : ℝ) + 1) ^ k * (z * ((U k).card : ℝ) ^ (j - 4)) * ((U k).card : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right hraw (by positivity)
    _ = ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
        rw [mul_assoc, mul_assoc, ← pow_add, Nat.sub_add_cancel hj, mul_assoc]

/-! ### Weights of multisets given by data -/

/-- The weight `ψ(𝔛, ℋ)` of the multiset `𝔛 = {𝓕 : d ∈ D, P d 𝓕}` (one copy per datum). -/
theorem psi_count {ι : Type*} (D : Finset ι) (P : ι → Finset (Finset V) → Prop)
    [∀ d F, Decidable (P d F)] (π : Finset V → ℝ) (H : Finset (Finset V)) :
    psi (fun F => (D.filter (fun d => P d F)).card) π H =
      ∑ d ∈ D, ∑ F ∈ univ.filter (fun F => P d F ∧ H ⊆ F), ∏ T ∈ F \ H, π T := by
  unfold psi
  calc ∑ F ∈ univ.filter (fun F => H ⊆ F), ((D.filter (fun d => P d F)).card : ℝ) *
        ∏ T ∈ F \ H, π T
      = ∑ F ∈ univ.filter (fun F => H ⊆ F), ∑ d ∈ D,
          if P d F then ∏ T ∈ F \ H, π T else 0 := by
        refine sum_congr rfl fun F _ => ?_
        rw [card_filter, Nat.cast_sum, sum_mul]
        refine sum_congr rfl fun d _ => ?_
        split_ifs <;> simp
    _ = ∑ d ∈ D, ∑ F ∈ univ.filter (fun F => H ⊆ F),
          if P d F then ∏ T ∈ F \ H, π T else 0 := sum_comm
    _ = _ := by
        refine sum_congr rfl fun d _ => ?_
        rw [← sum_filter, filter_filter]
        exact sum_congr (by ext F; simp only [mem_filter, mem_univ, true_and]; tauto)
          fun _ _ => rfl

/-- The sets `𝓕 ⊆ 𝓢` with `|𝓕| = f` and `𝓢 ∖ 𝓕` inside `U_k` have total weight
`Σ Π_𝓕 π · n^f ≤ 2^{|𝓢|} w^f Π_{𝓢} n λ`. -/
theorem sum_split_le (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w) (S : Finset (Finset V)) (f : ℕ)
    (G : Finset (Finset (Finset V)))
    (hG : ∀ F ∈ G, F ⊆ S ∧ F.card = f ∧ ∀ T ∈ S \ F, T ⊆ U k) :
    (∑ F ∈ G, ∏ T ∈ F, piLev U k w T) * ((U k).card : ℝ) ^ f ≤
      2 ^ S.card * w ^ f * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T := by
  have hP : 0 ≤ ∏ T ∈ S, ((U k).card : ℝ) * lam U k T :=
    prod_nonneg fun T _ => by unfold lam; positivity
  rw [sum_mul]
  calc ∑ F ∈ G, (∏ T ∈ F, piLev U k w T) * ((U k).card : ℝ) ^ f
      = ∑ _F ∈ G, w ^ f * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T := by
        refine sum_congr rfl fun F hF => ?_
        obtain ⟨h1, h2, h3⟩ := hG F hF
        rw [← h2]; exact prod_piLev_of_subset hn w h1 h3
    _ = (G.card : ℝ) * (w ^ f * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T) := by
        rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℝ) ^ S.card * (w ^ f * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have : G.card ≤ 2 ^ S.card := by
          rw [← card_powerset]
          exact card_le_card fun F hF => mem_powerset.2 (hG F hF).1
        exact_mod_cast this
    _ = 2 ^ S.card * w ^ f * ∏ T ∈ S, ((U k).card : ℝ) * lam U k T := by ring

/-! ### Lemma 7.1 (1) and (3) -/

/-- The multiset `𝔄^{(1)}_{𝓠,j,f}` of Lemma 7.1(1) (as a multiplicity function): one copy of `𝓕`
for every `𝓔 ∈ 𝔉_j` and every partition `𝓔 = 𝓠 ∪ 𝓩 ∪ 𝓕` with `|𝓕| = f` and all triangles of `𝓩`
inside `U_k` (`𝓩 = (𝓔 ∖ 𝓠) ∖ 𝓕` is determined by `𝓔` and `𝓕`). -/
def A1 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (𝓠 : Finset (Finset V))
    (f : ℕ) (𝓕 : Finset (Finset V)) : ℕ :=
  (𝔉.filter (fun 𝓔 => 𝓠 ⊆ 𝓔 ∧ 𝓕 ⊆ 𝓔 \ 𝓠 ∧ 𝓕.card = f ∧ ∀ T ∈ (𝓔 \ 𝓠) \ 𝓕, T ⊆ U k)).card

theorem psi_A1_le_sum (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w) {j : ℕ}
    (h0 : ∀ E ∈ 𝔉, E.card + 2 = j) (𝓠 : Finset (Finset V)) (f : ℕ) :
    psi (A1 U k 𝔉 𝓠 f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ f ≤
      2 ^ j * w ^ f *
        ∑ E ∈ 𝔉.filter (fun E => 𝓠 ⊆ E), ∏ T ∈ E \ 𝓠, ((U k).card : ℝ) * lam U k T := by
  unfold A1
  rw [psi_count, sum_mul, sum_filter, mul_sum]
  refine sum_le_sum fun E hE => ?_
  split_ifs with hQE
  · simp only [sdiff_empty, empty_subset, and_true]
    refine (sum_split_le hn hw (E \ 𝓠) f _ fun F hF => ?_).trans ?_
    · obtain ⟨-, h1, h2, h3⟩ := (mem_filter.1 hF).2
      exact ⟨h1, h2, h3⟩
    · have hc : (E \ 𝓠).card ≤ j := (card_le_card sdiff_subset).trans (by have := h0 E hE; omega)
      have hP : 0 ≤ ∏ T ∈ E \ 𝓠, ((U k).card : ℝ) * lam U k T :=
        prod_nonneg fun T _ => by unfold lam; positivity
      have h2 : (2 : ℝ) ^ (E \ 𝓠).card ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hc
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hP
  · have : univ.filter (fun F : Finset (Finset V) =>
        (𝓠 ⊆ E ∧ F ⊆ E \ 𝓠 ∧ F.card = f ∧ ∀ T ∈ (E \ 𝓠) \ F, T ⊆ U k) ∧ ∅ ⊆ F) = ∅ :=
      filter_eq_empty_iff.2 fun F _ h => hQE h.1.1
    rw [this, sum_empty, zero_mul, mul_zero]

/-- **Lemma 7.1(1)** (Kwan–Sah–Sawhney–Simkin): `ψ(𝔄^{(1)}_{𝓠,j,f}) = O(z w^f n^{j − v^j(𝓠) − f})`
for `𝔉_j` `(y, z)`-well-spread and `π_T = w/|U_{lev T}|`; explicitly
`ψ · n^{v^j(𝓠) + f} ≤ 2^j (j+1)^k z w^f n^j`. -/
theorem lemma_7_1_one (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) {𝓠 : Finset (Finset V)} (hQ : 𝓠.Nonempty)
    (f : ℕ) :
    psi (A1 U k 𝔉 𝓠 f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ (vj j 𝓠 + f) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by
  have h1 := psi_A1_le_sum hn hw (fun E hE => (h.1 E hE).1) 𝓠 f
  have h2 := ws1_sum hU hn h hz hQ
  rw [pow_add]
  calc psi (A1 U k 𝔉 𝓠 f) (piLev U k w) ∅ * (((U k).card : ℝ) ^ vj j 𝓠 * ((U k).card : ℝ) ^ f)
      = (psi (A1 U k 𝔉 𝓠 f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ f) *
          ((U k).card : ℝ) ^ vj j 𝓠 := by ring
    _ ≤ (2 ^ j * w ^ f * ∑ E ∈ 𝔉.filter (fun E => 𝓠 ⊆ E),
          ∏ T ∈ E \ 𝓠, ((U k).card : ℝ) * lam U k T) * ((U k).card : ℝ) ^ vj j 𝓠 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ j * w ^ f * ((∑ E ∈ 𝔉.filter (fun E => 𝓠 ⊆ E),
          ∏ T ∈ E \ 𝓠, ((U k).card : ℝ) * lam U k T) * ((U k).card : ℝ) ^ vj j 𝓠) := by ring
    _ ≤ 2 ^ j * w ^ f * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by ring

/-- **Lemma 7.1(1), the `y`-bound for `|𝓠| = 1`**: `ψ · n^{3 + f} ≤ 2^j (j+1)^k y w^f n^j`. -/
theorem lemma_7_1_one_y (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (hy : 0 ≤ y) (h : IsWellSpread U k j y z 𝔉) {𝓠 : Finset (Finset V)} (hQ : 𝓠.card = 1)
    (f : ℕ) :
    psi (A1 U k 𝔉 𝓠 f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ (vj j 𝓠 + f) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * y * w ^ f * ((U k).card : ℝ) ^ j := by
  obtain ⟨T, rfl⟩ := card_eq_one.1 hQ
  have hv : vj j ({T} : Finset (Finset V)) = 3 := by unfold vj; simp
  have h1 := psi_A1_le_sum hn hw (fun E hE => (h.1 E hE).1) {T} f
  have h2 := ws4_sum hU hn h hy T
  have hfe : 𝔉.filter (fun E => ({T} : Finset (Finset V)) ⊆ E) = 𝔉.filter (fun E => T ∈ E) :=
    filter_congr fun E _ => singleton_subset_iff
  rw [hfe] at h1
  rw [hv, pow_add]
  calc psi (A1 U k 𝔉 {T} f) (piLev U k w) ∅ * (((U k).card : ℝ) ^ 3 * ((U k).card : ℝ) ^ f)
      = (psi (A1 U k 𝔉 {T} f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ f) *
          ((U k).card : ℝ) ^ 3 := by ring
    _ ≤ (2 ^ j * w ^ f * ∑ E ∈ 𝔉.filter (fun E => T ∈ E),
          ∏ T' ∈ E \ {T}, ((U k).card : ℝ) * lam U k T') * ((U k).card : ℝ) ^ 3 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ j * w ^ f * ((∑ E ∈ 𝔉.filter (fun E => T ∈ E),
          ∏ T' ∈ E \ {T}, ((U k).card : ℝ) * lam U k T') * ((U k).card : ℝ) ^ 3) := by ring
    _ ≤ 2 ^ j * w ^ f * (((j : ℝ) + 1) ^ k * y * ((U k).card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * y * w ^ f * ((U k).card : ℝ) ^ j := by ring

/-- The multiset `𝔄^{(3)}_{T,T',j,f}` of Lemma 7.1(3): one copy of `𝓕` for every pair of distinct
`𝓔, 𝓔' ∈ 𝔉_j` with `T ∈ 𝓔`, `T' ∈ 𝓔'`, `𝓔 ∖ {T} = 𝓔' ∖ {T'}`, and every partition
`𝓔 ∖ {T} = 𝓩 ∪ 𝓕` with `|𝓕| = f` and all triangles of `𝓩` inside `U_k`. -/
def A3 (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (T T' : Finset V) (f : ℕ)
    (𝓕 : Finset (Finset V)) : ℕ :=
  ((𝔉 ×ˢ 𝔉).filter (fun p => p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧
    𝓕 ⊆ p.1 \ {T} ∧ 𝓕.card = f ∧ ∀ T'' ∈ (p.1 \ {T}) \ 𝓕, T'' ⊆ U k)).card

/-- **Lemma 7.1(3)** (Kwan–Sah–Sawhney–Simkin): `ψ(𝔄^{(3)}_{T,T',j,f}) = O(z w^f n^{j − 4 − f})`;
explicitly `ψ · n^{4 + f} ≤ 2^j (j+1)^k z w^f n^j` (`4 ≤ j`). -/
theorem lemma_7_1_three (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 0 ≤ w)
    (hz : 0 ≤ z) (h : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) (T T' : Finset V) (f : ℕ) :
    psi (A3 U k 𝔉 T T' f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ (4 + f) ≤
      2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by
  have h1 : psi (A3 U k 𝔉 T T' f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ f ≤
      2 ^ j * w ^ f * ∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T}, ((U k).card : ℝ) * lam U k T'' := by
    unfold A3
    rw [psi_count, sum_mul, ws2Pairs, sum_filter, mul_sum]
    refine sum_le_sum fun p hp => ?_
    split_ifs with hpp
    · simp only [sdiff_empty, empty_subset, and_true]
      refine (sum_split_le hn hw (p.1 \ {T}) f _ fun F hF => ?_).trans ?_
      · obtain ⟨-, -, -, -, h1, h2, h3⟩ := (mem_filter.1 hF).2
        exact ⟨h1, h2, h3⟩
      · have hc : (p.1 \ {T}).card ≤ j := (card_le_card sdiff_subset).trans
          (by have := (h.1 p.1 (mem_product.1 hp).1).1; omega)
        have hP : 0 ≤ ∏ T'' ∈ p.1 \ {T}, ((U k).card : ℝ) * lam U k T'' :=
          prod_nonneg fun T _ => by unfold lam; positivity
        have h2 : (2 : ℝ) ^ (p.1 \ {T}).card ≤ 2 ^ j := pow_le_pow_right₀ (by norm_num) hc
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hP
    · have : univ.filter (fun F : Finset (Finset V) =>
          (p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧ p.1 \ {T} = p.2 \ {T'} ∧ F ⊆ p.1 \ {T} ∧
            F.card = f ∧ ∀ T'' ∈ (p.1 \ {T}) \ F, T'' ⊆ U k) ∧ ∅ ⊆ F) = ∅ :=
        filter_eq_empty_iff.2 fun F _ h => hpp ⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.1⟩
      rw [this, sum_empty, zero_mul, mul_zero]
  have h2 := ws2_sum hU hn h hz hj T T'
  rw [pow_add]
  calc psi (A3 U k 𝔉 T T' f) (piLev U k w) ∅ * (((U k).card : ℝ) ^ 4 * ((U k).card : ℝ) ^ f)
      = (psi (A3 U k 𝔉 T T' f) (piLev U k w) ∅ * ((U k).card : ℝ) ^ f) *
          ((U k).card : ℝ) ^ 4 := by ring
    _ ≤ (2 ^ j * w ^ f * ∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T},
          ((U k).card : ℝ) * lam U k T'') * ((U k).card : ℝ) ^ 4 :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = 2 ^ j * w ^ f * ((∑ p ∈ ws2Pairs 𝔉 T T', ∏ T'' ∈ p.1 \ {T},
          ((U k).card : ℝ) * lam U k T'') * ((U k).card : ℝ) ^ 4) := by ring
    _ ≤ 2 ^ j * w ^ f * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = 2 ^ j * ((j : ℝ) + 1) ^ k * z * w ^ f * ((U k).card : ℝ) ^ j := by ring

end KSSS.Sec7
