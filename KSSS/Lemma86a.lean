/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CrudeOfX
public import KSSS.CrudeJoint
public import KSSS.Lemma72e

/-!
# §8, Lemma 8.6: tools for the assembly

* **`joint_union`**: union bound over a finite family of multisets for `ℛ = 𝒟 ∪ 𝒞(τ)`:
  `Pr[∃ i ∈ I, X(𝔎_i)(ℛ) > θ_i] ≤ |I| · 2(ds)^{ds}/γ^s` when `2γ κ(𝔎_i) ≤ θ_i`
  (empty multisets are harmless: their count is `0 ≤ θ_i`);
* supports and sizes of `𝔎^{(1)}, …, 𝔎^{(4)}` (`K1_supp`, …): configurations of triangles of
  `K_N`, of size at most `2g`;
* the thresholds `th1, …, th4` (`2γ` times the bounds of Lemma 7.2 with weight `2w`) and
  `kappa_K1_le`, …, `kappa_K4_le`;
* `lamU` (`λ_T = 1/|U_{lev T}|`, the weights of Definition 8.1);
* the good event `Good86` of the process (`t < τ_traj ∧ τ_cut`, process alive), the lower bound
  **`card_A_ge`** `|𝒜(t)| ≥ p_min³ e^{−g²C} |𝒜(0)|/2`, the threat bound **`threats_le_Thr`**
  `|𝒯_T| ≤ 3(K_thr + (g+7)/2)|𝒜(0)|/|E(0)|`, and **`good86_of_traj`**.
-/

@[expose] public section

namespace KSSS.Crude

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Union bound over multisets -/

open Classical in
/-- **Union bound for `ℛ = 𝒟 ∪ 𝒞(τ)`** over a finite family of multisets. -/
theorem joint_union {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ)
    (D : Θ → Finset (Finset V)) (𝔍 : Θ → Finset (Finset (Finset V))) (A0 : Θ → Finset (Finset V))
    (L : Θ → ℕ) (Good : Θ → ℕ → PState V → Prop) (a : Θ → ℝ) (ha : ∀ θ, 0 < a θ)
    (hgood : ∀ θ (t : ℕ) (ω : Fin (L θ) → Fin (A0 θ).card.factorial),
      Good θ t (run (𝔍 θ) (A0 θ) t ω) → a θ ≤ (run (𝔍 θ) (A0 θ) t ω).A.card)
    (lam : Finset V → ℝ) {w b ε : ℝ} (hw : 0 ≤ w) (hb : 0 ≤ b) (hε0 : 0 ≤ ε)
    (hlam0 : ∀ T, 0 ≤ lam T) (hlam1 : ∀ T, lam T ≤ 1)
    (hLa : ∀ θ, ∀ T ∈ A0 θ, (L θ : ℝ) / a θ ≤ w * lam T)
    (hD : ∀ U : Finset (Finset V), ∑ θ, ν θ * (if U ⊆ D θ then 1 else 0) ≤
      w ^ U.card * (∏ T ∈ U, lam T + b))
    {ι : Type*} (I : Finset ι) (x : ι → Finset (Finset V) → ℕ) (th : ι → ℝ)
    {d s : ℕ} {Ws : Finset (Finset V)}
    (hsupp : ∀ i ∈ I, ∀ S, x i S ≠ 0 → S ⊆ Ws) (hd : 1 ≤ d)
    (hx : ∀ i ∈ I, ∀ S, d < S.card → x i S = 0)
    (hε : ε * ((Ws.card + 1 : ℕ) : ℝ) ^ d ≤ 1)
    (hbε : ∀ m ≤ d * s, (2 * w) ^ m * b ≤ ε ^ m) {γ : ℝ} (hγ : 0 < γ)
    (hth0 : ∀ i ∈ I, 0 ≤ th i)
    (hth : ∀ i ∈ I, 2 * γ * kappa (x i) (fun T => 2 * w * lam T) ≤ th i) :
    ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial)
        (fun ω => ∃ i ∈ I, th i < Xc (x i) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) ≤
      I.card * (2 * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s) := by
  have hP : ∀ θ, IsPMF (unifP (L θ) (A0 θ).card.factorial) :=
    fun θ => isPMF_unifP (Nat.factorial_pos _)
  have hB0 : 0 ≤ 2 * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s := by positivity
  calc ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial)
        (fun ω => ∃ i ∈ I, th i < Xc (x i) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω))
      ≤ ∑ θ, ν θ * ∑ i ∈ I, pProb (unifP (L θ) (A0 θ).card.factorial)
          (fun ω => th i < Xc (x i) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) :=
        sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (pProb_exists_le (hP θ) I _) (hν θ)
    _ = ∑ i ∈ I, ∑ θ, ν θ * pProb (unifP (L θ) (A0 θ).card.factorial)
          (fun ω => th i < Xc (x i) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) := by
        simp_rw [mul_sum]; rw [sum_comm]
    _ ≤ ∑ _i ∈ I, 2 * ((d * s : ℕ) : ℝ) ^ (d * s) / γ ^ s := sum_le_sum fun i hi => ?_
    _ = _ := by rw [sum_const, nsmul_eq_mul]
  by_cases hne : ∃ S, x i S ≠ 0
  · refine le_trans (sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left
      (pProb_mono (hP θ) fun ω hω => (hth i hi).trans hω.le) (hν θ)) ?_
    exact joint_tail ν hν D 𝔍 A0 L Good a ha hgood lam hw hb hε0 hlam0 hlam1 hLa hD
      (hsupp i hi) hd (hx i hi) hne hε hbε hγ
  · push_neg at hne
    have hX0 : ∀ R, Xc (x i) R = 0 := fun R => by unfold Xc; simp [hne]
    refine le_trans (le_of_eq ?_) hB0
    refine sum_eq_zero fun θ _ => ?_
    have h0 : pProb (unifP (L θ) (A0 θ).card.factorial)
        (fun ω => th i < Xc (x i) (D θ ∪ cStop (𝔍 θ) (A0 θ) (Good θ) ω)) = 0 := by
      refine le_antisymm (le_trans (pProb_mono (hP θ) (T := fun _ => False) fun ω hω => ?_)
        (le_of_eq (by unfold pProb pE; simp))) (pProb_nonneg (hP θ) _)
      rw [hX0] at hω
      linarith [hth0 i hi]
    rw [h0, mul_zero]

/-! ### Supports and sizes of the multisets -/

/-- All triangles of `K_N`. -/
def allTri (V : Type*) [Fintype V] [DecidableEq V] : Finset (Finset V) :=
  (univ : Finset V).powersetCard 3

variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}

theorem K1_supp {F' : Finset (Finset (Finset V))} {m : ℕ}
    (hF : ∀ 𝓢 ∈ F', 𝓢 ⊆ allTri V ∧ 𝓢.card ≤ m) {T T' : Finset V} {j c : ℕ}
    {S : Finset (Finset V)} (h : K1 U k F' T T' j c S ≠ 0) : S ⊆ allTri V ∧ S.card ≤ m := by
  unfold K1 at h
  obtain ⟨d, hd⟩ := card_ne_zero.1 h
  obtain ⟨hd1, _, hdS⟩ := mem_filter.1 hd
  have h1 := (mem_product.1 hd1).1
  rw [← hdS]
  exact ⟨sdiff_subset.trans (hF _ h1).1, (card_le_card sdiff_subset).trans (hF _ h1).2⟩

theorem K2_supp {m : ℕ} (hF : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢 ⊆ allTri V ∧ 𝓢.card ≤ m)
    {e T : Finset V} {S : Finset (Finset V)} (h : K2 U k g F e T S ≠ 0) :
    S ⊆ allTri V ∧ S.card ≤ m := by
  unfold K2 at h
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨d, hd⟩ := card_ne_zero.1 hj'
  obtain ⟨hd1, _, hdS⟩ := mem_filter.1 hd
  have h1 := (mem_product.1 hd1).2
  rw [← hdS]
  exact ⟨sdiff_subset.trans (hF j hj _ h1).1, (card_le_card sdiff_subset).trans (hF j hj _ h1).2⟩

theorem K3_supp {m : ℕ} (hF : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢 ⊆ allTri V ∧ 𝓢.card ≤ m)
    {T T' : Finset V} {S : Finset (Finset V)} (h : K3 U k g F T T' S ≠ 0) :
    S ⊆ allTri V ∧ S.card ≤ 2 * m := by
  unfold K3 at h
  obtain ⟨j, hj, hj'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨j', hj2, hj2'⟩ := exists_ne_zero_of_sum_ne_zero hj'
  obtain ⟨d, hd⟩ := card_ne_zero.1 hj2'
  obtain ⟨hd1, _, hdS⟩ := mem_filter.1 hd
  obtain ⟨h1, h2⟩ := mem_product.1 (mem_product.1 hd1).2
  rw [← hdS]
  refine ⟨sdiff_subset.trans (union_subset (hF j hj _ h1).1 (hF j' hj2 _ h2).1), ?_⟩
  have := card_union_le d.2.1 d.2.2
  have := (hF j hj _ h1).2
  have := (hF j' hj2 _ h2).2
  have := card_le_card (sdiff_subset (s := d.2.1 ∪ d.2.2) (t := {T, T', d.1}))
  omega

theorem K4_supp {m : ℕ} (hF : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢 ⊆ allTri V ∧ 𝓢.card ≤ m)
    {T : Finset V} {j c : ℕ} (hj : j ∈ Icc 4 g) {S : Finset (Finset V)}
    (h : K4 U k g F T j c S ≠ 0) : S ⊆ allTri V ∧ S.card ≤ 2 * m := by
  unfold K4 at h
  obtain ⟨j', hj2, hj2'⟩ := exists_ne_zero_of_sum_ne_zero h
  obtain ⟨d, hd⟩ := card_ne_zero.1 hj2'
  obtain ⟨hd1, _, hdS⟩ := mem_filter.1 hd
  obtain ⟨h1, h2⟩ := mem_product.1 (mem_product.1 hd1).2
  have hj2' : j' ∈ Icc 4 g := mem_Icc.2 ⟨by have := (mem_Icc.1 hj2).1; omega, (mem_Icc.1 hj2).2⟩
  rw [← hdS]
  refine ⟨sdiff_subset.trans (union_subset (hF j hj _ h1).1 (hF j' hj2' _ h2).1), ?_⟩
  have := card_union_le d.2.1 d.2.2
  have := (hF j hj _ h1).2
  have := (hF j' hj2' _ h2).2
  have := card_le_card (sdiff_subset (s := d.2.1 ∪ d.2.2) (t := insert T d.1))
  omega

/-- Configurations of well-spread families are sets of at most `g` triangles. -/
theorem wellSpread_tri {y z : ℝ} (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j)) :
    ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢 ⊆ allTri V ∧ 𝓢.card ≤ g := by
  intro j hj 𝓢 h𝓢
  obtain ⟨h4, hg⟩ := mem_Icc.1 hj
  obtain ⟨hc, htri, _⟩ := (hF j h4 hg).1 𝓢 h𝓢
  refine ⟨fun T hT => mem_powersetCard.2 ⟨subset_univ _, htri T hT⟩, by omega⟩

/-! ### The weights and the thresholds -/

/-- The weights of Definition 8.1: `λ_T = 1/|U_{lev T}|`. -/
noncomputable def lamU (U : ℕ → Finset V) (k : ℕ) (T : Finset V) : ℝ :=
  1 / ((U (lev U k T)).card : ℝ)

theorem lamU_nonneg (T : Finset V) : 0 ≤ lamU U k T := by unfold lamU; positivity

theorem lamU_le_one (T : Finset V) : lamU U k T ≤ 1 := by
  unfold lamU
  rcases Nat.eq_zero_or_pos (U (lev U k T)).card with h | h
  · rw [h]; simp
  · rw [div_le_one (by exact_mod_cast h)]; exact_mod_cast h

theorem two_w_lamU (w : ℝ) : (fun T => 2 * w * lamU U k T) = piLev U k (2 * w) := by
  funext T; unfold lamU piLev; ring

theorem lamU_of_sub {T : Finset V} (hT : T ⊆ U k) : lamU U k T = 1 / ((U k).card : ℝ) := by
  unfold lamU; rw [lev_eq_k hT]

/-- `2γ ·` the bound of Lemma 7.2(1) (weight `2w`), as a function of `m = j − c`. -/
noncomputable def th1 (g k : ℕ) (z w γ n : ℝ) (m : ℕ) : ℝ :=
  2 * γ * (2 ^ g * ((g : ℝ) + 1) ^ k * z * (2 * w) ^ g * n ^ m / n ^ 5)

/-- `2γ ·` the bound of Lemma 7.2(2). -/
noncomputable def th2 (g k : ℕ) (z w γ : ℝ) : ℝ :=
  2 * γ * ((g : ℝ) * 2 ^ g * ((g : ℝ) + 1) ^ k * z * (2 * w) ^ g)

/-- `2γ ·` the bound of Lemma 7.2(3). -/
noncomputable def th3 (g k : ℕ) (z w γ : ℝ) : ℝ :=
  2 * γ * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * (2 * w) ^ (2 * g))

/-- `2γ ·` the bound of Lemma 7.2(4), as a function of `m = j − c`. -/
noncomputable def th4 (g k : ℕ) (z w γ n : ℝ) (m : ℕ) : ℝ :=
  2 * γ * ((g : ℝ) * 2 ^ (6 * g + 4) * ((g : ℝ) + 1) ^ (2 * k) * z ^ 2 * (2 * w) ^ (2 * g) *
    n ^ m / n ^ 3)

/-- From `κ n^{c+r} ≤ K n^j` to `κ ≤ K' n^{j−c}/n^r`. -/
theorem kappa_pow_le {κ K K' n : ℝ} {c j r : ℕ} (hn : 1 ≤ n) (hcj : c ≤ j) (hK : K ≤ K')
    (h : κ * n ^ (c + r) ≤ K * n ^ j) : κ ≤ K' * n ^ (j - c) / n ^ r := by
  have hn0 : 0 < n := by linarith
  have hnc : 0 < n ^ c := pow_pos hn0 c
  have hnr : 0 < n ^ r := pow_pos hn0 r
  have e1 : n ^ j = n ^ (j - c) * n ^ c := by rw [← pow_add, Nat.sub_add_cancel hcj]
  rw [le_div_iff₀ hnr]
  have h2 : κ * n ^ r * n ^ c ≤ K * n ^ (j - c) * n ^ c := by
    calc κ * n ^ r * n ^ c = κ * n ^ (c + r) := by rw [pow_add]; ring
      _ ≤ K * n ^ j := h
      _ = _ := by rw [e1]; ring
  have h3 := le_of_mul_le_mul_right h2 hnc
  have h4 : K * n ^ (j - c) ≤ K' * n ^ (j - c) :=
    mul_le_mul_of_nonneg_right hK (pow_nonneg hn0.le _)
  linarith

variable {y z : ℝ}

theorem kappa_K1_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w γ : ℝ} (hw : 1 ≤ 2 * w)
    (hγ : 0 < γ) (hz : 0 ≤ z) (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    {T T' : Finset V} (hTT : T ≠ T') {j c : ℕ} (hj : j ∈ Icc 4 g) (hc : c + 5 ≤ j) :
    2 * γ * kappa (K1 U k (F j) T T' j c) (fun T => 2 * w * lamU U k T) ≤
      th1 g k z w γ (U k).card (j - c) := by
  obtain ⟨h4, hg⟩ := mem_Icc.1 hj
  rw [two_w_lamU]
  have h := lemma_7_2_one hU hn hw hz (hF j h4 hg) hg hc hTT
  have hK : 2 ^ j * ((j : ℝ) + 1) ^ k * z * (2 * w) ^ g ≤
      2 ^ g * ((g : ℝ) + 1) ^ k * z * (2 * w) ^ g := by
    have h1 : (2 : ℝ) ^ j ≤ 2 ^ g := pow_le_pow_right₀ (by norm_num) hg
    have h2 : ((j : ℝ) + 1) ^ k ≤ ((g : ℝ) + 1) ^ k :=
      pow_le_pow_left₀ (by positivity) (by exact_mod_cast (by omega : j + 1 ≤ g + 1)) k
    have h3 : (0 : ℝ) ≤ (2 * w) ^ g := pow_nonneg (by linarith) _
    have h12 := mul_le_mul h1 h2 (by positivity) (by positivity)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h12 hz) h3
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have := kappa_pow_le hn1 (by omega : c ≤ j) hK h
  unfold th1
  have hγ2 : (0 : ℝ) ≤ 2 * γ := by linarith
  exact mul_le_mul_of_nonneg_left this hγ2

theorem kappa_K2_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w γ : ℝ} (hw : 1 ≤ 2 * w)
    (hγ : 0 < γ) (hz : 0 ≤ z) (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    {e T : Finset V} (he : e.card = 2) (heT : ¬ e ⊆ T) :
    2 * γ * kappa (K2 U k g F e T) (fun T => 2 * w * lamU U k T) ≤ th2 g k z w γ := by
  rw [two_w_lamU]
  have h := lemma_7_2_two hU hn hw hz hF he heT
  unfold th2
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem kappa_K3_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w γ : ℝ} (hw : 1 ≤ 2 * w)
    (hγ : 0 < γ) (hz : 1 ≤ z) (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    (T T' : Finset V) :
    2 * γ * kappa (K3 U k g F T T') (fun T => 2 * w * lamU U k T) ≤ th3 g k z w γ := by
  rw [two_w_lamU]
  have h := lemma_7_2_three hU hn hw hz hF T T'
  unfold th3
  exact mul_le_mul_of_nonneg_left h (by linarith)

theorem kappa_K4_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w γ : ℝ} (hw : 1 ≤ 2 * w)
    (hγ : 0 < γ) (hz : 1 ≤ z) (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j y z (F j))
    (T : Finset V) {j c : ℕ} (hj : j ∈ Icc 4 g) (hc : c + 4 ≤ j) :
    2 * γ * kappa (K4 U k g F T j c) (fun T => 2 * w * lamU U k T) ≤
      th4 g k z w γ (U k).card (j - c) := by
  obtain ⟨_, hg⟩ := mem_Icc.1 hj
  rw [two_w_lamU]
  have h := lemma_7_2_four hU hn hw hz hF T hc hg
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have := kappa_pow_le hn1 (by omega : c ≤ j) le_rfl h
  unfold th4
  exact mul_le_mul_of_nonneg_left this (by linarith)

/-! ### The good event and its consequences -/

variable {Jf : ℕ → Finset (Finset (Finset V))}

/-- The good event of Lemma 8.6: on trajectory, `t < τ_cut`, and the process alive so far
(`|E(t)| = |E(0)| − 3t`). -/
def Good86 (Jf : ℕ → Finset (Finset (Finset V))) (E0 : Finset (Finset V)) (g B : ℕ)
    (E0r A0r eps : ℝ) (J : ℕ → ℝ) (L t : ℕ) (S : PState V) : Prop :=
  OnTraj Jf E0 g B E0r A0r eps J t S ∧ t < L ∧ ((uncov E0 S).card : ℝ) = E0r - 3 * t

theorem arith_cardA {Acard u f e E0 A0 P r Pm rl : ℝ} (hb : u * f - u * e ≤ 3 * Acard)
    (h2e : 2 * e ≤ f) (hu : u = E0 * P) (hf : f = 3 * (A0 / E0) * P ^ 2 * r) (hE : 0 < E0)
    (hA : 0 < A0) (hPm : 0 < Pm) (hPP : Pm ≤ P) (hrl : rl ≤ r) (hrl0 : 0 < rl) :
    A0 * Pm ^ 3 * rl / 2 ≤ Acard := by
  have hP : 0 < P := lt_of_lt_of_le hPm hPP
  have hu0 : 0 ≤ u := by rw [hu]; positivity
  have hue : u * e ≤ u * f / 2 := by
    rw [show u * f / 2 = u * (f / 2) by ring]
    exact mul_le_mul_of_nonneg_left (by linarith) hu0
  have hE' : E0 ≠ 0 := ne_of_gt hE
  have key : u * f = 3 * (A0 * P ^ 3 * r) := by
    rw [hu, hf]; field_simp <;> ring
  have hP3 : Pm ^ 3 ≤ P ^ 3 := pow_le_pow_left₀ hPm.le hPP 3
  have h1 : A0 * Pm ^ 3 * rl ≤ A0 * P ^ 3 * r :=
    mul_le_mul (mul_le_mul_of_nonneg_left hP3 hA.le) hrl hrl0.le (by positivity)
  linarith

/-- **`|𝒜(t)| ≥ p_min³ e^{−g²C} |𝒜(0)|/2`** at a good state. -/
theorem card_A_ge {E0 : Finset (Finset V)} {g B : ℕ} {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ}
    (hp : DriftParams g B E0r A0r C eps Pmin Wn J) (hE0 : ∀ e ∈ E0, e.card = 2)
    {S : PState V} (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (htr : OnTraj Jf E0 g B E0r A0r eps J t S)
    (hU : ((uncov E0 S).card : ℝ) = E0r - 3 * t) :
    A0r * Pmin ^ 3 * rlow g C / 2 ≤ S.A.card := by
  have hb := three_a_bound E0 S hE0 hA3 (tEdges_subset_uncov hI hAE) htr.1
  have h2e := two_eedge_le hp htE hPP
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hE := hp.hE
  refine arith_cardA (u := ((uncov E0 S).card : ℝ)) (f := fedge g E0r A0r J t)
    (e := eedge B eps E0r t) (E0 := E0r) (P := pt E0r t) (r := Real.exp (-rho g A0r J t))
    ?_ h2e ?_ (fedge_eq _) hp.hE hp.hA hp.hPm hPP
    (exp_neg_rho_ge hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 (by linarith)) (Real.exp_pos _)
  · have := (abs_le.1 hb).1
    linarith
  · have hE' : E0r ≠ 0 := ne_of_gt hp.hE
    rw [hU]; unfold pt; field_simp <;> ring

/-- **The threat counts at a good state**: `|𝒯_T| ≤ 3(K_thr + (g+7)/2)|𝒜(0)|/|E(0)|`. -/
theorem threats_le_Thr {E0 : Finset (Finset V)} {g B : ℕ} {E0r A0r C eps Pmin Wn : ℝ}
    {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    {S : PState V} (hI : Inv ((Icc 4 g).biUnion Jf) S) (hA3 : ∀ T ∈ S.A, T.card = 3)
    (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0) {t : ℕ} (htE : 3 * ((t : ℝ) + 1) < E0r)
    (hPP : Pmin ≤ pt E0r t) (htr : OnTraj Jf E0 g B E0r A0r eps J t S)
    (hCA : CrudeA Jf g E0r A0r C eps Wn S) {T : Finset V} (hT : T ∈ S.A) :
    ((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) ≤
      3 * (Kthr g C + ((g : ℝ) + 7) / 2) * (A0r / E0r) := by
  have hA2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCAd : CADisj S := cADisj_of_inv hI hA2
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have ht3 : 3 * (t : ℝ) < E0r := by linarith
  have hee := eedge_ge (B := B) (eps := eps) hp.hE ht0 ht3 (by linarith [hp.heps])
  have he1 : 1 ≤ eedge B eps E0r t := le_trans hp.heps hee
  have hY : ∀ j ∈ Icc 4 g, |((XT (Jf j) S T (j - 4)).card : ℝ) - fjc g E0r A0r J j (j - 4) t| ≤
      ejc B eps E0r A0r j (j - 4) t := fun j hj =>
    htr.2 T hT j hj (j - 4) (by have := (mem_Icc.1 hj).1; omega)
  have hZ := (hCA.1 T hT).trans hee
  have tt := threat_traj Jf E0 hI hCAd hA3 hAE hsize htr.1 hT hY hZ he1
  have hft := fthreat_le hp.hE hp.hA hp.hC hp.hJ0 hp.hJ ht0 ht3
  have h2e := two_eedge_le hp htE hPP
  have hf : fedge g E0r A0r J t ≤ 3 * (A0r / E0r) := by
    rw [fedge_eq]
    have hP0 := pt_nonneg hp.hE ht3.le
    have hP1 := pt_le_one hp.hE ht0
    have hx := exp_neg_rho_le (g := g) hp.hA hp.hJ0 ht0
    have hx0 := Real.exp_pos (-rho g A0r J t)
    have hP2 : pt E0r t ^ 2 ≤ 1 := pow_le_one₀ hP0 hP1
    have hAE' : 0 ≤ 3 * (A0r / E0r) := by have := hp.hA; have := hp.hE; positivity
    calc 3 * (A0r / E0r) * pt E0r t ^ 2 * Real.exp (-rho g A0r J t)
        ≤ 3 * (A0r / E0r) * 1 * 1 :=
          mul_le_mul (mul_le_mul_of_nonneg_left hP2 hAE') hx hx0.le (by positivity)
      _ = 3 * (A0r / E0r) := by ring
  have hK := Kthr_ge (g := g) hp.hC
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hfe0 := fedge_nonneg (g := g) (J := J) hp.hE hp.hA t
  have hKt : fthreat g E0r A0r J t ≤ Kthr g C * fedge g E0r A0r J t := by
    unfold Kthr; exact hft
  have hupper := (abs_le.1 tt).2
  have hsum : Kthr g C * fedge g E0r A0r J t + ((g : ℝ) + 7) * eedge B eps E0r t ≤
      (Kthr g C + ((g : ℝ) + 7) / 2) * fedge g E0r A0r J t := by
    have := mul_le_mul_of_nonneg_left h2e (show (0 : ℝ) ≤ (g : ℝ) + 7 by linarith)
    linarith
  have hfin : (Kthr g C + ((g : ℝ) + 7) / 2) * fedge g E0r A0r J t ≤
      (Kthr g C + ((g : ℝ) + 7) / 2) * (3 * (A0r / E0r)) :=
    mul_le_mul_of_nonneg_left hf (by linarith)
  linarith

/-- **Good up to `t`** follows from the trajectories up to `t` (before `τ_cut`). -/
theorem good86_of_traj (E0 A0 : Finset (Finset V)) {g B L M : ℕ}
    {E0r A0r C eps Pmin Wn : ℝ} {J : ℕ → ℝ} (hp : DriftParams g B E0r A0r C eps Pmin Wn J)
    (hE0r : E0r = E0.card) (hA03 : ∀ T ∈ A0, T.card = 3) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    (hLt : ∀ t < L, 3 * ((t : ℝ) + 1) < E0r ∧ Pmin ≤ pt E0r t)
    (ω : Fin L → Fin M) {t : ℕ} (ht : t < L)
    (hon : ∀ i ≤ t, OnTraj Jf E0 g B E0r A0r eps J i (run ((Icc 4 g).biUnion Jf) A0 i ω)) :
    ∀ i ≤ t, Good86 Jf E0 g B E0r A0r eps J L i (run ((Icc 4 g).biUnion Jf) A0 i ω) := by
  set 𝔍 := (Icc 4 g).biUnion Jf
  have hJ2 : ∀ 𝓔 ∈ 𝔍, 2 ≤ 𝓔.card := by
    intro 𝓔 h
    obtain ⟨j, hj, hE⟩ := mem_biUnion.1 h
    rw [hsize j hj 𝓔 hE]; have := (mem_Icc.1 hj).1; omega
  have hcnt : ∀ i ≤ t, ((uncov E0 (run 𝔍 A0 i ω)).card : ℝ) = E0r - 3 * i := by
    intro i
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      intro hi
      have halive : AliveTo 𝔍 A0 ω i := ⟨by omega, fun s hs => by
        have hsL : s < L := by omega
        have hU := ih s hs (by omega)
        obtain ⟨h5, h6⟩ := hLt s hsL
        have hpos : 0 < (uncov E0 (run 𝔍 A0 s ω)).card := by
          have : (0 : ℝ) < (uncov E0 (run 𝔍 A0 s ω)).card := by rw [hU]; linarith
          exact_mod_cast this
        obtain ⟨e, he⟩ := card_pos.1 hpos
        exact card_A_pos_of_onTraj Jf E0 hp h5 h6 (hon s (by omega)) he⟩
      have hc := card_uncov_run 𝔍 A0 E0 hA03 hA0E hJ2 ω i halive
      rw [hE0r]
      have : (((uncov E0 (run 𝔍 A0 i ω)).card + 3 * i : ℕ) : ℝ) = (E0.card : ℝ) := by
        rw [hc]
      push_cast at this
      linarith
  exact fun i hi => ⟨hon i hi, by omega, hcnt i hi⟩

end KSSS.Crude
