/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegCoupleB

/-!
# Lemma 4.2(3): the coupling with `G^{(k)}(n, p)`

Let `γ` be a random `k`-graph in which every `k`-set `S` is present independently with
probability `p̂_S` (`bernLaw ph`), where `p̂_S ≥ 2 · 2^k Δ(G)/C(n, k−1)` for every `S ∉ H` (sets
of `H` are never added, so their probabilities are arbitrary). Given `γ`, the kernel `kern γ`
samples

* for every `k`-set `S`, the vector `(b_r(S))_{r < nR}` of non-adaptive coins: if `S ∈ H`
  from its unconditional law `Qv` (independent coins of probabilities `q̄_r`); otherwise from
  the conditional law `condK` given `γ(S)` (if `γ(S) = false` all coins are `false`), so that
  averaged over `γ` the coins are exactly independent with probabilities `q̄_r` (`mixS`);
* the adaptive coins `c_r` round by round (the kernel `Seq.kw` of `SeqProb.lean`).

The output `G' = (A_final ∖ G) ∩ γ` (`Gp`) is contained in `γ` by definition, and on the
support of the kernel `G' = A_final ∖ G` (`gp_eq`). **`reg_coupled`**: the kernel is a probability
kernel, `G'` is a `k`-graph disjoint from `H` contained in `γ`, and the probability that
(1) `Δ(G ∪ G') ≤ 9Δ(G)` or (2) all degrees of `G ∪ G'` within `(log n)²` fails is at most
`nR · 3n e^{−(log n)²/342}`.
-/

@[expose] public section

namespace KSSS.RegC

open Finset Pseudorandom KSSS.RegT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The law of the non-adaptive coin vector of one `k`-set. -/
noncomputable def Qv (V : Type*) [Fintype V] (j F₀ : ℕ) : (Fin (nR F₀) → Bool) → ℝ :=
  pw (bernLaw (fun r : Fin (nR F₀) => qb V j F₀ r))

/-- The law of the coin vector of the `k`-set `S` given `γ(S) = g`. -/
noncomputable def KS (H : Finset (Finset V)) (j F₀ : ℕ) (ph : KSet V (j + 2) → ℝ)
    (S : KSet V (j + 2)) (g : Bool) (x : Fin (nR F₀) → Bool) : ℝ :=
  if S.1 ∈ H then Qv V j F₀ x else condK (Qv V j F₀) (fun _ => false) (ph S) g x

/-- The outcome space of the kernel: coin vectors and adaptive coins. -/
abbrev Om (V : Type*) [Fintype V] [DecidableEq V] (j F₀ : ℕ) :=
  (KSet V (j + 2) → Fin (nR F₀) → Bool) × (Fin (nR F₀) → KSet V (j + 2) → Bool)

/-- The non-adaptive coins of the rounds. -/
def ecoins {j F₀ : ℕ} (ω : Om V j F₀) : Fin (nR F₀) → KSet V (j + 2) → Bool :=
  fun r S => ω.1 S r

/-- The final state. -/
noncomputable def fin (G H : Finset (Finset V)) (j : ℕ) (ω : Om V j (F0 G)) : RS V :=
  Seq.st (G, true) (upd G H j (F0 G)) (ecoins ω) ω.2 (nR (F0 G))

/-- **The coupling kernel** given `γ`. -/
noncomputable def kern (G H : Finset (Finset V)) (j : ℕ) (ph : KSet V (j + 2) → ℝ)
    (γ : KSet V (j + 2) → Bool) (ω : Om V j (F0 G)) : ℝ :=
  (∏ S, KS H j (F0 G) ph S (γ S) (ω.1 S)) *
    Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) (ecoins ω) ω.2

/-- The random `k`-graph `G'`. -/
noncomputable def Gp (G H : Finset (Finset V)) (j : ℕ) (γ : KSet V (j + 2) → Bool)
    (ω : Om V j (F0 G)) : Finset (Finset V) :=
  ((fin G H j ω).1 \ G) ∩ samp γ

theorem one_sub_prod_le {ι : Type*} (s : Finset ι) (q : ι → ℝ) (h : ∀ i, 0 ≤ q i ∧ q i ≤ 1) :
    1 - ∏ i ∈ s, (1 - q i) ≤ ∑ i ∈ s, q i := by
  classical
  refine Finset.induction_on s (by simp) ?_
  intro a s ha ih
  rw [prod_insert ha, sum_insert ha]
  have hP0 : 0 ≤ ∏ i ∈ s, (1 - q i) := prod_nonneg fun i _ => by linarith [(h i).2]
  have hP1 : ∏ i ∈ s, (1 - q i) ≤ 1 :=
    prod_le_one₀ (fun i _ => by linarith [(h i).2]) (fun i _ => by linarith [(h i).1])
  nlinarith [(h a).1, (h a).2]

theorem F0_bound {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) :
    (F0 G : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
  have hne : (univ : Finset V).Nonempty := Finset.card_pos.1 (by
    rw [card_univ]; have := le_n_aux hn; omega)
  obtain ⟨u, -, hu⟩ := exists_mem_eq_sup (univ : Finset V) hne (hdeg G)
  rw [F0, hu]
  exact le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_mono hGH u) (by positivity))
    (hHdeg u)

theorem qb_le {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V) (F₀ r : ℕ) :
    qb V j F₀ r ≤ 2 ^ (j + 2) * (F₀ : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) := by
  unfold qb
  have hc := choose_pos' hn
  have : (Fr F₀ r : ℝ) ≤ F₀ := by exact_mod_cast Fr_le F₀ r
  gcongr

theorem qb_le_one {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (r : ℕ) : qb V j (F0 G) r ≤ 1 := by
  refine (qb_le hn _ r).trans ?_
  have hc := choose_pos' hn
  have hb := F0_bound hn hGH hHdeg
  have hle : ((Fintype.card V - 1).choose (j + 1) : ℝ) ≤ ((Fintype.card V).choose (j + 1) : ℝ) := by
    exact_mod_cast Nat.choose_le_choose _ (Nat.sub_le _ _)
  rw [div_le_one hc]
  have : (0 : ℝ) ≤ F0 G := Nat.cast_nonneg _
  have h2 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
  nlinarith

theorem sum_qb_le {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V) (F₀ : ℕ) :
    ∑ r : Fin (nR F₀), qb V j F₀ r ≤
      2 * 2 ^ (j + 2) * (F₀ : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) := by
  rw [Fin.sum_univ_eq_sum_range (fun r => qb V j F₀ r)]
  unfold qb
  rw [← sum_div, ← mul_sum]
  have hc := choose_pos' hn
  refine div_le_div_of_nonneg_right ?_ hc.le
  have hs : ∑ r ∈ range (nR F₀), (Fr F₀ r : ℝ) ≤ 2 * F₀ := by
    calc ∑ r ∈ range (nR F₀), (Fr F₀ r : ℝ)
        ≤ ∑ r ∈ range (nR F₀), (F₀ : ℝ) * (1 / 2) ^ r := by
          refine sum_le_sum fun r _ => ?_
          have h1 : ((F₀ / 2 ^ r : ℕ) : ℝ) ≤ (F₀ : ℝ) / ((2 ^ r : ℕ) : ℝ) := Nat.cast_div_le
          rw [Nat.cast_pow, Nat.cast_ofNat] at h1
          rw [one_div_pow, mul_one_div]
          exact h1
      _ = (F₀ : ℝ) * ∑ r ∈ range (nR F₀), (1 / 2 : ℝ) ^ r := (mul_sum _ _ _).symm
      _ ≤ (F₀ : ℝ) * 2 := mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (Nat.cast_nonneg _)
      _ = 2 * F₀ := by ring
  have h2 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
  nlinarith

theorem isPMF_Qv {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) :
    IsPMF (bernLaw (fun r : Fin (nR (F0 G)) => qb V j (F0 G) r)) :=
  isPMF_bernLaw fun r => ⟨qb_nonneg _ _ _, qb_le_one hn hGH hHdeg _⟩

theorem one_sub_Qv_le {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) :
    1 - Qv V j (F0 G) (fun _ => false) ≤
      2 * 2 ^ (j + 2) * (F0 G : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) := by
  have h : Qv V j (F0 G) (fun _ => false) = ∏ r : Fin (nR (F0 G)), (1 - qb V j (F0 G) r) := by
    simp [Qv, pw, bernLaw]
  rw [h]
  exact (one_sub_prod_le _ _ fun r => ⟨qb_nonneg _ _ _, qb_le_one hn hGH hHdeg _⟩).trans
    (sum_qb_le hn _)

section Kernel

variable {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
  {G H : Finset (Finset V)} (hGH : G ⊆ H)
  (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
  {ph : KSet V (j + 2) → ℝ} (hph : ∀ S, 0 ≤ ph S ∧ ph S ≤ 1)
  (hp : ∀ S : KSet V (j + 2), S.1 ∉ H →
    2 * 2 ^ (j + 2) * (F0 G : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) ≤ ph S)
include hn hGH hHdeg hph hp

theorem KS_nonneg (S : KSet V (j + 2)) (g : Bool) (x : Fin (nR (F0 G)) → Bool) :
    0 ≤ KS H j (F0 G) ph S g x := by
  have hQ := isPMF_Qv hn hGH hHdeg
  unfold KS
  split_ifs with hS
  · exact pw_nonneg hQ x
  · exact condK_nonneg (fun x => pw_nonneg hQ x)
      ((one_sub_Qv_le hn hGH hHdeg).trans (hp S hS)) (hph S).1 g x

theorem KS_sum (S : KSet V (j + 2)) (g : Bool) : ∑ x, KS H j (F0 G) ph S g x = 1 := by
  have hQ := isPMF_Qv hn hGH hHdeg
  unfold KS
  split_ifs with hS
  · exact sum_pw hQ
  · exact condK_sum (sum_pw hQ) g

theorem mixS (S : KSet V (j + 2)) (x : Fin (nR (F0 G)) → Bool) :
    ∑ g, bernLaw ph S g * KS H j (F0 G) ph S g x = Qv V j (F0 G) x := by
  have hQ := isPMF_Qv hn hGH hHdeg
  rw [Fintype.sum_bool]
  simp only [bernLaw, if_true, Bool.false_eq_true, if_false]
  unfold KS
  split_ifs with hS
  · ring
  · have := mix_condK (Q := Qv V j (F0 G)) (fun x => pw_nonneg hQ x) (sum_pw hQ)
      ((one_sub_Qv_le hn hGH hHdeg).trans (hp S hS)) x
    linarith

theorem kern_nonneg (γ : KSet V (j + 2) → Bool) (ω : Om V j (F0 G)) :
    0 ≤ kern G H j ph γ ω :=
  mul_nonneg (prod_nonneg fun S _ => KS_nonneg hn hGH hHdeg hph hp S _ _)
    (Seq.kw_nonneg (fun r s x => Lc_nonneg j _ r s x) _ _ _ _)

theorem kern_sum (γ : KSet V (j + 2) → Bool) : ∑ ω, kern G H j ph γ ω = 1 := by
  unfold kern
  rw [Fintype.sum_prod_type]
  have h1 : ∀ bv : KSet V (j + 2) → Fin (nR (F0 G)) → Bool,
      ∑ c : Fin (nR (F0 G)) → KSet V (j + 2) → Bool,
        (∏ S, KS H j (F0 G) ph S (γ S) (bv S)) *
          Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) (fun r S => bv S r) c =
        ∏ S, KS H j (F0 G) ph S (γ S) (bv S) := by
    intro bv
    rw [← mul_sum, Seq.sum_kw _ (Lc j (F0 G)) (G, true) (upd G H j (F0 G))
      (fun r s => Lc_sum j _ r s), mul_one]
  refine (Fintype.sum_congr _ _ fun bv => h1 bv).trans ?_
  rw [← Fintype.prod_sum (fun S x => KS H j (F0 G) ph S (γ S) x)]
  exact prod_eq_one fun S _ => KS_sum hn hGH hHdeg hph hp S _

end Kernel

/-- On the support of the kernel, every added set is in `γ`. -/
theorem mem_samp_of_kern {j : ℕ} {G H : Finset (Finset V)} {ph : KSet V (j + 2) → ℝ}
    {γ : KSet V (j + 2) → Bool} {ω : Om V j (F0 G)} (hk : kern G H j ph γ ω ≠ 0) :
    (fin G H j ω).1 \ G ⊆ samp γ := by
  have hJ := Seq.st_always' (G, true) (upd G H j (F0 G)) (Jalw G H j (nR (F0 G)) (ecoins ω))
    ⟨subset_rfl, by simp⟩ (ecoins ω) ω.2
    (fun r hr s hs => always_step G H j (F0 G) _ (ecoins ω) r hr s _ hs) (nR (F0 G))
  intro S hS
  obtain ⟨-, hS'⟩ := hJ
  obtain ⟨-, hSH, hmem, r, hr⟩ := hS' S hS
  have hprod : (∏ S, KS H j (F0 G) ph S (γ S) (ω.1 S)) ≠ 0 := left_ne_zero_of_mul hk
  have hK := (prod_ne_zero_iff.1 hprod) ⟨S, hmem⟩ (mem_univ _)
  have hγ : γ ⟨S, hmem⟩ = true := by
    by_contra hf
    simp only [Bool.not_eq_true] at hf
    unfold KS at hK
    rw [if_neg hSH, hf] at hK
    have := condK_false_ne _ hK
    have h2 : ω.1 ⟨S, hmem⟩ r = false := by rw [this]
    simp only [ecoins] at hr
    rw [h2] at hr
    exact Bool.false_ne_true hr
  simp only [samp, mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype]
  exact ⟨⟨S, hmem⟩, hγ, rfl⟩

theorem gp_eq {j : ℕ} {G H : Finset (Finset V)} {ph : KSet V (j + 2) → ℝ}
    {γ : KSet V (j + 2) → Bool} {ω : Om V j (F0 G)} (hk : kern G H j ph γ ω ≠ 0) :
    Gp G H j γ ω = (fin G H j ω).1 \ G :=
  inter_eq_left.2 (mem_samp_of_kern hk)

theorem fin_struct {j : ℕ} (G H : Finset (Finset V)) (ω : Om V j (F0 G)) :
    G ⊆ (fin G H j ω).1 ∧ ∀ S ∈ (fin G H j ω).1 \ G, S.card = j + 2 ∧ S ∉ H := by
  have hJ := Seq.st_always' (G, true) (upd G H j (F0 G)) (Jalw G H j (nR (F0 G)) (ecoins ω))
    ⟨subset_rfl, by simp⟩ (ecoins ω) ω.2
    (fun r hr s hs => always_step G H j (F0 G) _ (ecoins ω) r hr s _ hs) (nR (F0 G))
  exact ⟨hJ.1, fun S hS => ⟨(hJ.2 S hS).1, (hJ.2 S hS).2.1⟩⟩

/-- Along a run without bad rounds the final hypergraph satisfies (1)–(2). -/
theorem fin_done {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H) (ω : Om V j (F0 G))
    (hω : ∀ r : Fin (nR (F0 G)), ¬ bad G H j (F0 G) r
      (Seq.st (G, true) (upd G H j (F0 G)) (ecoins ω) ω.2 r) (ecoins ω r) (ω.2 r)) :
    Done G (F0 G) (fin G H j ω).1 := by
  have hJ := Seq.st_inv (G, true) (upd G H j (F0 G)) (bad G H j (F0 G)) (Jinv G H j (F0 G))
    (Jinv_zero G H hGH j) (fun r s y x hJ hb => inv_step hn r s y x hJ hb) (ecoins ω) ω.2 hω
    (nR (F0 G)) le_rfl
  obtain ⟨-, hJ⟩ := hJ
  rcases hJ with hI | ⟨hD, -⟩
  · rw [Fr_nR] at hI
    refine ⟨fun u v => ?_, fun v => ?_⟩
    · have : (hdeg (fin G H j ω).1 u : ℝ) ≤ hdeg (fin G H j ω).1 v := by
        exact_mod_cast (hI.2.2.2.1 u v)
      have := sq_nonneg (Real.log (Fintype.card V))
      linarith
    · have h := hI.2.2.2.2.1 v
      change hdeg (fin G H j ω).1 v + 8 * 0 ≤ hdeg G v + 8 * F0 G at h
      omega
  · exact hD

open Classical in
/-- **Lemma 4.2(3), coupled form** (general target probabilities `p̂_S`). -/
theorem reg_coupled {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    (G H : Finset (Finset V)) (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (ph : KSet V (j + 2) → ℝ) (hph : ∀ S, 0 ≤ ph S ∧ ph S ≤ 1)
    (hp : ∀ S : KSet V (j + 2), S.1 ∉ H →
      2 * 2 ^ (j + 2) * (F0 G : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ) ≤ ph S) :
    (∀ γ ω, 0 ≤ kern G H j ph γ ω) ∧ (∀ γ, ∑ ω, kern G H j ph γ ω = 1) ∧
    (∀ γ ω, (∀ e ∈ Gp G H j γ ω, e.card = j + 2) ∧ Disjoint (Gp G H j γ ω) H ∧
      Gp G H j γ ω ⊆ samp γ) ∧
    ∑ γ, pw (bernLaw ph) γ * ∑ ω, kern G H j ph γ ω *
      (if (∀ v, hdeg (G ∪ Gp G H j γ ω) v ≤ 9 * F0 G) ∧
          ∀ u v, (hdeg (G ∪ Gp G H j γ ω) u : ℝ) ≤ hdeg (G ∪ Gp G H j γ ω) v +
            Real.log (Fintype.card V) ^ 2 then 0 else 1) ≤
      nR (F0 G) * (3 * Fintype.card V * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342))) := by
  refine ⟨kern_nonneg hn hGH hHdeg hph hp, kern_sum hn hGH hHdeg hph hp, fun γ ω => ?_, ?_⟩
  · refine ⟨fun e he => ((fin_struct G H ω).2 e (mem_inter.1 he).1).1, ?_, inter_subset_right⟩
    rw [disjoint_left]
    intro e he heH
    exact ((fin_struct G H ω).2 e (mem_inter.1 he).1).2 heH
  set T := nR (F0 G)
  set ε : ℝ := 3 * Fintype.card V * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342))
  set E : Om V j (F0 G) → Prop := fun ω => ∃ r : Fin T, bad G H j (F0 G) r
    (Seq.st (G, true) (upd G H j (F0 G)) (ecoins ω) ω.2 r) (ecoins ω r) (ω.2 r)
  have hQ := isPMF_Qv hn hGH hHdeg
  have hbern : IsPMF (bernLaw ph) := isPMF_bernLaw hph
  -- step A: pointwise domination by the bad event
  have hA : ∀ γ ω, kern G H j ph γ ω *
      (if (∀ v, hdeg (G ∪ Gp G H j γ ω) v ≤ 9 * F0 G) ∧
          ∀ u v, (hdeg (G ∪ Gp G H j γ ω) u : ℝ) ≤ hdeg (G ∪ Gp G H j γ ω) v +
            Real.log (Fintype.card V) ^ 2 then 0 else 1) ≤
      kern G H j ph γ ω * (if E ω then 1 else 0) := by
    intro γ ω
    have hk0 := kern_nonneg hn hGH hHdeg hph hp γ ω
    by_cases hk : kern G H j ph γ ω = 0
    · rw [hk, zero_mul, zero_mul]
    by_cases hE : E ω
    · rw [if_pos hE, mul_one]
      refine mul_le_of_le_one_right hk0 ?_
      split_ifs <;> norm_num
    · have hD := fin_done hn hGH ω (fun r hr => hE ⟨r, hr⟩)
      have hU : G ∪ Gp G H j γ ω = (fin G H j ω).1 := by
        rw [gp_eq hk]; exact union_sdiff_of_subset (fin_struct G H ω).1
      rw [if_pos, if_neg hE]
      rw [hU]
      refine ⟨fun v => ?_, hD.1⟩
      have h1 := hD.2 v
      have h2 : hdeg G v ≤ F0 G := le_sup (f := hdeg G) (mem_univ v)
      omega
  -- step B: average over `γ`
  have hB : ∀ ω : Om V j (F0 G), ∑ γ, pw (bernLaw ph) γ * (∏ S, KS H j (F0 G) ph S (γ S) (ω.1 S)) =
      ∏ S, Qv V j (F0 G) (ω.1 S) := by
    intro ω
    unfold pw
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun S g => bernLaw ph S g * KS H j (F0 G) ph S g (ω.1 S))]
    exact prod_congr rfl fun S _ => mixS hn hGH hHdeg hph hp S _
  -- step C: the coin vectors are the coins of the rounds
  have hC : ∀ bv : KSet V (j + 2) → Fin T → Bool, ∏ S, Qv V j (F0 G) (bv S) =
      ∏ r : Fin T, Pb V j (F0 G) r (fun S => bv S r) := by
    intro bv
    unfold Qv Pb pw
    exact prod_comm
  calc ∑ γ, pw (bernLaw ph) γ * ∑ ω, kern G H j ph γ ω *
        (if (∀ v, hdeg (G ∪ Gp G H j γ ω) v ≤ 9 * F0 G) ∧
          ∀ u v, (hdeg (G ∪ Gp G H j γ ω) u : ℝ) ≤ hdeg (G ∪ Gp G H j γ ω) v +
            Real.log (Fintype.card V) ^ 2 then 0 else 1)
      ≤ ∑ γ, pw (bernLaw ph) γ * ∑ ω, kern G H j ph γ ω * (if E ω then 1 else 0) :=
        sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => hA γ ω)
          (pw_nonneg hbern γ)
    _ = ∑ ω : Om V j (F0 G), (∑ γ, pw (bernLaw ph) γ * (∏ S, KS H j (F0 G) ph S (γ S) (ω.1 S))) *
          (Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) (ecoins ω) ω.2 *
            (if E ω then 1 else 0)) := by
        simp_rw [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun ω _ => ?_
        rw [sum_mul]
        refine sum_congr rfl fun γ _ => ?_
        unfold kern
        ring
    _ = ∑ bv : KSet V (j + 2) → Fin T → Bool, ∑ c : Fin T → KSet V (j + 2) → Bool,
          (∏ r : Fin T, Pb V j (F0 G) r (fun S => bv S r)) *
            Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) (fun r S => bv S r) c *
            (if ∃ r : Fin T, bad G H j (F0 G) r
              (Seq.st (G, true) (upd G H j (F0 G)) (fun r S => bv S r) c r)
              ((fun r S => bv S r) r) (c r) then 1 else 0) := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun bv _ => sum_congr rfl fun c _ => ?_
        rw [hB, hC, mul_assoc]
        rfl
    _ = ∑ e : Fin T → KSet V (j + 2) → Bool, ∑ c : Fin T → KSet V (j + 2) → Bool,
          (∏ r : Fin T, Pb V j (F0 G) r (e r)) *
            Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) e c *
            (if ∃ r : Fin T, bad G H j (F0 G) r
              (Seq.st (G, true) (upd G H j (F0 G)) e c r) (e r) (c r) then 1 else 0) :=
        (Equiv.piComm (fun (_ : KSet V (j + 2)) (_ : Fin T) => Bool)).sum_comp
          (fun e => ∑ c : Fin T → KSet V (j + 2) → Bool,
            (∏ r : Fin T, Pb V j (F0 G) r (e r)) *
              Seq.kw (Lc j (F0 G)) (G, true) (upd G H j (F0 G)) e c *
              (if ∃ r : Fin T, bad G H j (F0 G) r
                (Seq.st (G, true) (upd G H j (F0 G)) e c r) (e r) (c r) then 1 else 0))
    _ ≤ ∑ r ∈ range T, ε :=
        Seq.sum_bad T (Lc j (F0 G)) (Pb V j (F0 G)) (G, true) (upd G H j (F0 G))
          (bad G H j (F0 G)) (fun _ => ε) (fun r s x => Lc_nonneg j _ r s x)
          (fun r s => Lc_sum j _ r s)
          (fun r y => pw_nonneg (isPMF_bernLaw fun _ => ⟨qb_nonneg _ _ _,
            qb_le_one hn hGH hHdeg _⟩) y)
          (fun r => sum_pw (isPMF_bernLaw fun _ => ⟨qb_nonneg _ _ _, qb_le_one hn hGH hHdeg _⟩))
          (fun r s => round_bad hn hGH hHdeg r s)
    _ = T * ε := by rw [sum_const, card_range, nsmul_eq_mul]

end KSSS.RegC
