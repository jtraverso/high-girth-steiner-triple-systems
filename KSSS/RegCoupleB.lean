/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegCoupleA
public import KSSS.RegIter

/-!
# Lemma 4.2(3): the coupled rounds

The rounds of `reg_iter` are run with the deterministic spread schedule `F_r = ⌊F₀/2^r⌋`
(`F₀ = Δ(G)`), for `nR F₀ = ⌊log₂ F₀⌋ + 1` rounds (so `F_{nR} = 0`). Round `r` is performed
only while the state is alive, satisfies the invariant `RInv` of `reg_iter` with `F = F_r`, and
`F_r > (log n)²`. The sample of round `r` is `{S : b_r(S) ∧ c_r(S)}`, where

* `b_r(S)` is a **non-adaptive** coin of probability `q̄_r = 2^k F_r / C(n, k−1)` (`qb`), and
* `c_r(S)` is an adaptive coin of probability `π_r(S)/q̄_r` (`cp`), `π_r = prb A F_r j` the
  sampling probabilities of the round (`π_r ≤ q̄_r` by `prb_le`).

So the sample has exactly the law `bernLaw π_r` of `reg_step` (`sum_bern_and`), and every set
added in round `r` has `b_r(S) = true`. If the good event of `reg_step` fails, the state dies (and
nothing more happens). `round_bad` bounds the failure probability of one round by
`3n e^{−(log n)²/342}`; `inv_step` propagates the invariant along good rounds, and `always_step`
records that every added set is `k`-uniform, avoids `H` and has some coin `b_r(S) = true`.
-/

@[expose] public section

namespace KSSS.RegC

open Finset Pseudorandom KSSS.RegT

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `F₀ = Δ(G)`. -/
def F0 (G : Finset (Finset V)) : ℕ := univ.sup (hdeg G)

/-- The invariant of the rounds (as in `reg_iter`). -/
def RInv (G H : Finset (Finset V)) (j F₀ F : ℕ) (A : Finset (Finset V)) : Prop :=
  G ⊆ A ∧ (∀ e ∈ A \ G, e.card = j + 2) ∧ Disjoint (A \ G) H ∧
    (∀ u v, hdeg A u ≤ hdeg A v + F) ∧ (∀ v, hdeg A v + 8 * F ≤ hdeg G v + 8 * F₀) ∧ F ≤ F₀

/-- The target properties for `A = G ∪ G'`. -/
def Done (G : Finset (Finset V)) (F₀ : ℕ) (A : Finset (Finset V)) : Prop :=
  (∀ u v, (hdeg A u : ℝ) ≤ hdeg A v + Real.log (Fintype.card V) ^ 2) ∧
    ∀ v, hdeg A v ≤ hdeg G v + 8 * F₀

/-- The spread bound of round `r`. -/
def Fr (F₀ r : ℕ) : ℕ := F₀ / 2 ^ r

/-- The non-adaptive coin probability of round `r`. -/
noncomputable def qb (V : Type*) [Fintype V] (j F₀ r : ℕ) : ℝ :=
  2 ^ (j + 2) * (Fr F₀ r : ℝ) / ((Fintype.card V).choose (j + 1) : ℝ)

/-- The number of rounds. -/
def nR (F₀ : ℕ) : ℕ := Nat.log 2 F₀ + 1

/-- The state: the current hypergraph and an "alive" flag. -/
abbrev RS (V : Type*) := Finset (Finset V) × Bool

/-- Round `r` is performed at the state `s`. -/
def perform (G H : Finset (Finset V)) (j F₀ r : ℕ) (s : RS V) : Prop :=
  s.2 = true ∧ RInv G H j F₀ (Fr F₀ r) s.1 ∧ Real.log (Fintype.card V) ^ 2 < (Fr F₀ r : ℝ)

/-- The good event of `reg_step` for the sample `y`. -/
def good (H : Finset (Finset V)) {j : ℕ} (F : ℕ) (A : Finset (Finset V))
    (y : KSet V (j + 2) → Bool) : Prop :=
  (∀ v, (hdeg (samp y) v : ℝ) ≤ 4 * F) ∧
    ∀ u v, (hdeg (A ∪ (samp y \ (H ∪ A))) u : ℝ) ≤ hdeg (A ∪ (samp y \ (H ∪ A))) v + F / 2

/-- Coordinatewise `AND`. -/
def andC {j : ℕ} (b c : KSet V (j + 2) → Bool) : KSet V (j + 2) → Bool := fun S => b S && c S

open Classical in
/-- The update of round `r` with coins `b` (non-adaptive) and `c` (adaptive). -/
noncomputable def upd (G H : Finset (Finset V)) (j F₀ : ℕ) (r : ℕ) (s : RS V)
    (b c : KSet V (j + 2) → Bool) : RS V :=
  if perform G H j F₀ r s then
    (if good H (Fr F₀ r) s.1 (andC b c) then (s.1 ∪ (samp (andC b c) \ (H ∪ s.1)), true)
      else (s.1, false))
  else s

/-- The bad event of round `r`. -/
def bad (G H : Finset (Finset V)) (j F₀ r : ℕ) (s : RS V) (b c : KSet V (j + 2) → Bool) : Prop :=
  perform G H j F₀ r s ∧ ¬ good H (Fr F₀ r) s.1 (andC b c)

/-- `max 0 (min 1 x)`. -/
noncomputable def clamp (x : ℝ) : ℝ := max 0 (min 1 x)

/-- The adaptive coin probabilities `π_r(S)/q̄_r`. -/
noncomputable def cp (j F₀ r : ℕ) (s : RS V) (S : KSet V (j + 2)) : ℝ :=
  clamp (prb s.1 (Fr F₀ r) j S / qb V j F₀ r)

/-- The law of the adaptive coins of round `r`. -/
noncomputable def Lc (j F₀ r : ℕ) (s : RS V) : (KSet V (j + 2) → Bool) → ℝ :=
  pw (bernLaw (cp j F₀ r s))

/-- The law of the non-adaptive coins of round `r`. -/
noncomputable def Pb (V : Type*) [Fintype V] [DecidableEq V] (j F₀ r : ℕ) :
    (KSet V (j + 2) → Bool) → ℝ :=
  pw (bernLaw (fun _ : KSet V (j + 2) => qb V j F₀ r))

theorem clamp_mem (x : ℝ) : 0 ≤ clamp x ∧ clamp x ≤ 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem clamp_eq {x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ 1) : clamp x = x := by
  unfold clamp; rw [min_eq_right h1, max_eq_right h0]

theorem Lc_nonneg (j F₀ r : ℕ) (s : RS V) (x : KSet V (j + 2) → Bool) : 0 ≤ Lc j F₀ r s x :=
  pw_nonneg (isPMF_bernLaw fun S => clamp_mem _) x

theorem Lc_sum (j F₀ r : ℕ) (s : RS V) : ∑ x, Lc j F₀ r s x = 1 :=
  sum_pw (isPMF_bernLaw fun S => clamp_mem _)

theorem Fr_le (F₀ r : ℕ) : Fr F₀ r ≤ F₀ := Nat.div_le_self _ _

theorem Fr_succ (F₀ r : ℕ) : Fr F₀ (r + 1) = Fr F₀ r / 2 := by
  unfold Fr; rw [Nat.div_div_eq_div_mul, pow_succ]

theorem Fr_nR (F₀ : ℕ) : Fr F₀ (nR F₀) = 0 := by
  unfold Fr nR
  exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by norm_num) _)

theorem choose_pos' {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V) :
    (0 : ℝ) < ((Fintype.card V).choose (j + 1) : ℝ) := by
  have := Nat.choose_pos (le_n_aux hn); positivity

theorem choose_pos'' {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V) :
    (0 : ℝ) < ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
  have h1 : j + 1 ≤ Fintype.card V - 1 := by
    have : 72 * (j + 1) ≤ 72 * 2 ^ (j + 1) * (j + 1) := by
      have : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
      nlinarith
    omega
  have := Nat.choose_pos h1; positivity

theorem qb_nonneg (j F₀ r : ℕ) : 0 ≤ qb V j F₀ r := by unfold qb; positivity

/-- The hypotheses of `reg_step` at a performed round (as in the proof of `reg_iter`). -/
theorem round_hyps {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    {F : ℕ} {A : Finset (Finset V)} (hI : RInv G H j (F0 G) F A) :
    (∀ v, (hdeg (H ∪ A) v : ℝ) * (4 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ)) ∧
    (F : ℝ) * 2 ^ (j + 2) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ) := by
  obtain ⟨hGA, -, -, -, hinv, hFF₀⟩ := hI
  set F₀ := F0 G with hF₀
  set c : ℝ := ((Fintype.card V - 1).choose (j + 1) : ℝ) with hc
  have hF₀H : ∀ v, (hdeg G v : ℝ) * (36 * 2 ^ (j + 2)) ≤ c := fun v =>
    le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hdeg_mono hGH v) (by positivity))
      (hHdeg v)
  have hF₀c : (F₀ : ℝ) * (36 * 2 ^ (j + 2)) ≤ c := by
    have hne : (univ : Finset V).Nonempty := Finset.card_pos.1 (by
      rw [card_univ]; have := le_n_aux hn; omega)
    obtain ⟨u, -, hu⟩ := exists_mem_eq_sup (univ : Finset V) hne (hdeg G)
    rw [hF₀, F0, hu]; exact hF₀H u
  refine ⟨fun v => ?_, ?_⟩
  · have h1 : hdeg (H ∪ A) v ≤ hdeg H v + hdeg (A \ G) v := by
      have : H ∪ A = H ∪ (A \ G) := by
        ext e; simp only [mem_union, mem_sdiff]
        constructor
        · rintro (h | h)
          · exact Or.inl h
          · by_cases hg : e ∈ G
            · exact Or.inl (hGH hg)
            · exact Or.inr ⟨h, hg⟩
        · rintro (h | ⟨h, -⟩)
          · exact Or.inl h
          · exact Or.inr h
      rw [this]; exact hdeg_union_le _ _ v
    have h2 := hdeg_sdiff A G hGA v
    have h3 := hinv v
    have h5 : (hdeg (H ∪ A) v : ℝ) ≤ hdeg H v + 8 * F₀ := by
      have : hdeg (H ∪ A) v ≤ hdeg H v + 8 * F₀ := by omega
      exact_mod_cast this
    have h6 := hHdeg v
    have h7 : (0 : ℝ) ≤ 2 ^ (j + 2) := by positivity
    nlinarith
  · have : (F : ℝ) ≤ F₀ := by exact_mod_cast hFF₀
    have h7 : (0 : ℝ) < 2 ^ (j + 2) := by positivity
    nlinarith

/-- At a performed round, `q̄_r · (π_r/q̄_r) = π_r`. -/
theorem qb_mul_cp {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} {r : ℕ} {s : RS V} (hp : perform G H j (F0 G) r s)
    (S : KSet V (j + 2)) :
    qb V j (F0 G) r * cp j (F0 G) r s S = prb s.1 (Fr (F0 G) r) j S := by
  obtain ⟨-, hI, hlog⟩ := hp
  have hF : 0 < Fr (F0 G) r := by
    have : (0 : ℝ) < Fr (F0 G) r := lt_of_le_of_lt (sq_nonneg _) hlog
    exact_mod_cast this
  have hs := hI.2.2.2.1
  have hq : 0 < qb V j (F0 G) r := by
    unfold qb; have := choose_pos' hn
    have : (0 : ℝ) < Fr (F0 G) r := by exact_mod_cast hF
    positivity
  have h0 := prb_nonneg hs hF (le_n_aux hn) S
  have h1 := prb_le hs hF (le_n_aux hn) S
  unfold cp
  rw [clamp_eq (div_nonneg h0 hq.le) ((div_le_one hq).2 h1)]
  field_simp

open Classical in
/-- **One coupled round**: the probability that a performed round fails is at most
`3n e^{−(log n)²/342}`. -/
theorem round_bad {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (j + 2)) ≤ ((Fintype.card V - 1).choose (j + 1) : ℝ))
    (r : ℕ) (s : RS V) :
    ∑ y, ∑ x, Pb V j (F0 G) r y * Lc j (F0 G) r s x *
        (if bad G H j (F0 G) r s y x then 1 else 0) ≤
      3 * Fintype.card V * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)) := by
  have hε : 0 ≤ 3 * (Fintype.card V : ℝ) * Real.exp (-(Real.log (Fintype.card V) ^ 2 / 342)) := by
    positivity
  by_cases hp : perform G H j (F0 G) r s
  swap
  · have : ∀ y x, (if bad G H j (F0 G) r s y x then (1 : ℝ) else 0) = 0 := fun y x =>
      if_neg fun h => hp h.1
    simp only [this, mul_zero, sum_const_zero]
    exact hε
  have hp' := hp
  obtain ⟨-, hI, hlog⟩ := hp'
  set F := Fr (F0 G) r
  set A := s.1
  have hF : 0 < F := by
    have : (0 : ℝ) < F := lt_of_le_of_lt (sq_nonneg _) hlog
    exact_mod_cast this
  obtain ⟨hH', hFc⟩ := round_hyps hn hGH hHdeg hI
  have hs := hI.2.2.2.1
  have hstep := reg_step hn (subset_union_right : A ⊆ H ∪ A) hH' hFc hF hs
  have h1 : ∀ y x, (if bad G H j (F0 G) r s y x then (1 : ℝ) else 0) =
      (fun z : KSet V (j + 2) → Bool => if ¬ good H F A z then (1 : ℝ) else 0) (andC y x) := by
    intro y x
    by_cases hg : good H F A (andC y x)
    · have hnb : ¬ bad G H j (F0 G) r s y x := fun h => h.2 hg
      simp only [hnb, hg, not_true_eq_false, ↓reduceIte]
    · have hb : bad G H j (F0 G) r s y x := ⟨hp, hg⟩
      simp only [hb, hg, not_false_eq_true, ↓reduceIte]
  simp_rw [h1]
  unfold Pb Lc andC
  have h2 : (fun S => qb V j (F0 G) r * cp j (F0 G) r s S) = prb A F j := by
    funext S; exact qb_mul_cp hn hp S
  refine le_trans (le_of_eq (sum_bern_and _ _ (fun z => if ¬ good H F A z then (1 : ℝ) else 0))) ?_
  rw [h2]
  have h3 : ∑ z, pw (bernLaw (prb A F j)) z * (if ¬ good H F A z then (1 : ℝ) else 0) =
      pProb (bernLaw (prb A F j)) (fun ω => ¬ ((∀ v, (hdeg (samp ω) v : ℝ) ≤ 4 * F) ∧
        ∀ u v, (hdeg (A ∪ (samp ω \ (H ∪ A))) u : ℝ) ≤ hdeg (A ∪ (samp ω \ (H ∪ A))) v + F / 2)) := by
    unfold pProb pE
    refine Fintype.sum_congr _ _ fun z => ?_
    congr 1
    unfold good
    beta_reduce
    split_ifs <;> first | rfl | (exfalso; tauto)
  rw [h3]
  refine hstep.trans ?_
  have : -((F : ℝ) / 342) ≤ -(Real.log (Fintype.card V) ^ 2 / 342) := by
    have : Real.log (Fintype.card V) ^ 2 ≤ F := hlog.le
    linarith
  have := Real.exp_le_exp.2 this
  have hn0 : (0 : ℝ) ≤ 3 * Fintype.card V := by positivity
  exact mul_le_mul_of_nonneg_left this hn0

/-- The invariant along good rounds. -/
def Jinv (G H : Finset (Finset V)) (j F₀ r : ℕ) (s : RS V) : Prop :=
  s.2 = true ∧ (RInv G H j F₀ (Fr F₀ r) s.1 ∨
    (Done G F₀ s.1 ∧ (Fr F₀ r : ℝ) ≤ Real.log (Fintype.card V) ^ 2))

theorem Jinv_zero (G H : Finset (Finset V)) (hGH : G ⊆ H) (j : ℕ) :
    Jinv G H j (F0 G) 0 (G, true) := by
  refine ⟨rfl, Or.inl ⟨subset_rfl, by simp, by simp, fun u v => ?_, fun v => ?_, ?_⟩⟩
  · simp only [Fr, pow_zero, Nat.div_one]
    exact le_trans (le_sup (f := hdeg G) (mem_univ u)) (Nat.le_add_left _ _)
  · simp [Fr]
  · simp [Fr]

theorem inv_step {j : ℕ} (hn : 72 * 2 ^ (j + 1) * (j + 1) ≤ Fintype.card V)
    {G H : Finset (Finset V)} (r : ℕ) (s : RS V) (y x : KSet V (j + 2) → Bool)
    (hJ : Jinv G H j (F0 G) r s) (hb : ¬ bad G H j (F0 G) r s y x) :
    Jinv G H j (F0 G) (r + 1) (upd G H j (F0 G) r s y x) := by
  classical
  have hmono : (Fr (F0 G) (r + 1) : ℝ) ≤ Fr (F0 G) r := by
    rw [Fr_succ]; exact_mod_cast Nat.div_le_self _ _
  by_cases hp : perform G H j (F0 G) r s
  · have hg : good H (Fr (F0 G) r) s.1 (andC y x) := by
      by_contra h; exact hb ⟨hp, h⟩
    rw [upd, if_pos hp, if_pos hg]
    refine ⟨rfl, Or.inl ?_⟩
    dsimp only
    obtain ⟨-, ⟨hGA, hAk, hAH, hs, hinv, hFF₀⟩, hlog⟩ := hp
    obtain ⟨hsamp, hspread⟩ := hg
    set F := Fr (F0 G) r
    set A := s.1
    have hF : 0 < F := by
      have : (0 : ℝ) < F := lt_of_le_of_lt (sq_nonneg _) hlog
      exact_mod_cast this
    set A₁ := A ∪ (samp (andC y x) \ (H ∪ A))
    rw [Fr_succ]
    refine ⟨hGA.trans subset_union_left, ?_, ?_, ?_, ?_, le_trans (Nat.div_le_self _ _) hFF₀⟩
    · intro e he
      obtain ⟨he1, he2⟩ := mem_sdiff.1 he
      rcases mem_union.1 he1 with h | h
      · exact hAk e (mem_sdiff.2 ⟨h, he2⟩)
      · obtain ⟨h, -⟩ := mem_sdiff.1 h
        simp only [samp, mem_map, mem_filter, mem_univ, true_and,
          Function.Embedding.coe_subtype] at h
        obtain ⟨S, -, rfl⟩ := h
        exact (mem_powersetCard.1 S.2).2
    · rw [disjoint_left]
      intro e he heH
      obtain ⟨he1, he2⟩ := mem_sdiff.1 he
      rcases mem_union.1 he1 with h | h
      · exact disjoint_left.1 hAH (mem_sdiff.2 ⟨h, he2⟩) heH
      · exact (mem_sdiff.1 h).2 (mem_union_left _ heH)
    · intro u v
      exact nat_le_of_real (hspread u v)
    · intro v
      have h1 : hdeg A₁ v ≤ hdeg A v + hdeg (samp (andC y x)) v :=
        (hdeg_union_le _ _ v).trans (Nat.add_le_add_left (hdeg_mono sdiff_subset v) _)
      have h2 : hdeg (samp (andC y x)) v ≤ 4 * F := by
        have := hsamp v
        exact_mod_cast this
      have h3 := hinv v
      have h4 : 2 * (F / 2) ≤ F := Nat.mul_div_le F 2
      omega
  · rw [upd, if_neg hp]
    obtain ⟨halive, hJ⟩ := hJ
    refine ⟨halive, Or.inr ?_⟩
    rcases hJ with hI | ⟨hD, hle⟩
    · have hle : (Fr (F0 G) r : ℝ) ≤ Real.log (Fintype.card V) ^ 2 := by
        by_contra h; exact hp ⟨halive, hI, lt_of_not_ge h⟩
      refine ⟨⟨fun u v => ?_, fun v => ?_⟩, hmono.trans hle⟩
      · have : (hdeg s.1 u : ℝ) ≤ hdeg s.1 v + Fr (F0 G) r := by exact_mod_cast hI.2.2.2.1 u v
        linarith
      · have := hI.2.2.2.2.1 v; omega
    · exact ⟨hD, hmono.trans hle⟩

/-- The structural invariant: every added set is a `k`-set avoiding `H` with some non-adaptive
coin equal to `true`. -/
def Jalw (G H : Finset (Finset V)) (j T : ℕ) (e : Fin T → KSet V (j + 2) → Bool) (s : RS V) :
    Prop :=
  G ⊆ s.1 ∧ ∀ S ∈ s.1 \ G, S.card = j + 2 ∧ S ∉ H ∧
    ∃ h : S ∈ powersetCard (j + 2) (univ : Finset V), ∃ r : Fin T, e r ⟨S, h⟩ = true

theorem always_step (G H : Finset (Finset V)) (j F₀ T : ℕ) (e : Fin T → KSet V (j + 2) → Bool)
    (r : ℕ) (hr : r < T) (s : RS V) (x : KSet V (j + 2) → Bool) (hJ : Jalw G H j T e s) :
    Jalw G H j T e (upd G H j F₀ r s (e ⟨r, hr⟩) x) := by
  classical
  unfold upd
  split_ifs with hp hg
  · obtain ⟨hGA, hS⟩ := hJ
    refine ⟨hGA.trans subset_union_left, fun S hS' => ?_⟩
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hS'
    rcases mem_union.1 h1 with h | h
    · exact hS S (mem_sdiff.2 ⟨h, h2⟩)
    · obtain ⟨h, hnot⟩ := mem_sdiff.1 h
      simp only [samp, mem_map, mem_filter, mem_univ, true_and,
        Function.Embedding.coe_subtype] at h
      obtain ⟨S', hS'', rfl⟩ := h
      refine ⟨(mem_powersetCard.1 S'.2).2, fun hH => hnot (mem_union_left _ hH), S'.2,
        ⟨r, hr⟩, ?_⟩
      simp only [andC, Bool.and_eq_true] at hS''
      exact hS''.1
  · exact hJ
  · exact hJ

end KSSS.RegC
