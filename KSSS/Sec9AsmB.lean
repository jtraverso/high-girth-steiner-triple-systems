/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Asm

/-!
# §9, stages A–B: the failure of the good event over `(θ, R, e)`

The probability space of stages A–C is `Θ × Ω_R × Ω_e`: the random data `θ` (weights `ν`), the
reserve coins `ω ∈ Ω_R = (Finset V → Bool)` (law `bernLaw (resPi U k ϑ)`, `ϑ = n^{−θ*}`) and the
coupling coins `e ∈ Ω_e = (Fin T → Finset (Finset V) → Bool)` of the `T = g − 3` rounds of the
coupled regularization (law `PeB`, independent rounds with `p_{r+4} = n^β/n^{2(r+4)−6}`).

* `GsOf`, `AsOf`: `G*` and `𝒜*` as functions of the reserve coins;
* `GoodAB`: the good event at `(θ, ω, e)` — IG2–IG4, stage A succeeded (`RegOut`), every `𝔍_{r+4}`
  has maximum degree `≤ D_r` (`DmB`), and no round of the coupled regularization failed. These
  are exactly the hypotheses of `out84_good` that are not deterministic;
* **`fail_AB`**: `E_e Pr_{θ,ω}[¬GoodAB] ≤ ξ_p + S_A + T·S_J + Σ_{r<T} 3n^{3(r+2)}e^{−(log n)²/342}`,
  given the stage-A bound `S_A` (from `stage_A_whp`) and the degree bound `S_J` for each round
  (from `jdeg_whp_pos`, `jd_bound`), with the uniform form of `stageB_fail` for the rounds
  (`as_card_bounds`, `stageB_fail_unif`);
* **`jd_bound`**: `jdeg_whp_pos` on `Θ × Ω_R` (with `StrongWD.prod`) at the threshold `D_r`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G*` for the reserve coins `ω`. -/
noncomputable def GsOf (U : ℕ → Finset V) (k : ℕ) (G : Finset (Finset V)) (ω : Finset V → Bool) :
    Finset (Finset V) :=
  Gstar U k G (resR U k G ω)

/-- `𝒜*` for the reserve coins `ω` (the chosen output of Lemma 4.1). -/
noncomputable def AsOf (U : ℕ → Finset V) (k : ℕ) (G A : Finset (Finset V)) (p q : ℝ)
    (ω : Finset V → Bool) : Finset (Finset V) :=
  regA (GsOf U k G ω) (Astar0 A (GsOf U k G ω)) (U k).card (p * √q)

/-- The probabilities `p_{r+4} = n^β/n^{2(r+4)−6}` of the coupling coins of round `r`. -/
noncomputable def pjB (n β : ℝ) (r : ℕ) : ℝ := n ^ β / n ^ (2 * (r + 4) - 6)

theorem pjB_bounds {n β : ℝ} (hn : 1 ≤ n) (hβ1 : β ≤ 1) (r : ℕ) :
    0 ≤ pjB n β r ∧ pjB n β r ≤ 1 := by
  unfold pjB
  refine ⟨div_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) _), ?_⟩
  rw [div_le_one (pow_pos (by linarith) _)]
  calc n ^ β ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn hβ1
    _ = n ^ 1 := by rw [Real.rpow_one, pow_one]
    _ ≤ n ^ (2 * (r + 4) - 6) := pow_le_pow_right₀ hn (by omega)

/-- The law of the coupling coins (independent rounds). -/
noncomputable def PeB (U : ℕ → Finset V) (k : ℕ) (β : ℝ) {T : ℕ}
    (e : Fin T → Finset (Finset V) → Bool) : ℝ :=
  ∏ r : Fin T, pw (bernLaw (piR (U k) ((r : ℕ) + 4) (pjB ((U k).card : ℝ) β r))) (e r)

theorem PeB_pmf {U : ℕ → Finset V} {k : ℕ} {β : ℝ} (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (r : ℕ) :
    IsPMF (bernLaw (piR (U k) (r + 4) (pjB ((U k).card : ℝ) β r))) :=
  isPMF_bernLaw fun x => ⟨(piR_bounds (pjB_bounds (Nat.one_le_cast.2 hn) hβ1 r).1 x).1,
    (piR_bounds (pjB_bounds (Nat.one_le_cast.2 hn) hβ1 r).1 x).2.trans
      (pjB_bounds (Nat.one_le_cast.2 hn) hβ1 r).2⟩

theorem PeB_nonneg {U : ℕ → Finset V} {k : ℕ} {β : ℝ} (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) {T : ℕ}
    (e : Fin T → Finset (Finset V) → Bool) : 0 ≤ PeB U k β e :=
  prod_nonneg fun r _ => pw_nonneg (PeB_pmf hn hβ1 r) (e r)

theorem sum_PeB {U : ℕ → Finset V} {k : ℕ} {β : ℝ} (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (T : ℕ) :
    ∑ e : Fin T → Finset (Finset V) → Bool, PeB U k β e = 1 := by
  unfold PeB
  rw [← Fintype.prod_sum (fun (r : Fin T) (y : Finset (Finset V) → Bool) =>
    pw (bernLaw (piR (U k) ((r : ℕ) + 4) (pjB ((U k).card : ℝ) β r))) y)]
  exact prod_eq_one fun r _ => sum_pw (PeB_pmf hn hβ1 r)

/-- **The good event of stages A–B** at `(θ, ω, e)`. -/
def GoodAB (U : ℕ → Finset V) (k ℓ g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (p q ξ K ε β : ℝ) (T : ℕ) (G A I D : Finset (Finset V)) (ω : Finset V → Bool)
    (e : Fin T → Finset (Finset V) → Bool) : Prop :=
  (IG2 g F I D ∧ IterTyp U k ℓ G A p q ξ 4 ∧ IG4 g F G A I D) ∧
  RegOut (GsOf U k G ω) (Astar0 A (GsOf U k G ω)) (AsOf U k G A p q ω) (U k).card (p * √q) ∧
  (∀ r < T, ∀ t ∈ AsOf U k G A p q ω,
    (((Jcfg g F (AsOf U k G A p q ω) (I ∪ D) (r + 4)).filter (t ∈ ·)).card : ℝ) ≤
      DmB K (((U k).card : ℝ) ^ ε) p ((U k).card : ℝ) r) ∧
  ¬ ∃ r : Fin T, rBad U k g F (AsOf U k G A p q ω) (I ∪ D) (pjB ((U k).card : ℝ) β) r
      (Jst g F (AsOf U k G A p q ω) (I ∪ D) T e r) (e r) ()

/-- The indicator of the failure of `a ∧ b ∧ c ∧ ¬d`, split along the stages. -/
theorem ind_split {a b c d : Prop} [Decidable a] [Decidable b] [Decidable c] [Decidable d]
    (s : Finset ℕ) (Q : ℕ → Prop) [DecidablePred Q] (hc : a → ¬ c → ∃ r ∈ s, Q r) :
    (if a ∧ b ∧ c ∧ ¬ d then (0 : ℝ) else 1) ≤
      (if a then 0 else 1) + (if a ∧ ¬ b then 1 else 0) + ∑ r ∈ s, (if Q r then 1 else 0) +
        (if a ∧ b ∧ d then 1 else 0) := by
  have hs : 0 ≤ ∑ r ∈ s, (if Q r then (1 : ℝ) else 0) := sum_nonneg fun r _ => ind_nonneg'
  by_cases ha : a
  · by_cases hb : b
    · by_cases hcc : c
      · by_cases hd : d
        · simp only [ha, hb, hcc, hd, not_true_eq_false, and_false, if_false, and_self, if_true]
          linarith
        · simp only [ha, hb, hcc, hd, not_false_eq_true, and_self, if_true, not_true_eq_false,
            and_false, if_false]
          linarith
      · obtain ⟨r, hr, hQ⟩ := hc ha hcc
        have h1 : (1 : ℝ) ≤ ∑ r ∈ s, (if Q r then (1 : ℝ) else 0) :=
          le_trans (le_of_eq (if_pos hQ).symm) (single_le_sum (f := fun r =>
            if Q r then (1 : ℝ) else 0) (fun r _ => ind_nonneg') hr)
        have h2 : (0 : ℝ) ≤ if a ∧ b ∧ d then 1 else 0 := ind_nonneg'
        simp only [ha, hb, hcc, false_and, and_false, if_false, if_true, not_true_eq_false,
          true_and] at h2 ⊢
        linarith
    · have h2 : (0 : ℝ) ≤ if a ∧ b ∧ d then 1 else 0 := ind_nonneg'
      simp only [ha, hb, false_and, and_false, if_false, if_true, not_false_eq_true, and_self] at h2 ⊢
      linarith
  · have h2 : (0 : ℝ) ≤ if a ∧ b ∧ d then 1 else 0 := ind_nonneg'
    have h3 : (0 : ℝ) ≤ if a ∧ ¬ b then 1 else 0 := ind_nonneg'
    simp only [ha, false_and, if_false] at h2 h3 ⊢
    linarith

open Classical in
/-- **The failure of the good event of stages A–B**, averaged over the coupling coins. -/
theorem fail_AB {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k ℓ g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p q ξ ξp K ε β C th SA SJ : ℝ} {T : ℕ} {ν : Θ → ℝ}
    {G A I D : Θ → Finset (Finset V)} (hν : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1)
    (hth : ∀ x, 0 ≤ resPi U k th x ∧ resPi U k th x ≤ 1)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ x ∈ G θ, x.card = 2 ∧ x ⊆ U k) ∧
      ∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ)
    (hIG : ∑ θ, ν θ * (if IG2 g F (I θ) (D θ) ∧ IterTyp U k ℓ (G θ) (A θ) p q ξ 4 ∧
      IG4 g F (G θ) (A θ) (I θ) (D θ) then 0 else 1) ≤ ξp)
    (hSA0 : 0 ≤ SA)
    (hSA : ∀ θ, ν θ ≠ 0 → IterTyp U k ℓ (G θ) (A θ) p q ξ 4 →
      ∑ ω, pw (bernLaw (resPi U k th)) ω * (if RegOut (GsOf U k (G θ) ω)
        (Astar0 (A θ) (GsOf U k (G θ) ω)) (AsOf U k (G θ) (A θ) p q ω) (U k).card (p * √q)
        then 0 else 1) ≤ SA)
    (hJD : ∀ r < T, ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k th)) x.2 *
      (if Disjoint (G x.1) (edgesOf (I x.1 ∪ D x.1)) ∧ ∃ t ∈ AsOf U k (G x.1) (A x.1) p q x.2,
        DmB K (((U k).card : ℝ) ^ ε) p ((U k).card : ℝ) r <
          (((Jcfg g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (r + 4)).filter
            (t ∈ ·)).card : ℝ) then 1 else 0) ≤ SJ)
    (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 8)
    (hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8) (hq0 : 0 < q) (hβ1 : β ≤ 1)
    (hsl : SlackB g K β ε C ((U k).card : ℝ) p q) :
    ∑ e : Fin T → Finset (Finset V) → Bool, PeB U k β e *
      ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k th)) x.2 *
        (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e then 0 else 1) ≤
      ξp + SA + T * SJ + ∑ r ∈ range T, 3 * ((U k).card : ℝ) ^ (3 * (r + 2)) *
        Real.exp (-(Real.log ((U k).card : ℝ) ^ 2 / 342)) := by
  set n : ℝ := ((U k).card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := hsl.1
  have hnN : 1 ≤ (U k).card := Nat.one_le_cast.mp hn1
  set SB := ∑ r ∈ range T, 3 * n ^ (3 * (r + 2)) * Real.exp (-(Real.log n ^ 2 / 342)) with hSB
  have hSB0 : 0 ≤ SB := sum_nonneg fun r _ => by positivity
  set P : (Finset V → Bool) → ℝ := pw (bernLaw (resPi U k th)) with hP
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hP1 : ∑ ω, P ω = 1 := sum_pw (isPMF_bernLaw hth)
  have hPe0 : ∀ e : Fin T → Finset (Finset V) → Bool, 0 ≤ PeB U k β e := PeB_nonneg hnN hβ1
  have hPe1 := sum_PeB (U := U) (k := k) hnN hβ1 T
  -- the events
  set IGc : Θ → Prop := fun θ => IG2 g F (I θ) (D θ) ∧ IterTyp U k ℓ (G θ) (A θ) p q ξ 4 ∧
    IG4 g F (G θ) (A θ) (I θ) (D θ) with hIGc
  set RO : Θ × (Finset V → Bool) → Prop := fun x => RegOut (GsOf U k (G x.1) x.2)
    (Astar0 (A x.1) (GsOf U k (G x.1) x.2)) (AsOf U k (G x.1) (A x.1) p q x.2) (U k).card
    (p * √q) with hRO
  set JQ : Θ × (Finset V → Bool) → ℕ → Prop := fun x r =>
    Disjoint (G x.1) (edgesOf (I x.1 ∪ D x.1)) ∧ ∃ t ∈ AsOf U k (G x.1) (A x.1) p q x.2,
      DmB K (n ^ ε) p n r < (((Jcfg g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1)
        (r + 4)).filter (t ∈ ·)).card : ℝ) with hJQ
  set RB : Θ × (Finset V → Bool) → (Fin T → Finset (Finset V) → Bool) → Prop := fun x e =>
    ∃ r : Fin T, rBad U k g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (pjB n β) r
      (Jst g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) T e r) (e r) () with hRB
  set R : Θ × (Finset V → Bool) → ℝ := fun x => (if IGc x.1 then 0 else 1) +
    (if IGc x.1 ∧ ¬ RO x then 1 else 0) + ∑ r ∈ range T, (if JQ x r then 1 else 0) + SB with hR
  -- per outcome `x` of positive weight
  have hx : ∀ x : Θ × (Finset V → Bool), ν x.1 ≠ 0 →
      ∑ e, PeB U k β e * (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e
        then 0 else 1) ≤ R x := by
    intro x hx0
    obtain ⟨hG, hA⟩ := hamb x.1 hx0
    have hsplit : ∀ e, (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e
        then (0 : ℝ) else 1) ≤ (if IGc x.1 then 0 else 1) + (if IGc x.1 ∧ ¬ RO x then 1 else 0) +
          ∑ r ∈ range T, (if JQ x r then 1 else 0) + (if IGc x.1 ∧ RO x ∧ RB x e then 1 else 0) := by
      intro e
      refine le_trans (le_of_eq ?_) (ind_split (a := IGc x.1) (b := RO x)
        (c := ∀ r < T, ∀ t ∈ AsOf U k (G x.1) (A x.1) p q x.2,
          (((Jcfg g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (r + 4)).filter
            (t ∈ ·)).card : ℝ) ≤ DmB K (n ^ ε) p n r) (d := RB x e) (range T) (JQ x) ?_)
      · exact if_congr Iff.rfl rfl rfl
      · intro hIG hJ
        push_neg at hJ
        obtain ⟨r, hr, t, ht, hlt⟩ := hJ
        exact ⟨r, mem_range.2 hr, hIG.2.2.1, t, ht, hlt⟩
    have hB : ∑ e, PeB U k β e * (if IGc x.1 ∧ RO x ∧ RB x e then (1 : ℝ) else 0) ≤ SB := by
      by_cases hc : IGc x.1 ∧ RO x
      · have hcard := as_card_bounds (g := g) (K := K) (ε := ε) (C := C) hkℓ hsub hG hA
          (fun y hy => (mem_filter.1 hy).2.1) hc.1.2.1 hξ0 hξ hU1 hc.2 hq0 hβ1 hsl
        have h1 := stageB_fail U k g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1)
          (pjB n β) (pjB_bounds hn1 hβ1) T
        rw [Fintype.card_coe] at h1
        refine le_trans (le_of_eq ?_) (h1.trans (stageB_fail_unif hn1 hcard.1 hcard.2 T))
        refine sum_congr rfl fun e _ => ?_
        unfold PeB
        congr 1
        exact ite_one_zero_congr ⟨fun h => h.2.2, fun h => ⟨hc.1, hc.2, h⟩⟩
      · refine le_trans (le_of_eq ?_) hSB0
        refine sum_eq_zero fun e _ => ?_
        rw [if_neg (fun h => hc ⟨h.1, h.2.1⟩), mul_zero]
    calc ∑ e, PeB U k β e * (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1)
          x.2 e then (0 : ℝ) else 1)
        ≤ ∑ e, PeB U k β e * (((if IGc x.1 then 0 else 1) + (if IGc x.1 ∧ ¬ RO x then 1 else 0) +
            ∑ r ∈ range T, (if JQ x r then 1 else 0)) +
            (if IGc x.1 ∧ RO x ∧ RB x e then 1 else 0)) :=
          sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (hsplit e) (hPe0 e)
      _ = ((if IGc x.1 then 0 else 1) + (if IGc x.1 ∧ ¬ RO x then 1 else 0) +
            ∑ r ∈ range T, (if JQ x r then 1 else 0)) * ∑ e, PeB U k β e +
          ∑ e, PeB U k β e * (if IGc x.1 ∧ RO x ∧ RB x e then 1 else 0) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun e _ => by ring
      _ ≤ R x := by rw [hPe1, mul_one, hR]; linarith
  -- swap the sums and integrate `R`
  have hswap : ∑ e : Fin T → Finset (Finset V) → Bool, PeB U k β e *
      ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 *
        (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e then 0 else 1) =
      ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * ∑ e, PeB U k β e *
        (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e then 0 else 1) := by
    simp_rw [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun e _ => by ring
  rw [hswap]
  have hstep : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * ∑ e, PeB U k β e *
      (if GoodAB U k ℓ g F p q ξ K ε β T (G x.1) (A x.1) (I x.1) (D x.1) x.2 e then 0 else 1) ≤
      ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * R x := by
    refine sum_le_sum fun x _ => ?_
    by_cases h0 : ν x.1 = 0
    · simp [h0]
    exact mul_le_mul_of_nonneg_left (hx x h0) (mul_nonneg (hν x.1) (hP0 x.2))
  refine hstep.trans ?_
  have hexp : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * R x =
      ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * (if IGc x.1 then 0 else 1) +
      ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * (if IGc x.1 ∧ ¬ RO x then 1 else 0) +
      ∑ r ∈ range T, ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * (if JQ x r then 1 else 0) +
      SB * ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 := by
    rw [sum_comm (s := range T), mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun x _ => ?_
    rw [hR, ← mul_sum]; ring
  rw [hexp]
  have h1 : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 * (if IGc x.1 then (0 : ℝ) else 1) ≤ ξp := by
    rw [sum_prod_fst ν P hP1 (fun θ => if IGc θ then (0 : ℝ) else 1)]; exact hIG
  have h2 : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 *
      (if IGc x.1 ∧ ¬ RO x then (1 : ℝ) else 0) ≤ SA := by
    refine (sum_prod_le ν hν P _ (fun _ => SA) fun θ hθ => ?_).trans ?_
    · by_cases hc : IGc θ
      · refine le_trans (le_of_eq ?_) (hSA θ hθ hc.2.1)
        refine sum_congr rfl fun ω _ => ?_
        congr 1
        by_cases hr : RO (θ, ω)
        · rw [if_neg (fun h => h.2 hr)]; exact (if_pos hr).symm
        · rw [if_pos ⟨hc, hr⟩]; exact (if_neg hr).symm
      · refine le_trans (le_of_eq ?_) hSA0
        exact sum_eq_zero fun ω _ => by rw [if_neg (fun h => hc h.1), mul_zero]
    · rw [← sum_mul, hν1, one_mul]
  have h3 : ∑ r ∈ range T, ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 *
      (if JQ x r then (1 : ℝ) else 0) ≤ T * SJ := by
    refine (sum_le_sum fun r hr => hJD r (mem_range.1 hr)).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
  have h4 : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 = 1 := by
    have := sum_prod_fst ν P hP1 (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, hν1]
  rw [h4, mul_one]
  linarith

end KSSS.Sec9
