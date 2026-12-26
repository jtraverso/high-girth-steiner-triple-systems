/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutH
public import KSSS.Sec9MatchF
public import KSSS.Sec9B2X

/-!
# §9: the numerical hypotheses of the iteration step

* `RegN`: the inequalities between the parameters used by `b2_whp`, `typ_whp`, `mcond_conc` and `step_abs`
  (one tail base `γ_s = n^{o(1)}` for all applications of Corollary 2.7, reserve probability `r = r'`);
* `JfC`: the regularized forbidden configurations of the process;
* `total_fail`: the arithmetic of the total failure probability.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The threshold `thr_U`. -/
noncomputable def thU (U : ℕ → Finset V) (k : ℕ) (γs a2 : ℝ) : ℝ :=
  2 * γs * max (a2 * (U k).card) 1

/-- The threshold `thr_A` of A4. -/
noncomputable def thA (U : ℕ → Finset V) (k : ℕ) (γs r a2 : ℝ) : ℝ :=
  2 * γs * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1

/-- The deletion degree `d`. -/
noncomputable def dDel (U : ℕ → Finset V) (k g : ℕ) (γs r a2 p q γ Cw Q y Wm : ℝ) (w0 : ℕ) : ℝ :=
  2 * γs * max (spP (p * q) γ w0 * (spP (p * q) γ w0 * thA U k γs r a2) * Wm) 1 +
    ∑ j ∈ Icc 4 g, thrD2 k Cw Q y γs j

/-- The constant of `consist_91`. -/
noncomputable def Kc (Cw Q : ℝ) : ℝ := 4 * max Cw 1 ^ 3 * Q

/-- The well-distributedness constant of the output. -/
noncomputable def Co (Cw Q : ℝ) : ℝ := 2 * (Kc Cw Q ^ 3 * Q)

/-- The sum of the tail bounds of Corollary 2.7. -/
noncomputable def tailS (g s : ℕ) (γs : ℝ) : ℝ :=
  ∑ j ∈ Icc 4 g, 2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γs ^ s

/-- **The numerical hypotheses of the iteration step.** -/
structure RegN (U : ℕ → Finset V) (k ℓ g : ℕ)
    (p q ξ ξ' ξ₁ δ r β β8 K8 Cw b h9 η y γs γ ξ5 ε s0 t pb ag Q Wm a1 a2 : ℝ) (c w0 s n5 : ℕ) :
    Prop where
  hg : 4 ≤ g
  hr : 0 < r
  hr1 : r ≤ 1
  hp : 0 < p
  hp1 : p ≤ 1
  hq : 0 < q
  hq1 : q ≤ 1
  hξ0 : 0 ≤ ξ
  hξ8 : ξ ≤ 1 / 8
  hξ' : 0 ≤ ξ'
  hβ1 : β ≤ 1
  hK8 : 0 ≤ K8
  hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8
  h12 : 12 ≤ ((U k).card : ℝ) ^ (-β8) * (p * ((U k).card : ℝ) ^ 2)
  ha1 : 24 * K8 / (p ^ 2 * q * (U k).card) ≤ a1
  ha10 : 0 ≤ a1
  ha11 : a1 ≤ 1
  ha2 : K8 * ((U k).card : ℝ) ^ (-β8) ≤ a2
  ha20 : 0 ≤ a2
  ha21 : a2 ≤ 1
  ha2r : a2 ≤ r
  hQ : 1 ≤ Q
  hqa : p ^ 3 * a1 ≤ Q * (p / (U k).card)
  hqb : a2 * (1 / (c : ℝ)) ≤ Q * (p / (U k).card)
  hqc : pb * (p ^ 3 * r ^ 2) ≤ Q * (p / (U k).card)
  hc : 0 < c
  hCw : 0 ≤ Cw
  hb : 0 ≤ b
  hη : 0 ≤ η
  hh90 : 0 ≤ h9
  hy : 1 ≤ y
  hyz : ((U k).card : ℝ) ^ β ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card
  hε0 : 0 ≤ ε
  hε1 : ε ≤ 1
  hεW : ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * g) ≤ 1
  hh : h9 ≤ ε ^ s
  hbε : ∀ m ≤ 6 * g * s, (2 * Co Cw Q) ^ m * (b + h9 + b * h9 + η) ≤ ε ^ m
  hγs : 0 < γs
  hs1 : 1 ≤ s
  hs0 : s0 ≤ (1 - ξ) * (p ^ 2 * q * (U (k + 1)).card)
  hcc : (c : ℝ) ≤ r ^ 2 * s0 / 2 - ∑ j ∈ Icc 4 g, thrL U k (Kc Cw Q) y r p γs j - 2 * thU U k γs a2
  ht : 0 < t
  hγ0 : 0 ≤ γ
  hγ1 : γ ≤ 1
  hξ5 : 0 ≤ ξ5
  hw0n : (n5 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thU U k γs a2
  hw0w : (w0 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - 2 * thU U k γs a2
  hw01 : 1 ≤ w0
  hpq : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q
  he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * (2 * thU U k γs a2) ≤
    ξ5 * (p * q) ^ 2 * w0
  hWm : r * ((1 + ξ) * p * (U (k + 1)).card) + t + 2 * thU U k γs a2 ≤ Wm
  hd : dDel U k g γs r a2 p q γ Cw Q y Wm w0 ≤ ξ5 * (w0 : ℝ) ^ γ
  hsp1 : spP (p * q) γ w0 ≤ 1
  hpb : spP (p * q) γ w0 ≤ pb
  hpb1 : pb ≤ 1
  hpbM : pb ≤ ag / (r * p ^ 2 * (U (k + 1)).card)
  hag : 1 ≤ ag
  hzw : ((U k).card : ℝ) ^ β * (ag * (U k).card / (r * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤
    y * (U k).card
  hra : r * ag * (U k).card ≤ p * (U (k + 1)).card
  hpa : p * ag ≤ 1
  hyz2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
    ((U i).card : ℝ) ^ β ≤ y * p ^ (4 + 1) * (U i').card
  hthr1 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
    2 * γs * max (pb * thA U k γs r a2 * (U i').card) 1 ≤ ξ' / 8 * (p ^ 4 * q ^ 6 * (U i').card)
  hthr2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ), ∀ Qs : Finset (Finset V),
    (vset Qs).card ≤ 4 → Qs.card ≤ 6 → ∑ j ∈ Icc 4 g, thrR U i i' (Co Cw Q) y p γs Qs j ≤
      ξ' / 2 * (p ^ (vset Qs).card * q ^ Qs.card * (U i').card)
  hfin : 4 * η + (12 + 16 * (ℓ : ℝ)) * (Fintype.card V : ℝ) ^ 12 *
    (Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))) + Real.exp (-(r ^ 3 * s0 / 20)) +
      Real.exp (-((w0 : ℝ) ^ γ / 240)) + tailS g s γs) ≤ δ
  hδ1 : 2 * (ξ + δ) ≤ 1
  hδ2 : 2 * (ξ + δ) ≤ ξ₁
  hδ3 : ξ + ξ' ≤ ξ₁

/-- The regularized forbidden configurations `𝔍*` of the process. -/
noncomputable def JfC {Θ : Type*} (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (G A I D : Θ → Finset (Finset V)) (p q : ℝ) (e : Fin (g - 3) → Finset (Finset V) → Bool)
    (x : Θ × (Finset V → Bool)) : ℕ → Finset (Finset (Finset V)) :=
  Jout g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (g - 3) e

theorem tail_term_le {s a b : ℕ} {γs : ℝ} (hs : 1 ≤ s) (hγs : 0 < γs) (hab : a ≤ b) (ha : 1 ≤ a) :
    ((a * s : ℕ) : ℝ) ^ (a * s) / γs ^ s ≤ ((b * s : ℕ) : ℝ) ^ (b * s) / γs ^ s := by
  have h1 : a * s ≤ b * s := Nat.mul_le_mul_right _ hab
  have h2 : 1 ≤ a * s := Nat.mul_pos ha hs
  refine div_le_div_of_nonneg_right ?_ (pow_pos hγs _).le
  calc ((a * s : ℕ) : ℝ) ^ (a * s) ≤ ((b * s : ℕ) : ℝ) ^ (a * s) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h1) _
    _ ≤ ((b * s : ℕ) : ℝ) ^ (b * s) :=
        pow_le_pow_right₀ (by exact_mod_cast h2.trans h1) h1

/-- The arithmetic of the total failure probability. -/
theorem total_fail {N nk m pr qs η E1 E2 E3 T S T1 T2 T3 L : ℝ} (hN : 1 ≤ N) (hnk0 : 0 ≤ nk)
    (hnk : nk ≤ N) (hm0 : 0 ≤ m) (hm : m ≤ N) (hpr0 : 0 ≤ pr) (hpr : pr ≤ N ^ 2) (hqs0 : 0 ≤ qs)
    (hqs : qs ≤ 7 * N ^ 12) (hE1 : 0 ≤ E1) (hE2 : 0 ≤ E2) (hE3 : 0 ≤ E3) (hS0 : 0 ≤ S) (hS : S ≤ T)
    (hT1 : 0 ≤ T1) (hT1' : T1 ≤ T) (hT2 : 0 ≤ T2) (hT2' : T2 ≤ T) (hT3 : 0 ≤ T3) (hT3' : T3 ≤ T)
    (hL : 0 ≤ L) :
    (η + nk * ((1 + m + m * m) * (2 * E1)) + 2 * nk * S + m * m * S) +
      (η + pr * E2 + N * S + pr * T1) +
      ((η + nk * ((1 + m + m * m) * (2 * E1)) + 2 * nk * S + m * m * S) +
        (η + pr * E2 + N * S + pr * T1) + nk * E3 + nk * m * S + nk * m * T2) +
      L * (2 * (N * S)) + L * (2 * (qs * T3)) ≤
    4 * η + (12 + 16 * L) * N ^ 12 * (E1 + E2 + E3 + T) := by
  have hT : 0 ≤ T := hS0.trans hS
  have hP : 1 ≤ N ^ 12 := one_le_pow₀ hN
  have n1 : N ≤ N ^ 12 := le_self_pow₀ hN (by norm_num)
  have n2 : N ^ 2 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
  have n3 : N ^ 3 ≤ N ^ 12 := pow_le_pow_right₀ hN (by norm_num)
  have hN0 : 0 ≤ N := by linarith
  have mm : m * m ≤ N ^ 2 := by rw [sq]; exact mul_le_mul hm hm hm0 hN0
  have nm : nk * m ≤ N ^ 2 := by rw [sq]; exact mul_le_mul hnk hm hm0 hN0
  have a1 : nk * ((1 + m + m * m) * (2 * E1)) ≤ 6 * N ^ 12 * E1 := by
    have h1 : 1 + m + m * m ≤ 3 * N ^ 2 := by nlinarith only [hN, hm, mm]
    have h2 : nk * (1 + m + m * m) ≤ N * (3 * N ^ 2) :=
      mul_le_mul hnk h1 (by positivity) hN0
    calc nk * ((1 + m + m * m) * (2 * E1)) = (nk * (1 + m + m * m)) * (2 * E1) := by ring
      _ ≤ (N * (3 * N ^ 2)) * (2 * E1) := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = 6 * N ^ 3 * E1 := by ring
      _ ≤ 6 * N ^ 12 * E1 := mul_le_mul_of_nonneg_right (by linarith) hE1
  have a2 : nk * S ≤ N ^ 12 * T := mul_le_mul (hnk.trans n1) hS hS0 (by positivity)
  have a3 : m * m * S ≤ N ^ 12 * T := mul_le_mul (mm.trans n2) hS hS0 (by positivity)
  have a4 : pr * E2 ≤ N ^ 12 * E2 := mul_le_mul_of_nonneg_right (hpr.trans n2) hE2
  have a5 : N * S ≤ N ^ 12 * T := mul_le_mul n1 hS hS0 (by positivity)
  have a6 : pr * T1 ≤ N ^ 12 * T := mul_le_mul (hpr.trans n2) hT1' hT1 (by positivity)
  have a7 : nk * E3 ≤ N ^ 12 * E3 := mul_le_mul_of_nonneg_right (hnk.trans n1) hE3
  have a8 : nk * m * S ≤ N ^ 12 * T := mul_le_mul (nm.trans n2) hS hS0 (by positivity)
  have a9 : nk * m * T2 ≤ N ^ 12 * T := mul_le_mul (nm.trans n2) hT2' hT2 (by positivity)
  have b1 : L * (2 * (N * S)) ≤ L * (2 * (N ^ 12 * T)) :=
    mul_le_mul_of_nonneg_left (by linarith) hL
  have b2 : L * (2 * (qs * T3)) ≤ L * (2 * (7 * N ^ 12 * T)) := by
    have : qs * T3 ≤ 7 * N ^ 12 * T := mul_le_mul hqs hT3' hT3 (by positivity)
    exact mul_le_mul_of_nonneg_left (by linarith) hL
  have c1 : 0 ≤ N ^ 12 * E1 := by positivity
  have c2 : 0 ≤ N ^ 12 * E2 := by positivity
  have c3 : 0 ≤ N ^ 12 * E3 := by positivity
  have c4 : 0 ≤ N ^ 12 * T := by positivity
  have d1 : 0 ≤ L * (N ^ 12 * E1) := mul_nonneg hL c1
  have d2 : 0 ≤ L * (N ^ 12 * E2) := mul_nonneg hL c2
  have d3 : 0 ≤ L * (N ^ 12 * E3) := mul_nonneg hL c3
  have e : 4 * η + (12 + 16 * L) * N ^ 12 * (E1 + E2 + E3 + T) = 4 * η +
      (12 * (N ^ 12 * E1) + 12 * (N ^ 12 * E2) + 12 * (N ^ 12 * E3) + 12 * (N ^ 12 * T)) +
      (16 * (L * (N ^ 12 * E1)) + 16 * (L * (N ^ 12 * E2)) + 16 * (L * (N ^ 12 * E3)) +
        16 * (L * (N ^ 12 * T))) := by ring
  rw [e]
  have b1' : L * (2 * (N ^ 12 * T)) = 2 * (L * (N ^ 12 * T)) := by ring
  have b2' : L * (2 * (7 * N ^ 12 * T)) = 14 * (L * (N ^ 12 * T)) := by ring
  have a2' : 2 * nk * S = 2 * (nk * S) := by ring
  rw [b1'] at b1
  rw [b2'] at b2
  rw [a2']
  have a1' : 6 * N ^ 12 * E1 = 6 * (N ^ 12 * E1) := by ring
  rw [a1'] at a1
  linarith

theorem card_PairsIn_le (U : ℕ → Finset V) (k : ℕ) : (PairsIn U k).card ≤ Fintype.card V ^ 2 := by
  refine (card_le_card (t := (univ : Finset V).powersetCard 2) fun f hf =>
    mem_powersetCard.2 ⟨subset_univ _, (mem_filter.1 hf).2.1⟩).trans ?_
  rw [card_powersetCard, card_univ]
  exact Nat.choose_le_pow _ _

end KSSS.Sec9
