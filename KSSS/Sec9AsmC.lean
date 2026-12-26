/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9AsmB

/-!
# §9, stages A–C assembled (property A3 w.h.p. over `(θ, R, e)`)

* `jd_bound`: `jdeg_whp_pos` on `Θ × Ω_R` (via `StrongWD.prod`) at the threshold `D_r = DmB` of
  stage B, for every round `r`;
* **`stage_ABC`**: for every coin `e` outside a bad set (`𝔉^sup(e)` not `7n^β`-well-spread) and
  every `(θ, R)` in the good event `GoodAB`, the data `(𝓘 ∪ 𝓓, G*, 𝒜*, 𝔍*)` are those of
  Theorem 8.1 (`out84_good`); Theorem 8.1 is applied for each such `e` on the conditioned space
  `Θ × Ω_R` (`stage_C`); and the probability over `(θ, R, e)` that the good event fails, or `e` is
  bad, or the conclusion (A3) of Theorem 8.1 fails, is at most
  `3(ξ + |U_{k+1}|e^{−ϑn/4} + T·n³g·2(4gs)^{4gs}/n^{εs} + Σ_{r<T} 3n^{3(r+2)}e^{−(log n)²/342})
   + (g − 3)(N³ + 1)^g(3e^{−n^β/4} + (n^{2β}/n)^{⌈n^β⌉}) + h₈₁`.
  All hypotheses are explicit numerical conditions on `n = |U_k|`, `p, q, ξ, ϑ` and the constants.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process

universe u v

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

theorem AsOf_spec {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)} {p q : ℝ}
    (ω : Finset V → Bool) (hG : ∀ x ∈ G, x.card = 2 ∧ x ⊆ U k)
    (hA : ∀ t ∈ A, t.card = 3 ∧ tEdges t ⊆ G) :
    ∀ t ∈ AsOf U k G A p q ω, tEdges t ⊆ G ∧ t ⊆ U k ∧ t.card = 3 := by
  intro t ht
  have htA : t ∈ A := (mem_filter.1 (regA_subset _ _ _ _ ht)).1
  exact ⟨(hA t htA).2, tri_subset_U hG hA htA, (hA t htA).1⟩

open Classical in
/-- **The maximum degree of `𝔍_{r+4}` at the threshold `D_r`**, on `Θ × Ω_R`. -/
theorem jd_bound {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} {p q C b y εb β K ε th : ℝ} {s : ℕ} {ν : Θ → ℝ}
    {G A I D : Θ → Finset (Finset V)} (r : ℕ) (hU : IsVortex U k) (hn : 1 ≤ (U k).card)
    (hν : ∀ θ, 0 ≤ ν θ) (hth : ∀ x, 0 ≤ resPi U k th x ∧ resPi U k th x ≤ 1)
    (h3 : ∀ θ, ν θ ≠ 0 → ∀ T ∈ I θ ∪ D θ, T.card = 3)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ x ∈ G θ, x.card = 2 ∧ x ⊆ U k) ∧
      ∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ)
    (hwd : GWD EG U k p C b ν G I D) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hC : 1 ≤ 2 * C) (hb : 0 ≤ b)
    (hy : 0 ≤ y) (hws : ∀ j' ∈ Icc 4 g, IsWellSpread U k j' y (((U k).card : ℝ) ^ β) (F j'))
    (hyz : ((U k).card : ℝ) ^ β ≤ y * p ^ (3 * (r + 1)) * (U k).card) (hεb0 : 0 ≤ εb)
    (hεb : εb * (((U k).card ^ 2 + Fintype.card V ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1)
    (hbε : ∀ m ≤ 4 * g * s, (2 * C) ^ m * b ≤ εb ^ m)
    (hK : (g : ℝ) * 2 * (2 * C) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ k * y ≤ K) :
    ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k th)) x.2 *
      (if Disjoint (G x.1) (edgesOf (I x.1 ∪ D x.1)) ∧ ∃ t ∈ AsOf U k (G x.1) (A x.1) p q x.2,
        DmB K (((U k).card : ℝ) ^ ε) p ((U k).card : ℝ) r <
          (((Jcfg g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (r + 4)).filter
            (t ∈ ·)).card : ℝ) then 1 else 0) ≤
      ((U k).card : ℝ) ^ 3 * g * (2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) /
        (((U k).card : ℝ) ^ ε) ^ s) := by
  set n : ℝ := ((U k).card : ℝ) with hn'
  have hn0 : 0 < n := by have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; linarith
  set P : (Finset V → Bool) → ℝ := pw (bernLaw (resPi U k th))
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hP1 : ∑ ω, P ω = 1 := sum_pw (isPMF_bernLaw hth)
  have hwd' := GWD.prod (μ := P) hwd hP1
  have hne : ∀ x : Θ × (Finset V → Bool), ν x.1 * P x.2 ≠ 0 → ν x.1 ≠ 0 :=
    fun x h h0 => h (by rw [h0, zero_mul])
  have hj : (r + 4) - 3 = r + 1 := by omega
  have hyz' : n ^ β ≤ y * p ^ (3 * (r + 4 - 3)) * n := by rw [hj]; exact hyz
  have h := jdeg_whp_pos (j := r + 4) (γ := n ^ ε) (s := s)
    (G := fun x : Θ × (Finset V → Bool) => G x.1)
    (As := fun x => AsOf U k (G x.1) (A x.1) p q x.2) (F := F) hU hn
    (fun x => mul_nonneg (hν x.1) (hP0 x.2)) (fun x hx => h3 x.1 (hne x hx)) hwd' hp0 hp1 hC hb
    hy hws (by omega) hyz' hεb0 hεb hbε (Real.rpow_pos_of_pos hn0 ε)
    (fun x hx => AsOf_spec x.2 (hamb x.1 (hne x hx)).1 (hamb x.1 (hne x hx)).2)
    (fun x hx e he => ((hamb x.1 (hne x hx)).1 e he).1)
  refine le_trans (sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (hν x.1) (hP0 x.2))) h
  refine ite_one_zero_mono fun ⟨hd, t, ht, hlt⟩ => ⟨hd, t, ht, lt_of_le_of_lt ?_ hlt⟩
  rw [hj]
  unfold DmB
  have hγ : 0 ≤ n ^ ε := Real.rpow_nonneg hn0.le ε
  have hpp : 0 ≤ p ^ (3 * (r + 1)) := pow_nonneg hp0 _
  have hnn : 0 ≤ n ^ (r + 1) := pow_nonneg hn0.le _
  have e1 : (g : ℝ) * (2 * n ^ ε * ((2 * C) ^ (4 * g) * (2 ^ g * ((g : ℝ) + 1) ^ k * y *
      p ^ (3 * (r + 1)) * n ^ (r + 1)))) =
      ((g : ℝ) * 2 * (2 * C) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ k * y) * n ^ ε *
        p ^ (3 * (r + 1)) * n ^ (r + 1) := by ring
  rw [e1]
  gcongr

end KSSS.Sec9
