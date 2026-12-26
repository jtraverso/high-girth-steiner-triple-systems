/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9AsmC

/-!
# §9, stages A–C assembled: property A3 with high probability

**`stage_ABC`**: on the space `Θ × Ω_R × Ω_e` (random data, reserve coins, coupling coins), the
probability that

* the good event of stages A–B fails (`GoodAB`: IG2–IG4, Lemma 4.1 on `G*`, the degrees of the
  `𝔍_{r+4}`, the rounds of the coupled regularization), or
* the coupling coins are bad (`𝔉^sup(e)` not `7n^β`-well-spread), or
* the conclusion (A3) of Theorem 8.1 fails for the data `(𝓘 ∪ 𝓓, G*, 𝒜*, 𝔍*)`

is at most `3η + ζ + h₈₁`, with `η` the averaged failure of the good event (`fail_AB`: `ξ_p` (the
probability that IG2–IG4 fail, separate from the typicality error `ξ` so that the bound is
`n^{−ω(1)}` on the measure conditioned on IG2–IG4), stage A,
the degrees of the `𝔍_{r+4}`, the rounds), `ζ` the bound of `fsup_fail` and `h₈₁` the error term of
Theorem 8.1. The proof is `asm_abstract`: for every coin `e` outside the bad set whose good event
has probability `≥ 1/2`, `stage_C` (Theorem 8.1 on the conditioned space `Θ × Ω_R`, with
`out84_good` at every good outcome and `wd_ID` for the well-distributedness of `𝓘 ∪ 𝓓`).

The constants `β₈, K₈, α₈` are those of Theorem 8.1 for `g` and `C₈₄`; `β ≤ β₈` and
`7n^β ≤ n^{β₈}` (the paper takes `β` small with respect to Theorem 8.1).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process

universe u v

/-- `if` with two different decidability instances of equivalent propositions. -/
theorem ite_congr' {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) {a b : ℝ} :
    (if p then a else b) = if q then a else b := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

set_option maxHeartbeats 1000000 in
open Classical in
/-- **Stages A–C of the proof of Prop. 9.6**: property A3 holds with high probability over
`(θ, R, e)`, with an explicit failure bound. -/
theorem stage_ABC (g : ℕ) (hg : 4 ≤ g) (C84 : ℝ) (hC84 : 0 < C84) :
    ∃ β8 : ℝ, (0 < β8 ∧ β8 ≤ 1) ∧ ∃ K8 : ℝ, 0 < K8 ∧ ∀ M : ℕ, ∃ α8 : ℝ, 0 < α8 ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (ℓ : ℕ) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (G A I D : Θ → Finset (Finset V)) (p q ξ ξp Cw b y εb β K ε th CA : ℝ) (s : ℕ),
        IsVortex U (k + 1) → k < ℓ → (∀ θ, 0 ≤ ν θ) → ∑ θ, ν θ = 1 →
        (∀ θ, ν θ ≠ 0 → (∀ x ∈ G θ, x.card = 2 ∧ x ⊆ U k) ∧
          (∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ) ∧ (∀ t ∈ I θ ∪ D θ, t.card = 3)) →
        (∃ EG, GWD EG U k p Cw b ν G I D) →
        ∑ θ, ν θ * (if IG2 g F (I θ) (D θ) ∧ IterTyp U k ℓ (G θ) (A θ) p q ξ 4 ∧
          IG4 g F (G θ) (A θ) (I θ) (D θ) then 0 else 1) ≤ ξp →
        (∀ j ∈ Icc 4 g, IsWellSpread U k j y (((U k).card : ℝ) ^ β) (F j)) →
        n₀ ≤ (U k).card → (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        0 ≤ p → p < 1 → ((U k).card : ℝ) ^ (-(1 / 6 : ℝ)) < p * √q → 0 < q → q ≤ 1 →
        0 ≤ ξ → ξ ≤ 1 / 8 → 0 < th → th ≤ 1 → 4 ≤ CA * q ^ 6 → 2 ≤ CA →
        (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8 →
        4 * (2 * th * (U k).card) ≤ p ^ 4 * q ^ 6 * (U k).card / 4 →
        ξ * (p ^ 2 * q * (U k).card) + (1 + ξ) * (p ^ 2 * q * (U (k + 1)).card) +
          2 * (2 * th * (U k).card) ≤ p ^ 2 * q * (U k).card / (12 * CA ^ 5) →
        SlackB g K β ε C84 ((U k).card : ℝ) p q → 0 ≤ β → β ≤ β8 → β ≤ 1 →
        7 * ((U k).card : ℝ) ^ β ≤ ((U k).card : ℝ) ^ β8 → 4 * Cw ≤ ((U k).card : ℝ) ^ β8 →
        0 ≤ y → y ≤ ((U k).card : ℝ) ^ β →
        (∀ r < g - 3, ((U k).card : ℝ) ^ β ≤ y * p ^ (3 * (r + 1)) * (U k).card) →
        1 ≤ 2 * Cw → 0 ≤ b → 0 ≤ εb →
        εb * (((U k).card ^ 2 + Fintype.card V ^ 3 + 1 : ℕ) : ℝ) ^ (4 * g) ≤ 1 →
        (∀ m ≤ 4 * g * s, (2 * Cw) ^ m * b ≤ εb ^ m) →
        (g : ℝ) * 2 * (2 * Cw) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ k * y ≤ K →
        ∑ e : Fin (g - 3) → Finset (Finset V) → Bool, PeB U k β e *
          ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k th)) x.2 *
            (if GoodAB U k ℓ g F p q ξ K ε β (g - 3) (G x.1) (A x.1) (I x.1) (D x.1) x.2 e ∧
              ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2)
                (Jout g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (g - 3) e) ∧
              ¬ (∃ j ∈ Icc 4 g, ¬ IsWellSpread U k j (7 * ((U k).card : ℝ) ^ β)
                (7 * ((U k).card : ℝ) ^ β) (Fsup U k F e j)) then 0 else 1) ≤
          3 * (ξp + (U (k + 1)).card * Real.exp (-(th * (U k).card / 4)) +
            ((g - 3 : ℕ) : ℝ) * (((U k).card : ℝ) ^ 3 * g *
              (2 * ((4 * g * s : ℕ) : ℝ) ^ (4 * g * s) / (((U k).card : ℝ) ^ ε) ^ s)) +
            ∑ r ∈ range (g - 3), 3 * ((U k).card : ℝ) ^ (3 * (r + 2)) *
              Real.exp (-(Real.log ((U k).card : ℝ) ^ 2 / 342))) +
          ((g : ℝ) - 3) * (((Fintype.card V : ℝ) ^ 3 + 1) ^ g *
            (3 * Real.exp (-(((U k).card : ℝ) ^ β / 4)) +
              ((((U k).card : ℝ) ^ β) ^ 2 / ((U k).card : ℝ)) ^ ⌈((U k).card : ℝ) ^ β⌉₊)) +
          h81 (Fintype.card V) (U k).card b α8 β8 := by
  obtain ⟨β8, hβ8, K8, hK8, h8⟩ := stage_C.{u, max u v} g hg C84 hC84
  refine ⟨β8, hβ8, K8, hK8, fun M => ?_⟩
  obtain ⟨α8, hα8, h8'⟩ := h8 M
  refine ⟨α8, hα8, fun k => ?_⟩
  obtain ⟨nC, hnC⟩ := h8' k
  obtain ⟨nA, hnA⟩ := stage_A_whp.{u}
  refine ⟨max nC nA, fun V _ _ Θ _ U ℓ F ν G A I D p q ξ ξp Cw b y εb β K ε th CA s hU hkℓ hν hν1
    hamb ⟨EG, hwd⟩ hIG hws hn₀ hNM hp0 hp1 hpL hq0 hq1 hξ0 hξ hth0 hth1 hCA hCA2 hU1 hΔs hdeg hsl hβ0
    hββ hβ1 h7 h4C hy hyn hyz hCw hb hεb0 hεb hbε hK => ?_⟩
  have hUk : IsVortex U k := ⟨hU.1, fun i hi => hU.2 i (by omega)⟩
  have hsub : U (k + 1) ⊆ U k := hU.2 k (lt_add_one k)
  set n : ℝ := ((U k).card : ℝ) with hn
  have hn1 : (1 : ℝ) ≤ n := hsl.1
  have hn1N : 1 ≤ (U k).card := Nat.one_le_cast.mp hn1
  have hth : ∀ x, 0 ≤ resPi U k th x ∧ resPi U k th x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  set P : (Finset V → Bool) → ℝ := pw (bernLaw (resPi U k th)) with hP
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hP1 : ∑ ω, P ω = 1 := sum_pw (isPMF_bernLaw hth)
  have hμ0 : ∀ x : Θ × (Finset V → Bool), 0 ≤ ν x.1 * P x.2 :=
    fun x => mul_nonneg (hν x.1) (hP0 x.2)
  have hμ1 : ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 = 1 := by
    have := sum_prod_fst ν P hP1 (fun _ => (1 : ℝ))
    simp only [mul_one] at this
    rw [this, hν1]
  have hne : ∀ x : Θ × (Finset V → Bool), ν x.1 * P x.2 ≠ 0 → ν x.1 ≠ 0 :=
    fun x h h0 => h (by rw [h0, zero_mul])
  have hamb' : ∀ θ, ν θ ≠ 0 → (∀ x ∈ G θ, x.card = 2 ∧ x ⊆ U k) ∧
      ∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ := fun θ h => ⟨(hamb θ h).1, (hamb θ h).2.1⟩
  have h3 : ∀ θ, ν θ ≠ 0 → ∀ t ∈ I θ ∪ D θ, t.card = 3 := fun θ h => (hamb θ h).2.2
  have hCw0 : 0 ≤ Cw := by linarith
  have hK0 : 0 ≤ K := by
    have h2C : 0 ≤ 2 * Cw := by linarith
    have : 0 ≤ (g : ℝ) * 2 * (2 * Cw) ^ (4 * g) * 2 ^ g * ((g : ℝ) + 1) ^ k * y := by
      have := pow_nonneg h2C (4 * g)
      positivity
    linarith
  have hF : ∀ j ∈ Icc 4 g, IsWellSpread U k j (n ^ β) (n ^ β) (F j) :=
    fun j hj => IsWellSpread.mono (hws j hj) hyn le_rfl
  -- the averaged failure of the good event
  have hSA : ∀ θ, ν θ ≠ 0 → IterTyp U k ℓ (G θ) (A θ) p q ξ 4 →
      ∑ ω, P ω * (if RegOut (GsOf U k (G θ) ω) (Astar0 (A θ) (GsOf U k (G θ) ω))
        (AsOf U k (G θ) (A θ) p q ω) (U k).card (p * √q) then 0 else 1) ≤
        (U (k + 1)).card * Real.exp (-(th * (U k).card / 4)) := by
    intro θ hθ hT
    have h := hnA V U k ℓ (G θ) (A θ) p q ξ th CA (le_of_max_le_right hn₀) hkℓ (hamb θ hθ).1
      (hamb θ hθ).2.1 hT hpL hp1 hp0 hq0 hq1 hξ0 (by linarith) hCA hCA2 hth0 hth1
      (by have : (0 : ℝ) ≤ n := by linarith
          linarith) hΔs hdeg
    refine le_trans (le_of_eq ?_) h
    unfold pProb pE
    refine sum_congr rfl fun ω _ => ?_
    congr 1
    exact ite_not_one_zero.symm
  have hSA0 : 0 ≤ ((U (k + 1)).card : ℝ) * Real.exp (-(th * (U k).card / 4)) := by positivity
  have hη := fail_AB (T := g - 3) (C := C84) (K := K) (ε := ε) (β := β) (F := F) (g := g)
    hν hν1 hth hamb' hIG hSA0 hSA
    (fun r hr => jd_bound (s := s) r hUk hn1N hν hth h3 hamb' hwd hp0 hp1.le hCw hb hy hws
      (hyz r hr) hεb0 hεb hbε hK) hkℓ hsub hξ0 hξ hU1 hq0 hβ1 hsl
  -- the bad coins
  have hζ := fsup_fail hg hn1N hβ0 hβ1 hF (g - 3) le_rfl
  refine le_trans (le_of_eq ?_) (asm_abstract (PeB U k β) (PeB_nonneg hn1N hβ1)
    (sum_PeB hn1N hβ1 (g - 3))
    (fun x : Θ × (Finset V → Bool) => ν x.1 * P x.2) hμ0 hμ1
    (fun e x => GoodAB U k ℓ g F p q ξ K ε β (g - 3) (G x.1) (A x.1) (I x.1) (D x.1) x.2 e)
    (fun e x => A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2)
      (Jout g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (g - 3) e))
    (fun e => ∃ j ∈ Icc 4 g, ¬ IsWellSpread U k j (7 * n ^ β) (7 * n ^ β) (Fsup U k F e j))
    hη (le_trans (le_of_eq ?_) hζ) ?_ (h81_nonneg _ _ _ _ _))
  · refine sum_congr rfl fun e _ => ?_
    congr 1
    refine sum_congr rfl fun x _ => ?_
    congr 1
    exact ite_congr' Iff.rfl
  · refine sum_congr rfl fun e _ => ?_
    unfold PeB pjB
    congr 1
    exact ite_congr' Iff.rfl
  -- Theorem 8.1 for every good coin
  intro e hEB hhalf
  push_neg at hEB
  have hwsC : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread U k j (n ^ β8) (n ^ β8) (Fsup U k F e j) :=
    fun j h4 hjg => IsWellSpread.mono (hEB j (mem_Icc.2 ⟨h4, hjg⟩)) h7 h7
  have hwdC : ∀ Ds : Finset (Finset V), Ds.Nonempty → (∀ T ∈ Ds, T.card = 3) →
      2 * ∑ x : Θ × (Finset V → Bool), ν x.1 * P x.2 *
        (if Ds ⊆ I x.1 ∪ D x.1 then 1 else 0) ≤ (n ^ β8) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b) :=
    fun Ds hDs hD3 => wd_ID hUk hn1N hμ0 (fun x hx => h3 x.1 (hne x hx))
      (StrongWD.prod hwd.2 hP1) hp0 hp1.le hCw0 hb h4C Ds hDs hD3
  refine hnC V (Θ × (Finset V → Bool)) U (Fsup U k F e) (fun x => ν x.1 * P x.2)
    (fun x => I x.1 ∪ D x.1) (fun x => GsOf U k (G x.1) x.2)
    (fun x => AsOf U k (G x.1) (A x.1) p q x.2)
    (fun x => Jout g F (AsOf U k (G x.1) (A x.1) p q x.2) (I x.1 ∪ D x.1) (g - 3) e) b
    (fun x => GoodAB U k ℓ g F p q ξ K ε β (g - 3) (G x.1) (A x.1) (I x.1) (D x.1) x.2 e)
    hUk hμ0 hμ1 hhalf hwsC hb hwdC ?_ (le_of_max_le_left hn₀) hNM
  intro x hgood hx0
  have hθ := hne x hx0
  obtain ⟨⟨hIG2, hTyp, hIG4⟩, hreg, hjd, hnb⟩ := hgood
  exact out84_good hg e rfl hkℓ hsub (hamb x.1 hθ).1 (hamb x.1 hθ).2.1 (h3 x.1 hθ) hIG2.2.1
    hIG4.1 (fun y hy => (mem_filter.1 hy).2.1) hTyp hξ0 hξ hU1 hreg hq0 hq1 hK0 hββ hsl hjd hnb

end KSSS.Sec9
