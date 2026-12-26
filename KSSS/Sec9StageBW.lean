/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Slack

/-!
# §9, stage B: the data of Theorem 8.1 at every good outcome

* `SlackB`: the slack inequalities of `stageB_slack` as one predicate (`slackB_ev`: they hold
  for `n ≥ n₀` in the regime of Prop. 9.6);
* `StrongWD.prod`: strong well-distributedness lifts to a product space `Θ × Ω` (the reserve
  coins are independent of `(𝓘, 𝓓)`);
* `hdeg_liftF_eq`: degrees of a family lifted to `↥𝒜*`;
* **`out84_good`**: at an outcome `(θ, R, e)` where IG2–IG4 hold (in the form used), stage A
  succeeded (`RegOut`), the degrees of every `𝔍_{r+4}` are `≤ D_r = DmB K n^ε p n r` (the event
  of `jdeg_whp`) and no round of the coupled regularization failed, the stage-B data
  `(𝓘 ∪ 𝓓, G*, 𝒜*, 𝔍*)` satisfy the per-outcome fields of Definition 8.2 (`Out84`) with respect
  to `𝔉^sup(e)`, with constant `C` and exponent `β₈₄ ≥ β`, provided `n = |U_k|` satisfies the
  slack inequalities (`SlackB`). All numerical hypotheses of `out84_stageB` and `rounds_good` are
  discharged here.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg

/-- The slack inequalities of stage B at `(n, p, q)` (the conclusion of `stageB_slack`). -/
def SlackB (g : ℕ) (K β ε C n p q : ℝ) : Prop :=
  1 ≤ n ∧ 0 < p ∧ p ≤ 1 ∧
  72 * 2 ^ g * (g : ℝ) * 96 ≤ p ^ 3 * q * n ^ 3 ∧
  576 ≤ δB g * (p ^ 3 * q * n) ∧
  18 * 96 ^ g * (K * n ^ ε) ≤ δB g * q ^ g * n ^ 2 ∧
  2 ^ (g + 2) * (g.factorial : ℝ) * 192 ^ g * (K * n ^ ε) ≤ q ^ g * n ^ β ∧
  9 * 24 ^ g * (K * n ^ ε) * p ≤ C * q ^ g ∧
  2 * (3 * Real.log n) ^ 2 * 24 ≤ n ^ (-1 / C) * (p ^ 2 * q * n) ∧
  24 ≤ p ^ 2 * q * n ∧
  24 * n ^ (1 - β) ≤ p ^ 2 * q * n ∧
  4 * n ^ (2 - β) ≤ p * n ^ 2 ∧
  4 * n ^ (-(1 / 4 : ℝ)) ≤ n ^ (-1 / C) ∧
  n ^ (-(1 / 4 : ℝ)) ≤ 1 / 2

/-- The slack inequalities hold for `n ≥ n₀` in the regime of Prop. 9.6. -/
theorem slackB_ev (g : ℕ) {K q₀ β ν c₀ ε C : ℝ} (hq₀ : 0 < q₀) (hK : 0 ≤ K) (hε : 0 < ε)
    (hεβ : 2 * ε ≤ β) (hβ1 : β ≤ 1) (hεc : 2 * ε ≤ c₀) (hν0 : 0 ≤ ν) (hνβ : 4 * ν ≤ β)
    (hν1 : 16 * ν ≤ 1) (hC : 8 ≤ C) :
    ∃ n₀ : ℕ, ∀ n p q : ℝ, (n₀ : ℝ) ≤ n → n ^ (-ν) ≤ p → p ≤ n ^ (-c₀) → q₀ ≤ q → q ≤ 1 →
      SlackB g K β ε C n p q :=
  stageB_slack g hq₀ hK hε hεβ hβ1 hεc hν0 hνβ hν1 hC

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

open Classical in
/-- **Strong well-distributedness on a product space** `Θ × Ω` (weights `ν θ · μ ω`, `μ` a
probability), for data depending only on `θ`. -/
theorem StrongWD.prod {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] {U : ℕ → Finset V} {k : ℕ}
    {p C b : ℝ} {ν : Θ → ℝ} {μ : Ω → ℝ} {I D : Θ → Finset (Finset V)}
    (h : StrongWD EG U k p C b ν I D) (hμ : ∑ ω, μ ω = 1) :
    StrongWD EG U k p C b (fun x : Θ × Ω => ν x.1 * μ x.2) (fun x => I x.1) (fun x => D x.1) := by
  intro Is Ds Es hI hD hID hE hED
  refine le_trans (le_of_eq ?_) (h Is Ds Es hI hD hID hE hED)
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun θ _ => ?_
  calc ∑ ω, ν θ * μ ω * (if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then 1 else 0)
      = ∑ ω, μ ω * (ν θ * (if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then 1 else 0)) :=
        sum_congr rfl fun ω _ => by ring
    _ = ν θ * (if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then 1 else 0) := by
        rw [← sum_mul, hμ, one_mul]

/-- `GWD` on a product space. -/
theorem GWD.prod {Θ Ω : Type*} [Fintype Θ] [Fintype Ω] {U : ℕ → Finset V} {k : ℕ}
    {p C b : ℝ} {ν : Θ → ℝ} {μ : Ω → ℝ} {G I D : Θ → Finset (Finset V)}
    (h : GWD EG U k p C b ν G I D) (hμ : ∑ ω, μ ω = 1) :
    GWD EG U k p C b (fun x : Θ × Ω => ν x.1 * μ x.2) (fun x => G x.1) (fun x => I x.1)
      (fun x => D x.1) :=
  ⟨fun x hx => h.1 x.1 fun h0 => hx (by simp only [h0, zero_mul]), StrongWD.prod h.2 hμ⟩

/-- Degrees of a lifted family. -/
theorem hdeg_liftF_eq (As : Finset (Finset V)) (𝓕 : Finset (Finset (Finset V)))
    (h𝓕 : ∀ S ∈ 𝓕, S ⊆ As) (v : ↥As) :
    hdeg (liftF As 𝓕) v = (𝓕.filter (fun S => v.1 ∈ S)).card := by
  unfold hdeg
  rw [← card_filter_liftF As 𝓕 h𝓕 (fun S => v.1 ∈ S)]
  congr 1
  refine filter_congr fun S _ => ?_
  exact (Finset.mem_map' (embW As)).symm

omit [Fintype V] in
theorem Jcfg_sub {g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {As ID : Finset (Finset V)} {j : ℕ}
    {S : Finset (Finset V)} (hS : S ∈ Jcfg g F As ID j) : S ⊆ As := by
  simp only [Jcfg, mem_filter, mem_powersetCard] at hS
  exact hS.1.1

/-- **Stage B at a good outcome**: the data of Theorem 8.1 (`Out84`). -/
theorem out84_good {U : ℕ → Finset V} {k ℓ g : ℕ} (hg : 4 ≤ g)
    {F : ℕ → Finset (Finset (Finset V))} {G A I D R As : Finset (Finset V)}
    {p q ξ K ε β β84 C : ℝ} {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) (hT : T = g - 3)
    (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k)
    (hG : ∀ x ∈ G, x.card = 2 ∧ x ⊆ U k) (hA : ∀ t ∈ A, t.card = 3 ∧ tEdges t ⊆ G)
    (hID3 : ∀ t ∈ I ∪ D, t.card = 3) (hlin : IsLinear (I ∪ D))
    (h4 : Disjoint G (edgesOf (I ∪ D))) (hR : ∀ x ∈ R, IsCross U k x)
    (hTyp : IterTyp U k ℓ G A p q ξ 4) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 8)
    (hU1 : (1 + ξ) * (U (k + 1)).card ≤ ((U k).card : ℝ) / 8)
    (hreg : RegOut (Gstar U k G R) (Astar0 A (Gstar U k G R)) As (U k).card (p * √q))
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hK : 0 ≤ K) (hββ : β ≤ β84)
    (hsl : SlackB g K β ε C ((U k).card : ℝ) p q)
    (hjd : ∀ r < T, ∀ t ∈ As, (((Jcfg g F As (I ∪ D) (r + 4)).filter (t ∈ ·)).card : ℝ) ≤
      DmB K (((U k).card : ℝ) ^ ε) p ((U k).card : ℝ) r)
    (hnb : ¬ ∃ r : Fin T, rBad U k g F As (I ∪ D)
      (fun r => ((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * (r + 4) - 6)) r
      (Jst g F As (I ∪ D) T e r) (e r) ()) :
    Out84 U k g (Fsup U k F e) C β84 (I ∪ D) (Gstar U k G R) As (Jout g F As (I ∪ D) T e) := by
  obtain ⟨hn1, hp0, hp1, S0, S2a, S2b, S1, S3, S4, S4', S5, S6, hN1, hN1'⟩ := hsl
  set n : ℝ := ((U k).card : ℝ) with hn
  set Gs := Gstar U k G R
  have hn0 : 0 < n := by linarith
  have hGs : ∀ x ∈ Gs, x ∈ G := fun x hx => (mem_Gstar.1 hx).1
  have hGs2 : ∀ x ∈ Gs, x.card = 2 := fun x hx => (hG x (hGs x hx)).1
  have hA' : ∀ t ∈ As, t.card = 3 ∧ tEdges t ⊆ Gs := by
    intro t ht
    obtain ⟨htA, hts⟩ := mem_filter.1 (hreg.1 ht)
    exact ⟨(hA t htA).1, hts⟩
  have hAs : ∀ t ∈ As, t.card = 3 ∧ t ⊆ U k := fun t ht =>
    ⟨(hA' t ht).1, tri_subset_U (fun x hx => hG x (hGs x hx)) hA' ht⟩
  -- `p n² ≤ 4 |E(G*)|`
  have hmG := card_Gstar_ge hkℓ hsub hG hR hTyp
  have hm : p * n ^ 2 ≤ 4 * (Gs.card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hU1 (by positivity : (0 : ℝ) ≤ p * n)
    have h2 := mul_le_mul_of_nonneg_right hξ (by positivity : (0 : ℝ) ≤ p * n * n)
    have h3 : (0 : ℝ) ≤ p * n * n := by positivity
    nlinarith
  have hm0 : 0 < (Gs.card : ℝ) := by
    have : 0 < p * n ^ 2 := by positivity
    linarith
  have hne : Gs.Nonempty := card_pos.1 (by exact_mod_cast hm0)
  -- `p² q n |E(G*)| ≤ 24 |𝒜*|`
  have h24 : p ^ 2 * q * n * Gs.card ≤ 24 * (As.card : ℝ) := by
    have hav := avg_regOut hGs2 hA' hne hreg.2
    rw [mul_pow, Real.sq_sqrt hq0.le] at hav
    have hc : 0 ≤ p ^ 2 * q * n / 4 := by positivity
    have hlo := (abs_le.1 hav).1
    have h1 : n ^ (-(1 / 4 : ℝ)) * (p ^ 2 * q * n / 4) ≤ 1 / 2 * (p ^ 2 * q * n / 4) :=
      mul_le_mul_of_nonneg_right hN1' hc
    have h2 : p ^ 2 * q * n / 8 ≤ 3 * (As.card : ℝ) / Gs.card := by linarith
    rw [le_div_iff₀ hm0] at h2
    linarith
  -- `|𝒜*| ≤ n³`
  have ha3 : (As.card : ℝ) ≤ n ^ 3 := by
    have hsub3 : As ⊆ (U k).powersetCard 3 := fun t ht =>
      mem_powersetCard.2 ⟨(hAs t ht).2, (hAs t ht).1⟩
    have h1 := card_le_card hsub3
    rw [card_powersetCard] at h1
    have h2 := Nat.choose_le_pow (U k).card 3
    rw [hn]; exact_mod_cast h1.trans h2
  obtain ⟨cA1, cA2, cA3, cN2, cN3, cN4, cN5⟩ := stageB_conds (an := As.card) (B := n ^ β)
    (Bm := n ^ (1 - β)) (B2 := n ^ (2 - β)) hg hn1 hp0 hp1 hq0 hq1 hK
    (Real.rpow_nonneg hn0.le ε) (Real.rpow_nonneg hn0.le (-1 / C)) hm0 hm h24 ha3 S0 S2a S2b S1
    S3 S4 S4' S5 S6
  have hcard : Fintype.card ↥As = As.card := Fintype.card_coe As
  set Dm := DmB K (n ^ ε) p n
  have hDm0 : ∀ r, 0 ≤ Dm r := fun r =>
    DmB_nonneg hK (Real.rpow_nonneg hn0.le ε) hp0.le hn0.le r
  have hD : ∀ r < T, ∀ v : ↥As, (hdeg (liftF As (Jcfg g F As (I ∪ D) (r + 4))) v : ℝ) ≤ Dm r := by
    intro r hr v
    rw [hdeg_liftF_eq As _ (fun S hS => Jcfg_sub hS) v]
    exact hjd r hr v.1 v.2
  have hJ := Jfin_good U k g F As (I ∪ D)
    (fun r => n ^ β / n ^ (2 * (r + 4) - 6)) hAs T e Dm hDm0 hD
    (fun r hr => by rw [hcard]; exact cA1 r (hT ▸ hr))
    (fun r hr => by rw [hcard]; exact cA2 r (hT ▸ hr))
    (fun r hr => by rw [hcard]; exact cA3 r (hT ▸ hr)) hnb
  have hβle : ∀ a : ℝ, n ^ (a - β84) ≤ n ^ (a - β) := fun a =>
    Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  refine out84_stageB e hT hG hA hID3 hlin h4 hreg Dm (fun r hr => (hJ r hr).1)
    (fun r hr => (hJ r hr).2) hN1 hN1' ?_ ?_ ?_ ?_
  · intro j hj; rw [hcard]; exact cN2 j hj
  · exact cN3
  · exact le_trans (mul_le_mul_of_nonneg_right (hβle 1) hm0.le) cN4
  · exact le_trans (hβle 2) cN5

end KSSS.Sec9
