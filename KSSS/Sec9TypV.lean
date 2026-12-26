/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypR

/-!
# §9.3: the per-vertex typicality conditions of `mcond_whp` (deterministic)

At an outcome of the first four layers, for `v ∈ U_k ∖ U_{k+1}` with `W = W_v` (uncovered by
`𝓜* ∪ 𝓜†`), **`typ_vertex`** derives the conditions that `mcond_whp` needs at `v` (apart from the
`Λ`-bound of A4 and the law of the sparsification), from

* IG3 at `v` (`|X₀|`, `|E_a|`, `|E_{ab}|` with relative error `ξ`),
* the reserve counts `ResCnt v` (additive error `t`),
* the process bound `|uncX v| + deg_L(v) ≤ D` (`unc_term`, `deg_term`), through `Wv_sdiff_le`,
* `|W_v|` even (`Wv_even`),

under the parameter conditions `max(n₀, w₀) ≤ r(1 − ξ)p n₁ − t − D`, `w₀^{−1/3} ≤ pq`,
`2t + 2rξp³q² n₁ + 2D ≤ ξ'(pq)² w₀` and `d ≤ ξ' w₀^γ` (with `ξ'` the `ξ` of Lemma 5.4):
`w₀ ≤ |W_v| ≤ r(1 + ξ)p n₁ + t + D`, `W_v ⊆ U_{k+1}`, and Lemma 5.4 bounds the failure of `RobustPM(d)` in the
sparsified link graph by `e^{−w₀^γ/240}`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **The per-vertex conditions of `mcond_whp`.** -/
theorem typ_vertex {ξ5 γ : ℝ} {n₀ : ℕ}
    (h54 : ∀ (W : Finset V) (G : SimpleGraph ↥W) [DecidableRel G.Adj]
      (p : ℝ), n₀ ≤ Fintype.card ↥W → Even (Fintype.card ↥W) →
      (Fintype.card ↥W : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ5 →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card ↥W : ℝ) ^ γ / (p * Fintype.card ↥W)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ5 * (Fintype.card ↥W : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card ↥W : ℝ) ^ γ / 240)))
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hξ5 : 0 ≤ ξ5)
    {U : ℕ → Finset V} {k : ℕ} {G A Ms Md : Finset (Finset V)} {ω : Finset V → Bool} {v : V}
    (hv : v ∈ U k \ U (k + 1)) {p q r ξ t D d : ℝ} {w0 : ℕ}
    (hA3 : ∀ T ∈ A, T.card = 3)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hξ0 : 0 ≤ ξ)
    (hX0 : |((nbrIn G v (U (k + 1))).card : ℝ) - p * (U (k + 1)).card| ≤
      ξ * (p * (U (k + 1)).card))
    (hEa : ∀ a ∈ Wv U k G (Ms ∪ Md) v, |((extIn A {{v, a}} (U (k + 1))).card : ℝ) -
      p ^ 2 * q * (U (k + 1)).card| ≤ ξ * (p ^ 2 * q * (U (k + 1)).card))
    (hEab : ∀ a ∈ Wv U k G (Ms ∪ Md) v, ∀ b ∈ Wv U k G (Ms ∪ Md) v, a ≠ b →
      |((extIn A {{v, a}, {v, b}} (U (k + 1))).card : ℝ) -
        p ^ 3 * q ^ 2 * (U (k + 1)).card| ≤ ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card))
    (hRC : ResCnt U k G A ω r t v)
    (hMsR : Disjoint (edgesOf Ms) (resR U k G ω))
    (hMd : ∀ T ∈ Md, T.card = 3 ∧ T ⊆ U k ∧ T \ U (k + 1) ∈ tEdges T ∧
      T \ U (k + 1) ∈ G ∧ T \ U (k + 1) ∉ edgesOf Ms)
    (hMdd : ∀ T ∈ Md, ∀ T' ∈ Md, T ≠ T' → Disjoint (tEdges T) (tEdges T'))
    (hD : ((uncX U k (Gstar U k G (resR U k G ω)) Ms v).card : ℝ) +
      (degL (leftE U k G Ms) v).card ≤ D)
    (hev : Even (Wv U k G (Ms ∪ Md) v).card)
    (hw0n : (n₀ : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - D)
    (hw0w : (w0 : ℝ) ≤ r * ((1 - ξ) * p * (U (k + 1)).card) - t - D)
    (hw01 : 1 ≤ w0) (hpq : (w0 : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q)
    (he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * D ≤
      ξ5 * (p * q) ^ 2 * w0)
    (hd : d ≤ ξ5 * (w0 : ℝ) ^ γ) (hsp1 : spP (p * q) γ w0 ≤ 1) :
    w0 ≤ (Wv U k G (Ms ∪ Md) v).card ∧ ((Wv U k G (Ms ∪ Md) v).card : ℝ) ≤
        r * ((1 + ξ) * p * (U (k + 1)).card) + t + D ∧
      Wv U k G (Ms ∪ Md) v ⊆ U (k + 1) ∧
      pProb (bernLaw (fun _ : ↥(linkG A v (Wv U k G (Ms ∪ Md) v)).edgeFinset =>
          spP (p * q) γ (Wv U k G (Ms ∪ Md) v).card))
        (fun ζ => ¬ RobustPM (rsub (linkG A v (Wv U k G (Ms ∪ Md) v)) ζ) d) ≤
        Real.exp (-((w0 : ℝ) ^ γ / 240)) := by
  set W := Wv U k G (Ms ∪ Md) v with hWd
  obtain ⟨hR0, hRa, hRab⟩ := hRC
  have hWU : W ⊆ U (k + 1) := fun a ha => (mem_Wv.1 ha).1
  have hsd := (Wv_sdiff_le hv hMsR hMd hMdd).trans hD
  have hcard := Wv_card_ge (W := W) hr0 hX0 hR0 hsd
  have hw0 : w0 ≤ W.card := by
    have : (w0 : ℝ) ≤ W.card := hw0w.trans hcard
    exact_mod_cast this
  have hn0 : n₀ ≤ W.card := by
    have : (n₀ : ℝ) ≤ W.card := hw0n.trans hcard
    exact_mod_cast this
  have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hpq1 : p * q ≤ 1 := by nlinarith only [hp0, hp1, hq0, hq1]
  have hw0pos : (0 : ℝ) < w0 := by exact_mod_cast hw01
  have hWw : (w0 : ℝ) ≤ W.card := by exact_mod_cast hw0
  have he' : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * D ≤
      ξ5 * (p * q) ^ 2 * W.card :=
    he.trans (mul_le_mul_of_nonneg_left hWw (by positivity))
  have htyp := link_typ_det (W := W) hA3 hWU hp0 hp1 hq0 hq1 hr0 hξ0 hξ5 hX0 hEa hEab hR0
    (fun a ha => hRa a (hWU ha)) (fun a ha b hb _ => hRab a (hWU ha) b (hWU hb)) hsd he'
  have hc : (W.card : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p * q := by
    refine le_trans ?_ hpq
    exact Real.rpow_le_rpow_of_nonpos hw0pos hWw (by norm_num)
  have hsp1' : spP (p * q) γ W.card ≤ 1 := by
    rcases eq_or_lt_of_le hpq0 with h0 | h0
    · unfold spP; rw [← h0, zero_mul, div_zero]; norm_num
    · exact (spP_anti h0 hγ1 hw01 hw0).trans hsp1
  refine ⟨hw0, Wv_card_le hr0 hX0 hR0 hsd, hWU, ?_⟩
  exact link54_le h54 hγ0 hξ5 A v W hn0 hw0 hev hc hpq1 htyp hd hsp1'

end KSSS.Sec9
