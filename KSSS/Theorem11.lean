/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10Vortex
public import KSSS.Sec10InitD
public import KSSS.Sec10Iter

/-!
# Theorem 1.1: high-girth Steiner triple systems exist

* `IsSTS`: Steiner triple systems;
* **`theorem_1_1`**: for every `g` and every sufficiently large `N ≡ 1, 3 (mod 6)` there is a Steiner triple
  system of order `N` without `(j, j − 2)`-configurations, `4 ≤ j ≤ g`.
-/

@[expose] public section

namespace KSSS

open Finset

/-- `𝓣` is a Steiner triple system on the vertex set `V`: a set of triples such that every pair of vertices
is included in exactly one triple. -/
def IsSTS {V : Type*} (𝓣 : Finset (Finset V)) : Prop :=
  (∀ T ∈ 𝓣, T.card = 3) ∧ ∀ e : Finset V, e.card = 2 → ∃! T, T ∈ 𝓣 ∧ e ⊆ T

theorem GirthGT.mono {V : Type*} [DecidableEq V] {𝓣 : Finset (Finset V)} {g g' : ℕ}
    (h : GirthGT 𝓣 g') (hg : g ≤ g') : GirthGT 𝓣 g :=
  fun j h4 hj => h j h4 (hj.trans hg)

namespace Sec10

open KSSS.P810 KSSS.Sec9

/-- Data at stage `ℓ` give a Steiner triple system of girth greater than `g`. -/
theorem finish {g M ℓ : ℕ} {V : Type} [Fintype V] [DecidableEq V]
    {U : ℕ → Finset V} {𝓑 EH : Finset (Finset V)} {X₀ : Finset V} (h : Planted g M 𝓑 EH (U ℓ) X₀)
    (hN : Fintype.card V % 6 = 1 ∨ Fintype.card V % 6 = 3) {p q ξ C b : ℝ} (hξ : ξ < 1)
    {Z : Type} [Fintype Z] {μ : Z → ℝ} {G A I D : Z → Finset (Finset V)}
    (hgood : IterGood (Gab EH) U ℓ g (Fab g 𝓑) ℓ p q ξ C b μ G A I D)
    (hinv : DataInv (Gab EH) (Aab EH 𝓑) μ G A I D) :
    ∃ 𝓣 : Finset (Finset V), IsSTS 𝓣 ∧ GirthGT 𝓣 g := by
  classical
  obtain ⟨h0, h1, hamb, -, -, hfail⟩ := hgood
  obtain ⟨z, hz, hIG2⟩ : ∃ z, μ z ≠ 0 ∧ IG2 g (Fab g 𝓑) (I z) (D z) := by
    by_contra hcon
    push Not at hcon
    have h2 : ∑ z, μ z ≤ ξ := by
      refine le_trans (sum_le_sum fun z _ => ?_) hfail
      by_cases hz : μ z = 0
      · rw [hz, zero_mul]
      · rw [if_neg fun h3 => hcon z hz h3.1, mul_one]
    linarith
  obtain ⟨-, h2, h3⟩ := hinv z hz
  obtain ⟨𝓣, h4, h5, h6⟩ := final_absorb h hN h2 hIG2.2.1
    (fun j hj S hS => hIG2.2.2 j hj S (mem_Fab.2 hS))
    (fun e he heC => ((hamb z hz).1 e (h3 e he heC)).2)
  exact ⟨𝓣, ⟨h4, h5⟩, h6⟩

end Sec10

open Sec10 P810 in
/-- **Theorem 1.1** (Kwan–Sah–Sawhney–Simkin; conjectured by Erdős in 1973). Given `g ∈ ℕ`, there is
`N₀ ∈ ℕ` such that for every `N ≥ N₀` congruent to `1` or `3` modulo `6` there is a Steiner triple system of
order `N` which contains no `(j, j − 2)`-configuration (`j − 2` triples spanning at most `j` vertices) for any
`4 ≤ j ≤ g`; that is, a Steiner triple system of girth greater than `g`. In the paper: "The girth of a triple
system is the smallest integer `g ≥ 4` for which it has a `(g, g − 2)`-configuration" (infinite if there is
none). -/
theorem theorem_1_1 (g : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 1 ∨ N % 6 = 3) →
      ∃ 𝓣 : Finset (Finset (Fin N)), IsSTS 𝓣 ∧ ∀ j, 4 ≤ j → j ≤ g → ¬ HasConfig 𝓣 j := by
  obtain ⟨Mf, hset⟩ := sec10_setup
  obtain ⟨β₀, ρ₀, ν₀, hβ₀, hρ₀, hν₀, hiter⟩ := prop_9_6_iter
  set g' := max g 4 with hg'
  have hg4 : 4 ≤ g' := le_max_right _ _
  set β := min (β₀ g') 1 with hβ
  have hβ0 : 0 < β := lt_min (hβ₀ g') one_pos
  set ρ := min (ρ₀ g' β) (1 / 4) with hρ
  have hρ0 : 0 < ρ := lt_min (hρ₀ g' β hβ0) (by norm_num)
  have hρ4 : ρ ≤ 1 / 4 := min_le_right _ _
  set ν := ν₀ g' ρ with hν
  have hν0 : 0 < ν := hν₀ g' ρ hρ0
  obtain ⟨ℓ, Cws, N₁, hsetup⟩ := hset g' hg4 β ρ hβ0 (min_le_right _ _) hρ0 hρ4
  have hζ : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ)⁻¹ := by positivity
  obtain ⟨c₀, q₀, ξ₀, b₀, N₂, hc₀, hq₀, hξ₀, hb₀, hbS, hinit⟩ :=
    init_stage g' hg4 (Mf g') ℓ hν0 hζ
  obtain ⟨C, ξ, b, N₃, -, hξ, -, -, hstage⟩ := hiter g' β ρ ν hg4 hβ0 (min_le_left _ _) hρ0
    (min_le_left _ _) (by linarith) hν0 le_rfl ℓ Cws (Cini g') c₀ q₀ ξ₀ b₀
    (by linarith [Cini_one g']) hc₀ hq₀ hξ₀ hb₀ hbS ℓ le_rfl
  obtain ⟨N₄, hN₄⟩ := Filter.eventually_atTop.1 (hξ.eventually (gt_mem_nhds one_pos))
  refine ⟨max (max N₁ N₂) (max N₃ N₄), fun N hN hN6 => ?_⟩
  have hcard : Fintype.card (Fin N) = N := Fintype.card_fin N
  have hN1 : N₁ ≤ Fintype.card (Fin N) := by rw [hcard]; omega
  have hN2 : N₂ ≤ Fintype.card (Fin N) := by rw [hcard]; omega
  have hN3 : N₃ ≤ Fintype.card (Fin N) := by rw [hcard]; omega
  have hN4 : N₄ ≤ Fintype.card (Fin N) := by rw [hcard]; omega
  have hN6' : Fintype.card (Fin N) % 6 = 1 ∨ Fintype.card (Fin N) % 6 = 3 := by rwa [hcard]
  obtain ⟨U, 𝓑, EH, X₀, hpl, hsz, hvor, hstr⟩ := hsetup (Fin N) hN1
  obtain ⟨p, q, hp1, hp2, hq1, hq2, Θ, _, μ, G, A, I, hgood, hinv⟩ :=
    hinit (Fin N) U 𝓑 EH X₀ hN2 hN6' hpl hsz hvor
  obtain ⟨Z, _, μ', G', A', I', D', hgood', hinv'⟩ := hstage (Fin N) U (Fab g' 𝓑) p q hN3 hstr hp1 hp2
    hq1 hq2 (Gab EH) (Aab EH 𝓑) Θ μ G A I (fun _ => ∅) hgood (fun θ _ => by
      rw [union_empty]; exact hinv θ)
  obtain ⟨𝓣, h1, h2⟩ := finish hpl hN6' (hN₄ _ hN4) hgood' hinv'
  exact ⟨𝓣, h1, h2.mono (le_max_left _ _)⟩

end KSSS
