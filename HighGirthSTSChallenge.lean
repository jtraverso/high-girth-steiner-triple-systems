/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat

/-!
# High-girth Steiner triple systems

M. Kwan, A. Sah, M. Sawhney, M. Simkin, *High-girth Steiner triple systems*, Annals of Mathematics
200 (2024), no. 3, 1059–1156 (arXiv:2201.04554).

* `KSSS.theorem_1_1`: Theorem 1.1. For every `g` there is `N₀` such that for every `N ≥ N₀` with
  `N ≡ 1` or `3 (mod 6)` there is a Steiner triple system of order `N` without
  `(j, j - 2)`-configurations for `4 ≤ j ≤ g`.

A triple system on `V` is a `Finset (Finset V)`, so its triples are distinct. `N₀` is not computed.
The file imports only Mathlib.
-/

@[expose] public section

namespace KSSS

open Finset

section Configurations

variable {V : Type*} [DecidableEq V]

/-- The vertex set `V(𝓢)` of a family of triples. -/
def vset (𝓢 : Finset (Finset V)) : Finset V := 𝓢.biUnion id

/-- `𝓢` is a `(j, j-2)`-configuration: `j - 2` triples spanning at most `j` vertices. -/
def IsConfig (j : ℕ) (𝓢 : Finset (Finset V)) : Prop :=
  𝓢.card + 2 = j ∧ (vset 𝓢).card ≤ j

/-- The triple system `𝓣` contains a `(j, j-2)`-configuration. -/
def HasConfig (𝓣 : Finset (Finset V)) (j : ℕ) : Prop :=
  ∃ 𝓢 ⊆ 𝓣, IsConfig j 𝓢

end Configurations

/-- `𝓣` is a Steiner triple system on the vertex set `V`: a set of triples such that every pair of vertices
is included in exactly one triple. -/
def IsSTS {V : Type*} (𝓣 : Finset (Finset V)) : Prop :=
  (∀ T ∈ 𝓣, T.card = 3) ∧ ∀ e : Finset V, e.card = 2 → ∃! T, T ∈ 𝓣 ∧ e ⊆ T

/-- **Theorem 1.1** (Kwan–Sah–Sawhney–Simkin; conjectured by Erdős). Given `g ∈ ℕ`, there is `N₀ ∈ ℕ`
such that for every `N ≥ N₀` congruent to `1` or `3` modulo `6` there is a Steiner triple system of order
`N` which contains no `(j, j - 2)`-configuration (`j - 2` triples spanning at most `j` vertices) for any
`4 ≤ j ≤ g`; that is, a Steiner triple system of girth greater than `g`. -/
theorem theorem_1_1 (g : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 1 ∨ N % 6 = 3) →
      ∃ 𝓣 : Finset (Finset (Fin N)), IsSTS 𝓣 ∧ ∀ j, 4 ≤ j → j ≤ g → ¬ HasConfig 𝓣 j := by
  sorry

end KSSS
