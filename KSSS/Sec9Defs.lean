/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma86a
public import KSSS.WellSpread

/-!
# §9: definitions of the master iteration (Definitions 9.1–9.5)

All data are over a finite vertex type `V` (`N = |V|`) with a vortex `U₀ = V ⊇ U₁ ⊇ ⋯ ⊇ U_ℓ`;
graphs are sets of `2`-sets, triangles are `3`-sets. Random data are functions of a random
outcome `θ` of a finite type `Θ` with weights `ν` (as in `IsGood84`).

* `IterTyp` (Definition 9.1, iteration-typicality);
* `StrongWD` (Definition 9.2, strong well-distributedness of a random pair `(𝓘, 𝓓)`);
* `Structured` (Definition 9.3, `(ρ, β, ℓ)`-structured initial data, with the `O_{g,ℓ}(1)`
  constant of well-spreadness made explicit as `Cws`);
* `IterGood` (Definition 9.4, iteration-goodness for stage `k`);
* `updG`, `updA` (Definition 9.5, updating data).

Also: composition of a random outcome `θ` with a kernel `Ω θ` (`sum_sigma_weight`, `sigma_mass`),
the form in which every stage of the proof of Prop. 9.6 is run.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbours of `v` in `W` in the graph `G` (a set of `2`-sets). -/
def nbrIn (G : Finset (Finset V)) (v : V) (W : Finset V) : Finset V :=
  W.filter (fun u => ({v, u} : Finset V) ∈ G)

/-- The vertices `u ∈ W` with `uvw ∈ 𝒜` for every edge `vw ∈ Q`. -/
def extIn (A Q : Finset (Finset V)) (W : Finset V) : Finset V :=
  W.filter (fun u => ∀ e ∈ Q, insert u e ∈ A)

/-- **Definition 9.1** (`(p, q, ξ, h)`-iteration-typical with respect to `U_k ⊇ ⋯ ⊇ U_ℓ`). In the second
condition the paper allows every `Q ⊆ G[U_i]`; here no edge of `Q` lies inside `U_{i+1}`, which is all
that the proof of Proposition 9.6 uses. (For edges inside `U_ℓ = X` the condition is not available for
the initial data of §10: Prop. 8.10(2) excludes them, issue 68.) -/
def IterTyp (U : ℕ → Finset V) (k ℓ : ℕ) (G A : Finset (Finset V)) (p q ξ : ℝ) (h : ℕ) :
    Prop :=
  (∀ i, k ≤ i → i < ℓ → ∀ v ∈ U i,
    |((nbrIn G v (U i)).card : ℝ) - p * (U i).card| ≤ ξ * (p * (U i).card) ∧
    |((nbrIn G v (U (i + 1))).card : ℝ) - p * (U (i + 1)).card| ≤ ξ * (p * (U (i + 1)).card)) ∧
  (∀ i, k ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
    ∀ Q ⊆ G.filter (fun e => e ⊆ U i ∧ ¬ e ⊆ U (i + 1)),
    (vset Q).card ≤ h →
    |((extIn A Q (U i')).card : ℝ) - p ^ (vset Q).card * q ^ Q.card * (U i').card| ≤
      ξ * (p ^ (vset Q).card * q ^ Q.card * (U i').card))

open Classical in
/-- **Definition 9.2** (strongly `(p, C, b)`-well-distributed random pair `(𝓘, 𝓓)` with respect to
`U₀ ⊇ ⋯ ⊇ U_k`): for distinct triangles `I₁, …, I_s, D₁, …, D_t` and distinct edges
`e₁, …, e_r`, none of them an edge of a `D_j`,
`Pr[I's ∈ 𝓘, D's ∈ 𝓓, e's ∉ E(𝓘)] ≤ C^{s+t+r}(p^r N^{−s} Π_j p/|U_{lev D_j}| + b)`. The condition that no
`e_i` is an edge of a `D_j` is missing in the paper; without it the bound fails after one step of the
iteration (issue 64: an edge of `D₁ ∈ 𝓓` is automatically uncovered by `𝓘`). The edges `e_i` range over a
fixed (non-random) graph `EG` on the vertex set; the paper has all edges of `K_N` (`EG = K_N`), but for the
initial data of §10 the bound is only true for the edges of the graph that is being decomposed, since an
edge of the absorber is never covered by `𝓘` (issue 69). -/
def StrongWD {Θ : Type*} [Fintype Θ] (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (p C b : ℝ) (ν : Θ → ℝ)
    (I D : Θ → Finset (Finset V)) : Prop :=
  ∀ Is Ds Es : Finset (Finset V), (∀ T ∈ Is, T.card = 3) → (∀ T ∈ Ds, T.card = 3) →
    Disjoint Is Ds → (∀ e ∈ Es, e.card = 2 ∧ e ∈ EG) → Disjoint Es (edgesOf Ds) →
    ∑ θ, ν θ * (if Is ⊆ I θ ∧ Ds ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)) then 1 else 0) ≤
      C ^ (Is.card + Ds.card + Es.card) *
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) + b)

/-- `StrongWD` for the edges of a fixed graph `EG` containing the random graph `G`. -/
abbrev GWD {Θ : Type*} [Fintype Θ] (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (p C b : ℝ)
    (ν : Θ → ℝ) (G I D : Θ → Finset (Finset V)) : Prop :=
  (∀ θ, ν θ ≠ 0 → G θ ⊆ EG) ∧ StrongWD EG U k p C b ν I D

/-- **Definition 9.3** (`(ρ, β, ℓ)`-structured initial data `(U₀, …, U_ℓ, 𝔉₄, …, 𝔉_g)`), with the
well-spreadness constant `Cws` explicit: `|U_k| = ⌊|U_{k−1}|^{1−ρ}⌋` and every `𝔉_j` consists of
sets of `j − 2` edge-disjoint triangles and is `(Cws, |U_k|^β)`-well-spread with respect to
`U₀ ⊇ ⋯ ⊇ U_k` for every `k ≤ ℓ`. -/
def Structured (U : ℕ → Finset V) (ℓ : ℕ) (ρ β : ℝ) (g : ℕ) (Cws : ℝ)
    (F : ℕ → Finset (Finset (Finset V))) : Prop :=
  IsVortex U ℓ ∧
  (∀ k, 1 ≤ k → k ≤ ℓ → (U k).card = ⌊((U (k - 1)).card : ℝ) ^ (1 - ρ)⌋₊) ∧
  ∀ j ∈ Icc 4 g, ∀ k ≤ ℓ, IsWellSpread U k j Cws (((U k).card : ℝ) ^ β) (F j)

/-- `𝓘 ∪ 𝓓` contains no configuration of `⋃_{j=4}^g 𝔉_j`. -/
def AvoidsF (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (𝓣 : Finset (Finset V)) : Prop :=
  ∀ j ∈ Icc 4 g, ∀ S ∈ F j, ¬ S ⊆ 𝓣

/-- **IG2**: `𝓘, 𝓓` disjoint, `𝓘 ∪ 𝓓` a partial Steiner triple system avoiding `⋃ 𝔉_j`. -/
def IG2 (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (I D : Finset (Finset V)) : Prop :=
  Disjoint I D ∧ IsLinear (I ∪ D) ∧ AvoidsF g F (I ∪ D)

/-- **IG4**: no edge of `G` is covered by `𝓘 ∪ 𝓓`, and no `T ∈ 𝒜` completes a configuration. -/
def IG4 (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (G A I D : Finset (Finset V)) : Prop :=
  Disjoint G (edgesOf (I ∪ D)) ∧ ∀ T ∈ A, AvoidsF g F (insert T (I ∪ D))

/-- All degrees of the graph `G` are even. -/
def EvenDeg (G : Finset (Finset V)) : Prop := ∀ v : V, Even (G.filter (fun e => v ∈ e)).card

open Classical in
/-- **Definition 9.4** (`(p, q, ξ, C, b)`-iteration-good data `(G, 𝒜, 𝓘, 𝓓)` for stage `k`, with
respect to the initial data `(U₀, …, U_ℓ, 𝔉₄, …, 𝔉_g)`). The ambient conditions (`G ⊆ K_N[U_k]`,
`𝒜` triangles of `G`, `𝓘, 𝓓` sets of triangles) and IG0 hold for every outcome of positive
weight; IG1 is `StrongWD` for the edges of a fixed graph `EG` that contains `G` (`EG = K_N` in the paper,
see `StrongWD` and issue 69); IG2–IG4 hold with probability at least `1 − ξ`. -/
def IterGood {Θ : Type*} [Fintype Θ] (EG : Finset (Finset V)) (U : ℕ → Finset V) (ℓ g : ℕ)
    (F : ℕ → Finset (Finset (Finset V))) (k : ℕ) (p q ξ C b : ℝ) (ν : Θ → ℝ)
    (G A I D : Θ → Finset (Finset V)) : Prop :=
  (∀ θ, 0 ≤ ν θ) ∧ ∑ θ, ν θ = 1 ∧
  (∀ θ, ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
    (∀ T ∈ A θ, T.card = 3 ∧ tEdges T ⊆ G θ) ∧ (∀ T ∈ I θ ∪ D θ, T.card = 3)) ∧
  (∀ θ, ν θ ≠ 0 → EvenDeg (G θ)) ∧
  ((∀ θ, ν θ ≠ 0 → G θ ⊆ EG) ∧ StrongWD EG U k p C b ν I D) ∧
  ∑ θ, ν θ * (if IG2 g F (I θ) (D θ) ∧ IterTyp U k ℓ (G θ) (A θ) p q ξ 4 ∧
      IG4 g F (G θ) (A θ) (I θ) (D θ) then 0 else 1) ≤ ξ

/-- **Definition 9.5**: `G_U(𝓓)`, the edges of `G[U]` not covered by `𝓓`. -/
def updG (U' : Finset V) (G D : Finset (Finset V)) : Finset (Finset V) :=
  (G.filter (fun e => e ⊆ U')) \ edgesOf D

open Classical in
/-- **Definition 9.5**: `𝒜_U(𝓓)`, the triangles of `𝒜` with edges in `G_U(𝓓)` completing no
configuration of `⋃ 𝔉_j` (containing them) together with `𝓓`. -/
noncomputable def updA (U' : Finset V) (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (G A D : Finset (Finset V)) :
    Finset (Finset V) :=
  A.filter (fun T => tEdges T ⊆ updG U' G D ∧
    ∀ j ∈ Icc 4 g, ∀ S ∈ F j, T ∈ S → ¬ S ⊆ insert T D)

/-! ### Composition of a random outcome with a kernel -/

section Sigma

variable {Θ : Type*} [Fintype Θ] {Ω : Θ → Type*} [∀ θ, Fintype (Ω θ)]

/-- Sums over the composed space `Σ θ, Ω θ` with weights `ν θ · μ θ ω`. -/
theorem sum_sigma_weight (ν : Θ → ℝ) (μ : ∀ θ, Ω θ → ℝ) (f : (Σ θ, Ω θ) → ℝ) :
    ∑ x : Σ θ, Ω θ, ν x.1 * μ x.1 x.2 * f x = ∑ θ, ν θ * ∑ ω, μ θ ω * f ⟨θ, ω⟩ := by
  rw [Fintype.sum_sigma]
  refine Fintype.sum_congr _ _ fun θ => ?_
  rw [mul_sum]
  refine Fintype.sum_congr _ _ fun ω => ?_
  ring

/-- The composed weights form a probability distribution. -/
theorem sigma_mass (ν : Θ → ℝ) (μ : ∀ θ, Ω θ → ℝ) (hν : ∑ θ, ν θ = 1)
    (hμ : ∀ θ, ∑ ω, μ θ ω = 1) : ∑ x : Σ θ, Ω θ, ν x.1 * μ x.1 x.2 = 1 := by
  have := sum_sigma_weight ν μ (fun _ => 1)
  simp only [mul_one] at this
  rw [this]
  simp_rw [hμ, mul_one, hν]

/-- An event of conditional probability at most `ε θ` given every `θ` has probability at most
`Σ_θ ν θ ε θ`. -/
theorem sigma_bound (ν : Θ → ℝ) (μ : ∀ θ, Ω θ → ℝ) (hν : ∀ θ, 0 ≤ ν θ) (f : (Σ θ, Ω θ) → ℝ)
    (ε : Θ → ℝ) (h : ∀ θ, ∑ ω, μ θ ω * f ⟨θ, ω⟩ ≤ ε θ) :
    ∑ x : Σ θ, Ω θ, ν x.1 * μ x.1 x.2 * f x ≤ ∑ θ, ν θ * ε θ := by
  rw [sum_sigma_weight]
  exact sum_le_sum fun θ _ => mul_le_mul_of_nonneg_left (h θ) (hν θ)

end Sigma

/-! ### Elementary properties -/

theorem StrongWD.mono {Θ : Type*} [Fintype Θ] {EG : Finset (Finset V)} {U : ℕ → Finset V} {k : ℕ} {p C C' b b' : ℝ}
    {ν : Θ → ℝ} {I D : Θ → Finset (Finset V)} (h : StrongWD EG U k p C b ν I D) (hp : 0 ≤ p)
    (hC : 0 ≤ C) (hCC' : C ≤ C') (hb : 0 ≤ b) (hbb' : b ≤ b') (hU : ∀ T, 0 ≤ lamU U k T) :
    StrongWD EG U k p C' b' ν I D := by
  intro Is Ds Es hI hD hID hE hED
  refine (h Is Ds Es hI hD hID hE hED).trans ?_
  have h0 : 0 ≤ p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) := by
    have : 0 ≤ ∏ T ∈ Ds, (p * lamU U k T) := prod_nonneg fun T _ => mul_nonneg hp (hU T)
    positivity
  calc C ^ (Is.card + Ds.card + Es.card) *
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) + b)
      ≤ C' ^ (Is.card + Ds.card + Es.card) *
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) + b) :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hC hCC' _) (by linarith)
    _ ≤ C' ^ (Is.card + Ds.card + Es.card) *
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lamU U k T) + b') :=
        mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (hC.trans hCC') _)

end KSSS.Sec9
