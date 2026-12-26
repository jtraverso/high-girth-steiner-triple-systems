/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9A4

/-!
# §9.3: link graphs, first part (Chernoff over the reserve)

Proof of Prop. 9.6, §9.3, "Typicality of link graphs": for `v ∈ U_k ∖ U_{k+1}` and a set
`X ⊆ U_{k+1}` of vertices `x` with `vx ∈ G`, the reserve neighbours of `v` in `X`
(`resIn`: the `x ∈ X` with `vx ∈ R`) form a binomial subset of `X` with probability `r`
(the paper's `n^{−θ}`), so `|resIn| = r|X| ± t` with probability `≥ 1 − 2e^{−t²/(2(r|X| + t))}`
(**`resLink_abs`**, Chernoff via `bern_abs_tail`).

Applied to `X = N_{U_{k+1}}(v)` (size of `N_R(v)`), `X = extIn 𝒜 {vu} U_{k+1}` (degrees of the link
graph `L_v` into `N_R(v)`) and `X = extIn 𝒜 {vu, vw} U_{k+1}` (codegrees), with the sizes of `X`
given by iteration-typicality (`IterTyp`, `|V(Q)| ≤ 3`).

* `link_link_sub`: the vertices of `extIn 𝒜 Q U_{k+1}` for `Q` a set of edges at `v` are
  `G`-neighbours of `v` when every triangle of `𝒜` is a triangle of `G`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- The reserve neighbours of `v` inside `X`: the `x ∈ X` with `vx ∈ R`. -/
noncomputable def resIn (U : ℕ → Finset V) (k : ℕ) (G : Finset (Finset V)) (ω : Finset V → Bool)
    (v : V) (X : Finset V) : Finset V :=
  X.filter (fun x => ({v, x} : Finset V) ∈ resR U k G ω)

theorem pair_inj_on {v : V} {X : Finset V} (hne : ∀ x ∈ X, x ≠ v) :
    ∀ x ∈ X, ∀ y ∈ X, ({v, x} : Finset V) = {v, y} → x = y := by
  intro x hx y _ hxy
  have : x ∈ ({v, y} : Finset V) := hxy ▸ (by simp)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h | h
  · exact absurd h (hne x hx)
  · exact h

/-- **Chernoff over the reserve** at a vertex `v ∈ U_k ∖ U_{k+1}`: for `X ⊆ U_{k+1}` with `vx ∈ G`
for all `x ∈ X`, `Pr_R[t ≤ ||resIn v X| − r|X||] ≤ 2e^{−t²/(2(r|X| + t))}`. -/
theorem resLink_abs {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V)) {r t : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {v : V} (hv : v ∈ U k \ U (k + 1)) {X : Finset V} (hX : X ⊆ U (k + 1))
    (hXG : ∀ x ∈ X, ({v, x} : Finset V) ∈ G) (ht : 0 < t) :
    pProb (bernLaw (resPi U k r))
        (fun ω => t ≤ |((resIn U k G ω v X).card : ℝ) - r * X.card|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (r * X.card + t)))) := by
  classical
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hne : ∀ x ∈ X, x ≠ v := fun x hx h => (mem_sdiff.1 hv).2 (h ▸ hX hx)
  have hcr : ∀ x ∈ X, IsCross U k ({v, x} : Finset V) := fun x hx => ⟨v, hv, x, hX hx, rfl⟩
  have hinj := pair_inj_on hne
  set A := X.image (fun x => ({v, x} : Finset V)) with hA
  have hμ : ∑ e ∈ A, resPi U k r e = r * X.card := by
    rw [hA, sum_image hinj]
    rw [sum_congr rfl fun x hx => (by unfold resPi; rw [if_pos (hcr x hx)] :
      resPi U k r ({v, x} : Finset V) = r)]
    rw [sum_const, nsmul_eq_mul, mul_comm]
  have hs : ∀ ω, succ A ω = ((resIn U k G ω v X).card : ℝ) := by
    intro ω
    unfold succ
    rw [hA, sum_image hinj, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    have hf : X.filter (fun x => ω ({v, x} : Finset V) = true) = resIn U k G ω v X := by
      unfold resIn
      refine filter_congr fun x hx => ?_
      unfold resR
      rw [mem_filter]
      exact ⟨fun h => ⟨hXG x hx, hcr x hx, h⟩, fun h => h.2.2⟩
    rw [hf]
  have := bern_abs_tail hπ A hμ ht
  have heq : (fun ω => t ≤ |succ A ω - r * X.card|) =
      (fun ω => t ≤ |((resIn U k G ω v X).card : ℝ) - r * X.card|) :=
    funext fun ω => by rw [hs ω]
  rw [← heq]
  exact this

/-- Vertices of `extIn 𝒜 Q W` are `G`-neighbours of `v` when `Q` is a nonempty set of edges at `v`
and every triangle of `𝒜` is a triangle of `G` (its three pairs are in `G`). -/
theorem link_link_sub {A G Q : Finset (Finset V)} {v : V} {W : Finset V}
    (hAG : ∀ T ∈ A, ∀ a ∈ T, ∀ b ∈ T, a ≠ b → ({a, b} : Finset V) ∈ G)
    (hQ : ∀ e ∈ Q, v ∈ e ∧ e.card = 2) (hQne : Q.Nonempty) :
    ∀ x ∈ extIn A Q W, x ≠ v → ({v, x} : Finset V) ∈ G := by
  intro x hx hxv
  obtain ⟨e, he⟩ := hQne
  have hT := (mem_filter.1 hx).2 e he
  exact hAG _ hT v (mem_insert_of_mem (hQ e he).1) x (mem_insert_self _ _) (Ne.symm hxv)

end KSSS.Sec9
