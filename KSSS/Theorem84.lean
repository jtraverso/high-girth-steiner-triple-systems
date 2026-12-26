/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Theorem84Regime

/-!
# §8: Theorem 8.4 (Kwan–Sah–Sawhney–Simkin) in the paper's form

* `IsGood84`: Definition 8.2 ("goodness") of the data `U_0 ⊇ ⋯ ⊇ U_k`, `𝔉_j^{sup}` and the
  random initial data `𝒟, G = E(0), 𝒜, 𝔍_4, …, 𝔍_g` over a finite probability space `(Θ, ν)`,
  "with probability 1" meaning for every outcome of positive probability;
* **`theorem_8_4`**: `∀ g ≥ 4, ∀ C > 0, ∃ β > 0, ∀ M, ∃ α > 0, ∀ k, ∃ n₀` such that for all
  `(C, β, b)`-good data with `n = |U_k| ≥ n₀`, `N ≤ n^M` and `b ≤ N^{−1/β}`, over all randomness
  the process of Definition 8.3 fails to run for `τ_cut = ⌈(1 − n^{−β})|E|/3⌉` steps with the
  four claims of Theorem 8.4 at every `0 ≤ t ≤ τ_cut` with probability `≤ b^α + exp(−n^α)`.
  The hypothesis `N ≤ n^M` and the dependence of `α` on `M` are issue 38; `n₀` depends on the
  length `k` of the vortex through the `O_{g,k}` constants of §7.
-/

@[expose] public section

namespace KSSS.Regime

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-- **Definition 8.2 (goodness)** of `(U_i), (𝔉_j^{sup})` and the random initial data
`(𝒟, E, 𝒜, 𝔍_j)` with law `ν` on the finite space `Θ`; `n = |U_k|`. -/
structure IsGood84 {V : Type*} [Fintype V] [DecidableEq V] {Θ : Type*} [Fintype Θ]
    (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
    (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V)))
    (C β b : ℝ) : Prop where
  vortex : IsVortex U k
  prob_nonneg : ∀ θ, 0 ≤ ν θ
  prob_sum : ∑ θ, ν θ = 1
  /-- each `𝔉_j^{sup}` is `n^β`-well-spread -/
  wellSpread : ∀ j, 4 ≤ j → j ≤ g →
    IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) (F j)
  /-- `𝒟` is `(n^β, b)`-well-distributed -/
  wellDistributed : ∀ Ds : Finset (Finset V), (∀ T ∈ Ds, T.card = 3) →
    ∑ θ, ν θ * (if Ds ⊆ D θ then 1 else 0) ≤
      (((U k).card : ℝ) ^ β) ^ Ds.card * (∏ T ∈ Ds, lamU U k T + b)
  /-- `𝒟` is a set of edge-disjoint triangles of `K_N` -/
  D_tri : ∀ θ, ν θ ≠ 0 → ∀ T ∈ D θ, T.card = 3
  D_disj : ∀ θ, ν θ ≠ 0 → ∀ T ∈ D θ, ∀ T' ∈ D θ, T ≠ T' → (T ∩ T').card ≤ 1
  /-- `G ⊆ K_N[U_k]` has edge set `E` disjoint from `E(𝒟)` -/
  E_edges : ∀ θ, ν θ ≠ 0 → ∀ e ∈ E0 θ, e.card = 2 ∧ e ⊆ U k
  E_disj : ∀ θ, ν θ ≠ 0 → Disjoint (E0 θ) (edgesOf (D θ))
  /-- `𝒜` is a set of triangles of `G` -/
  A_tri : ∀ θ, ν θ ≠ 0 → ∀ T ∈ A0 θ, T.card = 3 ∧ tEdges T ⊆ E0 θ
  /-- `𝔍_j` consists of sets of `j − 2` triangles of `𝒜` -/
  J_sub : ∀ θ, ν θ ≠ 0 → ∀ j ∈ Icc 4 g, ∀ S ∈ Jf θ j, S ⊆ A0 θ ∧ S.card = j - 2
  /-- every `𝓢 ∈ 𝔍_j` completes, with triangles of `𝒟`, to some `𝓢' ∈ ⋃_j 𝔉_j^{sup}` -/
  J_lift : ∀ θ, ν θ ≠ 0 → ∀ j ∈ Icc 4 g, ∀ S ∈ Jf θ j,
    ∃ j' ∈ Icc 4 g, ∃ S' ∈ F j', S ⊆ S' ∧ S' \ S ⊆ D θ
  /-- every `e ∈ E` is in `(1 ± n^{−1/C}) 3|𝒜|/|E|` triangles of `𝒜` -/
  deg_edge : ∀ θ, ν θ ≠ 0 → ∀ e ∈ E0 θ,
    |(((A0 θ).filter (fun T => e ⊆ T)).card : ℝ) - 3 * ((A0 θ).card : ℝ) / (E0 θ).card| ≤
      ((U k).card : ℝ) ^ (-1 / C) * (3 * ((A0 θ).card : ℝ) / (E0 θ).card)
  /-- every `T ∈ 𝒜` is in `(j−2)|𝔍_j|/|𝒜| ± n^{−1/C}|𝒜|^{j−3}/|E|^{j−3}` configurations of `𝔍_j` -/
  deg_cfg : ∀ θ, ν θ ≠ 0 → ∀ T ∈ A0 θ, ∀ j ∈ Icc 4 g,
    |(((Jf θ j).filter (fun S => T ∈ S)).card : ℝ) - ((j : ℝ) - 2) * (Jf θ j).card / (A0 θ).card| ≤
      ((U k).card : ℝ) ^ (-1 / C) * ((A0 θ).card : ℝ) ^ (j - 3) / ((E0 θ).card : ℝ) ^ (j - 3)
  A_large : ∀ θ, ν θ ≠ 0 → ((U k).card : ℝ) ^ (1 - β) * (E0 θ).card ≤ (A0 θ).card
  E_large : ∀ θ, ν θ ≠ 0 → ((U k).card : ℝ) ^ (2 - β) ≤ (E0 θ).card
  J_size : ∀ θ, ν θ ≠ 0 → ∀ j ∈ Icc 4 g,
    ((Jf θ j).card : ℝ) ≤ C * ((A0 θ).card : ℝ) ^ (j - 2) / ((E0 θ).card : ℝ) ^ (j - 3)
  /-- no configuration of `⋃_j 𝔍_j` contains another -/
  antichain : ∀ θ, ν θ ≠ 0 → ∀ S ∈ (Icc 4 g).biUnion (Jf θ), ∀ S' ∈ (Icc 4 g).biUnion (Jf θ),
    S' ⊆ S → S' = S

/-- Terms of probability zero do not count. -/
theorem sum_nonzero {Θ : Type*} [Fintype Θ] (ν : Θ → ℝ) (f : Θ → ℝ) :
    ∑ θ, ν θ * f θ = ∑ θ : {θ // ν θ ≠ 0}, ν θ.1 * f θ.1 := by
  classical
  rw [← Fintype.sum_subtype_add_sum_subtype (fun θ => ν θ ≠ 0) (fun θ => ν θ * f θ)]
  have : ∑ θ : {θ // ¬ ν θ ≠ 0}, ν θ.1 * f θ.1 = 0 :=
    sum_eq_zero fun θ _ => by rw [show ν θ.1 = 0 from not_not.1 θ.2, zero_mul]
  rw [this, add_zero]

/-- A vertex of a triangle lies in one of its edges. -/
theorem mem_edge_of_tri {V : Type*} [DecidableEq V] {T : Finset V} (hT : T.card = 3) {v : V}
    (hv : v ∈ T) : ∃ e ∈ tEdges T, v ∈ e := by
  obtain ⟨w, hw, hwv⟩ : ∃ w ∈ T, w ≠ v := by
    by_contra h
    push_neg at h
    have : T ⊆ {v} := fun w hw => mem_singleton.2 (h w hw)
    have := card_le_card this
    rw [card_singleton] at this; omega
  refine ⟨{v, w}, ?_, mem_insert_self _ _⟩
  unfold tEdges
  rw [mem_powersetCard]
  exact ⟨by intro u hu; simp at hu; rcases hu with rfl | rfl <;> assumption, card_pair hwv.symm⟩

universe u v

/-- `α = 1/D_α` with `D_α = 2g(6gP(M+1)+6)`. -/
def Dalpha (g P M : ℕ) : ℕ := 2 * g * (6 * g * P * (M + 1) + 6)

set_option maxHeartbeats 1600000 in
open Classical in
/-- **Theorem 8.4 with the explicit constants** `β = 1/P`, `α = 1/D_α`, `n₀ = ⌈X^P⌉ + 1`. -/
theorem theorem_8_4_param (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) (M k : ℕ)
    (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
    (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
    (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ)
    (hgood : IsGood84 U k g F ν D E0 A0 Jf C ((Ppar g (Cpar C) : ℝ)⁻¹) b)
    (hn0 : ⌈Xreg g k (Cpar C) ^ Ppar g (Cpar C)⌉₊ + 1 ≤ (U k).card)
    (hNM : (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M)
    (hbN : b ≤ (Fintype.card V : ℝ) ^ (-1 / ((Ppar g (Cpar C) : ℝ)⁻¹))) :
    ∑ θ, ν θ * pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹))) *
          (E0 θ).card / 3⌉₊ (A0 θ).card.factorial)
        (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (((U k).card : ℝ) ^ (-((Ppar g (Cpar C) : ℝ)⁻¹)))
          (((U k).card : ℝ) ^ ((1 : ℝ) / 2)) ω) ≤
      b ^ ((Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹) +
        Real.exp (-(((U k).card : ℝ) ^ ((Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹))) := by
  obtain ⟨hCC, hCn⟩ := Cpar_ge C
  obtain ⟨hB2g, hBR, hRP, hdiv, hG⟩ := nat_facts hg hCn
  set Cn := Cpar C with hCndef
  set P := Ppar g Cn with hPdef
  set R := Rpar g Cn with hRdef
  have hPnat : P = 2 * Cn * R := rfl
  have hP0 : P ≠ 0 := by omega
  have hP0' : (0 : ℝ) < P := by exact_mod_cast Nat.pos_of_ne_zero hP0
  set Dα := Dalpha g P M with hDα
  have hDα0 : (0 : ℝ) < Dα := by exact_mod_cast (show 0 < Dα by rw [hDα]; unfold Dalpha; positivity)
  have hXr0 : 0 ≤ Xreg g k Cn := by
    unfold Xreg
    have h0 : 0 ≤ ((KDrift g k Cn).map abs).sum := List.sum_nonneg fun y hy => by
      obtain ⟨z, _, rfl⟩ := List.mem_map.1 hy; exact abs_nonneg z
    positivity
  set n : ℝ := ((U k).card : ℝ) with hndef
  have hn1 : (1 : ℝ) ≤ n := by
    have : 1 ≤ (U k).card := by omega
    rw [hndef]; exact_mod_cast this
  have hn0' : (0 : ℝ) ≤ n := by linarith
  set x : ℝ := n ^ ((P : ℝ)⁻¹) with hxdef
  have hnx : n = x ^ P := (Real.rpow_inv_natCast_pow hn0' hP0).symm
  have hx0 : 0 ≤ x := Real.rpow_nonneg hn0' _
  have hx1 : 1 ≤ x := Real.one_le_rpow hn1 (inv_nonneg.2 hP0'.le)
  have hxpos : 0 < x := by linarith
  -- `x` is large
  have hxX : Xreg g k Cn ≤ x := by
    have h1 : Xreg g k Cn ^ P ≤ n := by
      have := Nat.le_ceil (Xreg g k Cn ^ P)
      have h2 : ((⌈Xreg g k Cn ^ P⌉₊ : ℕ) : ℝ) ≤ n := by
        rw [hndef]; exact_mod_cast (by omega : ⌈Xreg g k Cn ^ P⌉₊ ≤ (U k).card)
      linarith
    have := Real.rpow_le_rpow (by positivity) h1 (inv_nonneg.2 hP0'.le)
    rwa [Real.pow_rpow_inv_natCast hXr0 hP0] at this
  -- the powers of `n`
  have hnβ : n ^ (-(P : ℝ)⁻¹) = 1 / x := by rw [Real.rpow_neg hn0', one_div]
  have hn1β : n ^ (1 - (P : ℝ)⁻¹) = x ^ (P - 1) := by
    rw [Real.rpow_sub (by linarith), Real.rpow_one, ← hxdef, hnx]
    rw [div_eq_iff hxpos.ne', ← pow_succ]; congr 1; omega
  have hn2β : n ^ (2 - (P : ℝ)⁻¹) = x ^ (2 * P - 1) := by
    rw [Real.rpow_sub (by linarith), ← hxdef, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, hnx, ← pow_mul]
    rw [div_eq_iff hxpos.ne', ← pow_succ]; congr 1; omega
  have hnC : n ^ (-1 / C) ≤ 1 / x ^ (2 * R) := by
    have h1 : n ^ (-1 / C) ≤ n ^ (-1 / (Cn : ℝ)) := by
      apply Real.rpow_le_rpow_of_exponent_le hn1
      have hCn0 : (0 : ℝ) < Cn := by exact_mod_cast (show 0 < Cn by omega)
      rw [div_le_div_iff₀ hC hCn0]; linarith
    have h2 : n ^ (-1 / (Cn : ℝ)) = 1 / x ^ (2 * R) := by
      have hCn0 : (Cn : ℝ) ≠ 0 := by exact_mod_cast (show Cn ≠ 0 by omega)
      rw [hnx, ← Real.rpow_natCast_mul hx0]
      have e : (P : ℝ) * (-1 / (Cn : ℝ)) = -((2 * R : ℕ) : ℝ) := by
        rw [hPnat]; push_cast; field_simp
      rw [e, Real.rpow_neg hx0, Real.rpow_natCast, one_div]
    rw [← h2]; exact h1
  have hnhalf : n ^ ((1 : ℝ) / 2) = x ^ (Cn * R) := by
    have e1 : n = (x ^ (Cn * R)) ^ 2 := by
      rw [hnx, ← pow_mul, hPnat]; congr 1; ring
    rw [e1, show (1 : ℝ) / 2 = ((2 : ℕ) : ℝ)⁻¹ by norm_num,
      Real.pow_rpow_inv_natCast (pow_nonneg hx0 _) (by norm_num)]
  have hnα : n ^ ((Dα : ℝ)⁻¹) ≤ x := by
    rw [hxdef]
    apply Real.rpow_le_rpow_of_exponent_le hn1
    have hle : (P : ℝ) ≤ Dα := by
      have : P ≤ Dα := by
        rw [hDα]; unfold Dalpha
        have h1 : P ≤ 6 * g * P * (M + 1) := by
          have : 1 ≤ 6 * g * (M + 1) := Nat.succ_le_of_lt (by positivity)
          calc P = 1 * P := (one_mul P).symm
            _ ≤ 6 * g * (M + 1) * P := Nat.mul_le_mul_right _ this
            _ = 6 * g * P * (M + 1) := by ring
        have h2 : 6 * g * P * (M + 1) + 6 ≤ 2 * g * (6 * g * P * (M + 1) + 6) := by
          have : 1 ≤ 2 * g := by omega
          calc 6 * g * P * (M + 1) + 6 = 1 * (6 * g * P * (M + 1) + 6) := (one_mul _).symm
            _ ≤ _ := Nat.mul_le_mul_right _ this
        omega
      exact_mod_cast this
    exact inv_anti₀ hP0' hle
  -- the reduction to outcomes of positive probability
  set Θ' := {θ // ν θ ≠ 0}
  have hgd := hgood
  obtain ⟨hU, hν, hν1, hF, hDw, hDtri, -, hE, hEd, hA, hJs, hJl, hdE, hdC, hAl, hEl, hJz,
    hanti⟩ := hgd
  have hb0 : 0 ≤ b := by
    have h := hDw ∅ (by simp)
    simp only [empty_subset, if_true, mul_one, card_empty, pow_zero, prod_empty, one_mul] at h
    linarith
  -- the lift
  let jl : Θ' → Finset (Finset V) → ℕ := fun θ S =>
    if h : ∃ j' ∈ Icc 4 g, ∃ S' ∈ F j', S ⊆ S' ∧ S' \ S ⊆ D θ.1 then h.choose else 0
  let Sl : Θ' → Finset (Finset V) → Finset (Finset V) := fun θ S =>
    if h : ∃ j' ∈ Icc 4 g, ∃ S' ∈ F j', S ⊆ S' ∧ S' \ S ⊆ D θ.1 then h.choose_spec.2.choose
    else ∅
  have hlift : ∀ θ : Θ', ∀ S ∈ (Icc 4 g).biUnion (Jf θ.1), jl θ S ∈ Icc 4 g ∧
      Sl θ S ∈ F (jl θ S) ∧ S ⊆ Sl θ S ∧ Sl θ S \ S ⊆ D θ.1 := by
    intro θ S hS
    obtain ⟨j, hj, hSj⟩ := mem_biUnion.1 hS
    have h := hJl θ.1 θ.2 j hj S hSj
    simp only [jl, Sl, dif_pos h]
    exact ⟨h.choose_spec.1, h.choose_spec.2.choose_spec.1, h.choose_spec.2.choose_spec.2.1,
      h.choose_spec.2.choose_spec.2.2⟩
  have hind : ∀ θ : Θ', Induced U k g F (D θ.1) (A0 θ.1) ((Icc 4 g).biUnion (Jf θ.1))
      (jl θ) (Sl θ) := fun θ => by
    refine ⟨fun S hS => (hlift θ S hS).1, fun S hS => (hlift θ S hS).2.1,
      fun S hS => (hlift θ S hS).2.2.1, fun S hS => (hlift θ S hS).2.2.2, fun S hS => ?_, ?_,
      fun T hT => ⟨(hA θ.1 θ.2 T hT).1, ?_⟩, fun j hj S hS => ((hF j (mem_Icc.1 hj).1
        (mem_Icc.1 hj).2).1 S hS).2.2⟩
    · obtain ⟨j, hj, hSj⟩ := mem_biUnion.1 hS
      exact (hJs θ.1 θ.2 j hj S hSj).1
    · rw [Finset.disjoint_left]
      intro T hTD hTA
      obtain ⟨h3, hTE⟩ := hA θ.1 θ.2 T hTA
      obtain ⟨v, hv⟩ := card_pos.1 (show 0 < T.card by omega)
      obtain ⟨e, he, -⟩ := mem_edge_of_tri h3 hv
      exact Finset.disjoint_left.1 (hEd θ.1 θ.2) (hTE he)
        (mem_biUnion.2 ⟨T, hTD, he⟩)
    · intro v hv
      obtain ⟨e, he, hve⟩ := mem_edge_of_tri (hA θ.1 θ.2 T hT).1 hv
      exact (hE θ.1 θ.2 e ((hA θ.1 θ.2 T hT).2 he)).2 hve
  -- the hypotheses of the regime theorem on `Θ'`
  have hν1' : ∑ θ : Θ', ν θ.1 = 1 := by
    have := sum_nonzero ν (fun _ => 1)
    simp only [mul_one] at this
    rw [← this, hν1]
  have hN' : (Fintype.card V : ℝ) ≤ x ^ (P * (M + 1)) := by
    calc (Fintype.card V : ℝ) ≤ n ^ M := hNM
      _ ≤ n ^ (M + 1) := pow_le_pow_right₀ hn1 (by omega)
      _ = x ^ (P * (M + 1)) := by rw [hnx, ← pow_mul]
  have hNpos : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by linarith) (le_trans hn1 (by
    rw [hndef]; exact_mod_cast card_le_univ (U k)))
  have hbN' : b * (Fintype.card V : ℝ) ^ P ≤ 1 := by
    have e : (Fintype.card V : ℝ) ^ (-1 / (P : ℝ)⁻¹) = ((Fintype.card V : ℝ) ^ P)⁻¹ := by
      rw [div_inv_eq_mul, neg_one_mul, Real.rpow_neg hNpos.le, Real.rpow_natCast]
    rw [e] at hbN
    have hNP : (0 : ℝ) < (Fintype.card V : ℝ) ^ P := by positivity
    calc b * (Fintype.card V : ℝ) ^ P ≤ ((Fintype.card V : ℝ) ^ P)⁻¹ * (Fintype.card V : ℝ) ^ P :=
          mul_le_mul_of_nonneg_right hbN hNP.le
      _ = 1 := inv_mul_cancel₀ hNP.ne'
  have hD' : ∀ U' : Finset (Finset V), ∑ θ : Θ', ν θ.1 * (if U' ⊆ D θ.1 then 1 else 0) ≤
      x ^ U'.card * (∏ T ∈ U', lamU U k T + b) := by
    intro U'
    have hR0 : 0 ≤ x ^ U'.card * (∏ T ∈ U', lamU U k T + b) :=
      mul_nonneg (pow_nonneg hx0 _) (add_nonneg (prod_nonneg fun T _ => lamU_nonneg T) hb0)
    by_cases h3 : ∀ T ∈ U', T.card = 3
    · rw [← sum_nonzero ν (fun θ => if U' ⊆ D θ then 1 else 0)]
      exact hDw U' h3
    · push_neg at h3
      obtain ⟨T, hT, hT3⟩ := h3
      refine le_trans (le_of_eq (sum_eq_zero fun θ _ => ?_)) hR0
      rw [if_neg (fun hsub => hT3 (hDtri θ.1 θ.2 T (hsub hT))), mul_zero]
  have hreg := theorem_8_4_regime (Θ := Θ') hg hCn k (M + 1) hxX U F hU hnx hF hN'
    (fun θ => ν θ.1) (fun θ => hν θ.1) hν1' hb0 hbN' (fun θ => D θ.1) (fun θ => E0 θ.1)
    (fun θ => A0 θ.1) (fun θ => Jf θ.1) jl Sl hD' hind (fun θ => hanti θ.1 θ.2)
    (fun θ j hj S hS => (hJs θ.1 θ.2 j hj S hS).2) (fun θ e he => (hE θ.1 θ.2 e he).1)
    (fun θ e he => (hE θ.1 θ.2 e he).2) (fun θ T hT => (hA θ.1 θ.2 T hT).2)
    (fun θ => by have h := hEl θ.1 θ.2; rw [← hndef, hn2β] at h; exact h)
    (fun θ => by have h := hAl θ.1 θ.2; rw [← hndef, hn1β] at h; exact h)
    (fun θ j hj => (hJz θ.1 θ.2 j hj).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCC (pow_nonneg (Nat.cast_nonneg _) _)) (pow_nonneg
        (Nat.cast_nonneg _) _)))
    (fun θ e he => by
      have h := hdE θ.1 θ.2 e he
      rw [← hndef, mul_div_assoc] at h
      exact h.trans (mul_le_mul_of_nonneg_right hnC (mul_nonneg (by norm_num)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))))
    (fun θ T hT j hj => by
      have h := hdC θ.1 θ.2 T hT j hj
      rw [← hndef] at h
      refine h.trans ?_
      rw [mul_div_assoc, ← div_pow]
      exact mul_le_mul_of_nonneg_right hnC
        (pow_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) _))
  rw [sum_nonzero ν, hnβ, hnhalf]
  have hex : Real.exp (-x) ≤ Real.exp (-(n ^ ((Dα : ℝ)⁻¹))) := Real.exp_le_exp.2 (by linarith)
  calc _ ≤ _ := hreg
    _ ≤ _ := add_le_add le_rfl hex

set_option maxHeartbeats 400000 in
/-- **Theorem 8.4** (Kwan–Sah–Sawhney–Simkin, *High-girth Steiner triple systems*). -/
theorem theorem_8_4 (g : ℕ) (hg : 4 ≤ g) (C : ℝ) (hC : 0 < C) :
    ∃ β : ℝ, 0 < β ∧ ∀ M : ℕ, ∃ α : ℝ, 0 < α ∧ ∀ k : ℕ, ∃ n₀ : ℕ,
      ∀ (V : Type u) [Fintype V] [DecidableEq V] (Θ : Type v) [Fintype Θ]
        (U : ℕ → Finset V) (F : ℕ → Finset (Finset (Finset V))) (ν : Θ → ℝ)
        (D E0 A0 : Θ → Finset (Finset V)) (Jf : Θ → ℕ → Finset (Finset (Finset V))) (b : ℝ),
        IsGood84 U k g F ν D E0 A0 Jf C β b → n₀ ≤ (U k).card →
        (Fintype.card V : ℝ) ≤ ((U k).card : ℝ) ^ M →
        b ≤ (Fintype.card V : ℝ) ^ (-1 / β) →
        ∑ θ, ν θ * pProb (unifP ⌈(1 - ((U k).card : ℝ) ^ (-β)) * (E0 θ).card / 3⌉₊
            (A0 θ).card.factorial)
          (fun ω => ¬ Concl84 (Jf θ) (E0 θ) (A0 θ) g (((U k).card : ℝ) ^ (-β))
            (((U k).card : ℝ) ^ ((1 : ℝ) / 2)) ω) ≤
          b ^ α + Real.exp (-(((U k).card : ℝ) ^ α)) := by
  obtain ⟨-, hCn⟩ := Cpar_ge C
  obtain ⟨-, -, hRP, -, -⟩ := nat_facts hg hCn
  have hP0' : (0 : ℝ) < Ppar g (Cpar C) := by
    have : 0 < Rpar g (Cpar C) := by unfold Rpar; positivity
    exact_mod_cast (show 0 < Ppar g (Cpar C) by omega)
  refine ⟨(Ppar g (Cpar C) : ℝ)⁻¹, inv_pos.2 hP0', fun M => ?_⟩
  have hD0 : (0 : ℝ) < Dalpha g (Ppar g (Cpar C)) M := by
    exact_mod_cast (show 0 < Dalpha g (Ppar g (Cpar C)) M by unfold Dalpha; positivity)
  refine ⟨(Dalpha g (Ppar g (Cpar C)) M : ℝ)⁻¹, inv_pos.2 hD0, fun k => ?_⟩
  exact ⟨_, fun V _ _ Θ _ U F ν D E0 A0 Jf b hgood hn0 hNM hbN =>
    theorem_8_4_param g hg C hC M k V Θ U F ν D E0 A0 Jf b hgood hn0 hNM hbN⟩

end KSSS.Regime
