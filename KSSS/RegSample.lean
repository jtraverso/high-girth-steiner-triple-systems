/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegFrac
public import PseudorandomLib.Bernstein

/-!
# Lemma 4.1 (triangle regularization)

The random subset `𝒯' ⊆ 𝒯` keeps each `T ∈ 𝒯` independently with probability `ψ(T)`
(`KSSS/RegFrac.lean`), on the finite product space of the EGJ package
(`Pseudorandom.pE`, PALOMAR-2026-10-17-000004, used through `require`). The Bernstein bound
`Pseudorandom.pE_upper_tail` / `pE_lower_tail` and a union bound over the edges give
`sample_conc`; `reg_triangles` is Lemma 4.1 with the explicit threshold
`n₀ = (2 · 16¹³ · 13! + 1)⁶`.
-/

@[expose] public section

namespace KSSS.Reg

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V]

section Sample

variable (𝒯 : Finset (Finset V)) (ψ : Finset V → ℝ)

/-- Each `T ∈ 𝒯` is kept with probability `ψ T`. -/
noncomputable def bern : 𝒯 → Bool → ℝ := fun i b => if b then ψ i.1 else 1 - ψ i.1

/-- The random subset. -/
def subOf (ω : 𝒯 → Bool) : Finset (Finset V) :=
  (univ.filter (fun i => ω i = true)).map (Function.Embedding.subtype _)

/-- The number of kept triangles containing `e`. -/
noncomputable def cnt (e : Finset V) (ω : 𝒯 → Bool) : ℝ :=
  ∑ i : 𝒯, (if e ⊆ i.1 then (1 : ℝ) else 0) * (if ω i = true then 1 else 0)

variable {𝒯 ψ}

theorem isPMF_bern (h : ∀ T ∈ 𝒯, 0 ≤ ψ T ∧ ψ T ≤ 1) : IsPMF (bern 𝒯 ψ) := by
  refine ⟨fun i b => ?_, fun i => ?_⟩
  · have := h i.1 i.2
    cases b <;> simp [bern] <;> linarith
  · simp [bern]

theorem subOf_subset (ω : 𝒯 → Bool) : subOf 𝒯 ω ⊆ 𝒯 := by
  intro T hT
  obtain ⟨i, -, rfl⟩ := mem_map.1 hT
  exact i.2

theorem card_triOf_subOf (e : Finset V) (ω : 𝒯 → Bool) :
    ((triOf (subOf 𝒯 ω) e).card : ℝ) = cnt 𝒯 e ω := by
  unfold triOf subOf cnt
  rw [filter_map, card_map, filter_filter, card_filter, Nat.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  by_cases h1 : ω i = true <;> by_cases h2 : e ⊆ i.1 <;> simp [h1, h2]

theorem sum_coe_ite (e : Finset V) (f : Finset V → ℝ) :
    ∑ i : 𝒯, (if e ⊆ i.1 then (1 : ℝ) else 0) * f i.1 = ∑ T ∈ triOf 𝒯 e, f T := by
  rw [Finset.sum_coe_sort 𝒯 (fun T => (if e ⊆ T then (1 : ℝ) else 0) * f T), triOf, sum_filter]
  exact sum_congr rfl fun T _ => by split_ifs <;> simp

theorem pE_cnt (hP : IsPMF (bern 𝒯 ψ)) (e : Finset V) :
    pE (bern 𝒯 ψ) (cnt 𝒯 e) = ∑ T ∈ triOf 𝒯 e, ψ T := by
  unfold cnt
  rw [pE_sum, ← sum_coe_ite e ψ]
  refine sum_congr rfl fun i _ => ?_
  rw [pE_const_mul (if e ⊆ i.1 then (1 : ℝ) else 0) (fun ω => if ω i = true then (1 : ℝ) else 0),
    pE_coord hP i (fun b => if b = true then (1 : ℝ) else 0)]
  simp [bern]

theorem coordGap_cnt (e : Finset V) :
    CoordGap (cnt 𝒯 e) (fun i => if e ⊆ i.1 then (1 : ℝ) else 0) := by
  intro i ω a b
  unfold cnt
  rw [← sum_sub_distrib, sum_eq_single i]
  · by_cases h : e ⊆ i.1 <;> cases a <;> cases b <;> simp [h]
  · intro j _ hji
    simp [Function.update_of_ne hji]
  · intro h; exact absurd (mem_univ i) h

theorem coordRare_cnt (e : Finset V) :
    CoordRare (cnt 𝒯 e) (fun _ => ({true} : Finset Bool)) := by
  intro i ω a b ha hb
  have ha' : a = false := by cases a <;> simp_all
  have hb' : b = false := by cases b <;> simp_all
  rw [ha', hb']

/-- Concentration for the random subset and a union bound over the edges. -/
theorem sample_conc (h : ∀ T ∈ 𝒯, 0 ≤ ψ T ∧ ψ T ≤ 1) (E : Finset (Finset V)) {μ t : ℝ}
    (ht : 0 < t) (hsum : ∀ e ∈ E, ∑ T ∈ triOf 𝒯 e, ψ T = μ)
    (hfail : (E.card : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * (μ + t))))) < 1) :
    ∃ 𝒯' ⊆ 𝒯, ∀ e ∈ E, |((triOf 𝒯' e).card : ℝ) - μ| ≤ t := by
  have hP := isPMF_bern h
  have hc : ∀ e : Finset V, ∀ i : 𝒯, 0 ≤ (if e ⊆ i.1 then (1 : ℝ) else 0) ∧
      (if e ⊆ i.1 then (1 : ℝ) else 0) ≤ 1 := fun e i => by split_ifs <;> norm_num
  have hq : ∀ i : 𝒯, ∑ a ∈ ({true} : Finset Bool), bern 𝒯 ψ i a ≤ ψ i.1 := fun i => by
    simp [bern]
  have htail : ∀ e ∈ E, pProb (bern 𝒯 ψ) (fun ω => t < |cnt 𝒯 e ω - μ|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (μ + t)))) := by
    intro e he
    have hE : pE (bern 𝒯 ψ) (cnt 𝒯 e) = μ := by rw [pE_cnt hP e, hsum e he]
    have hV : ∑ i : 𝒯, ψ i.1 * (if e ⊆ i.1 then (1 : ℝ) else 0) ^ 2 = μ := by
      rw [← hsum e he, ← sum_coe_ite e ψ]
      exact sum_congr rfl fun i _ => by split_ifs <;> simp
    have hu : pProb (bern 𝒯 ψ) (fun ω => t ≤ cnt 𝒯 e ω - pE (bern 𝒯 ψ) (cnt 𝒯 e)) ≤
        Real.exp (-(t ^ 2 / (2 * ((∑ i : 𝒯, ψ i.1 * (if e ⊆ i.1 then (1 : ℝ) else 0) ^ 2) +
          1 * t)))) :=
      pE_upper_tail (bern 𝒯 ψ) hP (cnt 𝒯 e) _ (fun i => ψ i.1) _ 1 one_pos (hc e)
        (coordGap_cnt e) (coordRare_cnt e) hq t ht
    have hl : pProb (bern 𝒯 ψ) (fun ω => t ≤ pE (bern 𝒯 ψ) (cnt 𝒯 e) - cnt 𝒯 e ω) ≤
        Real.exp (-(t ^ 2 / (2 * ((∑ i : 𝒯, ψ i.1 * (if e ⊆ i.1 then (1 : ℝ) else 0) ^ 2) +
          1 * t)))) :=
      pE_lower_tail (bern 𝒯 ψ) hP (cnt 𝒯 e) _ (fun i => ψ i.1) _ 1 one_pos (hc e)
        (coordGap_cnt e) (coordRare_cnt e) hq t ht
    rw [hE, hV, one_mul] at hu hl
    calc pProb (bern 𝒯 ψ) (fun ω => t < |cnt 𝒯 e ω - μ|)
        ≤ pProb (bern 𝒯 ψ) (fun ω => t ≤ cnt 𝒯 e ω - μ ∨ t ≤ μ - cnt 𝒯 e ω) := by
          refine pProb_mono hP fun ω hω => ?_
          rcases lt_abs.1 hω with h1 | h1
          · exact Or.inl h1.le
          · exact Or.inr (by linarith)
      _ ≤ _ := pProb_or_le hP _ _
      _ ≤ _ := by linarith
  have hbad : pProb (bern 𝒯 ψ) (fun ω => ∃ e ∈ E, t < |cnt 𝒯 e ω - μ|) < 1 :=
    calc _ ≤ ∑ e ∈ E, pProb (bern 𝒯 ψ) (fun ω => t < |cnt 𝒯 e ω - μ|) :=
          pProb_exists_le hP E _
      _ ≤ ∑ e ∈ E, 2 * Real.exp (-(t ^ 2 / (2 * (μ + t)))) := sum_le_sum htail
      _ = (E.card : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * (μ + t))))) := by
          rw [sum_const, nsmul_eq_mul]
      _ < 1 := hfail
  obtain ⟨ω, -, hω⟩ := exists_of_pProb_lt_one hP hbad
  push_neg at hω
  exact ⟨subOf 𝒯 ω, subOf_subset ω, fun e he => by rw [card_triOf_subOf]; exact hω e he⟩

end Sample

/-! ### The numerics -/

theorem exp_big {r : ℝ} (hr : 0 < r) (hK : 2 * 16 ^ 13 * ((Nat.factorial 13 : ℕ) : ℝ) < r ^ 2) :
    2 * r ^ 24 < Real.exp (r ^ 2 / 16) := by
  have h := Real.pow_div_factorial_le_exp (x := r ^ 2 / 16) (by positivity) 13
  have hf : (0 : ℝ) < (Nat.factorial 13 : ℕ) := by exact_mod_cast Nat.factorial_pos 13
  have h24 : 0 < r ^ 24 := by positivity
  have key : 2 * r ^ 24 < (r ^ 2 / 16) ^ 13 / ((Nat.factorial 13 : ℕ) : ℝ) := by
    rw [lt_div_iff₀ hf, div_pow, lt_div_iff₀ (by positivity)]
    calc 2 * r ^ 24 * ((Nat.factorial 13 : ℕ) : ℝ) * 16 ^ 13
        = r ^ 24 * (2 * 16 ^ 13 * ((Nat.factorial 13 : ℕ) : ℝ)) := by ring
      _ < r ^ 24 * r ^ 2 := mul_lt_mul_of_pos_left hK h24
      _ = (r ^ 2) ^ 13 := by ring
  exact key.trans_le h

theorem card_edges_le_sq {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2) :
    (E.card : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by
  have : E ⊆ univ.powersetCard 2 := fun e he =>
    mem_powersetCard.2 ⟨subset_univ _, hE e he⟩
  have h := card_le_card this
  rw [card_powersetCard, card_univ] at h
  have h2 : (Fintype.card V).choose 2 ≤ Fintype.card V ^ 2 := Nat.choose_le_pow _ _
  exact_mod_cast h.trans h2

/-- **Lemma 4.1** (Kwan–Sah–Sawhney–Simkin), with the explicit threshold
`n₀ = (2 · 16¹³ · 13! + 1)⁶`. Here `E` is the edge set of `G`, `𝒯` a set of its triangles,
`triOf 𝒯 e` the triangles of `𝒯` through `e`, and `ext 𝒯 S` the vertices `u ∉ S` forming a
triangle of `𝒯` with every pair of `S`. -/
theorem reg_triangles : ∃ n₀ : ℕ, ∀ (V : Type*) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
    ∀ C p : ℝ, 2 ≤ C → (Fintype.card V : ℝ) ^ (-(1 / 6 : ℝ)) < p → p < 1 →
    ∀ E 𝒯 : Finset (Finset V), (∀ e ∈ E, e.card = 2) → IsTriOf E 𝒯 →
      (∀ e ∈ E, |((triOf 𝒯 e).card : ℝ) - p ^ 2 * Fintype.card V| ≤
        p ^ 2 * Fintype.card V / (12 * C ^ 5)) →
      (∀ S, IsClique E S → 2 ≤ S.card → S.card ≤ 4 →
        C⁻¹ * p ^ S.card * Fintype.card V ≤ (ext 𝒯 S).card ∧
          ((ext 𝒯 S).card : ℝ) ≤ C * p ^ S.card * Fintype.card V) →
      ∃ 𝒯' ⊆ 𝒯, ∀ e ∈ E, |((triOf 𝒯' e).card : ℝ) - p ^ 2 * Fintype.card V / 4| ≤
        (Fintype.card V : ℝ) ^ (-(1 / 4 : ℝ)) * (p ^ 2 * Fintype.card V / 4) := by
  refine ⟨(2 * 16 ^ 13 * Nat.factorial 13 + 1) ^ 6,
    fun V _ _ hn C p hC hp _ E 𝒯 hE h𝒯 hdeg hext => ?_⟩
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  set K : ℝ := 2 * 16 ^ 13 * ((Nat.factorial 13 : ℕ) : ℝ) with hK_def
  have hK0 : 0 < K := by positivity
  have hn1 : (K + 1) ^ 6 ≤ n := by
    rw [hK_def, hn_def]; exact_mod_cast hn
  have hnpos : 0 < n := lt_of_lt_of_le (by positivity) hn1
  set r : ℝ := n ^ ((1 : ℝ) / 12) with hr_def
  have hr0 : 0 < r := Real.rpow_pos_of_pos hnpos _
  have hr12 : r ^ 12 = n := by
    rw [hr_def, ← Real.rpow_natCast, ← Real.rpow_mul hnpos.le]; norm_num
  have hneg : ∀ k : ℕ, n ^ (-((k : ℝ) / 12)) = (r ^ k)⁻¹ := by
    intro k
    rw [show -((k : ℝ) / 12) = (1 / 12) * (-(k : ℝ)) by ring, Real.rpow_mul hnpos.le,
      Real.rpow_neg hr0.le, Real.rpow_natCast]
  have h6 : n ^ (-(1 / 6 : ℝ)) = (r ^ 2)⁻¹ := by rw [← hneg 2]; norm_num
  have h4 : n ^ (-(1 / 4 : ℝ)) = (r ^ 3)⁻¹ := by rw [← hneg 3]; norm_num
  -- `r² > K`
  have hr2 : K < r ^ 2 := by
    by_contra hcon
    push_neg at hcon
    have h1 : (r ^ 2) ^ 6 < (K + 1) ^ 6 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num)
    have h2 : (r ^ 2) ^ 6 = n := by rw [← hr12]; ring
    linarith
  have hr1 : 1 ≤ r := by
    by_contra hcon
    push_neg at hcon
    have : r ^ 2 ≤ 1 := pow_le_one₀ hr0.le hcon.le
    have : (1 : ℝ) ≤ K := by
      rw [hK_def]
      have : (1 : ℝ) ≤ ((Nat.factorial 13 : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos 13
      nlinarith
    linarith
  rw [h6] at hp
  have hp0 : 0 < p := lt_trans (by positivity) hp
  have hpr : 1 < p * r ^ 2 := by
    have := mul_lt_mul_of_pos_right hp (by positivity : (0 : ℝ) < r ^ 2)
    rwa [inv_mul_cancel₀ (by positivity)] at this
  obtain ⟨h01, hsum⟩ := frac_weight hE h𝒯 (by linarith) hp0 hnpos hdeg hext
  set μ := p ^ 2 * n / 4 with hμ
  have hμ0 : 0 < μ := by positivity
  set t := (r ^ 3)⁻¹ * μ with ht_def
  have ht0 : 0 < t := by positivity
  rw [h4]
  refine sample_conc h01 E ht0 hsum ?_
  -- the failure probability
  have hr3 : 1 ≤ r ^ 3 := one_le_pow₀ hr1
  have htμ : t ≤ μ := by
    rw [ht_def]
    calc (r ^ 3)⁻¹ * μ ≤ 1 * μ :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hr3) hμ0.le
      _ = μ := one_mul μ
  have hX : r ^ 2 / 16 ≤ t ^ 2 / (2 * (μ + t)) := by
    have h1 : t ^ 2 / (4 * μ) ≤ t ^ 2 / (2 * (μ + t)) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
    have h2 : t ^ 2 / (4 * μ) = (p * r ^ 2) ^ 2 * r ^ 2 / 16 := by
      rw [ht_def, hμ, ← hr12]; field_simp; ring
    have h3 : r ^ 2 / 16 ≤ (p * r ^ 2) ^ 2 * r ^ 2 / 16 := by
      have : 1 ≤ (p * r ^ 2) ^ 2 := one_le_pow₀ hpr.le
      have : r ^ 2 ≤ (p * r ^ 2) ^ 2 * r ^ 2 := le_mul_of_one_le_left (by positivity) this
      linarith
    linarith
  have hE2 : (E.card : ℝ) ≤ r ^ 24 := by
    have := card_edges_le_sq hE
    rw [← hn_def, ← hr12] at this
    calc (E.card : ℝ) ≤ (r ^ 12) ^ 2 := this
      _ = r ^ 24 := by ring
  have hexp := exp_big hr0 hr2
  have hexp' : Real.exp (-(t ^ 2 / (2 * (μ + t)))) ≤ Real.exp (-(r ^ 2 / 16)) :=
    Real.exp_le_exp.2 (by linarith)
  calc (E.card : ℝ) * (2 * Real.exp (-(t ^ 2 / (2 * (μ + t)))))
      ≤ r ^ 24 * (2 * Real.exp (-(r ^ 2 / 16))) :=
        mul_le_mul hE2 (by linarith) (by positivity) (by positivity)
    _ = 2 * r ^ 24 / Real.exp (r ^ 2 / 16) := by rw [Real.exp_neg]; field_simp
    _ < 1 := (div_lt_one (Real.exp_pos _)).2 hexp

end KSSS.Reg
