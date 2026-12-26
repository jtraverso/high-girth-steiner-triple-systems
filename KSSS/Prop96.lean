/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreF

/-!
# Proposition 9.6 (the master iteration lemma)

**`prop_9_6`**. The asymptotic notation of the paper is made explicit through functions of `N = |V|`: the
input has errors `ξ(N) = o(1)`, `b(N) = N^{−ω(1)}` (`SuperPoly`) and constant `C`; the output has errors
`ξ'(N) = o(1)`, `b'(N) = N^{−ω(1)}` and constant `C'`, depending only on the data `g, β, ρ, ν, ℓ, C, ξ, b` and the
constants hidden in `p ≤ |U_k|^{−Ω(1)}`, `q = Ω(1)`, `ℓ = O(1)` (since `ℓ` is constant, `N` and `|U_k|` are
polynomially related). `𝓜` is a random set of triangles on an extension `π : Z → Θ` of the probability space
of the input; the updated data are iteration-good when conditioned on the event that `𝓜` covers all edges of `G`
except those in `G[U_{k+1}]`, which has probability `1 − o(1)` (issue 63). The hypothesis on `p` is
`|U_ℓ|^{−ν} ≤ p` (issue 65).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude

universe u v

/-- `b(N) = N^{−ω(1)}`. -/
def SuperPoly (b : ℕ → ℝ) : Prop :=
  ∀ A : ℕ, ∀ᶠ N : ℕ in Filter.atTop, b N ≤ ((N : ℝ) ^ A)⁻¹

theorem StepConcl.mono {V : Type u} [Fintype V] [DecidableEq V] {Θ : Type v} [Fintype Θ]
    {EG : Finset (Finset V)} {U : ℕ → Finset V} {ℓ g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {k : ℕ}
    {p q ξ ξ' C b b' : ℝ} {ν : Θ → ℝ} {G A I D : Θ → Finset (Finset V)}
    (h : StepConcl EG U ℓ g F k p q ξ C b ν G A I D) (hp : 0 ≤ p) (hq : 0 ≤ q) (hξ : ξ ≤ ξ') (hC : 0 ≤ C)
    (hb : 0 ≤ b) (hbb' : b ≤ b') : StepConcl EG U ℓ g F k p q ξ' C b' ν G A I D := by
  obtain ⟨Z, hZ, ν', π, M, h1, h2, h3, h4, h5⟩ := h
  exact ⟨Z, hZ, ν', π, M, h1, h2, h3, h4.trans hξ, h5.mono hp hq hξ hC le_rfl hb hbb'⟩

open Classical in
/-- **Proposition 9.6** (Kwan–Sah–Sawhney–Simkin): the master iteration lemma. -/
theorem prop_9_6 :
    ∃ (β₀ : ℕ → ℝ) (ρ₀ ν₀ : ℕ → ℝ → ℝ), (∀ g, 0 < β₀ g) ∧ (∀ g x, 0 < x → 0 < ρ₀ g x) ∧
      (∀ g x, 0 < x → 0 < ν₀ g x) ∧
      ∀ (g : ℕ) (β ρ ν : ℝ), 4 ≤ g → 0 < β → β ≤ β₀ g → 0 < ρ → ρ ≤ ρ₀ g β → 0 < ν → ν ≤ ν₀ g ρ →
      ∀ (ℓ : ℕ) (Cws C c₀ q₀ : ℝ) (ξ b : ℕ → ℝ), 0 ≤ C → 0 < c₀ → 0 < q₀ →
        Filter.Tendsto ξ Filter.atTop (nhds 0) → (∀ N, 0 ≤ b N) → SuperPoly b →
      ∃ (C' : ℝ) (ξ' b' : ℕ → ℝ) (N₀ : ℕ), 0 ≤ C' ∧
        Filter.Tendsto ξ' Filter.atTop (nhds 0) ∧ (∀ N, 0 ≤ b' N) ∧ SuperPoly b' ∧
        ∀ (V : Type u) [Fintype V] [DecidableEq V] (U : ℕ → Finset V)
          (F : ℕ → Finset (Finset (Finset V))) (k : ℕ) (p q : ℝ),
          N₀ ≤ Fintype.card V → Structured U ℓ ρ β g Cws F → k < ℓ →
          ((U ℓ).card : ℝ) ^ (-ν) ≤ p → p ≤ ((U k).card : ℝ) ^ (-c₀) → q₀ ≤ q → q ≤ 1 →
        ∀ (Θ : Type v) [Fintype Θ] (μ : Θ → ℝ) (EG : Finset (Finset V))
          (G A I D : Θ → Finset (Finset V)),
          IterGood EG U ℓ g F k p q (ξ (Fintype.card V)) C (b (Fintype.card V)) μ G A I D →
        ∃ (Z : Type (max u v)) (_ : Fintype Z) (μ' : Z → ℝ) (π : Z → Θ) (M : Z → Finset (Finset V)),
          (∀ z, 0 ≤ μ' z) ∧ (∀ θ, ∑ z ∈ univ.filter (fun z => π z = θ), μ' z = μ θ) ∧
          (∀ z, μ (π z) ≠ 0 → M z ⊆ A (π z)) ∧
          ∑ z, μ' z * (if CovOut (U (k + 1)) (G (π z)) (M z) then 0 else 1) ≤ ξ' (Fintype.card V) ∧
          IterGood EG U ℓ g F (k + 1) p q (ξ' (Fintype.card V)) C' (b' (Fintype.card V))
            (condW μ' (fun z => CovOut (U (k + 1)) (G (π z)) (M z)))
            (fun z => updG (U (k + 1)) (G (π z)) (M z))
            (fun z => updA (U (k + 1)) g F (G (π z)) (A (π z)) (I (π z) ∪ (D (π z) ∪ M z)))
            (fun z => I (π z)) (fun z => D (π z) ∪ M z) := by
  choose! β₁ hβ₁0 hcore using prop96_core.{u, v}
  refine ⟨fun g => if 4 ≤ g then min (β₁ g) 1 else 1, fun g x => x / (10000 * ((g : ℝ) + 1)),
    fun _ x => x / 100, fun g => ?_, fun g x hx => by positivity, fun g x hx => by positivity, ?_⟩
  · by_cases hg : 4 ≤ g
    · simp only [hg, if_true]; exact lt_min (hβ₁0 g hg) one_pos
    · simp only [hg, if_false]; exact one_pos
  intro g β ρ ν hg hβ0 hβ hρ0 hρ hν0 hν ℓ Cws C c₀ q₀ ξ b hC hc₀ hq₀ hξ hb0 hb
  simp only [hg, if_true] at hβ
  have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have hρ' : 10000 * (g : ℝ) * ρ ≤ β := by
    rw [le_div_iff₀ (by positivity)] at hρ
    nlinarith only [hρ, hρ0]
  obtain ⟨C', e, D, Bs, B, s₀, N₁, hC'0, he0, hD0, hBs0, hmain⟩ :=
    hcore g hg β ρ ν hβ0 (hβ.trans (min_le_left _ _)) hρ0 hρ' hν0 (by linarith) ℓ Cws C c₀ q₀ hC hc₀ hq₀
  set M : ℕ := 3 ^ ℓ with hMd
  have hM1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
  have hM0 : (0 : ℝ) < M := by exact_mod_cast hM1
  -- the exponent `s(N)`
  set Pr : ℕ → ℕ → Prop := fun N s =>
    Bs * ((s : ℝ) + 1) ≤ Real.log N / M ∧ b N ≤ ((N : ℝ) ^ (B * (s + 1)))⁻¹ with hPr
  have hPev : ∀ s, ∀ᶠ N : ℕ in Filter.atTop, Pr N s ∧ s ≤ N := by
    intro s
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, Bs * ((s : ℝ) + 1) * M ≤ Real.log N :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
        (Filter.eventually_ge_atTop _)
    filter_upwards [h1, hb (B * (s + 1)), Filter.eventually_ge_atTop s] with N a1 a2 a3
    exact ⟨⟨by rw [le_div_iff₀ hM0]; exact a1, a2⟩, a3⟩
  set sN : ℕ → ℕ := fun N => Nat.findGreatest (Pr N) N with hsN
  have hsle : ∀ s, ∀ᶠ N : ℕ in Filter.atTop, s ≤ sN N ∧ Pr N (sN N) := by
    intro s
    filter_upwards [hPev s] with N hN
    exact ⟨Nat.le_findGreatest hN.2 hN.1, Nat.findGreatest_spec hN.2 hN.1⟩
  set b' : ℕ → ℝ := fun N => 2 * ((N : ℝ) ^ ((sN N : ℝ) / M))⁻¹ with hb'd
  set ξ' : ℕ → ℝ := fun N => 2 * ξ N + 2 * ((N : ℝ) ^ (e / M))⁻¹ with hξ'd
  have hb'0 : ∀ N, 0 ≤ b' N := fun N => by rw [hb'd]; positivity
  have hξ'0 : Filter.Tendsto ξ' Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun N : ℕ => ((N : ℝ) ^ (e / M))⁻¹) Filter.atTop (nhds 0) :=
      ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).inv_tendsto_atTop
    have h2 := (hξ.const_mul 2).add (h1.const_mul 2)
    simpa using h2
  have hb'S : SuperPoly b' := by
    intro A
    filter_upwards [hsle (M * (A + 1)), Filter.eventually_ge_atTop 2] with N h1 hN2
    have hN2' : (2 : ℝ) ≤ N := by exact_mod_cast hN2
    have hN1 : (1 : ℝ) ≤ N := by linarith
    have h2 : (N : ℝ) ^ (A + 1) ≤ (N : ℝ) ^ ((sN N : ℝ) / M) := by
      rw [← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
      rw [le_div_iff₀ hM0]
      have h3 : ((M * (A + 1) : ℕ) : ℝ) ≤ sN N := by exact_mod_cast h1.1
      push_cast at h3 ⊢; linarith
    have h3 : 0 < (N : ℝ) ^ A := by positivity
    rw [hb'd]
    calc 2 * ((N : ℝ) ^ ((sN N : ℝ) / M))⁻¹ ≤ 2 * ((N : ℝ) ^ (A + 1))⁻¹ :=
          mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) h2) (by norm_num)
      _ ≤ N * ((N : ℝ) ^ (A + 1))⁻¹ := mul_le_mul_of_nonneg_right hN2' (by positivity)
      _ = ((N : ℝ) ^ A)⁻¹ := by rw [pow_succ]; field_simp
  -- the threshold
  have hξev : ∀ᶠ N : ℕ in Filter.atTop, 64 * D * ξ N ≤ 1 := by
    have h1 : ∀ᶠ N : ℕ in Filter.atTop, ξ N < 1 / (64 * D) :=
      hξ.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with N hN
    rw [lt_div_iff₀ (by positivity)] at hN; linarith
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.1 ((hsle s₀).and hξev)
  refine ⟨C', ξ', b', max (max N₁ N₂) (64 ^ M), hC'0, hξ'0, hb'0, hb'S, ?_⟩
  intro V _ _ U F k p q hNV hS hk hpℓ hpk hqq hq1 Θ _ μ EG G A I D hin
  set N : ℕ := Fintype.card V with hNd
  have hN1V : N₁ ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans hNV
  have hN2V : N₂ ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans hNV
  have hN64 : 64 ^ 3 ^ ℓ ≤ N := (le_max_right _ _).trans hNV
  obtain ⟨⟨hs, hP1, hP2⟩, hξN⟩ := hN₂ N hN2V
  have hρ2 : ρ ≤ 1 / 2 := by
    have hg4 : (4 : ℝ) ≤ g := by exact_mod_cast hg
    have hβ1 : β ≤ 1 := hβ.trans (min_le_right _ _)
    nlinarith only [hρ', hg4, hρ0, hβ1]
  have hNk : N ≤ (U k).card ^ M := vsize' hS hρ2 hN64 hk.le
  have hkN : (U k).card ≤ N := card_le_univ _
  have hN1 : 1 ≤ N := le_trans (Nat.one_le_pow _ _ (by norm_num)) hN64
  have hU1 : 1 ≤ (U k).card := by
    by_contra h0
    have : (U k).card = 0 := by omega
    rw [this, zero_pow (by omega)] at hNk
    omega
  have hUr : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hU1
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hNkr : (N : ℝ) ≤ ((U k).card : ℝ) ^ M := by exact_mod_cast hNk
  have hlog : Real.log N / M ≤ Real.log (U k).card := by
    rw [div_le_iff₀ hM0]
    calc Real.log N ≤ Real.log (((U k).card : ℝ) ^ M) := Real.log_le_log (by linarith) hNkr
      _ = Real.log (U k).card * M := by rw [Real.log_pow]; ring
  -- negative powers of `|U_k|` and of `N`
  have hneg : ∀ a : ℝ, 0 ≤ a → (((U k).card : ℝ) ^ a)⁻¹ ≤ ((N : ℝ) ^ (a / M))⁻¹ := by
    intro a ha
    refine inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _) ?_
    calc (N : ℝ) ^ (a / M) ≤ (((U k).card : ℝ) ^ M) ^ (a / M) :=
          Real.rpow_le_rpow (by linarith) hNkr (by positivity)
      _ = ((U k).card : ℝ) ^ a := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]; congr 1; field_simp
  have hstep := hmain V Θ EG U F k p q (ξ N) (b N) (sN N) μ G A I D hS hk hN1V hpℓ hpk hqq hq1 hξN hs
    (hP1.trans hlog) (hb0 N)
    (hP2.trans (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by linarith)
      (by exact_mod_cast hkN) _))) hin
  have hp0 : 0 ≤ p := le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hpℓ
  exact hstep.mono (ξ' := ξ' N) (b' := b' N) hp0 (by linarith) (by
      have h1 := hneg e he0.le
      rw [hξ'd, Real.rpow_neg (by linarith)]
      simp only
      linarith) hC'0 (by positivity) (by
      have h1 := hneg (sN N) (Nat.cast_nonneg _)
      rw [Real.rpow_natCast] at h1
      rw [hb'd]
      simp only
      linarith)

end KSSS.Sec9
