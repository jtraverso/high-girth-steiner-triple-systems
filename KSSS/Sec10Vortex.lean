/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10Plant
public import KSSS.Sec10InitC
public import KSSS.Sec9Core
public import KSSS.Lemma62

/-!
# §10: the vortex and the absorber

* `exists_vortex`: `V = U₀ ⊇ U₁ ⊇ ⋯` with `|U_{k+1}| = ⌊|U_k|^{1−ρ}⌋`, and `|U_k| ≤ N^{(1−ρ)^k}` (`vortex_upper`);
* **`sec10_setup`**: for `N` large there are a vortex of a length `ℓ` not depending on `N` and an absorbing
  structure `H` of Theorem 3.1 planted with flexible set `X = U_ℓ` and `V(H) ∖ X ⊆ U₀ ∖ U₁`, such that the
  size hypotheses of Prop. 8.10 hold and `(U₀, …, U_ℓ, 𝔉₄^𝓑, …, 𝔉_g^𝓑)` is `(ρ, β, ℓ)`-structured (Lemma 6.2).
-/

@[expose] public section

namespace KSSS.Sec10

open Finset KSSS KSSS.P810 KSSS.Sec9

theorem exists_vortex (V : Type) [Fintype V] [DecidableEq V] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ∃ U : ℕ → Finset V, U 0 = univ ∧ ∀ k, U (k + 1) ⊆ U k ∧
      (U (k + 1)).card = ⌊((U k).card : ℝ) ^ (1 - ρ)⌋₊ := by
  classical
  have hstep : ∀ S : Finset V, ∃ S' ⊆ S, S'.card = ⌊(S.card : ℝ) ^ (1 - ρ)⌋₊ := by
    intro S
    refine exists_subset_card_eq ?_
    rcases Nat.eq_zero_or_pos S.card with h | h
    · rw [h, Nat.cast_zero, Real.zero_rpow (by linarith), Nat.floor_zero]
    · refine Nat.floor_le_of_le ?_
      have h1 : (1 : ℝ) ≤ S.card := by exact_mod_cast h
      calc (S.card : ℝ) ^ (1 - ρ) ≤ (S.card : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
        _ = S.card := Real.rpow_one _
  choose f hf1 hf2 using hstep
  exact ⟨fun k => Nat.rec univ (fun _ S => f S) k, rfl, fun k => ⟨hf1 _, hf2 _⟩⟩

theorem vortex_upper {V : Type} [Fintype V] [DecidableEq V] {ρ : ℝ} (hρ1 : ρ ≤ 1)
    {U : ℕ → Finset V} (h0 : U 0 = univ)
    (h : ∀ k, (U (k + 1)).card = ⌊((U k).card : ℝ) ^ (1 - ρ)⌋₊) (k : ℕ) :
    ((U k).card : ℝ) ≤ (Fintype.card V : ℝ) ^ ((1 - ρ) ^ k) := by
  have hN : (0 : ℝ) ≤ Fintype.card V := Nat.cast_nonneg _
  induction k with
  | zero => rw [h0, card_univ, pow_zero, Real.rpow_one]
  | succ k ih =>
    rw [h k]
    calc ((⌊((U k).card : ℝ) ^ (1 - ρ)⌋₊ : ℕ) : ℝ) ≤ ((U k).card : ℝ) ^ (1 - ρ) :=
          Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ ≤ ((Fintype.card V : ℝ) ^ ((1 - ρ) ^ k)) ^ (1 - ρ) :=
          Real.rpow_le_rpow (Nat.cast_nonneg _) ih (by linarith)
      _ = _ := by rw [← Real.rpow_mul hN, pow_succ]

theorem ev_rpow_ge (c : ℝ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ N : ℕ in Filter.atTop, c ≤ (N : ℝ) ^ a :=
  ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop).eventually
    (Filter.eventually_ge_atTop c)

/-- The well-spreadness constant. -/
noncomputable def cwsI (g M ℓ : ℕ) : ℝ := 3 * 2 ^ (g.choose 3) * ((ℓ : ℝ) + 1) ^ g * (2 ^ M + 2)

set_option maxHeartbeats 1600000 in
/-- **The setup of §10.** -/
theorem sec10_setup : ∃ Mf : ℕ → ℕ, ∀ g, 4 ≤ g → ∀ β ρ : ℝ, 0 < β → β ≤ 1 → 0 < ρ → ρ ≤ 1 / 4 →
    ∃ (ℓ : ℕ) (Cws : ℝ) (N₀ : ℕ), ∀ (V : Type) [Fintype V] [DecidableEq V], N₀ ≤ Fintype.card V →
      ∃ (U : ℕ → Finset V) (𝓑 EH : Finset (Finset V)) (X₀ : Finset V),
        Planted g (Mf g) 𝓑 EH (U ℓ) X₀ ∧ SizeOK g 𝓑 (U ℓ ∪ X₀) ∧
        VortexOK U ℓ X₀ ((3 ^ ℓ : ℕ) : ℝ)⁻¹ ∧ Structured U ℓ ρ β g Cws (Fab g 𝓑) := by
  obtain ⟨C, hC⟩ := exists_planted
  choose Mf hMf using hC
  refine ⟨Mf, fun g hg β ρ hβ0 hβ1 hρ0 hρ1 => ?_⟩
  set M := Mf g with hM
  have hP4 := Pnib_ge hg
  have hg0 : (0 : ℝ) < g := by exact_mod_cast (show 0 < g by omega)
  set β₁ : ℝ := ((2 * Pnib g : ℕ) : ℝ)⁻¹ with hβ₁
  have hβ₁0 : 0 < β₁ := by
    have : 0 < 2 * Pnib g := by omega
    positivity
  set β' : ℝ := min (β / 2) β₁ with hβ'
  have hβ'0 : 0 < β' := lt_min (by linarith) hβ₁0
  have hβ'2 : β' ≤ β / 2 := min_le_left _ _
  -- the length of the vortex
  set δ : ℝ := β' / (12 * g * (C + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ0 (show 1 - ρ < 1 by linarith)
  set ℓ := n + 1 with hℓ
  have hε : (1 - ρ) ^ ℓ ≤ δ := by
    rw [hℓ, pow_succ]
    have h1 : 0 ≤ (1 - ρ) ^ n := pow_nonneg (by linarith) _
    exact (mul_le_of_le_one_right h1 (by linarith)).trans hn.le
  have hε0 : 0 ≤ (1 - ρ) ^ ℓ := pow_nonneg (by linarith) _
  set ζ : ℝ := ((3 ^ ℓ : ℕ) : ℝ)⁻¹ with hζ
  have h3ℓ : 3 ^ ℓ ≠ 0 := by positivity
  have hζ0 : 0 < ζ := by
    have : (0 : ℝ) < ((3 ^ ℓ : ℕ) : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h3ℓ
    positivity
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1
    ((Filter.eventually_ge_atTop (64 ^ 3 ^ ℓ)).and ((ev_rpow_ge (((M : ℝ) + 1) ^ (6 * g))
      (show 0 < β' / 2 by positivity)).and ((ev_rpow_ge 2 hρ0).and ((ev_rpow_ge 2
      (show (0 : ℝ) < 1 / 4 by norm_num)).and (ev_rpow_ge (cwsI g M ℓ)
      (show 0 < ζ * (β / 2) by positivity))))))
  refine ⟨ℓ, cwsI g M ℓ, N₀, fun V _ _ hVN => ?_⟩
  obtain ⟨hT1, hT2, hT3, hT4, hT5⟩ := hN₀ _ hVN
  set N : ℝ := (Fintype.card V : ℝ) with hN
  have hN1 : (1 : ℝ) ≤ N := by
    have : 1 ≤ Fintype.card V := le_trans (Nat.one_le_pow _ _ (by norm_num)) hT1
    rw [hN]; exact_mod_cast this
  have hN0 : 0 < N := by linarith
  obtain ⟨U, hU0, hU⟩ := exists_vortex V hρ0.le (show ρ < 1 by linarith)
  have hvor : ∀ k, IsVortex U k := fun k => ⟨hU0, fun i _ => (hU i).1⟩
  have hup := vortex_upper (by linarith) hU0 (fun k => (hU k).2)
  -- lower bounds for the sizes
  have hS0 : Structured U ℓ ρ β 0 0 (fun _ => ∅) := by
    refine ⟨hvor ℓ, fun k hk _ => ?_, fun j hj => ?_⟩
    · obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      exact (hU k').2
    · have := mem_Icc.1 hj; omega
  have hsz : ∀ i ≤ ℓ, N ^ ζ ≤ (U i).card := by
    intro i hi
    have h1 := vsize' hS0 (by linarith) hT1 hi
    have h2 : N ≤ ((U i).card : ℝ) ^ (3 ^ ℓ) := by rw [hN]; exact_mod_cast h1
    have h3 := Real.rpow_le_rpow hN0.le h2 hζ0.le
    rwa [hζ, Real.pow_rpow_inv_natCast (Nat.cast_nonneg _) h3ℓ] at h3
  have hNζ : 1 ≤ N ^ ζ := Real.one_le_rpow hN1 hζ0.le
  have hsz1 : ∀ i ≤ ℓ, 1 ≤ (U i).card := fun i hi => by
    exact_mod_cast hNζ.trans (hsz i hi)
  have hhalf2 : N ^ ((1 : ℝ) / 2) = N ^ ((1 : ℝ) / 4) * N ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_add hN0]; norm_num
  have hhalf4 : 4 ≤ N ^ ((1 : ℝ) / 2) := by
    rw [hhalf2]
    calc (4 : ℝ) = 2 * 2 := by norm_num
      _ ≤ _ := mul_le_mul hT4 hT4 (by norm_num) (by linarith)
  have hNhalf : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) = N := by
    rw [← Real.rpow_add hN0]; norm_num
  -- the absorbing structure
  set m := (U ℓ).card with hm
  have hm1 : 1 ≤ m := hsz1 ℓ le_rfl
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨Na, hNa, hplant⟩ := hMf g m hm1
  set z : ℝ := ((M : ℝ) + 1) * (m : ℝ) ^ C with hz
  have hmC : (1 : ℝ) ≤ (m : ℝ) ^ C := one_le_pow₀ hmr
  have hz1 : 1 ≤ z := by
    calc (1 : ℝ) = 1 * 1 := by norm_num
      _ ≤ z := mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) M]) hmC (by norm_num) (by positivity)
  have hNaz : (Na : ℝ) + 1 ≤ z := by
    have h1 : (Na : ℝ) ≤ M * (m : ℝ) ^ C := by exact_mod_cast hNa
    rw [hz, add_mul, one_mul]; linarith
  have hz6 : z ^ (6 * g) ≤ N ^ β' := by
    have h1 : (m : ℝ) ^ C ≤ N ^ ((1 - ρ) ^ ℓ * C) := by
      calc (m : ℝ) ^ C ≤ (N ^ ((1 - ρ) ^ ℓ)) ^ C := pow_le_pow_left₀ (by linarith) (hup ℓ) C
        _ = _ := by rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
    have h2 : ((m : ℝ) ^ C) ^ (6 * g) ≤ N ^ (β' / 2) := by
      calc ((m : ℝ) ^ C) ^ (6 * g) ≤ (N ^ ((1 - ρ) ^ ℓ * C)) ^ (6 * g) :=
            pow_le_pow_left₀ (by positivity) h1 _
        _ = N ^ ((1 - ρ) ^ ℓ * C * ((6 * g : ℕ) : ℝ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]
        _ ≤ N ^ (β' / 2) := by
            refine Real.rpow_le_rpow_of_exponent_le hN1 ?_
            have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg _
            calc (1 - ρ) ^ ℓ * C * ((6 * g : ℕ) : ℝ) ≤ δ * (C + 1) * ((6 * g : ℕ) : ℝ) := by
                  refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
                  exact mul_le_mul hε (by linarith) hC0 hδ0.le
              _ = β' / 2 := by rw [hδ]; push_cast; field_simp; ring
    calc z ^ (6 * g) = ((M : ℝ) + 1) ^ (6 * g) * ((m : ℝ) ^ C) ^ (6 * g) := by rw [hz, mul_pow]
      _ ≤ N ^ (β' / 2) * N ^ (β' / 2) := mul_le_mul hT2 h2 (by positivity) (by positivity)
      _ = N ^ β' := by rw [← Real.rpow_add hN0]; congr 1; ring
  have hzN : z ≤ N ^ β' := (le_self_pow₀ hz1 (by omega)).trans hz6
  have hroom : Na ≤ (univ \ U 1).card := by
    have h1 : (Na : ℝ) ≤ N / 2 := by
      have h2 : N ^ β' ≤ N ^ ((1 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
      have h3 : 2 * N ^ ((1 : ℝ) / 2) ≤ N := by
        calc 2 * N ^ ((1 : ℝ) / 2) ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right (by linarith) (by linarith)
          _ = N := hNhalf
      linarith
    have h2 : ((U 1).card : ℝ) ≤ N / 2 := by
      have h3 := hup 1
      rw [pow_one] at h3
      have h4 : N ^ (1 - ρ) * N ^ ρ = N := by rw [← Real.rpow_add hN0]; simp
      have h5 : N ^ (1 - ρ) * 2 ≤ N := by
        calc N ^ (1 - ρ) * 2 ≤ N ^ (1 - ρ) * N ^ ρ :=
              mul_le_mul_of_nonneg_left hT3 (by positivity)
          _ = N := h4
      linarith
    have h3 : Na + (U 1).card ≤ Fintype.card V := by
      have h4 : (Na : ℝ) + (U 1).card ≤ N := by linarith
      rw [hN] at h4; exact_mod_cast h4
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; omega
  have hℓ1 : U ℓ ⊆ U 1 := vortex_anti (hvor ℓ) (by omega) le_rfl
  obtain ⟨𝓑, EH, X₀, hX₀, hcard, hpl⟩ := hplant V (U ℓ) (univ \ U 1) rfl
    (disjoint_of_subset_left hℓ1 disjoint_sdiff) hroom
  have hX₀1 : Disjoint X₀ (U 1) := disjoint_of_subset_left hX₀ sdiff_disjoint
  -- sizes
  have hvh : (((U ℓ ∪ X₀).card : ℕ) : ℝ) + 1 ≤ z := by
    have : (((U ℓ ∪ X₀).card : ℕ) : ℝ) ≤ Na := by exact_mod_cast hcard
    linarith
  have hBc : (𝓑.card : ℝ) + 1 ≤ z ^ 3 := by
    have h1 : 𝓑 ⊆ (U ℓ ∪ X₀).powersetCard 3 := fun K hK =>
      mem_powersetCard.2 ⟨hpl.B_sub K hK, hpl.B_three K hK⟩
    have h2 := card_le_card h1
    rw [card_powersetCard] at h2
    have h3 := h2.trans (Nat.choose_le_pow _ _)
    have h4 : (𝓑.card : ℝ) ≤ (((U ℓ ∪ X₀).card : ℕ) : ℝ) ^ 3 := by exact_mod_cast h3
    have h5 : (0 : ℝ) ≤ (((U ℓ ∪ X₀).card : ℕ) : ℝ) := Nat.cast_nonneg _
    calc (𝓑.card : ℝ) + 1 ≤ ((((U ℓ ∪ X₀).card : ℕ) : ℝ) + 1) ^ 3 := by nlinarith [pow_nonneg h5 2]
      _ ≤ z ^ 3 := pow_le_pow_left₀ (by linarith) hvh 3
  have hB2g : ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ N ^ β' := by
    calc ((𝓑.card : ℝ) + 1) ^ (2 * g) ≤ (z ^ 3) ^ (2 * g) :=
          pow_le_pow_left₀ (by positivity) hBc _
      _ = z ^ (6 * g) := by rw [← pow_mul]; congr 1; ring
      _ ≤ N ^ β' := hz6
  have hββ : N ^ β' ≤ N ^ β₁ := Real.rpow_le_rpow_of_exponent_le hN1 (min_le_right _ _)
  refine ⟨U, 𝓑, EH, X₀, hpl, ⟨hB2g.trans hββ, ?_⟩, ⟨hvor ℓ, by omega, hX₀1, ?_, hsz⟩, hvor ℓ,
    hS0.2.1, ?_⟩
  · exact (by linarith : (((U ℓ ∪ X₀).card : ℕ) : ℝ) ≤ z).trans (hzN.trans hββ)
  · -- `|U₁| ≥ N^{1/2}`
    have h0 : (U 1).card = ⌊N ^ (1 - ρ)⌋₊ := (hU 0).2.trans (by rw [hU0, card_univ])
    rw [h0]
    have h1 := Nat.lt_floor_add_one (N ^ (1 - ρ))
    have h2 : N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 4) ≤ N ^ (1 - ρ) := by
      rw [← Real.rpow_add hN0]
      exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have h3 : N ^ ((1 : ℝ) / 2) * 2 ≤ N ^ ((1 : ℝ) / 2) * N ^ ((1 : ℝ) / 4) :=
      mul_le_mul_of_nonneg_left hT4 (by linarith)
    linarith
  · -- Lemma 6.2
    intro j hj k hk
    have hk1 := hsz1 k hk
    have hk1' : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hk1
    have h1 := lemma_6_2 (hvor k) hk1 g M 𝓑 X₀ hpl.ab2
      (fun _ u hu => disjoint_left.1 hX₀1 hu) β' hβ'0.le (by linarith) hB2g j (mem_Icc.1 hj).1
    have hc : 3 * 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g * (2 ^ M + 2) ≤ cwsI g M ℓ := by
      have h2 : (k : ℝ) ≤ ℓ := by exact_mod_cast hk
      unfold cwsI
      gcongr
    refine IsWellSpread.mono h1 (fun S hS => by
      simp only [mem_filter, mem_univ, true_and]
      exact mem_Fab.1 hS) hc ?_
    have h3 : cwsI g M ℓ ≤ ((U k).card : ℝ) ^ (β / 2) := by
      calc cwsI g M ℓ ≤ N ^ (ζ * (β / 2)) := hT5
        _ = (N ^ ζ) ^ (β / 2) := Real.rpow_mul hN0.le _ _
        _ ≤ ((U k).card : ℝ) ^ (β / 2) :=
          Real.rpow_le_rpow (by linarith) (hsz k hk) (by linarith)
    calc 3 * 2 ^ (g.choose 3) * ((k : ℝ) + 1) ^ g * (2 ^ M + 2) * ((U k).card : ℝ) ^ β'
        ≤ ((U k).card : ℝ) ^ (β / 2) * ((U k).card : ℝ) ^ (β / 2) := by
          refine mul_le_mul (hc.trans h3) ?_ (by positivity) (by positivity)
          exact Real.rpow_le_rpow_of_exponent_le hk1' hβ'2
      _ = ((U k).card : ℝ) ^ β := by
          rw [← Real.rpow_add (by linarith)]; congr 1; ring

end KSSS.Sec10
