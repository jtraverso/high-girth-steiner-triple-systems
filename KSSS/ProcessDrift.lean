/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessConfig

/-!
# §8, condition (A): the tracked statistics are supermartingales (state level)

The drift of a frozen statistic at a state `S` is `(1/|𝒜|)` times a sum over the choices `T*` that do
not freeze it (`ProcessStep`, `ProcessConfig`). Here we show that these sums are `≤ 0` for
`X_e^± = ±(|𝒳_e| − f_edge) − e_edge` and `X_{T,j,c}^± = ±(|𝔛_{T,j,c}| − f_{j,c}) − e_{j,c}`, under
explicit hypotheses on the state (those valid for `t < τ_stop`) and on the trajectories.

* `edge_arith`, `cfg_arith`: the inequalities over plain real variables (all constants explicit);
* `three_card_A`: `Σ_{e ∈ E(t)} |𝒳_e| = 3|𝒜(t)|` (each available triangle has its three edges
  uncovered, `tEdges_subset_uncov`);
* `card_keepT`, `card_threats_sdiff_Xe`: `|𝒜 ∖ ({T} ∪ 𝒯_T)| = |𝒜| − |𝒯_T| − 1` and
  `|𝒯_T ∖ 𝒳_e| = |𝒯_T| − |𝒳_e| + 1` for `T ∈ 𝒳_e`;
* **`edge_drift`**: condition (A) for `X_e^±`;
* **`cfg_drift`**: condition (A) for `X_{T,j,c}^±` (both `c ≥ 1` and `c = 0`).
-/

@[expose] public section

namespace KSSS.Process

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Arithmetic over plain variables -/

/-- **Condition (A) for edges, arithmetic core.** `x = |𝒳_e|`, `a = |𝒜|`, `s = Σ_{T∈𝒳_e} |𝒯_T ∖ 𝒳_e|`,
`u = f_threat − f_edge`, `D = |E(t)|`, `df = Δf_edge`, `de = Δe_edge`. -/
theorem edge_arith {x a s f u e D df de R B K K' : ℝ} (hx : |x - f| ≤ e) (he0 : 0 ≤ e)
    (hef : 2 * e ≤ f) (hs1 : x * (u - K * e) ≤ s) (hs2 : s ≤ x * (u + K * e))
    (ha : |3 * a - D * f| ≤ D * e) (hD : 18 ≤ D) (hu : 0 ≤ u) (hu' : u ≤ K' * f)
    (hdf : |df + 3 * u / D| ≤ R) (hR : D * R ≤ e) (hfe : f ≤ D * e) (hde : 3 * B * e / D ≤ de)
    (hB : 26 * K' + 6 * K + 2 ≤ B) (hK : 0 ≤ K) (hK' : 0 ≤ K') :
    -s - (a - x) * (df + de) ≤ 0 ∧ s + (a - x) * (df - de) ≤ 0 := by
  have hD0 : 0 < D := by linarith
  have hf : 0 ≤ f := by linarith
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨hd1, hd2⟩ := abs_le.1 hdf
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hdf
  have hx1' : x ≤ f + e := by linarith
  have hx2' : f - e ≤ x := by linarith
  have hx0 : 0 ≤ x := by linarith
  have hDe : D * e ≤ D * (f / 2) := mul_le_mul_of_nonneg_left (by linarith) hD0.le
  have hDf : 18 * f ≤ D * f := mul_le_mul_of_nonneg_right hD hf
  have hax : D * f / 12 ≤ a - x := by nlinarith
  have hax0 : 0 ≤ a - x := le_trans (by positivity) hax
  have h3a1 : 3 * a ≤ D * (f + e) := by linarith
  have h3a2 : D * (f - e) ≤ 3 * a := by linarith
  -- common pieces
  have hB0 : 0 ≤ B := by linarith
  have hgood : B * f * e / 4 ≤ (a - x) * de := by
    calc B * f * e / 4 = (D * f / 12) * (3 * B * e / D) := by field_simp; ring
      _ ≤ (a - x) * (3 * B * e / D) := by
          apply mul_le_mul_of_nonneg_right hax (by positivity)
      _ ≤ (a - x) * de := mul_le_mul_of_nonneg_left hde hax0
  have hRa : (a - x) * R ≤ (f + e) * e / 3 := by
    calc (a - x) * R ≤ a * R := mul_le_mul_of_nonneg_right (by linarith) hR0
      _ = (3 * a) * R / 3 := by ring
      _ ≤ (D * (f + e)) * R / 3 := by gcongr
      _ = (f + e) * (D * R) / 3 := by ring
      _ ≤ (f + e) * e / 3 := by gcongr
  have hxu1 : (f - e) * u ≤ x * u := mul_le_mul_of_nonneg_right hx2' hu
  have hxu2 : x * u ≤ (f + e) * u := mul_le_mul_of_nonneg_right hx1' hu
  have hxK : x * (K * e) ≤ (f + e) * (K * e) := mul_le_mul_of_nonneg_right hx1' (by positivity)
  have heu : e * u ≤ e * (K' * f) := mul_le_mul_of_nonneg_left hu' he0
  have hfK : (f + e) * (K * e) ≤ (3 / 2) * f * (K * e) := by
    have : f + e ≤ 3 / 2 * f := by linarith
    calc (f + e) * (K * e) ≤ 3 / 2 * f * (K * e) := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (3 / 2) * f * (K * e) := by ring
  have hfe2 : (f + e) * e / 3 ≤ f * e / 2 := by nlinarith
  constructor
  · -- plus sign
    have hlo : (a - x) * (-(3 * u / D) - R) ≤ (a - x) * df :=
      mul_le_mul_of_nonneg_left (by linarith) hax0
    have hau : (a - x) * (3 * u / D) ≤ (f + e) * u := by
      calc (a - x) * (3 * u / D) ≤ a * (3 * u / D) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = (3 * a) * u / D := by ring
        _ ≤ (D * (f + e)) * u / D := by gcongr
        _ = (f + e) * u := by field_simp
    have hs1' : x * u - x * (K * e) ≤ s := by linarith [hs1]
    have hfin : 2 * (e * (K' * f)) + (3 / 2) * f * (K * e) + f * e / 2 ≤ B * f * e / 4 := by
      have : 0 ≤ f * e := mul_nonneg hf he0
      have := mul_le_mul_of_nonneg_right hB this
      linarith
    linarith
  · -- minus sign
    have hhi : (a - x) * df ≤ (a - x) * (-(3 * u / D) + R) :=
      mul_le_mul_of_nonneg_left (by linarith) hax0
    have hau : (f - e) * u ≤ a * (3 * u / D) := by
      calc (f - e) * u = (D * (f - e)) * u / D := by field_simp
        _ ≤ (3 * a) * u / D := by gcongr
        _ = a * (3 * u / D) := by ring
    have hxD : x * (3 * u / D) ≤ (9 / 2) * K' * f * e := by
      have hx32 : x ≤ 3 / 2 * f := by linarith
      have hfD : f / D ≤ e := by rw [div_le_iff₀ hD0]; linarith
      calc x * (3 * u / D) ≤ (3 / 2 * f) * (3 * (K' * f) / D) := by
            apply mul_le_mul hx32 _ (by positivity) (by positivity)
            gcongr
        _ = (9 / 2) * K' * f * (f / D) := by ring
        _ ≤ (9 / 2) * K' * f * e := by gcongr
    have hs2' : s ≤ x * u + x * (K * e) := by linarith [hs2]
    have hfin : 2 * (e * (K' * f)) + (3 / 2) * f * (K * e) + (9 / 2) * K' * f * e + f * e / 2 ≤
        B * f * e / 4 := by
      have : 0 ≤ f * e := mul_nonneg hf he0
      have := mul_le_mul_of_nonneg_right hB this
      linarith
    have hexp : (a - x) * (-(3 * u / D) + R) = -(a * (3 * u / D)) + x * (3 * u / D) + (a - x) * R := by
      ring
    linarith

/-- **Condition (A) for configurations, arithmetic core.** `y = |𝔛_{T,c}|`, `z = |𝔛_{T,c−1}|`
(`0` for `c = 0`), `G`/`Lo` the gain/loss sums, `k = |𝒜| − 1 − |𝒯_T|` the number of non-freezing
choices, `th = |𝒯_T|`, `α = j−2−c`, `β = j−3−c`, `df = Δf_{j,c}`, `de = Δe_{j,c}`. -/
theorem cfg_arith {y z G Lo k a th f Fth e fy ey fz ez D df de R B K K' α β W Zb Q1 Q3 Q4 Q5 Q6 : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hG1 : G ≤ α * z) (hG2 : α * z - Zb ≤ G)
    (hL1 : β * y * Fth - y * W ≤ Lo) (hL2 : Lo ≤ β * y * Fth + y * W)
    (hy : |y - fy| ≤ ey) (hz : |z - fz| ≤ ez)
    (hk : k = a - 1 - th) (ha : |3 * a - D * f| ≤ D * e) (hth : |th - Fth| ≤ K * e)
    (hth0 : 0 ≤ th)
    (hdf : |df - 3 * (α * fz - β * fy * Fth) / (D * f)| ≤ R) (hde : 3 * B * ey / D ≤ de)
    (hD : 0 < D) (hf : 0 < f) (he0 : 0 ≤ e) (hef : 2 * e ≤ f) (hK : 0 ≤ K)
    (hFth : 0 ≤ Fth) (hfy : 0 ≤ fy) (hfz : 0 ≤ fz) (hW : 0 ≤ W) (hB0 : 0 ≤ B)
    (hk3 : 3 * (1 + Fth + K * e) ≤ D * f / 4)
    (h1 : ez ≤ Q1 * f * ey) (h2 : Fth ≤ K' * f) (h3 : W * (fy + ey) ≤ Q3 * f * ey)
    (h4 : (α * fz + β * fy * Fth) * (D * e + 3 * (1 + Fth + K * e)) ≤ Q4 * D * f ^ 2 * ey)
    (h5 : D * R ≤ Q5 * ey) (h6 : Zb ≤ Q6 * f * ey)
    (hB : 4 * (α * Q1 + β * K' + Q3 + Q4 + Q5 + Q6) ≤ B) :
    G - Lo - k * (df + de) ≤ 0 ∧ Lo - G + k * (df - de) ≤ 0 := by
  obtain ⟨hy1, hy2⟩ := abs_le.1 hy
  obtain ⟨hz1, hz2⟩ := abs_le.1 hz
  obtain ⟨ha1, ha2⟩ := abs_le.1 ha
  obtain ⟨ht1, ht2⟩ := abs_le.1 hth
  obtain ⟨hd1, hd2⟩ := abs_le.1 hdf
  have hR0 : 0 ≤ R := (abs_nonneg _).trans hdf
  have hey : 0 ≤ ey := (abs_nonneg _).trans hy
  have hez : 0 ≤ ez := (abs_nonneg _).trans hz
  have hDf : 0 < D * f := mul_pos hD hf
  have hDe : D * e ≤ D * (f / 2) := mul_le_mul_of_nonneg_left (by linarith) hD.le
  -- the number of non-freezing choices
  have hk0 : D * f / 12 ≤ k := by rw [hk]; linarith
  have hk0' : 0 ≤ k := le_trans (by positivity) hk0
  have hk1 : 3 * k ≤ D * (f + e) := by rw [hk]; linarith
  have hkabs : |D * f - 3 * k| ≤ D * e + 3 * (1 + Fth + K * e) := by
    rw [abs_le, hk]; constructor <;> linarith
  set M := α * fz - β * fy * Fth with hM
  have hMabs : |M| ≤ α * fz + β * fy * Fth := by
    rw [abs_le]; constructor
    · have : 0 ≤ α * fz := mul_nonneg hα hfz
      have : 0 ≤ β * fy * Fth := by positivity
      linarith
    · have : 0 ≤ β * fy * Fth := by positivity
      linarith
  have hMk : |M - k * (3 * M / (D * f))| ≤ Q4 * f * ey := by
    have e1 : M - k * (3 * M / (D * f)) = M * (D * f - 3 * k) / (D * f) := by
      field_simp
    rw [e1, abs_div, abs_mul, abs_of_pos hDf, div_le_iff₀ hDf]
    calc |M| * |D * f - 3 * k| ≤ (α * fz + β * fy * Fth) * (D * e + 3 * (1 + Fth + K * e)) :=
          mul_le_mul hMabs hkabs (abs_nonneg _) (by positivity)
      _ ≤ Q4 * D * f ^ 2 * ey := h4
      _ = Q4 * f * ey * (D * f) := by ring
  obtain ⟨hMk1, hMk2⟩ := abs_le.1 hMk
  have hkR : k * R ≤ Q5 * f * ey / 2 := by
    calc k * R = (3 * k) * R / 3 := by ring
      _ ≤ (D * (f + e)) * R / 3 := by gcongr
      _ ≤ (D * (3 / 2 * f)) * R / 3 := by gcongr; linarith
      _ = f * (D * R) / 2 := by ring
      _ ≤ f * (Q5 * ey) / 2 := by gcongr
      _ = Q5 * f * ey / 2 := by ring
  have hkde : B * f * ey / 4 ≤ k * de := by
    calc B * f * ey / 4 = (D * f / 12) * (3 * B * ey / D) := by field_simp; ring
      _ ≤ k * (3 * B * ey / D) := mul_le_mul_of_nonneg_right hk0 (by positivity)
      _ ≤ k * de := mul_le_mul_of_nonneg_left hde hk0'
  have hkdf1 : k * (3 * M / (D * f) - R) ≤ k * df := mul_le_mul_of_nonneg_left (by linarith) hk0'
  have hkdf2 : k * df ≤ k * (3 * M / (D * f) + R) := mul_le_mul_of_nonneg_left (by linarith) hk0'
  have hαz1 : α * z ≤ α * (fz + ez) := mul_le_mul_of_nonneg_left (by linarith) hα
  have hαz2 : α * (fz - ez) ≤ α * z := mul_le_mul_of_nonneg_left (by linarith) hα
  have hβF : 0 ≤ β * Fth := mul_nonneg hβ hFth
  have hβy1 : (β * Fth) * (fy - ey) ≤ (β * Fth) * y := mul_le_mul_of_nonneg_left (by linarith) hβF
  have hβy2 : (β * Fth) * y ≤ (β * Fth) * (fy + ey) := mul_le_mul_of_nonneg_left (by linarith) hβF
  have hyW : y * W ≤ (fy + ey) * W := mul_le_mul_of_nonneg_right (by linarith) hW
  have hαez : α * ez ≤ α * (Q1 * f * ey) := mul_le_mul_of_nonneg_left h1 hα
  have hβey : (β * ey) * Fth ≤ (β * ey) * (K' * f) := mul_le_mul_of_nonneg_left h2 (by positivity)
  have hfey : 0 ≤ f * ey := mul_nonneg hf.le hey
  have hfin := mul_le_mul_of_nonneg_right hB hfey
  have n1 : 0 ≤ α * ez := mul_nonneg hα hez
  have n2 : 0 ≤ (β * ey) * Fth := by positivity
  have n3 : 0 ≤ W * (fy + ey) := mul_nonneg hW (by linarith)
  have n5 : 0 ≤ Q5 * ey := le_trans (mul_nonneg hD.le hR0) h5
  have n5' : 0 ≤ Q5 * ey * f := mul_nonneg n5 hf.le
  constructor
  · linarith
  · linarith

end KSSS.Process
