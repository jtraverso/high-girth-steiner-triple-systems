/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.RegCount
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

/-!
# The fractional weighting of Lemma 4.1

`ψ(T) = 1/4 + 1/4 Σ_e c_e Σ_{J ∈ 𝒯₅(e)} ψ_{e,J}(T)` with `c_e = (p²n − |𝒯(e)|)/|𝒯₅(e)|`.
`frac_weight`: under the hypotheses of Lemma 4.1 (`C ≥ 1`, `p, n > 0`), `ψ` takes values in
`[0, 1]` on `𝒯` and `Σ_{T ∈ 𝒯(e)} ψ(T) = p²n/4` for every edge `e`.
-/

@[expose] public section

namespace KSSS.Reg

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `𝒯(e)`: the triangles of `𝒯` containing `e`. -/
def triOf (𝒯 : Finset (Finset V)) (e : Finset V) : Finset (Finset V) := 𝒯.filter (fun T => e ⊆ T)

/-- `𝒯₅(e)`: the `K₅`'s of `𝒯` containing `e`. -/
def K5of (𝒯 : Finset (Finset V)) (e : Finset V) : Finset (Finset V) :=
  (K5 𝒯).filter (fun J => e ⊆ J)

/-- `c_e = (a − |𝒯(e)|)/|𝒯₅(e)|` (with `a = p²n`). -/
noncomputable def cE (𝒯 : Finset (Finset V)) (a : ℝ) (e : Finset V) : ℝ :=
  (a - (triOf 𝒯 e).card) / (K5of 𝒯 e).card

/-- The fractional weighting `ψ`. -/
noncomputable def psiW (E 𝒯 : Finset (Finset V)) (a : ℝ) (T : Finset V) : ℝ :=
  1 / 4 + 1 / 4 * ∑ e ∈ E, cE 𝒯 a e * ∑ J ∈ K5of 𝒯 e, psiEJ e J T

theorem sum_psiW {E 𝒯 : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2) (h𝒯 : IsTriOf E 𝒯)
    (a : ℝ) (hK : ∀ e ∈ E, (K5of 𝒯 e).card ≠ 0) {e : Finset V} (he : e ∈ E) :
    ∑ T ∈ triOf 𝒯 e, psiW E 𝒯 a T = a / 4 := by
  have h3 : ∀ T ∈ 𝒯, T.card = 3 := fun T hT => (h𝒯 T hT).1
  have hinner : ∀ e' ∈ E, ∀ J ∈ K5of 𝒯 e',
      ∑ T ∈ triOf 𝒯 e, psiEJ e' J T = if e = e' then 1 else 0 := by
    intro e' he' J hJ
    obtain ⟨hJK, he'J⟩ := mem_filter.1 hJ
    exact sum_psiEJ (hE e' he') (hE e he) (K5_card hJK) he'J 𝒯
      (fun T hT hc => K5_tri hJK hT hc) h3
  unfold psiW
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
  have hmid : ∑ y ∈ E, ∑ x ∈ triOf 𝒯 e, cE 𝒯 a y * ∑ J ∈ K5of 𝒯 y, psiEJ y J x =
      ∑ y ∈ E, cE 𝒯 a y * (if e = y then ((K5of 𝒯 y).card : ℝ) else 0) := by
    refine sum_congr rfl fun y hy => ?_
    rw [← mul_sum, sum_comm, sum_congr rfl (hinner y hy)]
    congr 1
    split_ifs <;> simp
  rw [hmid]
  simp only [mul_ite, mul_zero]
  rw [sum_ite_eq E e, if_pos he]
  unfold cE
  rw [div_mul_cancel₀ _ (by exact_mod_cast hK e he)]
  ring

theorem card_edges_in_le {E : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2) {J : Finset V}
    (hJ : J.card = 5) : (E.filter (fun e => e ⊆ J)).card ≤ 10 := by
  have : E.filter (fun e => e ⊆ J) ⊆ J.powersetCard 2 := fun e he =>
    mem_powersetCard.2 ⟨(mem_filter.1 he).2, hE e (mem_filter.1 he).1⟩
  refine (card_le_card this).trans ?_
  rw [card_powersetCard, hJ]; decide

theorem abs_psiW_sub_le {E 𝒯 : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2) (a κ : ℝ)
    (hκ0 : 0 ≤ κ) (hc : ∀ e ∈ E, |cE 𝒯 a e| ≤ κ) (T : Finset V) :
    |psiW E 𝒯 a T - 1 / 4| ≤
      1 / 4 * (κ * (10 / 3 * ((K5 𝒯).filter (fun J => T ⊆ J)).card)) := by
  unfold psiW
  rw [add_sub_cancel_left, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  set f : Finset V → ℝ := fun J => if T ⊆ J then (1 / 3 : ℝ) else 0
  calc |∑ e ∈ E, cE 𝒯 a e * ∑ J ∈ K5of 𝒯 e, psiEJ e J T|
      ≤ ∑ e ∈ E, |cE 𝒯 a e * ∑ J ∈ K5of 𝒯 e, psiEJ e J T| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ e ∈ E, κ * ∑ J ∈ K5of 𝒯 e, f J := by
        refine sum_le_sum fun e he => ?_
        rw [abs_mul]
        exact mul_le_mul (hc e he) ((abs_sum_le_sum_abs _ _).trans
          (sum_le_sum fun J _ => abs_psiEJ_le e J T)) (abs_nonneg _) hκ0
    _ = κ * ∑ J ∈ K5 𝒯, ∑ e ∈ E, (if e ⊆ J then f J else 0) := by
        rw [← mul_sum]
        congr 1
        simp only [K5of, sum_filter]
        exact sum_comm
    _ ≤ κ * ∑ J ∈ K5 𝒯, (if T ⊆ J then (10 / 3 : ℝ) else 0) := by
        refine mul_le_mul_of_nonneg_left (sum_le_sum fun J hJ => ?_) hκ0
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        have h10 : (((E.filter (fun e => e ⊆ J)).card : ℕ) : ℝ) ≤ 10 := by
          exact_mod_cast card_edges_in_le hE (K5_card hJ)
        have h0 : (0 : ℝ) ≤ ((E.filter (fun e => e ⊆ J)).card : ℝ) := Nat.cast_nonneg _
        simp only [f]
        split_ifs
        · linarith
        · simp
    _ = κ * (10 / 3 * ((K5 𝒯).filter (fun J => T ⊆ J)).card) := by
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm (((K5 𝒯).filter _).card : ℝ)]

theorem isClique_of_edge {E : Finset (Finset V)} {e : Finset V} (he : e ∈ E) (h2 : e.card = 2) :
    IsClique E e := by
  intro v hv w hw hvw
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 h2
  simp only [mem_insert, mem_singleton] at hv hw
  rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
  · exact absurd rfl hvw
  · exact he
  · rw [pair_comm]; exact he
  · exact absurd rfl hvw

/-- **Lemma 4.1, deterministic part**: the fractional weighting `ψ`. -/
theorem frac_weight {E 𝒯 : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2) (h𝒯 : IsTriOf E 𝒯)
    {C p n : ℝ} (hC : 1 ≤ C) (hp : 0 < p) (hn : 0 < n)
    (hdeg : ∀ e ∈ E, |((triOf 𝒯 e).card : ℝ) - p ^ 2 * n| ≤ p ^ 2 * n / (12 * C ^ 5))
    (hext : ∀ S, IsClique E S → 2 ≤ S.card → S.card ≤ 4 →
      C⁻¹ * p ^ S.card * n ≤ (ext 𝒯 S).card ∧ ((ext 𝒯 S).card : ℝ) ≤ C * p ^ S.card * n) :
    (∀ T ∈ 𝒯, 0 ≤ psiW E 𝒯 (p ^ 2 * n) T ∧ psiW E 𝒯 (p ^ 2 * n) T ≤ 1) ∧
      ∀ e ∈ E, ∑ T ∈ triOf 𝒯 e, psiW E 𝒯 (p ^ 2 * n) T = p ^ 2 * n / 4 := by
  have hC0 : 0 < C := by linarith
  set L : ℕ → ℝ := fun k => C⁻¹ * p ^ k * n
  set U : ℕ → ℝ := fun k => C * p ^ k * n
  have hL : ∀ k, 0 < L k := fun k => by positivity
  have hK0 : ∀ e ∈ E, L 2 * L 3 * L 4 / 6 ≤ (K5of 𝒯 e).card := by
    intro e he
    have := card_K5_edge_ge h𝒯 L (hL 3).le (hL 4).le (fun S h1 h2 h3 => (hext S h1 h2 h3).1)
      (hE e he) (isClique_of_edge he (hE e he))
    unfold K5of; linarith
  have hKpos : ∀ e ∈ E, (0 : ℝ) < (K5of 𝒯 e).card := fun e he =>
    lt_of_lt_of_le (by have := hL 2; have := hL 3; have := hL 4; positivity) (hK0 e he)
  set κ := 1 / (2 * C ^ 2 * p ^ 7 * n ^ 2)
  have hc : ∀ e ∈ E, |cE 𝒯 (p ^ 2 * n) e| ≤ κ := by
    intro e he
    unfold cE
    rw [abs_div, abs_of_pos (hKpos e he)]
    rw [div_le_iff₀ (hKpos e he)]
    have hd := hdeg e he
    rw [abs_sub_comm] at hd
    calc |p ^ 2 * n - ((triOf 𝒯 e).card : ℝ)| ≤ p ^ 2 * n / (12 * C ^ 5) := hd
      _ = κ * (L 2 * L 3 * L 4 / 6) := by
          simp only [κ, L]; field_simp; ring
      _ ≤ κ * (K5of 𝒯 e).card := mul_le_mul_of_nonneg_left (hK0 e he) (by positivity)
  refine ⟨fun T hT => ?_, fun e he =>
    sum_psiW hE h𝒯 _ (fun e he => (hKpos e he).ne' ∘ (by intro h; exact_mod_cast h)) he⟩
  have hM := card_K5_tri_le h𝒯 U (by positivity) (fun S h1 h2 h3 => (hext S h1 h2 h3).2) hT
  have hb := abs_psiW_sub_le hE (p ^ 2 * n) κ (by positivity) hc T
  have hb' : 1 / 4 * (κ * (10 / 3 * (((K5 𝒯).filter (fun J => T ⊆ J)).card : ℝ))) ≤ 5 / 24 := by
    have h1 : (((K5 𝒯).filter (fun J => T ⊆ J)).card : ℝ) ≤ U 3 * U 4 / 2 := by linarith
    calc 1 / 4 * (κ * (10 / 3 * (((K5 𝒯).filter (fun J => T ⊆ J)).card : ℝ)))
        ≤ 1 / 4 * (κ * (10 / 3 * (U 3 * U 4 / 2))) := by gcongr
      _ = 5 / 24 := by simp only [κ, U]; field_simp; ring
  have := abs_le.1 (hb.trans hb')
  constructor <;> linarith [this.1, this.2]

end KSSS.Reg
