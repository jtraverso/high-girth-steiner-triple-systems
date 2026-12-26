/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypL

/-!
# §9.3: typicality of `L_v[W_v]` from IG3 and the reserve counts (deterministic)

For `v ∈ U_k ∖ U_{k+1}` write `n₁ = |U_{k+1}|`, `X₀ = N_G(v) ∩ U_{k+1}`, `N = N_R(v) ∩ U_{k+1}`,
`E_a = {u ∈ U_{k+1} : uva ∈ 𝒜}` and `E_{ab} = E_a ∩ E_b`. IG3 (Definition 9.1) gives
`|X₀| ≈ p n₁`, `|E_a| ≈ p²q n₁`, `|E_{ab}| ≈ p³q² n₁` (relative error `ξ`); the Chernoff bound over
the reserve (`resLink_abs`) gives `|N ∩ X| ≈ r|X|` (additive error `t`) for `X = X₀, E_a, E_{ab}`.
Then (`dev_comb`) `| |E_a ∩ N| − pq|N| | ≤ 2t + 2rξp²q n₁` and the same for the codegrees with
`(pq)²`, and `link_typical` gives

**`link_typ_det`**: `L_v[W]` is `(pq, ξ')`-typical whenever `|W △ N| ≤ D` and
`2t + 2rξp²q n₁ + 2D ≤ ξ'(pq)²|W|`.

`Wv_card_ge`: `|W| ≥ r(1 − ξ)p n₁ − t − D`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Combining the relative and additive errors.** -/
theorem dev_comb {EN E N X0 r c p n1 t ξ : ℝ} (hr0 : 0 ≤ r) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (h1 : |EN - r * E| ≤ t) (h2 : |E - c * p * n1| ≤ ξ * (c * p * n1))
    (h3 : |N - r * X0| ≤ t) (h4 : |X0 - p * n1| ≤ ξ * (p * n1)) :
    |EN - c * N| ≤ 2 * t + 2 * (r * ξ * (c * p * n1)) := by
  rw [abs_le] at h1 h2 h3 h4 ⊢
  have ht : 0 ≤ t := by linarith [h1.1, h1.2]
  have a1 := mul_le_mul_of_nonneg_left h2.2 hr0
  have a2 := mul_le_mul_of_nonneg_left h2.1 hr0
  have hcr : 0 ≤ c * r := mul_nonneg hc0 hr0
  have b1 := mul_le_mul_of_nonneg_left h4.2 hcr
  have b2 := mul_le_mul_of_nonneg_left h4.1 hcr
  have c1 := mul_le_mul_of_nonneg_left h3.2 hc0
  have c2 := mul_le_mul_of_nonneg_left h3.1 hc0
  have ct : c * t ≤ t := by nlinarith only [hc1, ht]
  constructor
  · nlinarith only [h1.1, a1, a2, b1, b2, c1, c2, ct]
  · nlinarith only [h1.2, a1, a2, b1, b2, c1, c2, ct]

omit [Fintype V] in
open Classical in
/-- `N_R(v) ∩ X = N_R(v) ∩ (X ∩ N_G(v))`: reserve edges are edges of `G`. -/
theorem resIn_nbrIn {U : ℕ → Finset V} {k : ℕ} {G : Finset (Finset V)} {ω : Finset V → Bool}
    (v : V) (X : Finset V) : resIn U k G ω v X = resIn U k G ω v (nbrIn G v X) := by
  ext x
  unfold resIn nbrIn
  simp only [mem_filter]
  constructor
  · rintro ⟨hx, hR⟩; exact ⟨⟨hx, (mem_filter.1 hR).1⟩, hR⟩
  · rintro ⟨⟨hx, -⟩, hR⟩; exact ⟨hx, hR⟩

omit [Fintype V] in
open Classical in
theorem resIn_inter {U : ℕ → Finset V} {k : ℕ} {G : Finset (Finset V)} {ω : Finset V → Bool}
    (v : V) {E Y : Finset V} (hE : E ⊆ Y) : E ∩ resIn U k G ω v Y = resIn U k G ω v E := by
  ext x
  unfold resIn
  simp only [mem_inter, mem_filter]
  constructor
  · rintro ⟨hx, -, hR⟩; exact ⟨hx, hR⟩
  · rintro ⟨hx, hR⟩; exact ⟨hx, hE hx, hR⟩

omit [Fintype V] in
theorem insert_pair_eq3 (x v a : V) : insert x ({v, a} : Finset V) = {v, a, x} := by
  ext y; simp only [mem_insert, mem_singleton]; tauto

/-- **Typicality of the link graph** from IG3 and the reserve counts. -/
theorem link_typ_det {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)} {ω : Finset V → Bool}
    {v : V} {W : Finset V} {p q r ξ t D ξ' : ℝ}
    (hA3 : ∀ T ∈ A, T.card = 3) (hW : W ⊆ U (k + 1))
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr0 : 0 ≤ r) (hξ0 : 0 ≤ ξ)
    (hξ'0 : 0 ≤ ξ')
    (hX0 : |((nbrIn G v (U (k + 1))).card : ℝ) - p * (U (k + 1)).card| ≤
      ξ * (p * (U (k + 1)).card))
    (hEa : ∀ a ∈ W, |((extIn A {{v, a}} (U (k + 1))).card : ℝ) -
      p ^ 2 * q * (U (k + 1)).card| ≤ ξ * (p ^ 2 * q * (U (k + 1)).card))
    (hEab : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → |((extIn A {{v, a}, {v, b}} (U (k + 1))).card : ℝ) -
      p ^ 3 * q ^ 2 * (U (k + 1)).card| ≤ ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card))
    (hR0 : |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) -
      r * (nbrIn G v (U (k + 1))).card| ≤ t)
    (hRa : ∀ a ∈ W, |((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ) -
      r * (extIn A {{v, a}} (U (k + 1))).card| ≤ t)
    (hRab : ∀ a ∈ W, ∀ b ∈ W, a ≠ b →
      |((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}, {v, b}} (U (k + 1))).card| ≤ t)
    (hsd : ((W \ resIn U k G ω v (U (k + 1))).card : ℝ) +
      (resIn U k G ω v (U (k + 1)) \ W).card ≤ D)
    (he : 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * (U (k + 1)).card)) + 2 * D ≤
      ξ' * (p * q) ^ 2 * W.card) :
    IsTypical (linkG A v W) (p * q) ξ' := by
  set N := resIn U k G ω v (U (k + 1)) with hN
  set n1 : ℝ := ((U (k + 1)).card : ℝ) with hn1
  have hn10 : 0 ≤ n1 := Nat.cast_nonneg _
  have hpq0 : 0 ≤ p * q := mul_nonneg hp0 hq0
  have hpq1 : p * q ≤ 1 := by nlinarith only [hp0, hp1, hq0, hq1]
  have hNc : (N.card : ℝ) = (resIn U k G ω v (nbrIn G v (U (k + 1)))).card := by
    rw [hN, ← resIn_nbrIn]
  have hR0' : |(N.card : ℝ) - r * (nbrIn G v (U (k + 1))).card| ≤ t := by rw [hNc]; exact hR0
  -- the condition for the degrees follows from the one for the codegrees
  have ht0 : 0 ≤ t := (abs_nonneg _).trans hR0
  have hD0 : 0 ≤ D := le_trans (by positivity) hsd
  have hW0 : (0 : ℝ) ≤ W.card := Nat.cast_nonneg _
  have he1 : 2 * t + 2 * (r * ξ * (p ^ 2 * q * n1)) + 2 * D ≤ ξ' * (p * q) * W.card := by
    rcases eq_or_lt_of_le hpq0 with h0 | h0
    · have e1 : p ^ 2 * q * n1 = p * (p * q) * n1 := by ring
      have e2 : p ^ 3 * q ^ 2 * n1 = p * (p * q) ^ 2 * n1 := by ring
      rw [e2, ← h0] at he
      rw [e1, ← h0]
      nlinarith only [he]
    · refine le_of_mul_le_mul_left ?_ h0
      have e1 : p * q * (2 * t + 2 * (r * ξ * (p ^ 2 * q * n1)) + 2 * D) =
          (p * q) * (2 * t + 2 * D) + 2 * (r * ξ * (p ^ 3 * q ^ 2 * n1)) := by ring
      have e2 : p * q * (ξ' * (p * q) * W.card) = ξ' * (p * q) ^ 2 * W.card := by ring
      rw [e1, e2]
      have : (p * q) * (2 * t + 2 * D) ≤ 1 * (2 * t + 2 * D) :=
        mul_le_mul_of_nonneg_right hpq1 (by linarith)
      linarith
  refine link_typical (N := N) (D := D) (e1 := 2 * t + 2 * (r * ξ * (p ^ 2 * q * n1)))
    (e2 := 2 * t + 2 * (r * ξ * (p ^ 3 * q ^ 2 * n1)))
    hpq0 hpq1 hξ'0 hsd (fun a ha => ?_) (fun a ha b hb hab => ?_) he1 he
  · refine ⟨extIn A {{v, a}} (U (k + 1)), fun x hx => ?_, ?_⟩
    · unfold extIn
      rw [mem_filter]
      simp only [mem_singleton, forall_eq]
      rw [insert_pair_eq3]
      constructor
      · rintro ⟨-, hT⟩
        refine ⟨fun hxa => ?_, hT⟩
        have := hA3 _ hT
        rw [hxa] at this
        have h2 : ({v, a, a} : Finset V).card ≤ 2 := by
          have : ({v, a, a} : Finset V) = {v, a} := by
            ext y; simp only [mem_insert, mem_singleton]; tauto
          rw [this]; exact card_le_two
        omega
      · rintro ⟨-, hT⟩; exact ⟨hW hx, hT⟩
    · have hI : extIn A {{v, a}} (U (k + 1)) ∩ N = resIn U k G ω v (extIn A {{v, a}} (U (k + 1))) :=
        resIn_inter v (filter_subset _ _)
      rw [hI]
      have h := dev_comb (EN := ((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ))
        (N := (N.card : ℝ)) (c := p * q) (p := p) (n1 := n1) hr0 hpq0 hpq1 (hRa a ha)
        (by
          have := hEa a ha
          have e : p * q * p * n1 = p ^ 2 * q * n1 := by ring
          rw [e]; exact this) hR0' hX0
      have e : p * q * p * n1 = p ^ 2 * q * n1 := by ring
      rw [e] at h
      exact h
  · refine ⟨extIn A {{v, a}, {v, b}} (U (k + 1)), fun x hx => ?_, ?_⟩
    · unfold extIn
      rw [mem_filter]
      have hQ : (∀ e ∈ ({{v, a}, {v, b}} : Finset (Finset V)), insert x e ∈ A) ↔
          insert x ({v, a} : Finset V) ∈ A ∧ insert x ({v, b} : Finset V) ∈ A := by
        constructor
        · intro h; exact ⟨h _ (mem_insert_self _ _), h _ (mem_insert_of_mem (mem_singleton_self _))⟩
        · intro h e he
          rcases mem_insert.1 he with rfl | he
          · exact h.1
          · rw [mem_singleton.1 he]; exact h.2
      rw [hQ, insert_pair_eq3 x v a, insert_pair_eq3 x v b]
      have hne : ∀ y, ({v, y, x} : Finset V) ∈ A → x ≠ y := by
        intro y hT hxy
        have := hA3 _ hT
        rw [hxy] at this
        have h2 : ({v, y, y} : Finset V).card ≤ 2 := by
          have : ({v, y, y} : Finset V) = {v, y} := by
            ext z; simp only [mem_insert, mem_singleton]; tauto
          rw [this]; exact card_le_two
        omega
      constructor
      · rintro ⟨-, h1, h2⟩; exact ⟨hne a h1, hne b h2, h1, h2⟩
      · rintro ⟨-, -, h1, h2⟩; exact ⟨hW hx, h1, h2⟩
    · have hI : extIn A {{v, a}, {v, b}} (U (k + 1)) ∩ N =
          resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1))) :=
        resIn_inter v (filter_subset _ _)
      rw [hI]
      have h := dev_comb (EN := ((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ))
        (N := (N.card : ℝ)) (c := (p * q) ^ 2) (p := p) (n1 := n1) hr0 (by positivity)
        (by nlinarith only [hpq0, hpq1]) (hRab a ha b hb hab)
        (by
          have := hEab a ha b hb hab
          have e : (p * q) ^ 2 * p * n1 = p ^ 3 * q ^ 2 * n1 := by ring
          rw [e]; exact this) hR0' hX0
      have e : (p * q) ^ 2 * p * n1 = p ^ 3 * q ^ 2 * n1 := by ring
      rw [e] at h
      exact h

/-- **`|W|` is not too large**: `|W| ≤ r(1 + ξ)p n₁ + t + D`. -/
theorem Wv_card_le {U : ℕ → Finset V} {k : ℕ} {G : Finset (Finset V)} {ω : Finset V → Bool}
    {v : V} {W : Finset V} {p r ξ t D : ℝ} (hr0 : 0 ≤ r)
    (hX0 : |((nbrIn G v (U (k + 1))).card : ℝ) - p * (U (k + 1)).card| ≤
      ξ * (p * (U (k + 1)).card))
    (hR0 : |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) -
      r * (nbrIn G v (U (k + 1))).card| ≤ t)
    (hsd : ((W \ resIn U k G ω v (U (k + 1))).card : ℝ) +
      (resIn U k G ω v (U (k + 1)) \ W).card ≤ D) :
    (W.card : ℝ) ≤ r * ((1 + ξ) * p * (U (k + 1)).card) + t + D := by
  have h1 : (W.card : ℝ) ≤ (resIn U k G ω v (U (k + 1))).card +
      (W \ resIn U k G ω v (U (k + 1))).card := by
    exact_mod_cast card_sub_le_sd (resIn U k G ω v (U (k + 1))) W
  rw [← resIn_nbrIn] at hR0
  rw [abs_le] at hX0 hR0
  have h2 := mul_le_mul_of_nonneg_left hX0.2 hr0
  have h3 : (0 : ℝ) ≤ (resIn U k G ω v (U (k + 1)) \ W).card := Nat.cast_nonneg _
  nlinarith only [h1, h2, h3, hR0.2, hsd]

/-- **`|W|` is large**: `|W| ≥ r(1 − ξ)p n₁ − t − D`. -/
theorem Wv_card_ge {U : ℕ → Finset V} {k : ℕ} {G : Finset (Finset V)} {ω : Finset V → Bool}
    {v : V} {W : Finset V} {p r ξ t D : ℝ} (hr0 : 0 ≤ r)
    (hX0 : |((nbrIn G v (U (k + 1))).card : ℝ) - p * (U (k + 1)).card| ≤
      ξ * (p * (U (k + 1)).card))
    (hR0 : |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) -
      r * (nbrIn G v (U (k + 1))).card| ≤ t)
    (hsd : ((W \ resIn U k G ω v (U (k + 1))).card : ℝ) +
      (resIn U k G ω v (U (k + 1)) \ W).card ≤ D) :
    r * ((1 - ξ) * p * (U (k + 1)).card) - t - D ≤ W.card := by
  have h1 : ((resIn U k G ω v (U (k + 1))).card : ℝ) ≤ W.card +
      (resIn U k G ω v (U (k + 1)) \ W).card := by
    exact_mod_cast card_sub_le_sd W (resIn U k G ω v (U (k + 1)))
  rw [← resIn_nbrIn] at hR0
  rw [abs_le] at hX0 hR0
  have h2 := mul_le_mul_of_nonneg_left hX0.1 hr0
  have h3 : (0 : ℝ) ≤ (W \ resIn U k G ω v (U (k + 1))).card := Nat.cast_nonneg _
  nlinarith only [h1, h2, h3, hR0.1, hsd]

end KSSS.Sec9
