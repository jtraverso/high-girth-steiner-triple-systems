/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.MatchCore
public import PseudorandomLib.Bernstein

/-!
# Lemma 5.4: random sparsification of an expanding bipartite graph

Let `G` be a bipartite graph between `X` and `Y` (`|X| = |Y| = m`) with
`e_G(S, Y ∖ S') ≥ D |S|` whenever `|S'| < |S| ≤ ⌈m/2⌉` (and symmetrically), and let `R'` keep each
edge of `G` independently with probability `q`. If `m² e^{−qD/12} ≤ 1/2`, then with probability at
least `1 − 4 m² e^{−qD/12}` the random graph `R'` has the property that `R' ∖ F` has a perfect
matching for every `F` of maximum degree `d < qD/2` (`sparse_matching`).

This is the second half of the proof of Lemma 5.4 (there `D = pn/10`, `q = n^γ/(pn)`, so
`qD/12 = n^γ/120`); the product space is the one of the EGJ package (`Pseudorandom.pE`,
PALOMAR-2026-10-17-000004), used through `require`.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

/-! ### A Bernoulli lower tail -/

section Bern

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Independent Bernoulli coordinates with success probabilities `π`. -/
noncomputable def bernLaw (π : ι → ℝ) : ι → Bool → ℝ := fun i b => if b then π i else 1 - π i

theorem isPMF_bernLaw {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) : IsPMF (bernLaw π) := by
  refine ⟨fun i b => ?_, fun i => ?_⟩
  · have := h i
    cases b <;> simp [bernLaw] <;> linarith
  · simp [bernLaw]

/-- The number of successes in `A`. -/
noncomputable def succ (A : Finset ι) (ω : ι → Bool) : ℝ :=
  ∑ i ∈ A, if ω i = true then (1 : ℝ) else 0

theorem bern_lower_tail {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (A : Finset ι) {μ : ℝ}
    (hμ : ∑ i ∈ A, π i = μ) (hμ0 : 0 < μ) :
    pProb (bernLaw π) (fun ω => μ / 2 ≤ μ - succ A ω) ≤ Real.exp (-(μ / 12)) := by
  have hP := isPMF_bernLaw h
  have hE : pE (bernLaw π) (succ A) = μ := by
    unfold succ
    rw [pE_sum, ← hμ]
    refine sum_congr rfl fun i _ => ?_
    rw [pE_coord hP i (fun b => if b = true then (1 : ℝ) else 0)]
    simp [bernLaw]
  have hgap : CoordGap (succ A) (fun i => if i ∈ A then (1 : ℝ) else 0) := by
    intro i ω a b
    unfold succ
    rw [← sum_sub_distrib]
    by_cases hi : i ∈ A
    · rw [sum_eq_single_of_mem i hi (fun j _ hji => by simp [Function.update_of_ne hji])]
      cases a <;> cases b <;> simp [hi]
    · rw [sum_eq_zero (fun j hj => by
        have : j ≠ i := fun h => hi (h ▸ hj)
        simp [Function.update_of_ne this])]
      simp [hi]
  have hrare : CoordRare (succ A) (fun _ => ({true} : Finset Bool)) := by
    intro i ω a b ha hb
    have ha' : a = false := by cases a <;> simp_all
    have hb' : b = false := by cases b <;> simp_all
    rw [ha', hb']
  have hV : ∑ i, π i * (if i ∈ A then (1 : ℝ) else 0) ^ 2 = μ := by
    rw [← hμ, ← sum_filter_add_sum_filter_not univ (fun i => i ∈ A)]
    rw [sum_eq_zero (s := univ.filter (fun i => i ∉ A)) (fun i hi => by
      simp [(mem_filter.1 hi).2]), add_zero]
    rw [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi => by simp [hi]
  have hl : pProb (bernLaw π) (fun ω => μ / 2 ≤ pE (bernLaw π) (succ A) - succ A ω) ≤
      Real.exp (-((μ / 2) ^ 2 / (2 * ((∑ i, π i * (if i ∈ A then (1 : ℝ) else 0) ^ 2) +
        1 * (μ / 2))))) :=
    pE_lower_tail (bernLaw π) hP (succ A) _ π _ 1 one_pos
      (fun i => by split_ifs <;> norm_num) hgap hrare (fun i => by simp [bernLaw])
      (μ / 2) (by positivity)
  rw [hE, hV, one_mul] at hl
  have : (μ / 2) ^ 2 / (2 * (μ + μ / 2)) = μ / 12 := by field_simp; ring
  rwa [this] at hl

end Bern

/-! ### The bipartite setting -/

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

section Bip

variable (X : Finset α) (Y : Finset β) (G : α → β → Prop) [∀ a b, Decidable (G a b)]

/-- The edges of `G` between `X` and `Y`. -/
def bedges : Finset (α × β) := (X ×ˢ Y).filter (fun x => G x.1 x.2)

/-- The random subgraph `R'` (keeping the edges `i` with `ω i = true`). -/
def kept (ω : bedges X Y G → Bool) (a : α) (b : β) : Prop :=
  ∃ h : (a, b) ∈ bedges X Y G, ω ⟨(a, b), h⟩ = true

instance (ω : bedges X Y G → Bool) (a : α) (b : β) : Decidable (kept X Y G ω a b) := by
  unfold kept; infer_instance

/-- The edges of `G` between `A` and `B`, as a set of indices. -/
def idxAB (A : Finset α) (B : Finset β) : Finset (bedges X Y G) :=
  univ.filter (fun i => i.1.1 ∈ A ∧ i.1.2 ∈ B)

variable {X Y G}

theorem card_idxAB {A : Finset α} {B : Finset β} (hA : A ⊆ X) (hB : B ⊆ Y) :
    (idxAB X Y G A B).card = eRel G A B := by
  unfold idxAB eRel
  rw [← card_map (Function.Embedding.subtype _)]
  congr 1
  ext x
  simp only [mem_map, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype,
    mem_product]
  constructor
  · rintro ⟨i, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨h1, h2⟩, (mem_filter.1 i.2).2⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨⟨x, mem_filter.2 ⟨mem_product.2 ⟨hA h1, hB h2⟩, h3⟩⟩, ⟨h1, h2⟩, rfl⟩

theorem eRel_kept (ω : bedges X Y G → Bool) (A : Finset α) (B : Finset β) :
    (eRel (kept X Y G ω) A B : ℝ) = succ (idxAB X Y G A B) ω := by
  unfold succ eRel
  rw [sum_boole]
  have hset : (A ×ˢ B).filter (fun x => kept X Y G ω x.1 x.2) =
      ((idxAB X Y G A B).filter (fun i => ω i = true)).map (Function.Embedding.subtype _) := by
    ext x
    rw [mem_filter, mem_map]
    simp only [idxAB, mem_filter, mem_univ, true_and, Function.Embedding.coe_subtype, mem_product]
    unfold kept
    constructor
    · rintro ⟨⟨h1, h2⟩, h, h3⟩
      exact ⟨⟨x, h⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    · rintro ⟨i, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
      exact ⟨⟨h1, h2⟩, i.2, h3⟩
  rw [hset, card_map]

end Bip

theorem eRel_flip (R : α → β → Prop) [∀ a b, Decidable (R a b)] (A : Finset α) (B : Finset β) :
    eRel (fun b a => R a b) B A = eRel R A B := by
  unfold eRel
  refine card_bij (fun x _ => x.swap) (fun x hx => ?_) (fun x _ y _ h => ?_) (fun y hy => ?_)
  · obtain ⟨h1, h2⟩ := mem_filter.1 hx
    obtain ⟨h1, h1'⟩ := mem_product.1 h1
    exact mem_filter.2 ⟨mem_product.2 ⟨h1', h1⟩, h2⟩
  · exact Prod.swap_injective h
  · obtain ⟨h1, h2⟩ := mem_filter.1 hy
    obtain ⟨h1, h1'⟩ := mem_product.1 h1
    exact ⟨y.swap, mem_filter.2 ⟨mem_product.2 ⟨h1', h1⟩, h2⟩, Prod.swap_swap y⟩

/-! ### Counting the pairs `(S, S')` -/

theorem card_small_subsets_le {Y : Finset β} {m k : ℕ} (hY : Y.card = m) (hk : 1 ≤ k)
    (hkm : k ≤ m) : (Y.powerset.filter (fun S' => S'.card < k)).card ≤ m ^ k := by
  have hsub : Y.powerset.filter (fun S' => S'.card < k) ⊆
      (range k).biUnion (fun l => Y.powersetCard l) := by
    intro S' hS'
    obtain ⟨h1, h2⟩ := mem_filter.1 hS'
    exact mem_biUnion.2 ⟨S'.card, mem_range.2 h2, mem_powersetCard.2 ⟨mem_powerset.1 h1, rfl⟩⟩
  refine (card_le_card hsub).trans (card_biUnion_le.trans ?_)
  have hm1 : 1 ≤ m := hk.trans hkm
  calc ∑ l ∈ range k, (Y.powersetCard l).card ≤ ∑ _l ∈ range k, m ^ (k - 1) := by
        refine sum_le_sum fun l hl => ?_
        rw [card_powersetCard, hY]
        exact (Nat.choose_le_pow _ _).trans
          (Nat.pow_le_pow_right hm1 (by have := mem_range.1 hl; omega))
    _ = k * m ^ (k - 1) := by rw [sum_const, card_range, smul_eq_mul]
    _ ≤ m * m ^ (k - 1) := Nat.mul_le_mul_right _ hkm
    _ = m ^ k := by rw [← pow_succ']; congr 1; omega

theorem geom_le_two {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (N : ℕ) :
    ∑ k ∈ range N, x ^ k ≤ 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ', sum_congr rfl (fun k _ => pow_succ' x k), ← mul_sum]
    have := mul_le_mul_of_nonneg_left ih hx0
    simp only [pow_zero]
    linarith

theorem exp_mul_nat (c : ℝ) (k : ℕ) : Real.exp (-(c * k)) = Real.exp (-c) ^ k := by
  rw [← Real.exp_nat_mul]; ring_nf

/-- The union bound over the pairs `(S, S')` of one side. -/
theorem sum_pairs_le {X : Finset α} {Y : Finset β} {m : ℕ} (hX : X.card = m) (hY : Y.card = m)
    {c : ℝ} (hc : (m : ℝ) ^ 2 * Real.exp (-c) ≤ 1 / 2) :
    ∑ p ∈ (X.powerset ×ˢ Y.powerset).filter
        (fun p => p.2.card < p.1.card ∧ p.1.card ≤ (m + 1) / 2),
      Real.exp (-(c * p.1.card)) ≤ 2 * ((m : ℝ) ^ 2 * Real.exp (-c)) := by
  set x := (m : ℝ) ^ 2 * Real.exp (-c)
  have hx0 : 0 ≤ x := by positivity
  set h : ℕ → ℝ := fun k => if 1 ≤ k then (m : ℝ) ^ k * Real.exp (-c) ^ k else 0
  rw [sum_filter, sum_product]
  calc ∑ S ∈ X.powerset, ∑ S' ∈ Y.powerset,
        (if S'.card < S.card ∧ S.card ≤ (m + 1) / 2 then Real.exp (-(c * S.card)) else 0)
      ≤ ∑ S ∈ X.powerset, h S.card := by
        refine sum_le_sum fun S hS => ?_
        have hSm : S.card ≤ m := hX ▸ card_le_card (mem_powerset.1 hS)
        by_cases h1 : 1 ≤ S.card
        · calc ∑ S' ∈ Y.powerset,
                (if S'.card < S.card ∧ S.card ≤ (m + 1) / 2 then Real.exp (-(c * S.card)) else 0)
              ≤ ∑ S' ∈ Y.powerset.filter (fun S' => S'.card < S.card),
                  Real.exp (-(c * S.card)) := by
                rw [sum_filter]
                refine sum_le_sum fun S' _ => ?_
                by_cases h2 : S'.card < S.card
                · by_cases h3 : S.card ≤ (m + 1) / 2
                  · simp [h2, h3]
                  · simp only [h2, h3, and_false, if_false, if_true]; positivity
                · simp [h2]
            _ = (Y.powerset.filter (fun S' => S'.card < S.card)).card *
                  Real.exp (-(c * S.card)) := by rw [sum_const, nsmul_eq_mul]
            _ ≤ (m : ℝ) ^ S.card * Real.exp (-(c * S.card)) := by
                refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                exact_mod_cast card_small_subsets_le hY h1 hSm
            _ = h S.card := by simp only [h, if_pos h1, exp_mul_nat]
        · have h0 : S.card = 0 := by omega
          rw [sum_eq_zero (fun S' _ => by rw [if_neg (by omega)])]
          simp [h, h0]
    _ = ∑ k ∈ range (m + 1), (m.choose k : ℝ) * h k := by
        rw [Finset.sum_powerset_apply_card, hX]
        simp only [nsmul_eq_mul]
    _ ≤ ∑ k ∈ range (m + 1), (if 1 ≤ k then x ^ k else 0) := by
        refine sum_le_sum fun k _ => ?_
        simp only [h]
        split_ifs with hk
        · have hch : (m.choose k : ℝ) ≤ (m : ℝ) ^ k := by exact_mod_cast Nat.choose_le_pow _ _
          calc (m.choose k : ℝ) * ((m : ℝ) ^ k * Real.exp (-c) ^ k)
              ≤ (m : ℝ) ^ k * ((m : ℝ) ^ k * Real.exp (-c) ^ k) :=
                mul_le_mul_of_nonneg_right hch (by positivity)
            _ = x ^ k := by simp only [x]; rw [mul_pow, ← pow_mul]; ring
        · simp
    _ = ∑ k ∈ range m, x ^ (k + 1) := by
        rw [sum_range_succ']
        simp
    _ = x * ∑ k ∈ range m, x ^ k := by
        rw [mul_sum]; exact sum_congr rfl fun k _ => pow_succ' x k
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left (geom_le_two hx0 hc m) hx0
    _ = 2 * x := mul_comm _ _

/-- **Lemma 5.4, random step**: with probability at least `1 − 4 m² e^{−qD/12}` the random
subgraph `R'` (each edge of `G` kept with probability `q`) is robustly matchable: `R' ∖ F` has a
perfect matching for every `F` of maximum degree `d < qD/2`. -/
theorem sparse_matching (X : Finset α) (Y : Finset β) (G : α → β → Prop)
    [∀ a b, Decidable (G a b)] (m : ℕ) (hX : X.card = m) (hY : Y.card = m) {q D : ℝ}
    (hq0 : 0 < q) (hq1 : q ≤ 1) (hD : 0 < D)
    (h1 : ∀ S ⊆ X, ∀ S' ⊆ Y, S'.card < S.card → S.card ≤ (m + 1) / 2 →
      D * S.card ≤ eRel G S (Y \ S'))
    (h2 : ∀ T' ⊆ X, ∀ T ⊆ Y, T'.card < T.card → T.card ≤ (m + 1) / 2 →
      D * T.card ≤ eRel (fun b a => G a b) T (X \ T'))
    (hsmall : (m : ℝ) ^ 2 * Real.exp (-(q * D / 12)) ≤ 1 / 2) :
    pProb (bernLaw (fun _ : bedges X Y G => q)) (fun ω => ¬ ∀ (F : α → β → Prop)
        [∀ a b, Decidable (F a b)] (d : ℕ), (d : ℝ) < q * D / 2 →
        (∀ x ∈ X, (Y.filter (F x)).card ≤ d) → (∀ y ∈ Y, (X.filter (fun x => F x y)).card ≤ d) →
        ∃ f : X → Y, Function.Bijective f ∧ ∀ x : X, kept X Y G ω x (f x) ∧ ¬ F x (f x)) ≤
      4 * ((m : ℝ) ^ 2 * Real.exp (-(q * D / 12))) := by
  have hP := isPMF_bernLaw (fun _ : bedges X Y G => (⟨hq0.le, hq1⟩ : 0 ≤ q ∧ q ≤ 1))
  set P1 := (X.powerset ×ˢ Y.powerset).filter
    (fun p => p.2.card < p.1.card ∧ p.1.card ≤ (m + 1) / 2)
  set P2 := (Y.powerset ×ˢ X.powerset).filter
    (fun p => p.2.card < p.1.card ∧ p.1.card ≤ (m + 1) / 2)
  set b1 : Finset α × Finset β → (bedges X Y G → Bool) → Prop := fun p ω =>
    succ (idxAB X Y G p.1 (Y \ p.2)) ω < q * D / 2 * p.1.card
  set b2 : Finset β × Finset α → (bedges X Y G → Bool) → Prop := fun p ω =>
    succ (idxAB X Y G (X \ p.2) p.1) ω < q * D / 2 * p.1.card
  -- one pair
  have hone : ∀ (A : Finset α) (B : Finset β), A ⊆ X → B ⊆ Y → ∀ k : ℕ, 1 ≤ k →
      D * k ≤ eRel G A B →
      pProb (bernLaw (fun _ : bedges X Y G => q))
        (fun ω => succ (idxAB X Y G A B) ω < q * D / 2 * k) ≤
        Real.exp (-(q * D / 12 * k)) := by
    intro A B hA hB k hk hDk
    set μ := q * (eRel G A B : ℝ)
    have hμ : ∑ i ∈ idxAB X Y G A B, (fun _ : bedges X Y G => q) i = μ := by
      rw [sum_const, card_idxAB hA hB, nsmul_eq_mul, mul_comm]
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have hμk : q * D * k ≤ μ := by
      have := mul_le_mul_of_nonneg_left hDk hq0.le
      simp only [μ]; linarith
    have hμ0 : 0 < μ := lt_of_lt_of_le (by positivity) hμk
    calc pProb _ (fun ω => succ (idxAB X Y G A B) ω < q * D / 2 * k)
        ≤ pProb (bernLaw (fun _ : bedges X Y G => q))
            (fun ω => μ / 2 ≤ μ - succ (idxAB X Y G A B) ω) :=
          pProb_mono hP fun ω hω => by linarith
      _ ≤ Real.exp (-(μ / 12)) :=
          bern_lower_tail (fun _ => ⟨hq0.le, hq1⟩) _ hμ hμ0
      _ ≤ Real.exp (-(q * D / 12 * k)) := Real.exp_le_exp.2 (by linarith)
  have hs1 : pProb (bernLaw (fun _ : bedges X Y G => q)) (fun ω => ∃ p ∈ P1, b1 p ω) ≤
      2 * ((m : ℝ) ^ 2 * Real.exp (-(q * D / 12))) := by
    refine (pProb_exists_le hP P1 b1).trans ((sum_le_sum fun p hp => ?_).trans
      (sum_pairs_le hX hY hsmall))
    obtain ⟨hp1, hlt, hle⟩ := mem_filter.1 hp
    obtain ⟨hS, hS'⟩ := mem_product.1 hp1
    exact hone _ _ (mem_powerset.1 hS) sdiff_subset _ (by omega)
      (h1 _ (mem_powerset.1 hS) _ (mem_powerset.1 hS') hlt hle)
  have hs2 : pProb (bernLaw (fun _ : bedges X Y G => q)) (fun ω => ∃ p ∈ P2, b2 p ω) ≤
      2 * ((m : ℝ) ^ 2 * Real.exp (-(q * D / 12))) := by
    refine (pProb_exists_le hP P2 b2).trans ((sum_le_sum fun p hp => ?_).trans
      (sum_pairs_le hY hX hsmall))
    obtain ⟨hp1, hlt, hle⟩ := mem_filter.1 hp
    obtain ⟨hT, hT'⟩ := mem_product.1 hp1
    have := h2 _ (mem_powerset.1 hT') _ (mem_powerset.1 hT) hlt hle
    rw [eRel_flip] at this
    exact hone _ _ sdiff_subset (mem_powerset.1 hT) _ (by omega) this
  refine le_trans (pProb_mono hP fun ω hω => ?_)
    ((pProb_or_le hP (fun ω => ∃ p ∈ P1, b1 p ω) (fun ω => ∃ p ∈ P2, b2 p ω)).trans
      (by linarith [hs1, hs2]))
  by_contra hcon
  push_neg at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  refine hω fun F _ d hd hFX hFY => robust_matching (kept X Y G ω) F X Y m d hX hY hFX hFY ?_ ?_
  · intro S hS S' hS' hlt hle
    have := hc1 (S, S') (mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hS, mem_powerset.2 hS'⟩,
      hlt, hle⟩)
    replace this : q * D / 2 * S.card ≤ succ (idxAB X Y G S (Y \ S')) ω := not_lt.1 this
    have hk : (1 : ℝ) ≤ S.card := by exact_mod_cast (show 1 ≤ S.card by omega)
    have : (d : ℝ) * S.card < eRel (kept X Y G ω) S (Y \ S') := by
      rw [eRel_kept]
      calc (d : ℝ) * S.card < q * D / 2 * S.card := mul_lt_mul_of_pos_right hd (by linarith)
        _ ≤ _ := this
    exact_mod_cast this
  · intro T' hT' T hT hlt hle
    have := hc2 (T, T') (mem_filter.2 ⟨mem_product.2 ⟨mem_powerset.2 hT, mem_powerset.2 hT'⟩,
      hlt, hle⟩)
    replace this : q * D / 2 * T.card ≤ succ (idxAB X Y G (X \ T') T) ω := not_lt.1 this
    have hk : (1 : ℝ) ≤ T.card := by exact_mod_cast (show 1 ≤ T.card by omega)
    have : (d : ℝ) * T.card < eRel (fun b a => kept X Y G ω a b) T (X \ T') := by
      rw [eRel_flip, eRel_kept]
      calc (d : ℝ) * T.card < q * D / 2 * T.card := mul_lt_mul_of_pos_right hd (by linarith)
        _ ≤ _ := this
    exact_mod_cast this

end KSSS
