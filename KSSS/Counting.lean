/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Basic
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Prod

/-!
# Counting Erdős configurations (Kwan–Sah–Sawhney–Simkin, §6)

In the complete graph on an `n`-vertex set `V`:

* `card_erdosContaining_le` — the number of Erdős `j`-configurations containing a given nonempty
  set `𝓡` of triangles is at most `2^{C(j,3)} n^{j - v^j(𝓡)}`, where `v^j(𝓡) = |𝓡| + 2` if
  `|𝓡| ∈ {1, j-2}` and `|𝓡| + 3` otherwise (Definition 6.1; the `O(n^{j - v(𝓡)})` count stated
  before it, which is the model for condition WS1);
* `IsErdos.vset_erase` — deleting a triangle from an Erdős configuration deletes no vertex;
* `card_erdosPairs_le` — for triangles `T, T'`, the number of pairs of distinct Erdős
  `j`-configurations `𝓔 ∋ T`, `𝓔' ∋ T'` with `𝓔 \ {T} = 𝓔' \ {T'}` is at most
  `4^{C(j,3)} n^{j-4}` (the model for condition WS2).
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [DecidableEq V]

/-- `v^j(𝓡)`, the minimum number of vertices of a nonempty subset `𝓡` of an Erdős
`j`-configuration (Definition 6.1). -/
def vj (j : ℕ) (𝓡 : Finset (Finset V)) : ℕ :=
  if 𝓡.card = 1 ∨ 𝓡.card + 2 = j then 𝓡.card + 2 else 𝓡.card + 3

/-- A nonempty subset of an Erdős `j`-configuration spans at least `v^j(𝓡)` vertices. -/
theorem IsErdos.vj_le {j : ℕ} {𝓔 𝓡 : Finset (Finset V)} (h : IsErdos j 𝓔) (hR : 𝓡 ⊆ 𝓔)
    (hne : 𝓡.Nonempty) : vj j 𝓡 ≤ (vset 𝓡).card := by
  have h1 := h.card_vset_ge hR (card_pos.2 hne)
  have hle := card_le_card hR
  have hc := h.2.2.1
  unfold vj
  split_ifs with hcase
  · exact h1
  · push Not at hcase
    exact h.2.2.2.2 𝓡 hR (by have := card_pos.2 hne; omega) (by omega)

/-- Deleting a triangle from an Erdős configuration deletes no vertex (Lemma 2.1(1)). -/
theorem IsErdos.vset_erase {j : ℕ} {𝓔 : Finset (Finset V)} (h : IsErdos j 𝓔) (T : Finset V) :
    vset (𝓔.erase T) = vset 𝓔 := by
  refine subset_antisymm (vset_mono (erase_subset _ _)) fun v hv => ?_
  have h2 := h.two_le_deg hv
  obtain ⟨T', hT', hne⟩ : ∃ T' ∈ 𝓔.filter (fun T => v ∈ T), T' ≠ T := by
    by_contra hall
    push Not at hall
    have : 𝓔.filter (fun T => v ∈ T) ⊆ {T} := fun X hX => mem_singleton.2 (hall X hX)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  rw [mem_filter] at hT'
  exact mem_vset.2 ⟨T', mem_erase.2 ⟨hne, hT'.1⟩, hT'.2⟩

variable [Fintype V]

/-- The number of `j`-subsets of `V` containing a given set `U` is at most `n^{j - |U|}`. -/
theorem card_supersets_le (U : Finset V) (j : ℕ) :
    ((univ : Finset (Finset V)).filter (fun W => W.card = j ∧ U ⊆ W)).card ≤
      Fintype.card V ^ (j - U.card) := by
  have hsub : (univ : Finset (Finset V)).filter (fun W => W.card = j ∧ U ⊆ W) ⊆
      ((univ \ U).powersetCard (j - U.card)).image (fun D => D ∪ U) := by
    intro W hW
    rw [mem_filter] at hW
    refine mem_image.2 ⟨W \ U, mem_powersetCard.2 ⟨sdiff_subset_sdiff (subset_univ _) le_rfl, ?_⟩,
      sdiff_union_of_subset hW.2.2⟩
    rw [card_sdiff_of_subset hW.2.2, hW.2.1]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_powersetCard]
  refine (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left ?_ _)
  exact (card_le_card sdiff_subset).trans (card_univ.le)

/-- The Erdős `j`-configurations of the complete graph on `V` containing `𝓡`. -/
noncomputable def erdosContaining (j : ℕ) (𝓡 : Finset (Finset V)) : Finset (Finset (Finset V)) :=
  @Finset.filter _ (fun 𝓔 => IsErdos j 𝓔 ∧ 𝓡 ⊆ 𝓔) (Classical.decPred _) univ

theorem mem_erdosContaining {j : ℕ} {𝓡 𝓔 : Finset (Finset V)} :
    𝓔 ∈ erdosContaining j 𝓡 ↔ IsErdos j 𝓔 ∧ 𝓡 ⊆ 𝓔 := by
  unfold erdosContaining
  simp

/-- The configurations on a fixed vertex set `W` of size `j`: at most `2^{C(j,3)}`. -/
theorem card_fiber_le {j : ℕ} (s : Finset (Finset (Finset V))) (hs : ∀ 𝓔 ∈ s, IsErdos j 𝓔)
    (W : Finset V) (hW : W.card = j) :
    (s.filter (fun 𝓔 => vset 𝓔 = W)).card ≤ 2 ^ (j.choose 3) := by
  have hsub : s.filter (fun 𝓔 => vset 𝓔 = W) ⊆ (W.powersetCard 3).powerset := by
    intro 𝓔 h𝓔
    rw [mem_filter] at h𝓔
    rw [mem_powerset]
    intro T hT
    rw [mem_powersetCard]
    exact ⟨h𝓔.2 ▸ subset_vset hT, (hs 𝓔 h𝓔.1).2.1 T hT⟩
  refine (card_le_card hsub).trans (le_of_eq ?_)
  rw [card_powerset, card_powersetCard, hW]

/-- **Counting Erdős configurations through a set of triangles.** In the complete graph on `n`
vertices, at most `2^{C(j,3)} n^{j - v^j(𝓡)}` Erdős `j`-configurations contain a given nonempty set
`𝓡` of triangles. -/
theorem card_erdosContaining_le (j : ℕ) {𝓡 : Finset (Finset V)} (hne : 𝓡.Nonempty) :
    (erdosContaining j 𝓡).card ≤ 2 ^ (j.choose 3) * Fintype.card V ^ (j - vj j 𝓡) := by
  classical
  set s := erdosContaining j 𝓡 with hsdef
  rcases s.eq_empty_or_nonempty with h0 | ⟨𝓔₀, h𝓔₀⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  obtain ⟨hE₀, hR₀⟩ := mem_erdosContaining.1 h𝓔₀
  have hvj := hE₀.vj_le hR₀ hne
  have hRj : (vset 𝓡).card ≤ j := hE₀.2.2.2.1 ▸ card_le_card (vset_mono hR₀)
  have hn : 1 ≤ Fintype.card V := by
    have := card_le_univ (vset 𝓔₀)
    rw [hE₀.2.2.2.1] at this
    have := hE₀.1
    omega
  have himg : s.image vset ⊆ (univ : Finset (Finset V)).filter
      (fun W => W.card = j ∧ vset 𝓡 ⊆ W) := by
    intro W hW
    obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
    obtain ⟨hE, hR⟩ := mem_erdosContaining.1 h𝓔
    exact mem_filter.2 ⟨mem_univ _, hE.2.2.2.1, vset_mono hR⟩
  have hfib : ∀ W ∈ s.image vset, (s.filter (fun 𝓔 => vset 𝓔 = W)).card ≤ 2 ^ (j.choose 3) := by
    intro W hW
    obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
    exact card_fiber_le s (fun 𝓔 h => (mem_erdosContaining.1 h).1) _
      (mem_erdosContaining.1 h𝓔).1.2.2.2.1
  refine (card_le_mul_card_image s _ hfib).trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_card himg).trans ((card_supersets_le _ j).trans ?_)
  exact Nat.pow_le_pow_right hn (by omega)

/-- Pairs of distinct Erdős `j`-configurations `𝓔 ∋ T`, `𝓔' ∋ T'` with `𝓔 \ {T} = 𝓔' \ {T'}`. -/
noncomputable def erdosPairs (j : ℕ) (T T' : Finset V) :
    Finset (Finset (Finset V) × Finset (Finset V)) :=
  @Finset.filter _ (fun p => IsErdos j p.1 ∧ IsErdos j p.2 ∧ p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧
    p.1.erase T = p.2.erase T') (Classical.decPred _) univ

/-- **Counting pairs of Erdős configurations differing in one triangle.** At most
`4^{C(j,3)} n^{j-4}` such pairs exist for fixed `T, T'`. -/
theorem card_erdosPairs_le (j : ℕ) (T T' : Finset V) :
    (erdosPairs j T T').card ≤ 4 ^ (j.choose 3) * Fintype.card V ^ (j - 4) := by
  classical
  set s := erdosPairs j T T' with hsdef
  have hmem : ∀ p ∈ s, IsErdos j p.1 ∧ IsErdos j p.2 ∧ p.1 ≠ p.2 ∧ T ∈ p.1 ∧ T' ∈ p.2 ∧
      p.1.erase T = p.2.erase T' := by
    intro p hp
    have hp' : p ∈ erdosPairs j T T' := hsdef ▸ hp
    unfold erdosPairs at hp'
    simpa using hp'
  rcases s.eq_empty_or_nonempty with h0 | ⟨p₀, hp₀⟩
  · rw [h0, card_empty]; exact Nat.zero_le _
  -- both members of a pair have the same vertex set, containing `T ∪ T'`
  have hsame : ∀ p ∈ s, vset p.1 = vset p.2 := by
    intro p hp
    obtain ⟨h1, h2, -, -, -, he⟩ := hmem p hp
    rw [← h1.vset_erase T, ← h2.vset_erase T', he]
  have hTT : T ≠ T' := by
    obtain ⟨h1, h2, hne, hT, hT', he⟩ := hmem p₀ hp₀
    rintro rfl
    apply hne
    rw [← insert_erase hT, ← insert_erase hT', he]
  obtain ⟨h1₀, h2₀, -, hT₀, hT'₀, -⟩ := hmem p₀ hp₀
  have hU : 4 ≤ (T ∪ T').card := by
    have h3 := h1₀.2.1 T hT₀
    have h3' := h2₀.2.1 T' hT'₀
    have : T ⊂ T ∪ T' := by
      refine ssubset_of_subset_of_ne subset_union_left fun h => hTT ?_
      have hsub : T' ⊆ T := h ▸ subset_union_right
      exact (eq_of_subset_of_card_le hsub (by omega)).symm
    have := card_lt_card this
    omega
  have hn : 4 ≤ Fintype.card V := hU.trans (card_le_univ _)
  have himg : s.image (fun p => vset p.1) ⊆ (univ : Finset (Finset V)).filter
      (fun W => W.card = j ∧ T ∪ T' ⊆ W) := by
    intro W hW
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hW
    obtain ⟨h1, h2, -, hT, hT', -⟩ := hmem p hp
    refine mem_filter.2 ⟨mem_univ _, h1.2.2.2.1, union_subset (subset_vset hT) ?_⟩
    rw [hsame p hp]; exact subset_vset hT'
  have hfib : ∀ W ∈ s.image (fun p => vset p.1),
      (s.filter (fun p => vset p.1 = W)).card ≤ 4 ^ (j.choose 3) := by
    intro W hW
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hW
    have hWc : (vset q.1).card = j := (hmem q hq).1.2.2.2.1
    have hsub : s.filter (fun p => vset p.1 = vset q.1) ⊆
        ((vset q.1).powersetCard 3).powerset ×ˢ ((vset q.1).powersetCard 3).powerset := by
      intro p hp
      rw [mem_filter] at hp
      obtain ⟨h1, h2, -, -, -, -⟩ := hmem p hp.1
      rw [mem_product, mem_powerset, mem_powerset]
      constructor
      · intro X hX
        exact mem_powersetCard.2 ⟨hp.2 ▸ subset_vset hX, h1.2.1 X hX⟩
      · intro X hX
        exact mem_powersetCard.2 ⟨hp.2 ▸ hsame p hp.1 ▸ subset_vset hX, h2.2.1 X hX⟩
    refine (card_le_card hsub).trans (le_of_eq ?_)
    rw [card_product, card_powerset, card_powersetCard, hWc, ← mul_pow]
    rfl
  refine (card_le_mul_card_image s _ hfib).trans (Nat.mul_le_mul_left _ ?_)
  refine (card_le_card himg).trans ((card_supersets_le _ j).trans ?_)
  exact Nat.pow_le_pow_right (by omega) (by omega)

end KSSS
