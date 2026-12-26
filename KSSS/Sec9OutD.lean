/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9OutB
public import KSSS.Sec9IG

/-!
# §9.4, iteration-typicality of the updated data (deterministic part)

With `G' = G_{U_{k+1}}(𝓜)` and `𝒜' = 𝒜_{U_{k+1}}(𝓘 ∪ 𝓓 ∪ 𝓜)`:

* `nbrIn_upd`: `N_{G'}(v) ∩ W` loses at most the `u ∈ W` with `uv ∈ E(𝓜)` (the paper's (1));
* `extIn_upd`: the apices lost at `Q` have an edge `uv ∈ E(𝓜)`, `v ∈ V(Q)` (the paper's (2b)), or are
  counted by `lostU` (the paper's (2a));
* **`ig3_upd`**: `(G', 𝒜')` is `(p, q, ξ + ξ', 4)`-iteration-typical if, for every `v ∈ U_i`, at most
  `ξ'p⁴q⁶|U_{i*}|/8` vertices `u ∈ U_{i*}` have `uv ∈ E(𝓜)`, and `|lostU| ≤ ξ'p^{|V(Q)|}q^{|Q|}|U_{i*}|/2`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset KSSS.Crude KSSS.Process

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `u ∈ W` with `uv ∈ E(𝓜)`. -/
def covN (M : Finset (Finset V)) (v : V) (W : Finset V) : Finset V :=
  W.filter (fun u => ({v, u} : Finset V) ∈ edgesOf M)

theorem mem_updA {U' : Finset V} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A D : Finset (Finset V)} {T : Finset V} : T ∈ updA U' g F G A D ↔ T ∈ A ∧
      tEdges T ⊆ updG U' G D ∧ ∀ j ∈ Icc 4 g, ∀ S ∈ F j, T ∈ S → ¬ S ⊆ insert T D := by
  simp only [updA, mem_filter]

theorem abs_loss{x x' X ξ ξ' : ℝ} (h : |x - X| ≤ ξ * X) (h1 : x' ≤ x) (h2 : x ≤ x' + ξ' * X)
    (hX : 0 ≤ X) (hξ' : 0 ≤ ξ') : |x' - X| ≤ (ξ + ξ') * X := by
  rw [abs_le] at h ⊢
  have := mul_nonneg hξ' hX
  constructor <;> nlinarith only [h.1, h.2, h1, h2, this]

theorem nbrIn_upd {U' : Finset V} {G M : Finset (Finset V)} {v : V} {W : Finset V} (hv : v ∈ U')
    (hW : W ⊆ U') : (nbrIn (updG U' G M) v W).card ≤ (nbrIn G v W).card ∧
      (nbrIn G v W).card ≤ (nbrIn (updG U' G M) v W).card + (covN M v W).card := by
  constructor
  · refine card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨h1, (mem_filter.1 (mem_sdiff.1 h2).1).1⟩
  · rw [← card_union_add_card_inter]
    refine le_trans (card_le_card fun u hu => ?_) (Nat.le_add_right _ _)
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    by_cases hc : ({v, u} : Finset V) ∈ edgesOf M
    · exact mem_union_right _ (mem_filter.2 ⟨h1, hc⟩)
    · refine mem_union_left _ (mem_filter.2 ⟨h1, mem_sdiff.2 ⟨mem_filter.2 ⟨h2, ?_⟩, hc⟩⟩)
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hv
      · exact hW h1

theorem extIn_upd {U : ℕ → Finset V} {i' g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {U' : Finset V} {G A I D M Q : Finset (Finset V)} (hG2 : ∀ e ∈ G, e.card = 2)
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) (hGID : Disjoint G (edgesOf (I ∪ D)))
    (hQ : Q ⊆ updG U' G M) (hW : U i' ⊆ U') :
    (extIn (updA U' g F G A (I ∪ (D ∪ M))) Q (U i')).card ≤ (extIn A Q (U i')).card ∧
    (extIn A Q (U i')).card ≤ (extIn (updA U' g F G A (I ∪ (D ∪ M))) Q (U i')).card +
      (∑ v ∈ vset Q, (covN M v (U i')).card + (lostU U i' g F A I (D ∪ M) Q).card) := by
  classical
  constructor
  · refine card_le_card fun u hu => ?_
    obtain ⟨h1, h2⟩ := mem_filter.1 hu
    exact mem_filter.2 ⟨h1, fun e he => (mem_updA.1 (h2 e he)).1⟩
  · have hsub : extIn A Q (U i') ⊆ extIn (updA U' g F G A (I ∪ (D ∪ M))) Q (U i') ∪
        ((vset Q).biUnion (fun v => covN M v (U i')) ∪ lostU U i' g F A I (D ∪ M) Q) := by
      intro u hu
      obtain ⟨huW, huA⟩ := mem_filter.1 hu
      by_cases hc : ∃ v ∈ vset Q, ({v, u} : Finset V) ∈ edgesOf M
      · obtain ⟨v, hv, hvu⟩ := hc
        exact mem_union_right _ (mem_union_left _ (mem_biUnion.2 ⟨v, hv, mem_filter.2 ⟨huW, hvu⟩⟩))
      push_neg at hc
      by_cases hu' : ∀ e ∈ Q, insert u e ∈ updA U' g F G A (I ∪ (D ∪ M))
      · exact mem_union_left _ (mem_filter.2 ⟨huW, hu'⟩)
      push_neg at hu'
      obtain ⟨e, he, heA⟩ := hu'
      have hGc : ∀ f ∈ G, f ∉ edgesOf M → f ∉ edgesOf (I ∪ (D ∪ M)) := by
        intro f hf hfM hfI
        obtain ⟨T, hT, hfT⟩ := mem_biUnion.1 hfI
        rcases mem_union.1 hT with hT | hT
        · exact disjoint_left.1 hGID hf (mem_biUnion.2 ⟨T, mem_union_left _ hT, hfT⟩)
        rcases mem_union.1 hT with hT | hT
        · exact disjoint_left.1 hGID hf (mem_biUnion.2 ⟨T, mem_union_right _ hT, hfT⟩)
        · exact hfM (mem_biUnion.2 ⟨T, hT, hfT⟩)
      -- the edges `uv`, `v ∈ V(Q)`, are edges of `G`
      have hvG : ∀ v ∈ vset Q, v ≠ u → ({v, u} : Finset V) ∈ G := by
        intro v hv hvu
        obtain ⟨e', he', hve'⟩ := mem_biUnion.1 hv
        refine (hA _ (huA e' he')).2 (mem_tEdges.2 ⟨?_, card_pair hvu⟩)
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_insert_of_mem hve'
        · exact mem_insert_self _ _
      refine mem_union_right _ (mem_union_right _ (mem_lostU.2 ⟨huW, huA,
        fun v hv hvu => hGc _ (hvG v hv hvu) (hc v hv), ?_⟩))
      -- the triangle `u ∪ e` is not available because of a configuration
      by_contra hno
      push_neg at hno
      refine heA (mem_updA.2 ⟨huA e he, fun f hf => ?_, fun j hj S hS hTS hSsub =>
        hno e he j hj S hS hTS hSsub⟩)
      have hfG := (hA _ (huA e he)).2 hf
      obtain ⟨hfT, hf2⟩ := mem_tEdges.1 hf
      have heG := hQ he
      have heU : e ⊆ U' := (mem_filter.1 (mem_sdiff.1 heG).1).2
      refine mem_sdiff.2 ⟨mem_filter.2 ⟨hfG, fun x hx => ?_⟩, hGc f hfG ?_⟩
      · rcases mem_insert.1 (hfT hx) with rfl | h
        · exact hW huW
        · exact heU h
      · by_cases huf : u ∈ f
        · obtain ⟨v, hvf, hvu⟩ := exists_mem_ne (by omega : 1 < f.card) u
          have hve : v ∈ e := (mem_insert.1 (hfT hvf)).resolve_left hvu
          have hfeq : f = {v, u} := (eq_of_subset_of_card_le (by
            intro z hz; simp only [mem_insert, mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption) (by rw [hf2, card_pair hvu])).symm
          rw [hfeq]
          exact hc v (mem_biUnion.2 ⟨e, he, hve⟩)
        · have hfe : f ⊆ e := fun x hx => (mem_insert.1 (hfT hx)).resolve_left
            (fun h => huf (h ▸ hx))
          have hfeq : f = e := eq_of_subset_of_card_le hfe (by
            rw [hf2, hG2 e (mem_filter.1 (mem_sdiff.1 heG).1).1])
          rw [hfeq]
          exact (mem_sdiff.1 heG).2
    refine (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
    exact (card_union_le _ _).trans (Nat.add_le_add_right card_biUnion_le _)

/-- A set of edges on at most `4` vertices has at most `6` edges. -/
theorem card_edges_le_six {Q : Finset (Finset V)} (hQ2 : ∀ e ∈ Q, e.card = 2)
    (h : (vset Q).card ≤ 4) : Q.card ≤ 6 := by
  have h1 : Q ⊆ (vset Q).powersetCard 2 := fun e he =>
    mem_powersetCard.2 ⟨fun x hx => mem_biUnion.2 ⟨e, he, hx⟩, hQ2 e he⟩
  refine (card_le_card h1).trans ?_
  rw [card_powersetCard]
  exact (Nat.choose_le_choose 2 h).trans (by decide)

/-- **IG3 for the updated data.** -/
theorem ig3_upd {U : ℕ → Finset V} {k ℓ g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D M : Finset (Finset V)} {p q ξ ξ' : ℝ} (hU : IsVortex U ℓ)
    (hG2 : ∀ e ∈ G, e.card = 2) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hGID : Disjoint G (edgesOf (I ∪ D))) (hT : IterTyp U k ℓ G A p q ξ 4)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hξ' : 0 ≤ ξ')
    (h1 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ), ∀ v ∈ U i,
      ((covN M v (U i')).card : ℝ) ≤ ξ' / 8 * (p ^ 4 * q ^ 6 * (U i').card))
    (h2 : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ),
      ∀ Q : Finset (Finset V), (∀ e ∈ Q, e.card = 2 ∧ e ⊆ U i) → (vset Q).card ≤ 4 → Q.Nonempty →
      ((lostU U i' g F A I (D ∪ M) Q).card : ℝ) ≤
        ξ' / 2 * (p ^ (vset Q).card * q ^ Q.card * (U i').card)) :
    IterTyp U (k + 1) ℓ (updG (U (k + 1)) G M) (updA (U (k + 1)) g F G A (I ∪ (D ∪ M))) p q
      (ξ + ξ') 4 := by
  have hanti : ∀ i, k + 1 ≤ i → i ≤ ℓ → U i ⊆ U (k + 1) := fun i hi hil => hU.anti hi hil
  have hpq : p ^ 4 * q ^ 6 ≤ p := by
    have e1 : p ^ 4 ≤ p := by
      calc p ^ 4 ≤ p ^ 1 := pow_le_pow_of_le_one hp0 hp1 (by norm_num)
        _ = p := pow_one p
    have e2 : q ^ 6 ≤ 1 := pow_le_one₀ hq0 hq1
    calc p ^ 4 * q ^ 6 ≤ p * 1 := mul_le_mul e1 e2 (pow_nonneg hq0 _) hp0
      _ = p := mul_one p
  have hdeg : ∀ i, k + 1 ≤ i → i < ℓ → ∀ i' ∈ ({i, i + 1} : Finset ℕ), ∀ v ∈ U i,
      |((nbrIn G v (U i')).card : ℝ) - p * (U i').card| ≤ ξ * (p * (U i').card) →
      |((nbrIn (updG (U (k + 1)) G M) v (U i')).card : ℝ) - p * (U i').card| ≤
        (ξ + ξ') * (p * (U i').card) := by
    intro i hi hil i' hi' v hv h
    have hi'l : k + 1 ≤ i' ∧ i' ≤ ℓ := by
      simp only [mem_insert, mem_singleton] at hi'; omega
    obtain ⟨n1, n2⟩ := nbrIn_upd (G := G) (M := M) (hanti i hi hil.le hv) (hanti i' hi'l.1 hi'l.2)
    have hX : (0 : ℝ) ≤ p * (U i').card := mul_nonneg hp0 (Nat.cast_nonneg _)
    refine abs_loss h (by exact_mod_cast n1) ?_ hX hξ'
    have h3 := h1 i hi hil i' hi' v hv
    have n2' : ((nbrIn G v (U i')).card : ℝ) ≤ (nbrIn (updG (U (k + 1)) G M) v (U i')).card +
        (covN M v (U i')).card := by exact_mod_cast n2
    have h4 : p ^ 4 * q ^ 6 * ((U i').card : ℝ) ≤ p * (U i').card :=
      mul_le_mul_of_nonneg_right hpq (Nat.cast_nonneg _)
    have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ ξ' / 8)
    have h6 : ξ' / 8 * (p * (U i').card) ≤ ξ' * (p * (U i').card) :=
      mul_le_mul_of_nonneg_right (by linarith) hX
    linarith
  refine ⟨fun i hi hil v hv => ⟨?_, ?_⟩, fun i hi hil i' hi' Q hQ hVQ => ?_⟩
  · exact hdeg i hi hil i (by simp) v hv (hT.1 i (by omega) hil v hv).1
  · exact hdeg i hi hil (i + 1) (by simp) v hv (hT.1 i (by omega) hil v hv).2
  · have hi'l : k + 1 ≤ i' ∧ i' ≤ ℓ := by
      simp only [mem_insert, mem_singleton] at hi'; omega
    have hQu : Q ⊆ updG (U (k + 1)) G M := hQ.trans (filter_subset _ _)
    have hQG : Q ⊆ G.filter (fun e => e ⊆ U i ∧ ¬ e ⊆ U (i + 1)) := fun e he => by
      obtain ⟨h3, h4⟩ := mem_filter.1 (hQ he)
      exact mem_filter.2 ⟨(mem_filter.1 (mem_sdiff.1 h3).1).1, h4⟩
    have hQ2 : ∀ e ∈ Q, e.card = 2 ∧ e ⊆ U i := fun e he =>
      ⟨hG2 e (mem_filter.1 (hQG he)).1, (mem_filter.1 (hQG he)).2.1⟩
    have h := hT.2 i (by omega) hil i' hi' Q hQG hVQ
    obtain ⟨n1, n2⟩ := extIn_upd (U := U) (i' := i') (g := g) (F := F) hG2 hA hGID hQu
      (hanti i' hi'l.1 hi'l.2)
    set X : ℝ := p ^ (vset Q).card * q ^ Q.card * (U i').card with hXd
    have hX : 0 ≤ X := by positivity
    refine abs_loss h (by exact_mod_cast n1) ?_ hX hξ'
    have n2' : ((extIn A Q (U i')).card : ℝ) ≤
        (extIn (updA (U (k + 1)) g F G A (I ∪ (D ∪ M))) Q (U i')).card +
        (∑ v ∈ vset Q, ((covN M v (U i')).card : ℝ) + (lostU U i' g F A I (D ∪ M) Q).card) := by
      exact_mod_cast n2
    refine n2'.trans (add_le_add le_rfl ?_)
    rcases Q.eq_empty_or_nonempty with rfl | hne
    · have e1 : vset (∅ : Finset (Finset V)) = ∅ := rfl
      have e2 : lostU U i' g F A I (D ∪ M) ∅ = ∅ := by
        refine eq_empty_of_forall_notMem fun u h => ?_
        obtain ⟨-, -, -, e, he, -⟩ := mem_lostU.1 h
        exact absurd he (notMem_empty e)
      rw [e1, e2, sum_empty, card_empty, Nat.cast_zero, add_zero]
      exact mul_nonneg hξ' hX
    have hc6 := card_edges_le_six (fun e he => (hQ2 e he).1) hVQ
    have hlow : p ^ 4 * q ^ 6 * ((U i').card : ℝ) ≤ X :=
      mul_le_mul_of_nonneg_right (mul_le_mul (pow_le_pow_of_le_one hp0 hp1 hVQ)
        (pow_le_pow_of_le_one hq0 hq1 hc6) (pow_nonneg hq0 _) (pow_nonneg hp0 _))
        (Nat.cast_nonneg _)
    have hvU : ∀ v ∈ vset Q, v ∈ U i := fun v hv => by
      obtain ⟨e, he, hve⟩ := mem_biUnion.1 hv
      exact (hQ2 e he).2 hve
    have hs : ∑ v ∈ vset Q, ((covN M v (U i')).card : ℝ) ≤ 4 * (ξ' / 8 * X) := by
      refine (sum_le_sum (g := fun _ => ξ' / 8 * X) fun v hv =>
        (h1 i hi hil i' hi' v (hvU v hv)).trans
          (mul_le_mul_of_nonneg_left hlow (by positivity))).trans ?_
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hVQ) (by positivity)
    have hl := h2 i hi hil i' hi' Q hQ2 hVQ hne
    linarith

end KSSS.Sec9
