/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma79

/-!
# Lemma 7.8 (moment-link): the weight system and the weights of single configurations

Ground set `Finset V × Fin 4`: edges (mark `0`) and three marked copies of every triangle. Weights
(`piM`, with `m = |U_{k+1}|`, `a` in place of `n^γ`): an edge inside `U_{k+1}` weighs `p`, any other
edge `r p` (only edges of `K_N[U_k]` not inside `U_k ∖ U_{k+1}` occur); `π_{T,1} = 1/N`,
`π_{T,2} = p/|U_{lev T}|`, `π_{T,3} = a/(r p² m)`.

For `T ∈ 𝒩_e(U_{k+1})` (`e` between `U_k ∖ U_{k+1}` and `U_{k+1}`), the triangles `𝓐` marked `2`
and `𝓑` marked `3` (the latter in `𝒲_3`: one vertex in `U_k ∖ U_{k+1}`, two in `U_{k+1}`), the
configuration of Lemma 7.8 is `tpart e T ∪ rpart T 𝓢 𝓐 𝓑` with
`tpart e T = (E(T) ∖ {e}) ∪ {(T,3)}` and `rpart` the rest (`mcfg4`).

* `prod_tpart`: `Π_{tpart} π = p (r p) · a/(r p² m)`;
* `prod_rpart_le`: `Π_{rpart} π ≤ p Π_{𝓢∖{T}} λ` (uses `r a n ≤ p m` and linearity);
* `prod_mcfg4_crude`: `Π_{mcfg4 ∖ ℋ} π ≤ w^{|𝓢 ∖ ℋ³|} Π_{𝓢 ∖ ℋ³} λ` (`π_{T,3} ≤ w/n`, `w ≥ 1`).
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- The weight system of Lemma 7.8 on `Finset V × Fin 4` (`a` plays the role of `n^γ`). -/
noncomputable def piM (U : ℕ → Finset V) (k : ℕ) (r p a : ℝ) (x : Finset V × Fin 4) : ℝ :=
  if x.2 = 0 then (if x.1 ⊆ U (k + 1) then p else r * p)
  else if x.2 = 1 then 1 / (Fintype.card V : ℝ)
  else if x.2 = 2 then p * lam U k x.1
  else a / (r * p ^ 2 * (U (k + 1)).card)

/-- The part `(E(T) ∖ {e}) ∪ {(T, 3)}` of a configuration of Lemma 7.8. -/
def tpart (e T : Finset V) : Finset (Finset V × Fin 4) :=
  ((tEdges T).erase e).image (fun x => (x, 0)) ∪ {(T, 3)}

/-- The rest of a configuration of Lemma 7.8: the edges of the triangles marked `3`, and the
marked triangles of `𝓢 ∖ {T}` (`𝓐` marked `2`, `𝓑` marked `3`, the others `1`). -/
def rpart (T : Finset V) (S A B : Finset (Finset V)) : Finset (Finset V × Fin 4) :=
  (B.biUnion tEdges).image (fun x => (x, 0)) ∪ ((S \ {T}) \ (A ∪ B)).image (fun x => (x, 1)) ∪
    A.image (fun x => (x, 2)) ∪ B.image (fun x => (x, 3))

/-- The configuration of Lemma 7.8 attached to `(𝓢, T, Φ)`, `Φ` encoded by `(𝓐, 𝓑)`. -/
def mcfg4 (e T : Finset V) (S A B : Finset (Finset V)) : Finset (Finset V × Fin 4) :=
  tpart e T ∪ rpart T S A B

/-- The multiset `𝔐_{e,j}` of Lemma 7.8: data `((𝓢, T), (𝓐, 𝓑))` with `𝓢 ∈ 𝔉_j`,
`T ∈ 𝓢 ∩ 𝒩_e(U_{k+1})`, some triangle of `𝓢 ∖ {T}` inside `U_k`, and a marking of `𝓢 ∖ {T}` with
`𝓐` marked `2`, `𝓑` marked `3` (disjoint, not both empty), every triangle of `𝓑` having one vertex in
`U_k ∖ U_{k+1}` and two in `U_{k+1}`. -/
def Mcfg (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e : Finset V)
    (𝓚 : Finset (Finset V × Fin 4)) : ℕ :=
  (((𝔉 ×ˢ fan e (U (k + 1))) ×ˢ
    ((univ : Finset (Finset (Finset V))) ×ˢ (univ : Finset (Finset (Finset V))))).filter (fun d =>
    (d.1.2 ∈ d.1.1 ∧ (∃ T' ∈ d.1.1, T' ≠ d.1.2 ∧ T' ⊆ U k) ∧ d.2.1 ⊆ d.1.1 \ {d.1.2} ∧
      d.2.2 ⊆ d.1.1 \ {d.1.2} ∧ Disjoint d.2.1 d.2.2 ∧ (d.2.1 ∪ d.2.2).Nonempty ∧
      ∀ T' ∈ d.2.2, T' ⊆ U k ∧ (T' \ U (k + 1)).card = 1 ∧ (T' ∩ U (k + 1)).card = 2) ∧
    mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 = 𝓚)).card

theorem piM_zero (r p a : ℝ) (x : Finset V) :
    piM U k r p a (x, 0) = if x ⊆ U (k + 1) then p else r * p := by simp [piM]
theorem piM_one (r p a : ℝ) (x : Finset V) : piM U k r p a (x, 1) = 1 / (Fintype.card V : ℝ) := by
  simp [piM]
theorem piM_two (r p a : ℝ) (x : Finset V) : piM U k r p a (x, 2) = p * lam U k x := by
  simp [piM]
theorem piM_three (r p a : ℝ) (x : Finset V) :
    piM U k r p a (x, 3) = a / (r * p ^ 2 * (U (k + 1)).card) := by simp [piM]

theorem disj_marks (X Y : Finset (Finset V)) {i i' : Fin 4} (h : i ≠ i') :
    Disjoint (X.image (fun x => (x, i))) (Y.image (fun x => (x, i'))) :=
  disjoint_left.2 fun x hx hx' => by
    obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    obtain ⟨_, -, h'⟩ := mem_image.1 hx'
    exact h (congrArg Prod.snd h').symm

/-! ### Edge weights -/

theorem prod_ew {r p : ℝ} (X : Finset (Finset V)) :
    ∏ x ∈ X, (if x ⊆ U (k + 1) then p else r * p) =
      p ^ (X.filter (fun x => x ⊆ U (k + 1))).card *
        (r * p) ^ (X.filter (fun x => ¬ x ⊆ U (k + 1))).card := by
  rw [prod_ite, prod_const, prod_const]

theorem filter_tEdges_inside (T W : Finset V) :
    (tEdges T).filter (fun x => x ⊆ W) = (T ∩ W).powersetCard 2 := by
  ext x
  simp only [tEdges, mem_filter, mem_powersetCard, subset_inter_iff]
  tauto

/-- A triangle with two vertices in `U_{k+1}`: `Π_{E(T)} π = p (r p)²`. -/
theorem prod_tEdges_w3 {r p : ℝ} {T : Finset V} (hT3 : T.card = 3)
    (hW : (T ∩ U (k + 1)).card = 2) :
    ∏ x ∈ tEdges T, (if x ⊆ U (k + 1) then p else r * p) = p * (r * p) ^ 2 := by
  have h1 : ((tEdges T).filter (fun x => x ⊆ U (k + 1))).card = 1 := by
    rw [filter_tEdges_inside, card_powersetCard, hW]; rfl
  have h2 : ((tEdges T).filter (fun x => ¬ x ⊆ U (k + 1))).card = 2 := by
    have := card_filter_add_card_filter_not (s := tEdges T) (fun x => x ⊆ U (k + 1))
    have hc : (tEdges T).card = 3 := by rw [tEdges, card_powersetCard, hT3]; rfl
    rw [h1, hc] at this
    omega
  rw [prod_ew, h1, h2, pow_one]

/-- The fan triangle `T = e ∪ {v}`, `v ∈ U_{k+1}`, of a crossing edge `e`. -/
theorem fan_facts {r p : ℝ} {e T : Finset V} (he : e.card = 2) (heU : e ⊆ U k)
    (he1 : (e ∩ U (k + 1)).card = 1) (hk1 : U (k + 1) ⊆ U k) (hT : T ∈ fan e (U (k + 1))) :
    T.card = 3 ∧ T ⊆ U k ∧ (T ∩ U (k + 1)).card = 2 ∧ e ∈ tEdges T ∧
      ∏ x ∈ (tEdges T).erase e, (if x ⊆ U (k + 1) then p else r * p) = p * (r * p) := by
  obtain ⟨v, hv, hve, rfl⟩ := mem_fan.1 hT
  have hT3 : (insert v e).card = 3 := by rw [card_insert_of_notMem hve, he]
  have hTU : insert v e ⊆ U k := insert_subset (hk1 hv) heU
  have hTW : insert v e ∩ U (k + 1) = insert v (e ∩ U (k + 1)) := by
    rw [insert_inter_of_mem hv]
  have hTW2 : (insert v e ∩ U (k + 1)).card = 2 := by
    rw [hTW, card_insert_of_notMem (fun h => hve (mem_inter.1 h).1), he1]
  have heT : e ∈ tEdges (insert v e) := mem_tEdges.2 ⟨subset_insert v e, he⟩
  have hein : ¬ e ⊆ U (k + 1) := fun h => by
    rw [inter_eq_left.2 h, he] at he1; omega
  refine ⟨hT3, hTU, hTW2, heT, ?_⟩
  have h1 : (((tEdges (insert v e)).erase e).filter (fun x => x ⊆ U (k + 1))).card = 1 := by
    rw [filter_erase, erase_eq_of_notMem (s := (tEdges (insert v e)).filter
      (fun x => x ⊆ U (k + 1))) (a := e) (fun h => hein (mem_filter.1 h).2),
      filter_tEdges_inside, card_powersetCard, hTW2]; rfl
  have h2 : (((tEdges (insert v e)).erase e).filter (fun x => ¬ x ⊆ U (k + 1))).card = 1 := by
    have := card_filter_add_card_filter_not (s := (tEdges (insert v e)).erase e)
      (fun x => x ⊆ U (k + 1))
    have hc : ((tEdges (insert v e)).erase e).card = 2 := by
      rw [card_erase_of_mem heT, tEdges, card_powersetCard, hT3]; rfl
    rw [h1, hc] at this
    omega
  rw [prod_ew, h1, h2, pow_one, pow_one]

theorem tEdges_disjoint_of_lin {S : Finset (Finset V)} (hlin : IsLinear S) {T T' : Finset V}
    (hT : T ∈ S) (hT' : T' ∈ S) (hne : T ≠ T') : Disjoint (tEdges T) (tEdges T') :=
  disjoint_left.2 fun x hx hx' => by
    obtain ⟨h1, h2⟩ := mem_tEdges.1 hx
    obtain ⟨h1', -⟩ := mem_tEdges.1 hx'
    have := card_le_card (subset_inter h1 h1')
    have := hlin T hT T' hT' hne
    omega

/-! ### The two parts of a configuration -/

theorem prod_tpart {r p a : ℝ} {e T : Finset V} (he : e.card = 2) (heU : e ⊆ U k)
    (he1 : (e ∩ U (k + 1)).card = 1) (hk1 : U (k + 1) ⊆ U k) (hT : T ∈ fan e (U (k + 1))) :
    ∏ x ∈ tpart e T, piM U k r p a x = p * (r * p) * (a / (r * p ^ 2 * (U (k + 1)).card)) := by
  have hd : Disjoint (((tEdges T).erase e).image (fun x => (x, (0 : Fin 4))))
      ({(T, 3)} : Finset (Finset V × Fin 4)) :=
    disjoint_singleton_right.2 fun h => by
      obtain ⟨_, -, h'⟩ := mem_image.1 h
      exact absurd (congrArg Prod.snd h') (by simp)
  unfold tpart
  rw [prod_union hd, prod_image (fun x _ x' _ h => congrArg Prod.fst h), prod_singleton,
    piM_three]
  simp only [piM_zero]
  rw [(fan_facts (r := r) (p := p) he heU he1 hk1 hT).2.2.2.2]

theorem disjoint_tpart_rpart {e T : Finset V} {S A B : Finset (Finset V)} (hlin : IsLinear S)
    (hT : T ∈ S) (hB : B ⊆ S \ {T}) (heT : e ∈ tEdges T) :
    Disjoint (tpart e T) (rpart T S A B) := by
  unfold tpart rpart
  rw [disjoint_union_left]
  constructor
  · refine disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨disjoint_union_right.2 ⟨?_,
      disj_marks _ _ (by decide)⟩, disj_marks _ _ (by decide)⟩, disj_marks _ _ (by decide)⟩
    refine disjoint_left.2 fun x hx hx' => ?_
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    obtain ⟨y', hy', h'⟩ := mem_image.1 hx'
    obtain rfl : y' = y := congrArg Prod.fst h'
    obtain ⟨T', hT'B, hyT'⟩ := mem_biUnion.1 hy'
    have hT'S := hB hT'B
    have hne : T ≠ T' := fun h => (mem_sdiff.1 hT'S).2 (mem_singleton.2 h.symm)
    exact disjoint_left.1 (tEdges_disjoint_of_lin hlin hT (mem_sdiff.1 hT'S).1 hne)
      (mem_erase.1 hy).2 hyT'
  · refine disjoint_singleton_left.2 fun h => ?_
    rcases mem_union.1 h with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · rcases mem_union.1 h2 with h3 | h3
        · obtain ⟨_, -, h'⟩ := mem_image.1 h3; exact absurd (congrArg Prod.snd h') (by simp)
        · obtain ⟨_, -, h'⟩ := mem_image.1 h3; exact absurd (congrArg Prod.snd h') (by simp)
      · obtain ⟨_, -, h'⟩ := mem_image.1 h2; exact absurd (congrArg Prod.snd h') (by simp)
    · obtain ⟨T', hT', h'⟩ := mem_image.1 h1
      have := congrArg Prod.fst h'
      simp only at this
      rw [this] at hT'
      exact (mem_sdiff.1 (hB hT')).2 (mem_singleton_self _)

/-- `Π_{rpart} π ≤ p Π_{𝓢∖{T}} λ`. -/
theorem prod_rpart_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p a : ℝ} (hr : 0 < r)
    (hp : 0 < p) (hp1 : p ≤ 1) (hm : 0 < (U (k + 1)).card) (ha : 0 ≤ a)
    (hra : r * a * (U k).card ≤ p * (U (k + 1)).card) {T : Finset V} {S A B : Finset (Finset V)}
    (hlin : IsLinear S) (htri : IsTriSys S) (hA : A ⊆ S \ {T}) (hB : B ⊆ S \ {T})
    (hAB : Disjoint A B) (hABne : (A ∪ B).Nonempty)
    (hBw : ∀ T' ∈ B, T' ⊆ U k ∧ (T' ∩ U (k + 1)).card = 2) :
    ∏ x ∈ rpart T S A B, piM U k r p a x ≤ p * ∏ x ∈ S \ {T}, lam U k x := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < (U k).card := by linarith
  have hm0 : (0 : ℝ) < (U (k + 1)).card := by exact_mod_cast hm
  unfold rpart
  rw [prod_union (disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨disj_marks _ _ (by decide),
      disj_marks _ _ (by decide)⟩, disj_marks _ _ (by decide)⟩),
    prod_union (disjoint_union_left.2 ⟨disj_marks _ _ (by decide), disj_marks _ _ (by decide)⟩),
    prod_union (disj_marks _ _ (by decide))]
  rw [prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h),
    prod_image (fun x _ x' _ h => congrArg Prod.fst h)]
  simp only [piM_zero, piM_one, piM_two, piM_three]
  have hpd : (B : Set (Finset V)).PairwiseDisjoint tEdges := by
    intro T1 hT1 T2 hT2 hne
    exact tEdges_disjoint_of_lin hlin (mem_sdiff.1 (hB hT1)).1 (mem_sdiff.1 (hB hT2)).1 hne
  rw [prod_biUnion hpd]
  have hBe : ∀ T' ∈ B, ∏ x ∈ tEdges T', (if x ⊆ U (k + 1) then p else r * p) = p * (r * p) ^ 2 :=
    fun T' hT' => prod_tEdges_w3 (htri T' (mem_sdiff.1 (hB hT')).1) (hBw T' hT').2
  rw [prod_congr rfl hBe]
  -- the triangles marked `3` together with their edges
  have hkey : ∀ T' ∈ B, p * (r * p) ^ 2 * (a / (r * p ^ 2 * (U (k + 1)).card)) ≤
      p * lam U k T' := by
    intro T' hT'
    have hlam : lam U k T' = 1 / (U k).card := by unfold lam; rw [lev_eq_k (hBw T' hT').1]
    rw [hlam]
    have e1 : p * (r * p) ^ 2 * (a / (r * p ^ 2 * (U (k + 1)).card)) =
        r * p * a / (U (k + 1)).card := by
      field_simp
    rw [e1, div_le_iff₀ hm0]
    have h1 : r * p * a * (U k).card ≤ p * (U (k + 1)).card := by
      calc r * p * a * (U k).card = p * (r * a * (U k).card) := by ring
        _ ≤ p * (p * (U (k + 1)).card) := mul_le_mul_of_nonneg_left hra hp.le
        _ ≤ 1 * (p * (U (k + 1)).card) := by gcongr
        _ = p * (U (k + 1)).card := one_mul _
    calc r * p * a = r * p * a * (U k).card / (U k).card := by field_simp
      _ ≤ p * (U (k + 1)).card / (U k).card := by gcongr
      _ = p * (1 / (U k).card) * (U (k + 1)).card := by ring
  have hB3 : (∏ x ∈ B, p * (r * p) ^ 2) * ∏ x ∈ B, a / (r * p ^ 2 * (U (k + 1)).card) ≤
      ∏ x ∈ B, p * lam U k x := by
    rw [← prod_mul_distrib]
    exact prod_le_prod₀ (fun T' _ => by positivity) hkey
  have hR1 : ∏ x ∈ (S \ {T}) \ (A ∪ B), (1 / (Fintype.card V : ℝ)) ≤
      ∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x :=
    prod_le_prod₀ (fun _ _ => by positivity) fun x _ => inv_N_le_lam x (lam_pos hU hn x)
  have hAl : 0 ≤ ∏ x ∈ A, p * lam U k x := prod_nonneg fun x _ => mul_nonneg hp.le (lam_nonneg x)
  have hBl : 0 ≤ ∏ x ∈ B, p * lam U k x := prod_nonneg fun x _ => mul_nonneg hp.le (lam_nonneg x)
  have hRl : 0 ≤ ∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x := prod_nonneg fun x _ => lam_nonneg x
  have hP0 : 0 ≤ ∏ x ∈ B, p * (r * p) ^ 2 := prod_nonneg fun _ _ => by positivity
  have hP1 : 0 ≤ ∏ x ∈ (S \ {T}) \ (A ∪ B), (1 / (Fintype.card V : ℝ)) :=
    prod_nonneg fun _ _ => by positivity
  have hABS : A ∪ B ⊆ S \ {T} := union_subset hA hB
  have hpow : p ^ (A ∪ B).card ≤ p := pow_le_of_le_one hp.le hp1 (card_pos.2 hABne).ne'
  calc _ = ((∏ x ∈ B, p * (r * p) ^ 2) * ∏ x ∈ B, a / (r * p ^ 2 * (U (k + 1)).card)) *
          (∏ x ∈ (S \ {T}) \ (A ∪ B), (1 / (Fintype.card V : ℝ))) *
          ∏ x ∈ A, p * lam U k x := by ring
    _ ≤ (∏ x ∈ B, p * lam U k x) * (∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x) *
          ∏ x ∈ A, p * lam U k x := by gcongr
    _ = (∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x) * ∏ x ∈ A ∪ B, p * lam U k x := by
        rw [prod_union hAB]; ring
    _ = (∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x) * (p ^ (A ∪ B).card * ∏ x ∈ A ∪ B, lam U k x) := by
        rw [prod_mul_distrib, prod_const]
    _ ≤ (∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x) * (p * ∏ x ∈ A ∪ B, lam U k x) := by
        gcongr
        exact prod_nonneg fun x _ => lam_nonneg x
    _ = p * ((∏ x ∈ (S \ {T}) \ (A ∪ B), lam U k x) * ∏ x ∈ A ∪ B, lam U k x) := by ring
    _ = p * ∏ x ∈ S \ {T}, lam U k x := by rw [prod_sdiff hABS]

/-! ### Membership in a configuration -/

theorem mem_mcfg4_marked {e T : Finset V} {S A B : Finset (Finset V)} {x : Finset V × Fin 4}
    (hx : x ∈ mcfg4 e T S A B) (hx0 : x.2 ≠ 0) :
    (x.2 = 3 ∧ (x.1 = T ∨ x.1 ∈ B)) ∨ (x.2 = 2 ∧ x.1 ∈ A) ∨
      (x.2 = 1 ∧ x.1 ∈ (S \ {T}) \ (A ∪ B)) := by
  unfold mcfg4 tpart rpart at hx
  rcases mem_union.1 hx with h | h
  · rcases mem_union.1 h with h1 | h1
    · obtain ⟨_, -, rfl⟩ := mem_image.1 h1; exact absurd rfl hx0
    · rw [mem_singleton.1 h1]; exact Or.inl ⟨rfl, Or.inl rfl⟩
  · rcases mem_union.1 h with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · rcases mem_union.1 h2 with h3 | h3
        · obtain ⟨_, -, rfl⟩ := mem_image.1 h3; exact absurd rfl hx0
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h3; exact Or.inr (Or.inr ⟨rfl, hy⟩)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h2; exact Or.inr (Or.inl ⟨rfl, hy⟩)
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1; exact Or.inl ⟨rfl, Or.inr hy⟩

theorem mem_mcfg4_edge {e T : Finset V} {S A B : Finset (Finset V)} {x : Finset V × Fin 4}
    (hx : x ∈ mcfg4 e T S A B) (hx0 : x.2 = 0) :
    x.1 ∈ (tEdges T).erase e ∨ x.1 ∈ B.biUnion tEdges := by
  unfold mcfg4 tpart rpart at hx
  rcases mem_union.1 hx with h | h
  · rcases mem_union.1 h with h1 | h1
    · obtain ⟨y, hy, rfl⟩ := mem_image.1 h1; exact Or.inl hy
    · rw [mem_singleton.1 h1] at hx0; exact absurd hx0 (by simp)
  · rcases mem_union.1 h with h1 | h1
    · rcases mem_union.1 h1 with h2 | h2
      · rcases mem_union.1 h2 with h3 | h3
        · obtain ⟨y, hy, rfl⟩ := mem_image.1 h3; exact Or.inr hy
        · obtain ⟨y, -, rfl⟩ := mem_image.1 h3; exact absurd hx0 (by simp)
      · obtain ⟨y, -, rfl⟩ := mem_image.1 h2; exact absurd hx0 (by simp)
    · obtain ⟨y, -, rfl⟩ := mem_image.1 h1; exact absurd hx0 (by simp)

/-- Marked elements of a configuration are determined by their triangle. -/
theorem mcfg4_marked_unique {e T : Finset V} {S A B : Finset (Finset V)} (hA : A ⊆ S \ {T})
    (hB : B ⊆ S \ {T}) (hAB : Disjoint A B) {x y : Finset V × Fin 4}
    (hx : x ∈ mcfg4 e T S A B) (hx0 : x.2 ≠ 0) (hy : y ∈ mcfg4 e T S A B) (hy0 : y.2 ≠ 0)
    (hxy : x.1 = y.1) : x = y := by
  refine Prod.ext hxy ?_
  have hTA : T ∉ A := fun h => (mem_sdiff.1 (hA h)).2 (mem_singleton_self _)
  have hTB : T ∉ B := fun h => (mem_sdiff.1 (hB h)).2 (mem_singleton_self _)
  have hR : ∀ X, X ∈ (S \ {T}) \ (A ∪ B) → X ≠ T ∧ X ∉ A ∧ X ∉ B := fun X hX => by
    obtain ⟨h1, h2⟩ := mem_sdiff.1 hX
    exact ⟨fun h => (mem_sdiff.1 h1).2 (mem_singleton.2 h), fun h => h2 (mem_union_left _ h),
      fun h => h2 (mem_union_right _ h)⟩
  rcases mem_mcfg4_marked hx hx0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
    rcases mem_mcfg4_marked hy hy0 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩
  · rw [a1, b1]
  · rw [← hxy] at b2
    rcases a2 with a2 | a2
    · exact absurd (a2 ▸ b2) hTA
    · exact absurd a2 (disjoint_left.1 hAB b2)
  · rw [← hxy] at b2
    have := hR _ b2
    rcases a2 with a2 | a2
    · exact absurd a2 this.1
    · exact absurd a2 this.2.2
  · rw [hxy] at a2
    rcases b2 with b2 | b2
    · exact absurd (b2 ▸ a2) hTA
    · exact absurd b2 (disjoint_left.1 hAB a2)
  · rw [a1, b1]
  · rw [← hxy] at b2
    exact absurd a2 (hR _ b2).2.1
  · rw [hxy] at a2
    have := hR _ a2
    rcases b2 with b2 | b2
    · exact absurd b2 this.1
    · exact absurd b2 this.2.2
  · rw [hxy] at a2
    exact absurd b2 (hR _ a2).2.1
  · rw [a1, b1]

/-- Every triangle of `𝓢` carries a mark in the configuration. -/
theorem mcfg4_covers {e T : Finset V} {S A B : Finset (Finset V)} (hT : T ∈ S) {X : Finset V}
    (hX : X ∈ S) : ∃ x ∈ mcfg4 e T S A B, x.2 ≠ 0 ∧ x.1 = X := by
  unfold mcfg4 tpart rpart
  by_cases hXT : X = T
  · exact ⟨(T, 3), mem_union_left _ (mem_union_right _ (mem_singleton_self _)), by simp,
      hXT.symm⟩
  by_cases hXB : X ∈ B
  · exact ⟨(X, 3), mem_union_right _ (mem_union_right _ (mem_image.2 ⟨X, hXB, rfl⟩)), by simp,
      rfl⟩
  by_cases hXA : X ∈ A
  · exact ⟨(X, 2), mem_union_right _ (mem_union_left _ (mem_union_right _
      (mem_image.2 ⟨X, hXA, rfl⟩))), by simp, rfl⟩
  refine ⟨(X, 1), mem_union_right _ (mem_union_left _ (mem_union_left _ (mem_union_right _
    (mem_image.2 ⟨X, ?_, rfl⟩)))), by simp, rfl⟩
  refine mem_sdiff.2 ⟨mem_sdiff.2 ⟨hX, fun h => hXT (mem_singleton.1 h)⟩, fun h => ?_⟩
  rcases mem_union.1 h with h1 | h1
  · exact hXA h1
  · exact hXB h1

/-! ### The crude bound -/

/-- Drop the edges, bound every marked element by `w λ`: `Π_{mcfg4 ∖ ℋ} π ≤ w^{|𝓢∖ℋ³|} Π_{𝓢∖ℋ³} λ`. -/
theorem prod_mcfg4_crude (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {r p a w : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (ha : 0 ≤ a) (hw : 1 ≤ w)
    (hπ3 : a / (r * p ^ 2 * (U (k + 1)).card) ≤ w / (U k).card) {e T : Finset V}
    {S A B : Finset (Finset V)} (hT : T ∈ S) (hTU : T ⊆ U k) (hA : A ⊆ S \ {T})
    (hB : B ⊆ S \ {T}) (hAB : Disjoint A B) (hBU : ∀ T' ∈ B, T' ⊆ U k)
    (H : Finset (Finset V × Fin 4)) (hH : H ⊆ mcfg4 e T S A B) :
    ∏ x ∈ mcfg4 e T S A B \ H, piM U k r p a x ≤
      w ^ (S \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst).card *
        ∏ x ∈ S \ (H.filter (fun x => x.2 ≠ 0)).image Prod.fst, lam U k x := by
  set H3 := (H.filter (fun x => x.2 ≠ 0)).image Prod.fst with hH3
  set L := mcfg4 e T S A B \ H with hL
  set M := L.filter (fun x => x.2 ≠ 0) with hM
  have hw0 : (0 : ℝ) ≤ w := by linarith
  rw [← prod_filter_mul_prod_filter_not L (fun x => x.2 = 0)]
  have h0 : ∏ x ∈ L.filter (fun x => x.2 = 0), piM U k r p a x ≤ 1 := by
    refine prod_le_one₀ (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨x1, x2⟩ := x
      have : x2 = 0 := (mem_filter.1 hx).2
      subst this
      rw [piM_zero]; split_ifs <;> positivity
    · obtain ⟨x1, x2⟩ := x
      have : x2 = 0 := (mem_filter.1 hx).2
      subst this
      rw [piM_zero]
      split_ifs
      · exact hp1
      · calc r * p ≤ 1 * 1 := mul_le_mul hr1 hp1 hp0 zero_le_one
          _ = 1 := one_mul 1
  have hM' : L.filter (fun x => ¬ x.2 = 0) = M := rfl
  rw [hM']
  have hxL : ∀ x ∈ M, x ∈ mcfg4 e T S A B ∧ x ∉ H ∧ x.2 ≠ 0 := fun x hx =>
    ⟨(mem_sdiff.1 (mem_filter.1 hx).1).1, (mem_sdiff.1 (mem_filter.1 hx).1).2,
      (mem_filter.1 hx).2⟩
  have hpiM : ∀ x ∈ M, 0 ≤ piM U k r p a x ∧ piM U k r p a x ≤ w * lam U k x.1 := by
    intro x hx
    obtain ⟨hxc, -, hx0⟩ := hxL x hx
    have hl0 := lam_nonneg (U := U) (k := k) x.1
    have hl1 : lam U k x.1 ≤ w * lam U k x.1 := le_mul_of_one_le_left hl0 hw
    obtain ⟨x1, x2⟩ := x
    rcases mem_mcfg4_marked hxc hx0 with ⟨a1, a2⟩ | ⟨a1, -⟩ | ⟨a1, -⟩
    · simp only at a1 a2
      subst a1
      rw [piM_three]
      have hx1U : x1 ⊆ U k := a2.elim (fun h => h ▸ hTU) (hBU x1)
      have hlam : lam U k x1 = 1 / (U k).card := by unfold lam; rw [lev_eq_k hx1U]
      refine ⟨by positivity, ?_⟩
      rw [hlam, mul_one_div]
      exact hπ3
    · simp only at a1
      subst a1
      rw [piM_two]
      exact ⟨mul_nonneg hp0 hl0, (mul_le_of_le_one_left hl0 hp1).trans hl1⟩
    · simp only at a1
      subst a1
      rw [piM_one]
      exact ⟨by positivity, (inv_N_le_lam x1 (lam_pos hU hn x1)).trans hl1⟩
  have hinj : Set.InjOn Prod.fst (M : Set (Finset V × Fin 4)) := by
    intro x hx x' hx' h
    exact mcfg4_marked_unique hA hB hAB (hxL x hx).1 (hxL x hx).2.2 (hxL x' hx').1
      (hxL x' hx').2.2 h
  have himg : M.image Prod.fst = S \ H3 := by
    ext X
    constructor
    · intro hX
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hX
      obtain ⟨hxc, hxH, hx0⟩ := hxL x hx
      refine mem_sdiff.2 ⟨?_, fun h3 => ?_⟩
      · rcases mem_mcfg4_marked hxc hx0 with ⟨-, a2⟩ | ⟨-, a2⟩ | ⟨-, a2⟩
        · rcases a2 with a2 | a2
          · exact a2 ▸ hT
          · exact (mem_sdiff.1 (hB a2)).1
        · exact (mem_sdiff.1 (hA a2)).1
        · exact (mem_sdiff.1 (mem_sdiff.1 a2).1).1
      · obtain ⟨y, hy, hyx⟩ := mem_image.1 h3
        obtain ⟨hyH, hy0⟩ := mem_filter.1 hy
        have := mcfg4_marked_unique hA hB hAB (hH hyH) hy0 hxc hx0 hyx
        exact hxH (this ▸ hyH)
    · intro hX
      obtain ⟨hXS, hXH⟩ := mem_sdiff.1 hX
      obtain ⟨x, hx, hx0, rfl⟩ := mcfg4_covers (e := e) (A := A) (B := B) hT hXS
      refine mem_image.2 ⟨x, mem_filter.2 ⟨mem_sdiff.2 ⟨hx, fun hxH => hXH ?_⟩, hx0⟩, rfl⟩
      exact mem_image.2 ⟨x, mem_filter.2 ⟨hxH, hx0⟩, rfl⟩
  have h1 : ∏ x ∈ M, piM U k r p a x ≤ ∏ x ∈ M, w * lam U k x.1 :=
    prod_le_prod₀ (fun x hx => (hpiM x hx).1) fun x hx => (hpiM x hx).2
  rw [← prod_image (f := fun X => w * lam U k X) hinj, himg, prod_mul_distrib, prod_const] at h1
  have hM0 : 0 ≤ ∏ x ∈ M, piM U k r p a x := prod_nonneg fun x hx => (hpiM x hx).1
  calc (∏ x ∈ L.filter (fun x => x.2 = 0), piM U k r p a x) * ∏ x ∈ M, piM U k r p a x
      ≤ 1 * ∏ x ∈ M, piM U k r p a x := mul_le_mul_of_nonneg_right h0 hM0
    _ ≤ _ := by rw [one_mul]; exact h1

end KSSS.Sec7
