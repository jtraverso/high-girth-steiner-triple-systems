/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9RegC

/-!
# §9, stage B (third part): the hypotheses of every round, by induction

Proof of Prop. 9.6, §9.1, the maximum degrees of `𝔥¹` and `𝔥²` (`a = |𝒜*|`, `n = |U_k|`):

* `card_sup_mul_le`: `#{S ∈ ([W] choose m) : R ⊆ S} · |W|^{|R|} ≤ |W|^m`;
* `card_meet_le`: a triangle meets at most `3n²` triangles of `𝒜*`;
* `hdeg_hOne_le`: `deg_{𝔥¹}(v) ≤ 6n²a^r` (the paper's `O(n^{3(j−3)−1})`, `j = r + 4`);
* `hdeg_hTwo_le`: `deg_{𝔥²}(v) ≤ Σ_{r' < r} 2D'_{r'} a^{r−r'}` if every earlier `𝔍*_{r'+4}` has maximum
  degree `≤ D'_{r'}` (the paper's `Σ_{j'<j} n^{3(j−j')} o((|𝒜*|/|E|)^{j'−3})`);
* `rHyp_of`: the hypotheses of `reg_coupled` in round `r` from these bounds and three explicit
  numerical conditions (`hA1`–`hA3`);
* **`rounds_good`**: if the numerical conditions hold for every round and no round fails
  (`rBad`), then every round has a good outcome; consequently every final `𝔍*_{r+4}` has maximum
  degree `≤ 9D_r` and all its degrees within `(log |𝒜*|)²` of each other (Lemma 4.2 (1)–(2)).
* `Jfin_card`, `Jfin_antichain`, `Jfin_vd`: every set of the final `𝔍*_{r+4}` has `r + 2`
  elements; no set of an earlier `𝔍*` is contained in a set of a later one; the sets of
  `𝔍*_{r+4} ∖ 𝔊` are vertex-disjoint and their coins succeed.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.RegT KSSS.RegC KSSS.Reg

/-! ### Counting supersets and meeting triangles -/

/-- The number of `m`-sets containing `R`. -/
def supCnt {W : Type*} [Fintype W] [DecidableEq W] (m : ℕ) (R : Finset W) : ℕ :=
  ((powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S)).card

theorem card_sup_mul_le {W : Type*} [Fintype W] [DecidableEq W] (R : Finset W) (m : ℕ) :
    (supCnt m R : ℝ) * (Fintype.card W : ℝ) ^ R.card ≤ (Fintype.card W : ℝ) ^ m := by
  unfold supCnt
  by_cases hR : R.card ≤ m
  · have heq : (powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S) =
        ((univ : Finset W).powerset).filter (fun S => S.card = m ∧ R ⊆ S) := by
      ext S; simp [mem_powersetCard]
    have h := card_supersets_in (univ : Finset W) R m
    rw [← heq, card_univ] at h
    have h' : (((powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S)).card : ℝ) ≤
        (Fintype.card W : ℝ) ^ (m - R.card) := by exact_mod_cast h
    calc (((powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S)).card : ℝ) *
          (Fintype.card W : ℝ) ^ R.card
        ≤ (Fintype.card W : ℝ) ^ (m - R.card) * (Fintype.card W : ℝ) ^ R.card :=
          mul_le_mul_of_nonneg_right h' (by positivity)
      _ = (Fintype.card W : ℝ) ^ m := by rw [← pow_add, Nat.sub_add_cancel hR]
  · have : (powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S) = ∅ := by
      refine filter_eq_empty_iff.2 fun S hS hRS => hR ?_
      rw [← (mem_powersetCard.1 hS).2]; exact card_le_card hRS
    rw [this, card_empty, Nat.cast_zero, zero_mul]
    positivity

/-- The supersets of `R` among the `m`-sets: `cnt(R) ≤ |W|^m/|W|^{|R|}`. -/
theorem card_sup_le_div {W : Type*} [Fintype W] [DecidableEq W] (hW : 0 < Fintype.card W)
    (R : Finset W) (m : ℕ) :
    (((powersetCard m (univ : Finset W)).filter (fun S => R ⊆ S)).card : ℝ) ≤
      (Fintype.card W : ℝ) ^ m / (Fintype.card W : ℝ) ^ R.card := by
  rw [le_div_iff₀ (by positivity)]
  exact card_sup_mul_le R m

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A triangle meets at most `3n²` triangles of `𝒜*` (all inside `U_k`). -/
theorem card_meet_le {U : ℕ → Finset V} {k : ℕ} {As : Finset (Finset V)}
    (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) (t : Finset V) (ht : t.card = 3) :
    ((univ.filter (fun b : ↥As => ¬ Disjoint t b.1)).card : ℝ) ≤ 3 * ((U k).card : ℝ) ^ 2 := by
  have hsub : (univ.filter (fun b : ↥As => ¬ Disjoint t b.1)).map (embW As) ⊆
      t.biUnion (fun x => ((U k).powersetCard 2).image (insert x)) := by
    intro T hT
    obtain ⟨b, hb, rfl⟩ := mem_map.1 hT
    have hb' := (mem_filter.1 hb).2
    rw [not_disjoint_iff] at hb'
    obtain ⟨x, hxt, hxb⟩ := hb'
    refine mem_biUnion.2 ⟨x, hxt, mem_image.2 ⟨b.1.erase x, mem_powersetCard.2 ⟨?_, ?_⟩, ?_⟩⟩
    · exact (erase_subset _ _).trans (hAs b.1 b.2).2
    · rw [card_erase_of_mem hxb, (hAs b.1 b.2).1]
    · exact insert_erase hxb
  have h1 := (card_le_card hsub).trans card_biUnion_le
  rw [card_map] at h1
  have h2 : ∑ x ∈ t, (((U k).powersetCard 2).image (insert x)).card ≤ 3 * (U k).card ^ 2 := by
    calc ∑ x ∈ t, (((U k).powersetCard 2).image (insert x)).card
        ≤ ∑ _x ∈ t, (U k).card ^ 2 := sum_le_sum fun x _ =>
          card_image_le.trans (by rw [card_powersetCard]; exact Nat.choose_le_pow _ _)
      _ = 3 * (U k).card ^ 2 := by rw [sum_const, ht, smul_eq_mul]
  exact_mod_cast h1.trans h2

/-! ### Degrees of `𝔥¹`, `𝔥²`, `𝔊` -/

theorem hdeg_union_le {W : Type*} [DecidableEq W] (A B : Finset (Finset W)) (v : W) :
    hdeg (A ∪ B) v ≤ hdeg A v + hdeg B v := by
  unfold hdeg
  rw [filter_union]
  exact card_union_le _ _

theorem hdeg_mono {W : Type*} [DecidableEq W] {A B : Finset (Finset W)} (h : A ⊆ B) (v : W) :
    hdeg A v ≤ hdeg B v := card_le_card (filter_subset_filter _ h)

/-- `Σ_v deg(v) = Σ_{S} |S|`. -/
theorem sum_hdeg {W : Type*} [Fintype W] [DecidableEq W] (A : Finset (Finset W)) :
    ∑ v, hdeg A v = ∑ S ∈ A, S.card := by
  unfold hdeg
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [← card_filter, filter_mem_eq_inter, univ_inter]

/-- `F₀ = Δ` is bounded by any bound on the degrees. -/
theorem F0_le {W : Type*} [Fintype W] [DecidableEq W] {G : Finset (Finset W)} {D : ℝ}
    (hD0 : 0 ≤ D) (h : ∀ v, (hdeg G v : ℝ) ≤ D) : (F0 G : ℝ) ≤ D := by
  unfold F0
  rcases (univ : Finset W).eq_empty_or_nonempty with he | hne
  · rw [he, sup_empty]; simpa using hD0
  · obtain ⟨v, -, hv⟩ := exists_mem_eq_sup _ hne (hdeg G)
    rw [hv]; exact h v

section Degrees

variable {U : ℕ → Finset V} {k : ℕ} {As : Finset (Finset V)}

/-- **`Δ(𝔥¹) ≤ 6n²a^r`**. -/
theorem hdeg_hOne_le (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) (hW : 0 < Fintype.card ↥As)
    (r : ℕ) (v : ↥As) :
    (hdeg (hOne As r) v : ℝ) ≤ 6 * ((U k).card : ℝ) ^ 2 * (Fintype.card ↥As : ℝ) ^ r := by
  classical
  set a : ℝ := (Fintype.card ↥As : ℝ)
  have ha : 0 < a := Nat.cast_pos.2 hW
  set M1 := univ.filter (fun b : ↥As => b ≠ v ∧ ¬ Disjoint v.1 b.1) with hM1d
  set M2 : ↥As → Finset ↥As := fun a' => univ.filter (fun b : ↥As => b ≠ v ∧ b ≠ a' ∧ ¬ Disjoint a'.1 b.1) with hM2d
  set B1 := M1.biUnion (fun b => (powersetCard (r + 2) (univ : Finset ↥As)).filter (fun S => {v, b} ⊆ S)) with hB1d
  set B2 := (univ.filter (fun a' : ↥As => a' ≠ v)).biUnion (fun a' => (M2 a').biUnion
    (fun b => (powersetCard (r + 2) (univ : Finset ↥As)).filter (fun S => {v, a', b} ⊆ S))) with hB2d
  have hsub : (hOne As r).filter (fun S => v ∈ S) ⊆ B1 ∪ B2 := by
    rw [hB1d, hB2d, hM1d, hM2d]
    intro S hS
    obtain ⟨hS1, hvS⟩ := mem_filter.1 hS
    obtain ⟨hSp, a', ha', b, hb, hab, hdis⟩ := mem_filter.1 hS1
    by_cases hav : a' = v
    · subst hav
      exact mem_union_left _ (mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, Ne.symm hab, hdis⟩,
        mem_filter.2 ⟨hSp, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩⟩)
    by_cases hbv : b = v
    · subst hbv
      exact mem_union_left _ (mem_biUnion.2 ⟨a', mem_filter.2 ⟨mem_univ _, hav,
        fun h => hdis (disjoint_comm.1 h)⟩,
        mem_filter.2 ⟨hSp, by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption⟩⟩)
    · refine mem_union_right _ (mem_biUnion.2 ⟨a', mem_filter.2 ⟨mem_univ _, hav⟩,
        mem_biUnion.2 ⟨b, mem_filter.2 ⟨mem_univ _, hbv, Ne.symm hab, hdis⟩, mem_filter.2 ⟨hSp, ?_⟩⟩⟩)
      intro x hx; simp at hx; rcases hx with rfl | rfl | rfl <;> assumption
  have hv3 : v.1.card = 3 := (hAs v.1 v.2).1
  have hM1 : (M1.card : ℝ) ≤ 3 * ((U k).card : ℝ) ^ 2 := by
    refine le_trans ?_ (card_meet_le hAs v.1 hv3)
    have : M1 ⊆ univ.filter (fun b : ↥As => ¬ Disjoint v.1 b.1) := by
      rw [hM1d]; intro b hb; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.2⟩
    exact_mod_cast card_le_card this
  have hM2 : ∀ a' : ↥As, ((M2 a').card : ℝ) ≤ 3 * ((U k).card : ℝ) ^ 2 := by
    intro a'
    refine le_trans ?_ (card_meet_le hAs a'.1 (hAs a'.1 a'.2).1)
    have : M2 a' ⊆ univ.filter (fun b : ↥As => ¬ Disjoint a'.1 b.1) := by
      rw [hM2d]; intro b hb; exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hb).2.2.2⟩
    exact_mod_cast card_le_card this
  -- the counts of supersets
  have hc2 : ∀ b ∈ M1, (supCnt (r + 2) {v, b} : ℝ) * a ^ 2 ≤ a ^ (r + 2) := by
    intro b hb
    have h := card_sup_mul_le ({v, b} : Finset ↥As) (r + 2)
    rw [hM1d] at hb
    rwa [card_pair (mem_filter.1 hb).2.1.symm] at h
  have hc3 : ∀ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v), ∀ b ∈ M2 a',
      (supCnt (r + 2) {v, a', b} : ℝ) * a ^ 3 ≤ a ^ (r + 2) := by
    intro a' ha' b hb
    have h := card_sup_mul_le ({v, a', b} : Finset ↥As) (r + 2)
    rw [hM2d] at hb
    have hb' := (mem_filter.1 hb).2
    have ha'' := (mem_filter.1 ha').2
    rwa [card_insert_of_notMem (by simp [Ne.symm ha'', Ne.symm hb'.1]),
      card_pair (Ne.symm hb'.2.1)] at h
  have hB1 : (B1.card : ℝ) * a ^ 2 ≤ 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) := by
    have h1 : (B1.card : ℝ) ≤ ∑ b ∈ M1, (supCnt (r + 2) {v, b} : ℝ) := by
      have : B1.card ≤ ∑ b ∈ M1, supCnt (r + 2) ({v, b} : Finset ↥As) := by
        rw [hB1d]; exact card_biUnion_le
      exact_mod_cast this
    calc (B1.card : ℝ) * a ^ 2 ≤ (∑ b ∈ M1, (supCnt (r + 2) {v, b} : ℝ)) * a ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ∑ b ∈ M1, (supCnt (r + 2) {v, b} : ℝ) * a ^ 2 := sum_mul _ _ _
      _ ≤ ∑ _b ∈ M1, a ^ (r + 2) := sum_le_sum hc2
      _ = M1.card * a ^ (r + 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) :=
          mul_le_mul_of_nonneg_right hM1 (by positivity)
  have hB2 : (B2.card : ℝ) * a ^ 3 ≤ a * (3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2)) := by
    have h1 : (B2.card : ℝ) ≤ ∑ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v),
        ∑ b ∈ M2 a', (supCnt (r + 2) {v, a', b} : ℝ) := by
      have : B2.card ≤ ∑ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v),
          ∑ b ∈ M2 a', supCnt (r + 2) ({v, a', b} : Finset ↥As) := by
        rw [hB2d]
        exact card_biUnion_le.trans (sum_le_sum fun a' _ => card_biUnion_le)
      exact_mod_cast this
    calc (B2.card : ℝ) * a ^ 3
        ≤ (∑ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v), ∑ b ∈ M2 a', (supCnt (r + 2) {v, a', b} : ℝ)) * a ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ∑ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v), ∑ b ∈ M2 a', (supCnt (r + 2) {v, a', b} : ℝ) * a ^ 3 := by
          rw [sum_mul]; exact sum_congr rfl fun a' _ => sum_mul _ _ _
      _ ≤ ∑ a' ∈ univ.filter (fun a' : ↥As => a' ≠ v), ∑ _b ∈ M2 a', a ^ (r + 2) :=
          sum_le_sum fun a' ha' => sum_le_sum fun b hb => hc3 a' ha' b hb
      _ ≤ ∑ _a' ∈ (univ : Finset ↥As), 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) := by
          refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans
            (sum_le_sum fun a' _ => ?_)
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (hM2 a') (by positivity)
      _ = a * (3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2)) := by
          rw [sum_const, card_univ, nsmul_eq_mul]
  have hB2' : (B2.card : ℝ) * a ^ 2 ≤ 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) := by
    have : (B2.card : ℝ) * a ^ 3 = a * ((B2.card : ℝ) * a ^ 2) := by ring
    rw [this] at hB2
    exact le_of_mul_le_mul_left hB2 ha
  have htot : (hdeg (hOne As r) v : ℝ) * a ^ 2 ≤ 6 * ((U k).card : ℝ) ^ 2 * a ^ r * a ^ 2 := by
    have h1 : (hdeg (hOne As r) v : ℝ) ≤ B1.card + B2.card := by
      exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
    calc (hdeg (hOne As r) v : ℝ) * a ^ 2 ≤ (B1.card + B2.card) * a ^ 2 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = B1.card * a ^ 2 + B2.card * a ^ 2 := by ring
      _ ≤ 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) + 3 * ((U k).card : ℝ) ^ 2 * a ^ (r + 2) :=
          add_le_add hB1 hB2'
      _ = 6 * ((U k).card : ℝ) ^ 2 * a ^ r * a ^ 2 := by ring
  exact le_of_mul_le_mul_right htot (by positivity)

/-- **`Δ(𝔥²)`** from the maximum degrees `D'_{r'}` and sizes `≤ aD'_{r'}` of the earlier `𝔍*`. -/
theorem hdeg_hTwo_le (hW : 0 < Fintype.card ↥As) {Js : ℕ → Finset (Finset ↥As)} {r : ℕ}
    (Dj : ℕ → ℝ) (hJc : ∀ r' < r, ∀ S ∈ Js r', S.card = r' + 2)
    (hJd : ∀ r' < r, ∀ v, (hdeg (Js r') v : ℝ) ≤ Dj r')
    (hJs : ∀ r' < r, ((Js r').card : ℝ) ≤ (Fintype.card ↥As : ℝ) * Dj r') (v : ↥As) :
    (hdeg (hTwo As Js r) v : ℝ) ≤
      ∑ r' ∈ range r, 2 * Dj r' * (Fintype.card ↥As : ℝ) ^ (r - r') := by
  classical
  set a : ℝ := (Fintype.card ↥As : ℝ)
  have ha : 0 < a := Nat.cast_pos.2 hW
  have hsub : (hTwo As Js r).filter (fun S => v ∈ S) ⊆ (range r).biUnion (fun r' =>
      (Js r').biUnion (fun S' => (powersetCard (r + 2) (univ : Finset ↥As)).filter
        (fun S => insert v S' ⊆ S))) := by
    intro S hS
    obtain ⟨hS1, hvS⟩ := mem_filter.1 hS
    obtain ⟨hSp, r', hr', S', hS', hsub⟩ := mem_filter.1 hS1
    exact mem_biUnion.2 ⟨r', hr', mem_biUnion.2 ⟨S', hS', mem_filter.2 ⟨hSp,
      insert_subset hvS hsub⟩⟩⟩
  have h1 : (hdeg (hTwo As Js r) v : ℝ) ≤ ∑ r' ∈ range r, ∑ S' ∈ Js r', (supCnt (r + 2) (insert v S') : ℝ) := by
    have : hdeg (hTwo As Js r) v ≤ ∑ r' ∈ range r, ∑ S' ∈ Js r', supCnt (r + 2) (insert v S') :=
      (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun r' _ => card_biUnion_le))
    exact_mod_cast this
  refine h1.trans (sum_le_sum fun r' hr' => ?_)
  have hr'r := mem_range.1 hr'
  have hpow : a ^ (r + 2) = a ^ (r - r') * a ^ (r' + 2) := by
    rw [← pow_add]; congr 1; omega
  -- `S' ∋ v`: `|S'| = r' + 2`; `S' ∌ v`: `|S' ∪ {v}| = r' + 3`
  have hin : ∀ S' ∈ (Js r').filter (fun S' => v ∈ S'), (supCnt (r + 2) (insert v S') : ℝ) ≤ a ^ (r - r') := by
    intro S' hS'
    obtain ⟨hS'J, hvS'⟩ := mem_filter.1 hS'
    have h := card_sup_mul_le (insert v S') (r + 2)
    rw [insert_eq_of_mem hvS', hJc r' hr'r S' hS'J, hpow] at h
    rw [insert_eq_of_mem hvS']
    exact le_of_mul_le_mul_right h (by positivity)
  have hout : ∀ S' ∈ (Js r').filter (fun S' => v ∉ S'), (supCnt (r + 2) (insert v S') : ℝ) * a ≤ a ^ (r - r') := by
    intro S' hS'
    obtain ⟨hS'J, hvS'⟩ := mem_filter.1 hS'
    have h := card_sup_mul_le (insert v S') (r + 2)
    rw [card_insert_of_notMem hvS', hJc r' hr'r S' hS'J, hpow,
      show r' + 2 + 1 = (r' + 2) + 1 from rfl, pow_succ] at h
    have : (supCnt (r + 2) (insert v S') : ℝ) * a * a ^ (r' + 2) ≤ a ^ (r - r') * a ^ (r' + 2) := by
      calc (supCnt (r + 2) (insert v S') : ℝ) * a * a ^ (r' + 2) = (supCnt (r + 2) (insert v S') : ℝ) * (a ^ (r' + 2) * a) := by ring
        _ ≤ _ := h
    exact le_of_mul_le_mul_right this (by positivity)
  have hdv : (((Js r').filter (fun S' => v ∈ S')).card : ℝ) ≤ Dj r' := hJd r' hr'r v
  have hcs : (((Js r').filter (fun S' => v ∉ S')).card : ℝ) ≤ a * Dj r' :=
    le_trans (by exact_mod_cast card_filter_le _ _) (hJs r' hr'r)
  have hD0 : 0 ≤ Dj r' := le_trans (Nat.cast_nonneg _) hdv
  rw [← sum_filter_add_sum_filter_not (Js r') (fun S' => v ∈ S')]
  have hA : ∑ S' ∈ (Js r').filter (fun S' => v ∈ S'), (supCnt (r + 2) (insert v S') : ℝ) ≤ Dj r' * a ^ (r - r') := by
    calc ∑ S' ∈ (Js r').filter (fun S' => v ∈ S'), (supCnt (r + 2) (insert v S') : ℝ)
        ≤ ∑ _S' ∈ (Js r').filter (fun S' => v ∈ S'), a ^ (r - r') := sum_le_sum hin
      _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ Dj r' * a ^ (r - r') := mul_le_mul_of_nonneg_right hdv (by positivity)
  have hB : (∑ S' ∈ (Js r').filter (fun S' => v ∉ S'), (supCnt (r + 2) (insert v S') : ℝ)) * a ≤
      a * Dj r' * a ^ (r - r') := by
    calc (∑ S' ∈ (Js r').filter (fun S' => v ∉ S'), (supCnt (r + 2) (insert v S') : ℝ)) * a
        = ∑ S' ∈ (Js r').filter (fun S' => v ∉ S'), (supCnt (r + 2) (insert v S') : ℝ) * a := sum_mul _ _ _
      _ ≤ ∑ _S' ∈ (Js r').filter (fun S' => v ∉ S'), a ^ (r - r') := sum_le_sum hout
      _ = _ := by rw [sum_const, nsmul_eq_mul]
      _ ≤ a * Dj r' * a ^ (r - r') := mul_le_mul_of_nonneg_right hcs (by positivity)
  have hB' : ∑ S' ∈ (Js r').filter (fun S' => v ∉ S'), (supCnt (r + 2) (insert v S') : ℝ) ≤ Dj r' * a ^ (r - r') := by
    have : a * Dj r' * a ^ (r - r') = (Dj r' * a ^ (r - r')) * a := by ring
    rw [this] at hB
    exact le_of_mul_le_mul_right hB ha
  linarith

end Degrees

/-! ### The hypotheses of every round -/

section Induction

variable (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
  (As ID : Finset (Finset V)) (pj : ℕ → ℝ)

theorem card_of_mem_liftF {r : ℕ} {S : Finset ↥As} (hS : S ∈ liftF As (Jcfg g F As ID (r + 4))) :
    S.card = r + 2 := by
  rw [mem_liftF] at hS
  simp only [Jcfg, mem_filter, mem_powersetCard] at hS
  rw [← card_map (embW As), hS.1.2]
  omega

/-- Every set of `newJ` has `r + 2` elements. -/
theorem card_of_mem_newJ {Js : ℕ → Finset (Finset ↥As)} {r : ℕ} {y : Finset (Finset V) → Bool}
    {S : Finset ↥As} (hS : S ∈ newJ g F As ID Js r y) : S.card = r + 2 := by
  rcases newJ_sub g F As ID hS with h | h
  · exact card_of_mem_liftF g F As ID (mem_filter.1 h).1
  · exact h.1

/-- The degrees of `𝔊` are those of `𝔍_{r+4}`. -/
theorem hdeg_Gred_le (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) (v : ↥As) :
    hdeg (Gred g F As ID Js r) v ≤ hdeg (liftF As (Jcfg g F As ID (r + 4))) v :=
  hdeg_mono (filter_subset _ _) v

/-- Sets outside `𝔥¹` are vertex-disjoint, hence candidates of Lemma 6.3. -/
theorem isVD_of_notMem_hOne (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) {r : ℕ}
    (S : KSet ↥As (r + 2)) (hS : S.1 ∉ hOne As r) : IsVD (U k) (r + 4) (embK As (r + 2) S) := by
  have hSc : S.1.card = r + 2 := (mem_powersetCard.1 S.2).2
  refine ⟨?_, fun T hT => ?_, fun T hT T' hT' hne => ?_⟩
  · show (S.1.map (embW As)).card + 2 = r + 4
    rw [card_map, hSc]
  · obtain ⟨b, -, rfl⟩ := mem_map.1 hT
    exact hAs b.1 b.2
  · obtain ⟨b, hb, rfl⟩ := mem_map.1 hT
    obtain ⟨b', hb', rfl⟩ := mem_map.1 hT'
    by_contra hdis
    refine hS (mem_filter.2 ⟨S.2, b, hb, b', hb', fun h => hne (by rw [h]), hdis⟩)

/-- The numerical form of the hypotheses of `reg_coupled` in round `r`. -/
theorem rHyp_of (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) {Js : ℕ → Finset (Finset ↥As)} {r : ℕ}
    (Dm : ℕ → ℝ) (hDm0 : 0 ≤ Dm r)
    (hD : ∀ v, (hdeg (liftF As (Jcfg g F As ID (r + 4))) v : ℝ) ≤ Dm r)
    (hJc : ∀ r' < r, ∀ S ∈ Js r', S.card = r' + 2)
    (hJd : ∀ r' < r, ∀ v, (hdeg (Js r') v : ℝ) ≤ 9 * Dm r')
    (hJs : ∀ r' < r, ((Js r').card : ℝ) ≤ (Fintype.card ↥As : ℝ) * (9 * Dm r'))
    (hA1 : 72 * 2 ^ (r + 1) * (r + 1) ≤ Fintype.card ↥As)
    (hA2 : (6 * ((U k).card : ℝ) ^ 2 * (Fintype.card ↥As : ℝ) ^ r +
        ∑ r' ∈ range r, 2 * (9 * Dm r') * (Fintype.card ↥As : ℝ) ^ (r - r') + Dm r) *
        (36 * 2 ^ (r + 2)) ≤ ((Fintype.card ↥As - 1).choose (r + 1) : ℝ))
    (hA3 : 2 * 2 ^ (r + 2) * Dm r / ((Fintype.card ↥As).choose (r + 1) : ℝ) ≤ pj r) :
    rHyp U k g F As ID pj Js r := by
  have hW : 0 < Fintype.card ↥As := lt_of_lt_of_le (by positivity) hA1
  refine ⟨hA1, fun v => ?_, fun S hS => ?_⟩
  · refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hA2
    have h1 := hdeg_union_le (hOne As r ∪ hTwo As Js r) (Gred g F As ID Js r) v
    have h2 := hdeg_union_le (hOne As r) (hTwo As Js r) v
    have h3 := hdeg_hOne_le hAs hW r v
    have h4 := hdeg_hTwo_le hW (fun r' => 9 * Dm r') hJc hJd hJs v
    have h5 : (hdeg (Gred g F As ID Js r) v : ℝ) ≤ Dm r :=
      le_trans (by exact_mod_cast hdeg_Gred_le g F As ID Js r v) (hD v)
    have h12 : (hdeg (Hset g F As ID Js r) v : ℝ) ≤
        hdeg (hOne As r) v + hdeg (hTwo As Js r) v + hdeg (Gred g F As ID Js r) v := by
      unfold Hset; exact_mod_cast h1.trans (Nat.add_le_add_right h2 _)
    linarith
  · have hVD := isVD_of_notMem_hOne U k As hAs S (fun h => hS (mem_union_left _ (mem_union_left _ h)))
    have hpi : piR (U k) (r + 4) (pj r) (embK As (r + 2) S) = pj r := by
      unfold piR; rw [if_pos hVD]
    rw [hpi]
    refine le_trans ?_ hA3
    have hc : (0 : ℝ) ≤ ((Fintype.card ↥As).choose (r + 1) : ℝ) := Nat.cast_nonneg _
    have hF0 : (F0 (Gred g F As ID Js r) : ℝ) ≤ Dm r := F0_le hDm0 fun v =>
      le_trans (by exact_mod_cast hdeg_Gred_le g F As ID Js r v) (hD v)
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hF0 (by positivity)) hc

/-- The size of a hypergraph with all edges nonempty is at most the sum of its degrees. -/
theorem card_le_sum_hdeg {W : Type*} [Fintype W] [DecidableEq W] {A : Finset (Finset W)}
    (hA : ∀ S ∈ A, 1 ≤ S.card) : A.card ≤ ∑ v, hdeg A v := by
  rw [sum_hdeg]
  calc A.card = ∑ _S ∈ A, 1 := by rw [sum_const, smul_eq_mul, mul_one]
    _ ≤ ∑ S ∈ A, S.card := sum_le_sum hA

/-- **Every round has a good outcome** when the numerical conditions hold and no round fails. -/
theorem rounds_good (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) (T : ℕ)
    (e : Fin T → Finset (Finset V) → Bool) (Dm : ℕ → ℝ) (hDm0 : ∀ r, 0 ≤ Dm r)
    (hD : ∀ r < T, ∀ v, (hdeg (liftF As (Jcfg g F As ID (r + 4))) v : ℝ) ≤ Dm r)
    (hA1 : ∀ r < T, 72 * 2 ^ (r + 1) * (r + 1) ≤ Fintype.card ↥As)
    (hA2 : ∀ r < T, (6 * ((U k).card : ℝ) ^ 2 * (Fintype.card ↥As : ℝ) ^ r +
        ∑ r' ∈ range r, 2 * (9 * Dm r') * (Fintype.card ↥As : ℝ) ^ (r - r') + Dm r) *
        (36 * 2 ^ (r + 2)) ≤ ((Fintype.card ↥As - 1).choose (r + 1) : ℝ))
    (hA3 : ∀ r < T, 2 * 2 ^ (r + 2) * Dm r / ((Fintype.card ↥As).choose (r + 1) : ℝ) ≤ pj r)
    (hnb : ¬ ∃ r : Fin T, rBad U k g F As ID pj r (Jst g F As ID T e r) (e r) ()) :
    ∀ r (hr : r < T), ∃ c, GoodC As (Gred g F As ID (Jst g F As ID T e r) r)
      (Hset g F As ID (Jst g F As ID T e r) r) r (gam As (r + 2) (e ⟨r, hr⟩)) c := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro hr
    -- the earlier rounds were good: degree bounds for the final `𝔍*_{r'+4}`, `r' < r`
    have hJc : ∀ r' < r, ∀ S ∈ Jst g F As ID T e r r', S.card = r' + 2 := by
      intro r' hr' S hS
      rw [Jst_past g F As ID T e hr.le hr', Jst_final g F As ID T e r' (by omega)] at hS
      exact card_of_mem_newJ g F As ID hS
    have hJd : ∀ r' < r, ∀ v, (hdeg (Jst g F As ID T e r r') v : ℝ) ≤ 9 * Dm r' := by
      intro r' hr' v
      rw [Jst_past g F As ID T e hr.le hr', Jst_final g F As ID T e r' (by omega)]
      obtain ⟨c, hc, heq⟩ := newJ_good g F As ID (ih r' hr' (by omega))
      rw [heq]
      refine le_trans (Nat.cast_le.2 (hc.1 v)) ?_
      push_cast
      exact (mul_le_mul_of_nonneg_left (F0_le (hDm0 r') fun u =>
        le_trans (by exact_mod_cast hdeg_Gred_le g F As ID (Jst g F As ID T e r') r' u) (hD r' (by omega) u)) (by norm_num))
    have hJs : ∀ r' < r, ((Jst g F As ID T e r r').card : ℝ) ≤
        (Fintype.card ↥As : ℝ) * (9 * Dm r') := by
      intro r' hr'
      have h1 := card_le_sum_hdeg (A := Jst g F As ID T e r r') fun S hS => by
        rw [hJc r' hr' S hS]; omega
      have h2 : ((∑ v, hdeg (Jst g F As ID T e r r') v : ℕ) : ℝ) ≤ ∑ _v : ↥As, 9 * Dm r' := by
        push_cast; exact sum_le_sum fun v _ => hJd r' hr' v
      rw [sum_const, card_univ, nsmul_eq_mul] at h2
      exact le_trans (by exact_mod_cast h1) h2
    have hH := rHyp_of U k g F As ID pj hAs Dm (hDm0 r) (hD r hr) hJc hJd hJs (hA1 r hr) (hA2 r hr)
      (hA3 r hr)
    by_contra hno
    exact hnb ⟨⟨r, hr⟩, hH, hno⟩

/-- **The final `𝔍*_{r+4}`**: maximum degree `≤ 9D_r` and all degrees within `(log a)²`. -/
theorem Jfin_good (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) (T : ℕ)
    (e : Fin T → Finset (Finset V) → Bool) (Dm : ℕ → ℝ) (hDm0 : ∀ r, 0 ≤ Dm r)
    (hD : ∀ r < T, ∀ v, (hdeg (liftF As (Jcfg g F As ID (r + 4))) v : ℝ) ≤ Dm r)
    (hA1 : ∀ r < T, 72 * 2 ^ (r + 1) * (r + 1) ≤ Fintype.card ↥As)
    (hA2 : ∀ r < T, (6 * ((U k).card : ℝ) ^ 2 * (Fintype.card ↥As : ℝ) ^ r +
        ∑ r' ∈ range r, 2 * (9 * Dm r') * (Fintype.card ↥As : ℝ) ^ (r - r') + Dm r) *
        (36 * 2 ^ (r + 2)) ≤ ((Fintype.card ↥As - 1).choose (r + 1) : ℝ))
    (hA3 : ∀ r < T, 2 * 2 ^ (r + 2) * Dm r / ((Fintype.card ↥As).choose (r + 1) : ℝ) ≤ pj r)
    (hnb : ¬ ∃ r : Fin T, rBad U k g F As ID pj r (Jst g F As ID T e r) (e r) ())
    (r : ℕ) (hr : r < T) :
    (∀ v, (hdeg (Jst g F As ID T e T r) v : ℝ) ≤ 9 * Dm r) ∧
      ∀ u v, (hdeg (Jst g F As ID T e T r) u : ℝ) ≤ hdeg (Jst g F As ID T e T r) v +
        Real.log (Fintype.card ↥As) ^ 2 := by
  have hg := rounds_good U k g F As ID pj hAs T e Dm hDm0 hD hA1 hA2 hA3 hnb r hr
  obtain ⟨c, hc, heq⟩ := newJ_good g F As ID hg
  rw [Jst_final g F As ID T e r hr, heq]
  refine ⟨fun v => ?_, hc.2⟩
  refine le_trans (Nat.cast_le.2 (hc.1 v)) ?_
  push_cast
  exact (mul_le_mul_of_nonneg_left (F0_le (hDm0 r) fun u =>
    le_trans (by exact_mod_cast hdeg_Gred_le g F As ID (Jst g F As ID T e r) r u) (hD r hr u)) (by norm_num))

/-! ### Structure of the final `𝔍*` (for every outcome of the coins) -/

theorem Jfin_card (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (r : ℕ) (hr : r < T)
    {S : Finset ↥As} (hS : S ∈ Jst g F As ID T e T r) : S.card = r + 2 := by
  rw [Jst_final g F As ID T e r hr] at hS
  exact card_of_mem_newJ g F As ID hS

/-- No set of an earlier `𝔍*` is contained in a set of a later one. -/
theorem Jfin_antichain (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) {r r' : ℕ} (hr : r < T)
    (hr' : r' < r) {S S' : Finset ↥As} (hS : S ∈ Jst g F As ID T e T r)
    (hS' : S' ∈ Jst g F As ID T e T r') : ¬ S' ⊆ S := by
  intro hsub
  rw [Jst_final g F As ID T e r hr] at hS
  have hS'r : S' ∈ Jst g F As ID T e r r' := by
    rw [Jst_past g F As ID T e hr.le hr']; exact hS'
  rcases newJ_sub g F As ID hS with h | ⟨hc, hH, -⟩
  · exact (mem_filter.1 h).2 r' (mem_range.2 hr') S' hS'r hsub
  · exact hH (mem_union_left _ (mem_union_right _ (mem_filter.2
      ⟨mem_powersetCard.2 ⟨subset_univ _, hc⟩, r', mem_range.2 hr', S', hS'r, hsub⟩)))

/-- The sets of `𝔍*_{r+4}` not in `𝔍_{r+4}` are vertex-disjoint sets whose coin succeeds. -/
theorem Jfin_new (hAs : ∀ T ∈ As, T.card = 3 ∧ T ⊆ U k) (T : ℕ)
    (e : Fin T → Finset (Finset V) → Bool) (r : ℕ) (hr : r < T) {S : Finset ↥As}
    (hS : S ∈ Jst g F As ID T e T r) :
    S ∈ liftF As (Jcfg g F As ID (r + 4)) ∨
      (IsVD (U k) (r + 4) (S.map (embW As)) ∧ e ⟨r, hr⟩ (S.map (embW As)) = true) := by
  rw [Jst_final g F As ID T e r hr] at hS
  rcases newJ_sub g F As ID hS with h | ⟨hc, hH, hy⟩
  · exact Or.inl (mem_filter.1 h).1
  · right
    refine ⟨?_, hy⟩
    have := isVD_of_notMem_hOne U k As hAs ⟨S, mem_powersetCard.2 ⟨subset_univ _, hc⟩⟩
      (fun h => hH (mem_union_left _ (mem_union_left _ h)))
    exact this

end Induction

end KSSS.Sec9
