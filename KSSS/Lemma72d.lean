/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma72c

/-!
# Lemma 7.2(4): tools

* `datum_bound2`: the weight of one datum when a whole set `𝓞` of triangles inside `U_k` is free;
* `classA_gen`: the class (A) sum with a general fiber (`≤ m` data over a pair `(𝓢, 𝓢')`) and a
  general normalization `n^N`;
* `side4`, `side4B`: the failure of (A) and of the reversed inequality (the paper's (B)) force the
  case (C) `|ℋ| = 1`, `𝓢' ∖ ℋ = 𝓢 ∖ {T}`.
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {y z : ℝ}

/-- One datum with a free set `𝓞` (inside `U_k`): if `(𝓟₁ ∪ 𝓟₂) ∖ 𝓞 ⊆ 𝓕`, `𝓞 ⊆ 𝓟₁ ∪ 𝓟₂` and
`N + |𝓞| ≤ |𝓟₁| + |𝓟₂| + v₁ + v₂`, then `Π_𝓕 π · n^N ≤ w^M (Π_{𝓟₁} nλ n^{v₁})(Π_{𝓟₂} nλ n^{v₂})`. -/
theorem datum_bound2 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    {F P1 P2 O : Finset (Finset V)} (hsub : (P1 ∪ P2) \ O ⊆ F) (hdis : Disjoint P1 P2)
    (hO : O ⊆ P1 ∪ P2) (hOU : ∀ x ∈ O, x ⊆ U k) {N M v1 v2 : ℕ} (hF : F.card ≤ M)
    (hN : N + O.card ≤ P1.card + P2.card + v1 + v2) :
    (∏ x ∈ F, piLev U k w x) * ((U k).card : ℝ) ^ N ≤
      w ^ M * ((∏ x ∈ P1, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ v1) *
        ((∏ x ∈ P2, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ v2) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hcF : P1.card + P2.card ≤ F.card + O.card := by
    have h1 := card_le_card hsub
    have h2 := card_sdiff_add_card_inter (P1 ∪ P2) O
    have h3 := card_le_card (inter_subset_right (s₁ := P1 ∪ P2) (s₂ := O))
    rw [card_union_of_disjoint hdis] at h2
    omega
  have hNle : N ≤ F.card + (v1 + v2) := by omega
  have h1 : ((U k).card : ℝ) ^ N ≤ ((U k).card : ℝ) ^ F.card * ((U k).card : ℝ) ^ (v1 + v2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hn1 hNle
  have hπ0 : 0 ≤ ∏ x ∈ F, piLev U k w x := prod_piLev_nonneg hw0 F
  have h2 : ∏ x ∈ F, ((U k).card : ℝ) * lam U k x ≤
      ∏ x ∈ (P1 ∪ P2) \ O, ((U k).card : ℝ) * lam U k x := by
    rw [← prod_sdiff hsub]
    have := prod_nlam_le_one hU hn (F \ ((P1 ∪ P2) \ O))
    have h0 := prod_nlam_nonneg hU hn ((P1 ∪ P2) \ O)
    nlinarith
  have h3 : ∏ x ∈ (P1 ∪ P2) \ O, ((U k).card : ℝ) * lam U k x =
      (∏ x ∈ P1, ((U k).card : ℝ) * lam U k x) * ∏ x ∈ P2, ((U k).card : ℝ) * lam U k x := by
    rw [← prod_nlam_of_subset hn (A := (P1 ∪ P2) \ O) (B := P1 ∪ P2) sdiff_subset
      fun x hx => hOU x (by
      obtain ⟨-, h⟩ := mem_sdiff.1 hx
      by_contra h'
      exact h (mem_sdiff.2 ⟨(mem_sdiff.1 hx).1, h'⟩)), prod_union hdis]
  have hwM : w ^ F.card ≤ w ^ M := pow_le_pow_right₀ hw hF
  calc (∏ x ∈ F, piLev U k w x) * ((U k).card : ℝ) ^ N
      ≤ (∏ x ∈ F, piLev U k w x) * (((U k).card : ℝ) ^ F.card *
          ((U k).card : ℝ) ^ (v1 + v2)) := mul_le_mul_of_nonneg_left h1 hπ0
    _ = (w ^ F.card * ∏ x ∈ F, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ (v1 + v2) := by
        rw [← prod_piLev_mul]; ring
    _ ≤ (w ^ M * ∏ x ∈ (P1 ∪ P2) \ O, ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ (v1 + v2) := by
        gcongr
        exact prod_nlam_nonneg hU hn F
    _ = _ := by rw [h3, pow_add]; ring

/-- The class (A) sum with general fibers and normalization. -/
theorem classA_gen (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    {j j' : ℕ} {y' : ℝ} {𝔉 𝔉' : Finset (Finset (Finset V))}
    (h : IsWellSpread U k j y z 𝔉) (h' : IsWellSpread U k j' y' z 𝔉') {M N m : ℕ} {α : Type*}
    [DecidableEq α] (D : Finset (α × (Finset (Finset V) × Finset (Finset V))))
    (τ : Finset (Finset V) × Finset (Finset V) → Finset α)
    (σ1 σ2 : Finset (Finset V) × Finset (Finset V) → Finset (Finset V))
    (hσ : ∀ b b', σ1 b = σ1 b' → σ2 b = σ2 b' → b = b')
    (F : α × (Finset (Finset V) × Finset (Finset V)) → Finset (Finset V))
    (Z1 : Finset (Finset V)) (Z2 : Finset (Finset V) → Finset (Finset V)) (cZ : ℕ)
    (hD : ∀ d ∈ D, σ1 d.2 ∈ 𝔉 ∧ σ2 d.2 ∈ 𝔉' ∧ d.1 ∈ τ d.2 ∧ (τ d.2).card ≤ m ∧
      (σ1 d.2 ∩ Z1).Nonempty ∧ (σ2 d.2 ∩ Z2 (σ1 d.2)).Nonempty ∧ (Z2 (σ1 d.2)).card ≤ cZ ∧
      (∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ N ≤
        w ^ M * ((∏ x ∈ σ1 d.2 \ Z1, ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ vj j (σ1 d.2 ∩ Z1)) *
        ((∏ x ∈ σ2 d.2 \ Z2 (σ1 d.2), ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ vj j' (σ2 d.2 ∩ Z2 (σ1 d.2)))) :
    (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ N ≤
      w ^ M * m * (2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j)) *
        (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j')) := by
  have hw0 : (0 : ℝ) ≤ w := by linarith
  obtain ⟨X, hX⟩ : ∃ X : Finset (Finset V) → ℝ, ∀ S, X S =
      (∏ x ∈ S \ Z1, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j (S ∩ Z1) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : Finset (Finset V) → Finset (Finset V) → ℝ, ∀ S S', Y S S' =
      (∏ x ∈ S' \ Z2 S, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j' (S' ∩ Z2 S) :=
    ⟨_, fun _ _ => rfl⟩
  have hX0 : ∀ S, 0 ≤ X S := fun S => by
    rw [hX]; exact mul_nonneg (prod_nlam_nonneg hU hn _) (by positivity)
  have hY0 : ∀ S S', 0 ≤ Y S S' := fun S S' => by
    rw [hY]; exact mul_nonneg (prod_nlam_nonneg hU hn _) (by positivity)
  have hC2 : 0 ≤ 2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j') := by positivity
  have h1 : (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ N ≤
      ∑ d ∈ D, w ^ M * (X (σ1 d.2) * Y (σ1 d.2) (σ2 d.2)) := by
    rw [sum_mul]
    refine sum_le_sum fun d hd => ((hD d hd).2.2.2.2.2.2.2).trans (le_of_eq ?_)
    rw [hX, hY]; ring
  have h2 := sum_fiber_snd D τ m (fun d hd => ⟨(hD d hd).2.2.2.1, (hD d hd).2.2.1⟩)
    (fun b => w ^ M * (X (σ1 b) * Y (σ1 b) (σ2 b)))
    (fun b => mul_nonneg (pow_nonneg hw0 _) (mul_nonneg (hX0 _) (hY0 _ _)))
  set Bs := D.image Prod.snd with hBs
  have hBm : ∀ b ∈ Bs, ∃ d ∈ D, d.2 = b := fun b hb => mem_image.1 hb
  have h3 : ∑ b ∈ Bs, X (σ1 b) * Y (σ1 b) (σ2 b) ≤
      (2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j)) *
        (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j')) := by
    rw [← sum_fiberwise_of_maps_to (g := σ1) (t := Bs.image σ1)
      (fun b hb => mem_image_of_mem σ1 hb)]
    have hinner : ∀ S ∈ Bs.image σ1, ∑ b ∈ Bs.filter (fun b => σ1 b = S),
        X (σ1 b) * Y (σ1 b) (σ2 b) ≤
        X S * (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j')) := by
      intro S hS
      obtain ⟨b0, hb0, hb0S⟩ := mem_image.1 hS
      obtain ⟨d0, hd0, rfl⟩ := hBm b0 hb0
      have hcZ : (Z2 S).card ≤ cZ := hb0S ▸ (hD d0 hd0).2.2.2.2.2.2.1
      rw [sum_congr rfl fun b hb => by rw [(mem_filter.1 hb).2], ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hX0 S)
      have hinj : Set.InjOn σ2 (Bs.filter (fun b => σ1 b = S) : Set _) := fun b hb b' hb' hbb =>
        hσ b b' ((mem_filter.1 hb).2.trans (mem_filter.1 hb').2.symm) hbb
      rw [← sum_image (f := fun S' => Y S S') hinj]
      have hsub : (Bs.filter (fun b => σ1 b = S)).image σ2 ⊆
          𝔉'.filter (fun S' => (S' ∩ Z2 S).Nonempty) := by
        intro S' hS'
        obtain ⟨b, hb, rfl⟩ := mem_image.1 hS'
        obtain ⟨hbB, hbS⟩ := mem_filter.1 hb
        obtain ⟨d, hd', rfl⟩ := hBm b hbB
        obtain ⟨-, h2', -, -, -, h5, -⟩ := hD d hd'
        refine mem_filter.2 ⟨h2', ?_⟩
        rw [← hbS]; exact h5
      refine (sum_le_sum_of_subset_of_nonneg hsub fun S' _ _ => hY0 S S').trans ?_
      have := ws1_trace hU hn h' hz (Z2 S)
      simp only [hY]
      refine this.trans ?_
      gcongr
      · norm_num
    calc ∑ S ∈ Bs.image σ1, ∑ b ∈ Bs.filter (fun b => σ1 b = S), X (σ1 b) * Y (σ1 b) (σ2 b)
        ≤ ∑ S ∈ Bs.image σ1, X S *
            (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j')) := sum_le_sum hinner
      _ = (∑ S ∈ Bs.image σ1, X S) *
            (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j')) := by rw [sum_mul]
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ hC2
          have hsub : Bs.image σ1 ⊆ 𝔉.filter (fun S => (S ∩ Z1).Nonempty) := by
            intro S hS
            obtain ⟨b, hb, rfl⟩ := mem_image.1 hS
            obtain ⟨d, hd', rfl⟩ := hBm b hb
            exact mem_filter.2 ⟨(hD d hd').1, (hD d hd').2.2.2.2.1⟩
          refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hX0 S).trans ?_
          simp only [hX]
          exact ws1_trace hU hn h hz Z1
  calc (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ N
      ≤ ∑ d ∈ D, w ^ M * (X (σ1 d.2) * Y (σ1 d.2) (σ2 d.2)) := h1
    _ ≤ m * ∑ b ∈ Bs, w ^ M * (X (σ1 b) * Y (σ1 b) (σ2 b)) := h2
    _ = m * w ^ M * ∑ b ∈ Bs, X (σ1 b) * Y (σ1 b) (σ2 b) := by rw [← mul_sum]; ring
    _ ≤ m * w ^ M * ((2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j)) *
          (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j'))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ### The case analysis of Lemma 7.2(4) -/

omit [Fintype V] in
/-- If (A) fails: `𝓢 ∩ ℋ = ∅` and `𝓢' ⊆ 𝓢 ∪ ℋ`. -/
theorem side4 {j j' : ℕ} {S S' H O : Finset (Finset V)} {T : Finset V}
    (hS : S.card + 2 = j) (hTS : T ∈ S) (hO : O ⊆ S \ {T}) (hOne : O.Nonempty)
    (hOH : Disjoint O H) (hTH : T ∉ H) (hS'2 : (S' ∩ insert T O).card = 2)
    (hC : ¬ (j + j' + 1 ≤ (S \ insert T H).card + (S' \ (S ∪ H)).card +
      vj j (S ∩ insert T H) + vj j' (S' ∩ (S ∪ H)))) (hS' : S'.card + 2 = j') :
    S ∩ H = ∅ ∧ S' ⊆ S ∪ H := by
  have e1 := card_sdiff_add_card_inter S (insert T H)
  have e2 := card_sdiff_add_card_inter S' (S ∪ H)
  have v1 := vj_ge2 (j := j) (X := S ∩ insert T H)
  have v2 := vj_ge2 (j := j') (X := S' ∩ (S ∪ H))
  obtain ⟨o, ho⟩ := hOne
  have hoS := (mem_sdiff.1 (hO ho)).1
  have hoZ : o ∉ insert T H := fun h => (mem_insert.1 h).elim
    (fun h' => (mem_sdiff.1 (hO ho)).2 (mem_singleton.2 h')) (disjoint_left.1 hOH ho)
  have hlt : (S ∩ insert T H).card < S.card :=
    card_lt_card ⟨inter_subset_left, fun h => hoZ (mem_inter.1 (h hoS)).2⟩
  have hb2 : 2 ≤ (S' ∩ (S ∪ H)).card := by
    have hsub : S' ∩ insert T O ⊆ S' ∩ (S ∪ H) := inter_subset_inter_left
      (insert_subset (mem_union_left _ hTS) ((hO.trans sdiff_subset).trans subset_union_left))
    have := card_le_card hsub
    omega
  have ha : (S ∩ insert T H).card = 1 := by
    by_contra ha
    have := vj_ge3 (j := j) ha (by omega)
    omega
  have hb : (S' ∩ (S ∪ H)).card + 2 = j' := by
    by_contra hb
    have := vj_ge3 (j := j') (by omega) hb
    omega
  constructor
  · refine eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨X, hX⟩ := card_eq_one.1 ha
    have hT1 : T ∈ S ∩ insert T H := mem_inter.2 ⟨hTS, mem_insert_self _ _⟩
    have hx1 : x ∈ S ∩ insert T H :=
      mem_inter.2 ⟨(mem_inter.1 hx).1, mem_insert_of_mem (mem_inter.1 hx).2⟩
    rw [hX] at hT1 hx1
    rw [mem_singleton.1 hx1, ← mem_singleton.1 hT1] at hx
    exact hTH (mem_inter.1 hx).2
  · have : S' ∩ (S ∪ H) = S' := eq_of_subset_of_card_le inter_subset_left (by omega)
    rw [← this]; exact inter_subset_right

omit [Fintype V] in
/-- If (A) and the reversed inequality fail: the case (C). -/
theorem side4B {j j' : ℕ} {S S' H O : Finset (Finset V)} {T : Finset V}
    (hS : S.card + 2 = j) (hS' : S'.card + 2 = j') (hTS : T ∈ S) (hO : O ⊆ S \ {T})
    (hOH : Disjoint O H) (hTH : T ∉ H) (hS'2 : (S' ∩ insert T O).card = 2) (hS'S : ¬ S' ⊆ S)
    (hHK : H ⊆ S ∪ S') (hSH : S ∩ H = ∅) (hS'SH : S' ⊆ S ∪ H)
    (hC : ¬ (j' + j + 1 ≤ (S' \ insert T H).card + (S \ insert T (S' ∪ H)).card +
      vj j' (S' ∩ insert T H) + vj j (S ∩ insert T (S' ∪ H)))) :
    H.card = 1 ∧ S' \ H = S \ {T} := by
  have e1 := card_sdiff_add_card_inter S' (insert T H)
  have e2 := card_sdiff_add_card_inter S (insert T (S' ∪ H))
  have v1 := vj_ge2 (j := j') (X := S' ∩ insert T H)
  have v2 := vj_ge2 (j := j) (X := S ∩ insert T (S' ∪ H))
  have hOT : T ∉ O := fun h => (mem_sdiff.1 (hO h)).2 (mem_singleton_self _)
  -- `𝓢' ⊄ ℋ ∪ {T}`
  have ha2 : (S' ∩ insert T H).card + 2 ≠ j' := by
    intro ha
    have hS'Z : S' ⊆ insert T H := by
      have : S' ∩ insert T H = S' := eq_of_subset_of_card_le inter_subset_left (by omega)
      rw [← this]; exact inter_subset_right
    have hsub : S' ∩ insert T O ⊆ {T} := by
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      rcases mem_insert.1 (hS'Z hx1) with h1 | h1
      · exact mem_singleton.2 h1
      · rcases mem_insert.1 hx2 with h2 | h2
        · exact mem_singleton.2 h2
        · exact absurd h1 (disjoint_left.1 hOH h2)
    have := card_le_card hsub
    rw [card_singleton] at this; omega
  have hHS' : H ⊆ S' := by
    intro x hx
    rcases mem_union.1 (hHK hx) with h1 | h1
    · have : x ∈ S ∩ H := mem_inter.2 ⟨h1, hx⟩
      rw [hSH] at this; exact absurd this (notMem_empty _)
    · exact h1
  have hHne : H.Nonempty := by
    by_contra hH0
    rw [not_nonempty_iff_eq_empty] at hH0
    subst hH0
    exact hS'S (by simpa using hS'SH)
  have ha : (S' ∩ insert T H).card = 1 := by
    by_contra ha
    have := vj_ge3 (j := j') ha ha2
    have hb := vj_ge2 (j := j) (X := S ∩ insert T (S' ∪ H))
    omega
  -- `|ℋ| = 1` and `T ∉ 𝓢'`
  have hHsub : H ⊆ S' ∩ insert T H := fun x hx => mem_inter.2 ⟨hHS' hx, mem_insert_of_mem hx⟩
  have hH1 : H.card = 1 := by
    have := card_le_card hHsub
    have := hHne.card_pos
    omega
  have hTS' : T ∉ S' := by
    intro hT
    obtain ⟨x, hx⟩ := hHne
    have hsub2 : ({T, x} : Finset (Finset V)) ⊆ S' ∩ insert T H :=
      insert_subset (mem_inter.2 ⟨hT, mem_insert_self _ _⟩) (singleton_subset_iff.2 (hHsub hx))
    have hne : T ≠ x := fun h => hTH (h ▸ hx)
    have := card_le_card hsub2
    rw [card_pair hne] at this; omega
  -- `𝓢 ⊆ 𝓢' ∪ ℋ ∪ {T}`
  have hb3 : 3 ≤ (S ∩ insert T (S' ∪ H)).card := by
    have hsub3 : insert T (S' ∩ insert T O) ⊆ S ∩ insert T (S' ∪ H) := by
      refine insert_subset (mem_inter.2 ⟨hTS, mem_insert_self _ _⟩) fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := mem_inter.1 hx
      rcases mem_insert.1 hx2 with h2 | h2
      · exact absurd (h2 ▸ hx1) hTS'
      · exact mem_inter.2 ⟨(mem_sdiff.1 (hO h2)).1, mem_insert_of_mem (mem_union_left _ hx1)⟩
    have hTn : T ∉ S' ∩ insert T O := fun h => hTS' (mem_inter.1 h).1
    have := card_le_card hsub3
    rw [card_insert_of_notMem hTn] at this; omega
  have hb : (S ∩ insert T (S' ∪ H)).card + 2 = j := by
    by_contra hb
    have := vj_ge3 (j := j) (by omega) hb
    omega
  have hSZ : S ⊆ insert T (S' ∪ H) := by
    have : S ∩ insert T (S' ∪ H) = S := eq_of_subset_of_card_le inter_subset_left (by omega)
    rw [← this]; exact inter_subset_right
  refine ⟨hH1, ?_⟩
  ext x
  simp only [mem_sdiff, mem_singleton]
  constructor
  · rintro ⟨hx1, hx2⟩
    rcases mem_union.1 (hS'SH hx1) with h1 | h1
    · exact ⟨h1, fun h => hTS' (h ▸ hx1)⟩
    · exact absurd h1 hx2
  · rintro ⟨hx1, hx2⟩
    rcases mem_insert.1 (hSZ hx1) with h1 | h1
    · exact absurd h1 hx2
    · rcases mem_union.1 h1 with h2 | h2
      · refine ⟨h2, fun h => ?_⟩
        have : x ∈ S ∩ H := mem_inter.2 ⟨hx1, h⟩
        rw [hSH] at this; exact notMem_empty _ this
      · have : x ∈ S ∩ H := mem_inter.2 ⟨hx1, h2⟩
        rw [hSH] at this; exact absurd this (notMem_empty _)

end KSSS.Sec7
