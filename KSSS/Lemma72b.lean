/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma72a

/-!
# Lemma 7.2(3): pairs of configurations through a common triangle

For triangles `T, T'` the multiset `𝔎^{(3)}_{T,T'}` (`K3`) collects, for every triangle
`T* ∉ {T, T'}` inside `U_k` and every pair of distinct configurations `𝓢 ∈ 𝔉_j`, `𝓢' ∈ 𝔉_{j'}`
(`4 ≤ j, j' ≤ g`) with `{T,T',T*} ∩ 𝓢 = {T,T*}` and `{T,T',T*} ∩ 𝓢' = {T',T*}`, one copy of
`(𝓢 ∪ 𝓢') ∖ {T, T', T*}`.

**Lemma 7.2(3)** (`lemma_7_2_three`): `κ(𝔎^{(3)}_{T,T'}) ≤ g³ 2^{5g+4} (g+1)^{2k} z² w^{2g}`
(`w, z ≥ 1`).

Proof (the paper's, in "trace" form). For a planted set `ℋ` and a datum, put `𝓩₁ = ℋ ∪ {T}` and
`𝓩₂ = 𝓢 ∪ ℋ ∪ {T'}`; then `𝓠 = 𝓢 ∩ 𝓩₁` and `𝓡' = 𝓢' ∩ 𝓩₂` are the sets of Claim 1. Either
(A) `v^j(𝓠) + v^{j'}(𝓡')` is large (and then WS1 applied to `𝓠` and to `𝓡'`, grouped by the traces
`𝓢 ∩ 𝓩₁ ⊆ 𝓩₁`, `𝓢' ∩ 𝓩₂ ⊆ 𝓩₂`, gives the bound; `ws1_trace`, `classA_sum`), or the same with the
roles of `(𝓢, T)` and `(𝓢', T')` exchanged (this replaces the paper's order `⪯_ℋ`), or
(B) `ℋ = ∅`, `j = j'` and `𝓢 ∖ {T} = 𝓢' ∖ {T'}` (WS2).
-/

@[expose] public section

namespace KSSS.Sec7

open Finset KSSS.Weight

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}
variable {y z : ℝ}

/-- The multiset `𝔎^{(3)}_{T,T'}` of Lemma 7.2(3): data `(T*, (𝓢, 𝓢'))`. -/
def K3 (U : ℕ → Finset V) (k g : ℕ) (𝔉 : ℕ → Finset (Finset (Finset V))) (T T' : Finset V)
    (𝓚 : Finset (Finset V)) : ℕ :=
  ∑ j ∈ Icc 4 g, ∑ j' ∈ Icc 4 g, (((univ : Finset (Finset V)) ×ˢ (𝔉 j ×ˢ 𝔉 j')).filter (fun d =>
    (d.1.card = 3 ∧ d.1 ≠ T ∧ d.1 ≠ T' ∧ d.1 ⊆ U k ∧ d.2.1 ≠ d.2.2 ∧
      ({T, T', d.1} : Finset (Finset V)) ∩ d.2.1 = {T, d.1} ∧
      ({T, T', d.1} : Finset (Finset V)) ∩ d.2.2 = {T', d.1}) ∧
    (d.2.1 ∪ d.2.2) \ {T, T', d.1} = 𝓚)).card

omit [Fintype V] in
theorem vj_ge2 {j : ℕ} {X : Finset (Finset V)} : X.card + 2 ≤ vj j X := by
  unfold vj; split_ifs <;> omega

omit [Fintype V] in
theorem vj_ge3 {j : ℕ} {X : Finset (Finset V)} (h1 : X.card ≠ 1) (h2 : X.card + 2 ≠ j) :
    X.card + 3 ≤ vj j X := by
  unfold vj; rw [if_neg (by tauto)]

omit [Fintype V] in
theorem inter3 {T T' t : Finset V} {S : Finset (Finset V)}
    (h : ({T, T', t} : Finset (Finset V)) ∩ S = {T, t}) :
    T ∈ S ∧ t ∈ S ∧ (T' ∈ S → T' = T ∨ T' = t) := by
  have hT : T ∈ ({T, T', t} : Finset (Finset V)) ∩ S := by rw [h]; exact mem_insert_self _ _
  have ht : t ∈ ({T, T', t} : Finset (Finset V)) ∩ S := by
    rw [h]; exact mem_insert_of_mem (mem_singleton_self _)
  refine ⟨(mem_inter.1 hT).2, (mem_inter.1 ht).2, fun hT' => ?_⟩
  have : T' ∈ ({T, T', t} : Finset (Finset V)) ∩ S :=
    mem_inter.2 ⟨mem_insert_of_mem (mem_insert_self _ _), hT'⟩
  rw [h] at this
  rcases mem_insert.1 this with h1 | h1
  · exact Or.inl h1
  · exact Or.inr (mem_singleton.1 h1)

/-! ### WS1 grouped by traces -/

/-- `Σ_{𝓢 : 𝓢 ∩ 𝓩 ≠ ∅} Π_{𝓢∖𝓩} nλ · n^{v^j(𝓢 ∩ 𝓩)} ≤ 2^{|𝓩|} (j+1)^k z n^j`. -/
theorem ws1_trace (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {j : ℕ}
    {𝔉 : Finset (Finset (Finset V))} (h : IsWellSpread U k j y z 𝔉) (hz : 0 ≤ z)
    (Z : Finset (Finset V)) :
    ∑ S ∈ 𝔉.filter (fun S => (S ∩ Z).Nonempty),
      (∏ x ∈ S \ Z, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j (S ∩ Z) ≤
      2 ^ Z.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) := by
  rw [← sum_fiberwise_of_maps_to (g := fun S => S ∩ Z) (t := Z.powerset)
    (fun S _ => mem_powerset.2 inter_subset_right)]
  calc ∑ B ∈ Z.powerset, ∑ S ∈ (𝔉.filter (fun S => (S ∩ Z).Nonempty)).filter
        (fun S => S ∩ Z = B),
        (∏ x ∈ S \ Z, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j (S ∩ Z)
      ≤ ∑ _B ∈ Z.powerset, ((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j := by
        refine sum_le_sum fun B _ => ?_
        rcases B.eq_empty_or_nonempty with rfl | hB
        · refine (sum_eq_zero fun S hS => ?_).trans_le (by positivity)
          exfalso
          obtain ⟨h1, h2⟩ := mem_filter.1 hS
          have h3 := (mem_filter.1 h1).2
          rw [h2] at h3
          exact not_nonempty_empty h3
        · have hsub : (𝔉.filter (fun S => (S ∩ Z).Nonempty)).filter (fun S => S ∩ Z = B) ⊆
              𝔉.filter (fun S => B ⊆ S) := by
            intro S hS
            obtain ⟨h1, h2⟩ := mem_filter.1 hS
            refine mem_filter.2 ⟨(mem_filter.1 h1).1, ?_⟩
            rw [← h2]; exact inter_subset_left
          have hle : ∑ S ∈ (𝔉.filter (fun S => (S ∩ Z).Nonempty)).filter (fun S => S ∩ Z = B),
              (∏ x ∈ S \ Z, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j (S ∩ Z) ≤
              ∑ S ∈ 𝔉.filter (fun S => B ⊆ S),
                (∏ x ∈ S \ B, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ vj j B := by
            refine le_trans (le_of_eq (sum_congr rfl fun S hS => ?_))
              (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => ?_)
            · obtain ⟨-, h2⟩ := mem_filter.1 hS
              have hSB : S \ Z = S \ B := by
                rw [← h2]; ext x; simp only [mem_sdiff, mem_inter]; tauto
              rw [hSB, h2]
            · exact mul_nonneg (prod_nlam_nonneg hU hn _) (by positivity)
          refine hle.trans ?_
          rw [← sum_mul]
          exact ws1_sum hU hn h hz hB
    _ = 2 ^ Z.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) := by
        rw [sum_const, card_powerset, nsmul_eq_mul]; push_cast; ring

/-- Fibers over the second component, of size at most `m`. -/
theorem sum_fiber_snd {α β : Type*} [DecidableEq α] [DecidableEq β] (D : Finset (α × β))
    (σ : β → Finset α) (m : ℕ) (hσ : ∀ d ∈ D, (σ d.2).card ≤ m ∧ d.1 ∈ σ d.2) (G : β → ℝ)
    (hG : ∀ b, 0 ≤ G b) : ∑ d ∈ D, G d.2 ≤ m * ∑ b ∈ D.image Prod.snd, G b := by
  rw [← sum_fiberwise_of_maps_to (fun d hd => mem_image_of_mem Prod.snd hd), mul_sum]
  refine sum_le_sum fun b hb => ?_
  obtain ⟨d0, hd0, hd0b⟩ := mem_image.1 hb
  rw [sum_congr rfl fun d hd => by rw [(mem_filter.1 hd).2], sum_const, nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (hG b)
  have hinj : Set.InjOn Prod.fst (D.filter (fun d => d.2 = b) : Set (α × β)) := by
    intro d hd d' hd' h
    exact Prod.ext h ((mem_filter.1 hd).2.trans (mem_filter.1 hd').2.symm)
  have h1 := card_le_card_of_injOn Prod.fst (s := D.filter (fun d => d.2 = b)) (t := σ b)
    (fun d hd => by
      have hd' := mem_filter.1 hd
      rw [← hd'.2]; exact (hσ d hd'.1).2) hinj
  have h2 : (σ b).card ≤ m := hd0b ▸ (hσ d0 hd0).1
  exact_mod_cast h1.trans h2

/-! ### One datum -/

/-- The weight of one datum: if `(𝓟₁ ∖ {t}) ∪ 𝓟₂ ⊆ 𝓕` (disjoint, `t ∈ 𝓟₁` inside `U_k`) and
`N + 1 ≤ |𝓟₁| + |𝓟₂| + v₁ + v₂`, then `Π_𝓕 π · n^N ≤ w^M (Π_{𝓟₁} nλ n^{v₁})(Π_{𝓟₂} nλ n^{v₂})`. -/
theorem datum_bound (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w)
    {F P1 P2 : Finset (Finset V)} {t : Finset V} (hsub : P1.erase t ∪ P2 ⊆ F)
    (hdis : Disjoint P1 P2) (ht : t ∈ P1) (htU : t ⊆ U k) {N M v1 v2 : ℕ} (hF : F.card ≤ M)
    (hN : N + 1 ≤ P1.card + P2.card + v1 + v2) :
    (∏ x ∈ F, piLev U k w x) * ((U k).card : ℝ) ^ N ≤
      w ^ M * ((∏ x ∈ P1, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ v1) *
        ((∏ x ∈ P2, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ v2) := by
  have hn1 : (1 : ℝ) ≤ (U k).card := by exact_mod_cast hn
  have hw0 : (0 : ℝ) ≤ w := by linarith
  have hdis' : Disjoint (P1.erase t) P2 := disjoint_of_subset_left (erase_subset _ _) hdis
  have hcF : P1.card - 1 + P2.card ≤ F.card := by
    have := card_le_card hsub
    rw [card_union_of_disjoint hdis', card_erase_of_mem ht] at this
    exact this
  have hP1 : 1 ≤ P1.card := card_pos.2 ⟨t, ht⟩
  have hNle : N ≤ F.card + (v1 + v2) := by omega
  have h1 : ((U k).card : ℝ) ^ N ≤ ((U k).card : ℝ) ^ F.card * ((U k).card : ℝ) ^ (v1 + v2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hn1 hNle
  have hπ0 : 0 ≤ ∏ x ∈ F, piLev U k w x := prod_piLev_nonneg hw0 F
  have h2 : ∏ x ∈ F, ((U k).card : ℝ) * lam U k x ≤
      ∏ x ∈ P1.erase t ∪ P2, ((U k).card : ℝ) * lam U k x := by
    rw [← prod_sdiff hsub]
    have := prod_nlam_le_one hU hn (F \ (P1.erase t ∪ P2))
    have h0 := prod_nlam_nonneg hU hn (P1.erase t ∪ P2)
    nlinarith
  have h3 : ∏ x ∈ P1.erase t ∪ P2, ((U k).card : ℝ) * lam U k x =
      (∏ x ∈ P1, ((U k).card : ℝ) * lam U k x) * ∏ x ∈ P2, ((U k).card : ℝ) * lam U k x := by
    rw [prod_union hdis', ← mul_prod_erase P1 _ ht, nlam_eq_one hn htU, one_mul]
  have hwM : w ^ F.card ≤ w ^ M := pow_le_pow_right₀ hw hF
  calc (∏ x ∈ F, piLev U k w x) * ((U k).card : ℝ) ^ N
      ≤ (∏ x ∈ F, piLev U k w x) * (((U k).card : ℝ) ^ F.card *
          ((U k).card : ℝ) ^ (v1 + v2)) := mul_le_mul_of_nonneg_left h1 hπ0
    _ = (w ^ F.card * ∏ x ∈ F, ((U k).card : ℝ) * lam U k x) * ((U k).card : ℝ) ^ (v1 + v2) := by
        rw [← prod_piLev_mul]; ring
    _ ≤ (w ^ M * ∏ x ∈ P1.erase t ∪ P2, ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ (v1 + v2) := by
        gcongr
        exact prod_nlam_nonneg hU hn F
    _ = _ := by rw [h3, pow_add]; ring

/-! ### The class (A) -/

/-- The data of class (A): `Σ_d Π_{𝓕_d} π · n^{j+j'} ≤ w^M j 2^{|𝓩₁|} 2^{c} (j+1)^k (j'+1)^k z² n^{j+j'}`. -/
theorem classA_sum (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {w : ℝ} (hw : 1 ≤ w) (hz : 0 ≤ z)
    {j j' : ℕ} {y' : ℝ} {𝔉 𝔉' : Finset (Finset (Finset V))}
    (h : IsWellSpread U k j y z 𝔉) (h' : IsWellSpread U k j' y' z 𝔉') {M : ℕ}
    (D : Finset (Finset V × (Finset (Finset V) × Finset (Finset V))))
    (σ1 σ2 : Finset (Finset V) × Finset (Finset V) → Finset (Finset V))
    (hσ : ∀ b b', σ1 b = σ1 b' → σ2 b = σ2 b' → b = b')
    (F : Finset V × (Finset (Finset V) × Finset (Finset V)) → Finset (Finset V))
    (Z1 : Finset (Finset V)) (Z2 : Finset (Finset V) → Finset (Finset V)) (cZ : ℕ)
    (hD : ∀ d ∈ D, σ1 d.2 ∈ 𝔉 ∧ σ2 d.2 ∈ 𝔉' ∧ d.1 ∈ σ1 d.2 ∧ (σ1 d.2 ∩ Z1).Nonempty ∧
      (σ2 d.2 ∩ Z2 (σ1 d.2)).Nonempty ∧ (Z2 (σ1 d.2)).card ≤ cZ ∧
      (∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ (j + j') ≤
        w ^ M * ((∏ x ∈ σ1 d.2 \ Z1, ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ vj j (σ1 d.2 ∩ Z1)) *
        ((∏ x ∈ σ2 d.2 \ Z2 (σ1 d.2), ((U k).card : ℝ) * lam U k x) *
          ((U k).card : ℝ) ^ vj j' (σ2 d.2 ∩ Z2 (σ1 d.2)))) :
    (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ (j + j') ≤
      w ^ M * j * (2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j)) *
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
  have hC1 : 0 ≤ 2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j) := by positivity
  have hC2 : 0 ≤ 2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j') := by positivity
  -- step 1: one datum
  have h1 : (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ (j + j') ≤
      ∑ d ∈ D, w ^ M * (X (σ1 d.2) * Y (σ1 d.2) (σ2 d.2)) := by
    rw [sum_mul]
    refine sum_le_sum fun d hd => ((hD d hd).2.2.2.2.2.2).trans (le_of_eq ?_)
    rw [hX, hY]; ring
  -- step 2: at most `j` triangles `T*`
  have h2 := sum_fiber_snd D σ1 j (fun d hd => ⟨by
      have := (h.1 _ (hD d hd).1).1; omega, (hD d hd).2.2.1⟩)
    (fun b => w ^ M * (X (σ1 b) * Y (σ1 b) (σ2 b)))
    (fun b => mul_nonneg (pow_nonneg hw0 _) (mul_nonneg (hX0 _) (hY0 _ _)))
  -- step 3: the pairs `(𝓢, 𝓢')`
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
      have hcZ : (Z2 S).card ≤ cZ := hb0S ▸ (hD d0 hd0).2.2.2.2.2.1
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
        obtain ⟨-, h2', -, -, h5, -⟩ := hD d hd'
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
            exact mem_filter.2 ⟨(hD d hd').1, (hD d hd').2.2.2.1⟩
          refine (sum_le_sum_of_subset_of_nonneg hsub fun S _ _ => hX0 S).trans ?_
          simp only [hX]
          exact ws1_trace hU hn h hz Z1
  calc (∑ d ∈ D, ∏ x ∈ F d, piLev U k w x) * ((U k).card : ℝ) ^ (j + j')
      ≤ ∑ d ∈ D, w ^ M * (X (σ1 d.2) * Y (σ1 d.2) (σ2 d.2)) := h1
    _ ≤ j * ∑ b ∈ Bs, w ^ M * (X (σ1 b) * Y (σ1 b) (σ2 b)) := h2
    _ = j * w ^ M * ∑ b ∈ Bs, X (σ1 b) * Y (σ1 b) (σ2 b) := by rw [← mul_sum]; ring
    _ ≤ j * w ^ M * ((2 ^ Z1.card * (((j : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j)) *
          (2 ^ cZ * (((j' : ℝ) + 1) ^ k * z * ((U k).card : ℝ) ^ j'))) :=
        mul_le_mul_of_nonneg_left h3 (by positivity)
    _ = _ := by ring

/-! ### The inclusions -/

omit [Fintype V] in
theorem incl_A {S S' H : Finset (Finset V)} {T T' t : Finset V} (hTS : T ∈ S) (htS : t ∈ S)
    (hT'S : T' ∈ S → T' = T ∨ T' = t) (ht' : t ≠ T') :
    (S \ insert T H).erase t ∪ (S' \ (S ∪ insert T' H)) ⊆ ((S ∪ S') \ {T, T', t}) \ H := by
  intro x hx
  simp only [mem_union, mem_erase, mem_sdiff, mem_insert, mem_singleton] at hx ⊢
  rcases hx with ⟨hxt, hxS, hxTH⟩ | ⟨hxS', hxSTH⟩
  · refine ⟨⟨Or.inl hxS, ?_⟩, fun hH => hxTH (Or.inr hH)⟩
    rintro (h1 | h1 | h1)
    · exact hxTH (Or.inl h1)
    · subst h1
      rcases hT'S hxS with h2 | h2
      · exact hxTH (Or.inl h2)
      · exact hxt h2
    · exact hxt h1
  · refine ⟨⟨Or.inr hxS', ?_⟩, fun hH => hxSTH (Or.inr (Or.inr hH))⟩
    rintro (h1 | h1 | h1)
    · exact hxSTH (Or.inl (h1 ▸ hTS))
    · exact hxSTH (Or.inr (Or.inl h1))
    · exact hxSTH (Or.inl (h1 ▸ htS))

omit [Fintype V] in
theorem incl_B {S S' : Finset (Finset V)} {T T' t : Finset V}
    (hT'S : T' ∈ S → T' = T ∨ T' = t) (ht' : t ≠ T') :
    (S \ {T}).erase t ∪ ∅ ⊆ ((S ∪ S') \ {T, T', t}) \ ∅ := by
  intro x hx
  simp only [union_empty, sdiff_empty, mem_erase, mem_sdiff, mem_singleton, mem_union,
    mem_insert] at hx ⊢
  obtain ⟨hxt, hxS, hxT⟩ := hx
  refine ⟨Or.inl hxS, ?_⟩
  rintro (h1 | h1 | h1)
  · exact hxT h1
  · subst h1
    rcases hT'S hxS with h2 | h2
    · exact hxT h2
    · exact hxt h2
  · exact hxt h1

end KSSS.Sec7
