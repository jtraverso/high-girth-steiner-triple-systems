/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec10InitB

/-!
# §10: the initial sparsification, IG3 (iteration-typicality)

* `VortexOK`: the vortex `U₀ ⊇ ⋯ ⊇ U_ℓ = X` with `X₀ ∩ U₁ = ∅`, `|U₁| ≥ N^{1/2}`, `|U_i| ≥ N^ζ`;
* `no_edge_in`, `ext_avail`: no edge of `H` lies inside `U₁`, and the triangles `eu` with `e ⊆ U_i`,
  `e ⊄ U_{i+1}`, `u ∈ U_1` are available at the start (conditions of the general forms of Prop. 8.10(1), (2));
* **`init_typ`**: the union bound over the vertices, the edge sets `Q` with `|V(Q)| ≤ 4` and the sets `U_i`.
-/

@[expose] public section

namespace KSSS.Sec10

open Finset Pseudorandom KSSS KSSS.P810 KSSS.Process KSSS.Sec9 KSSS.Regime KSSS.Traj

variable {V : Type} [Fintype V] [DecidableEq V] {𝓑 EH : Finset (Finset V)}

/-- The vortex over the planted absorber. -/
structure VortexOK (U : ℕ → Finset V) (ℓ : ℕ) (X₀ : Finset V) (ζ : ℝ) : Prop where
  vortex : IsVortex U ℓ
  pos : 1 ≤ ℓ
  disj : Disjoint X₀ (U 1)
  one : (Fintype.card V : ℝ) ^ ((1 : ℝ) / 2) ≤ (U 1).card
  size : ∀ i ≤ ℓ, (Fintype.card V : ℝ) ^ ζ ≤ (U i).card

omit [DecidableEq V] in
theorem vortex_anti {U : ℕ → Finset V} {ℓ : ℕ} (h : IsVortex U ℓ) {i i' : ℕ} (hi : i ≤ i')
    (hi' : i' ≤ ℓ) : U i' ⊆ U i := by
  induction i', hi using Nat.le_induction with
  | base => exact subset_rfl
  | succ j hj ih => exact (h.2 j (by omega)).trans (ih (by omega))

/-- No edge of `H` lies inside `U₁`. -/
theorem no_edge_in {g M ℓ : ℕ} {U : ℕ → Finset V} {X₀ : Finset V} {ζ : ℝ}
    (h : Planted g M 𝓑 EH (U ℓ) X₀) (hU : VortexOK U ℓ X₀ ζ) {e : Finset V} (he : e ⊆ U 1) :
    e ∉ EH := by
  intro heH
  refine h.EH_X e heH fun x hx => ?_
  rcases mem_union.1 (h.EH_sub e heH hx) with h1 | h1
  · exact h1
  · exact absurd (he hx) (disjoint_left.1 hU.disj h1)

/-- The triangles `eu` are available. -/
theorem ext_avail {g M ℓ : ℕ} {U : ℕ → Finset V} {X₀ : Finset V} {ζ : ℝ}
    (h : Planted g M 𝓑 EH (U ℓ) X₀) (hU : VortexOK U ℓ X₀ ζ) {e : Finset V} (he2 : e.card = 2)
    (he : e ⊆ U 1) (heX : ¬ e ⊆ U ℓ) {u : V} (hu : u ∈ U 1) (hue : u ∉ e) :
    insert u e ∈ Aab EH 𝓑 := by
  have hT : insert u e ⊆ U 1 := insert_subset hu he
  refine mem_Aab_of_out h.B_sub (by rw [card_insert_of_notMem hue, he2]) (fun f hf => ?_) ?_
  · obtain ⟨hf1, hf2⟩ := mem_tEdges.1 hf
    exact mem_Gab.2 ⟨hf2, no_edge_in h hU (hf1.trans hT)⟩
  · intro hsub
    refine heX fun x hx => ?_
    rcases mem_union.1 (hsub (mem_insert_of_mem hx)) with h1 | h1
    · exact h1
    · exact absurd (he hx) (disjoint_left.1 hU.disj h1)

omit [DecidableEq V] in
/-- The number of sets of at most six pairs. -/
theorem card_smallQ [DecidableEq V] (hN : 1 ≤ Fintype.card V) :
    ((((univ : Finset V).powersetCard 2).powerset.filter (fun Q => Q.card ≤ 6)).card : ℝ) ≤
      7 * (Fintype.card V : ℝ) ^ 12 := by
  set E := (univ : Finset V).powersetCard 2 with hE
  have h1 : E.powerset.filter (fun Q => Q.card ≤ 6) ⊆ (range 7).biUnion (fun i => E.powersetCard i) := by
    intro Q hQ
    obtain ⟨h2, h3⟩ := mem_filter.1 hQ
    exact mem_biUnion.2 ⟨Q.card, mem_range.2 (by omega), mem_powersetCard.2 ⟨mem_powerset.1 h2, rfl⟩⟩
  have hEc : E.card ≤ Fintype.card V ^ 2 := by
    rw [hE, card_powersetCard, card_univ]; exact Nat.choose_le_pow _ _
  have h2 : ∀ i ∈ range 7, (E.powersetCard i).card ≤ Fintype.card V ^ 12 := by
    intro i hi
    have hi' := mem_range.1 hi
    rw [card_powersetCard]
    calc E.card.choose i ≤ E.card ^ i := Nat.choose_le_pow _ _
      _ ≤ (Fintype.card V ^ 2) ^ i := Nat.pow_le_pow_left hEc _
      _ = Fintype.card V ^ (2 * i) := by rw [pow_mul]
      _ ≤ Fintype.card V ^ 12 := Nat.pow_le_pow_right hN (by omega)
  have h3 := (card_le_card h1).trans (card_biUnion_le.trans (sum_le_card_nsmul _ _ _ h2))
  rw [card_range, smul_eq_mul] at h3
  exact_mod_cast h3

/-- The failure bound of Prop. 8.10(1), (2) for sets of size at least `N^ζ`. -/
noncomputable def DelI (g s : ℕ) (ζ N : ℝ) : ℝ :=
  Real.exp (-(N ^ alI g)) + N ^ 2 * Real.exp (-((N ^ ζ) ^ ((1 : ℝ) / 2))) +
    4 * N ^ 6 * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / ((N ^ ζ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s)

theorem Bq_ge {g : ℕ} (hg : 4 ≤ g) : 24 * Pnib g ≤ Bq g ∧ 0 < Bq g := by
  have h1 := Pnib_ge hg
  have h2 : 1 ≤ aq g := by unfold aq; omega
  have h3 : 24 * Pnib g ≤ Bq g := by unfold Bq; exact Nat.le_mul_of_pos_right _ (by omega)
  exact ⟨h3, by omega⟩

/-- `|W|^{−1/D} ≤ |W|^{−1/B̃}` for `D ≤ B̃`. -/
theorem rpow_D_le {w : ℝ} (hw : 1 ≤ w) {D B : ℕ} (hD : 0 < D) (hDB : D ≤ B) :
    w ^ (-((D : ℕ) : ℝ)⁻¹) ≤ w ^ (-((B : ℕ) : ℝ)⁻¹) := by
  refine Real.rpow_le_rpow_of_exponent_le hw (neg_le_neg ?_)
  have h1 : (0 : ℝ) < D := by exact_mod_cast hD
  exact inv_anti₀ h1 (by exact_mod_cast hDB)

set_option maxHeartbeats 1600000 in
/-- **IG3 for the initial data**: the probability of not being iteration-typical at time `τ`. -/
theorem init_typ {g M ℓ s : ℕ} (hg : 4 ≤ g) {U : ℕ → Finset V} {X₀ : Finset V} {ζ : ℝ} (hζ : 0 < ζ)
    (h : Planted g M 𝓑 EH (U ℓ) X₀) (hs : SizeOK g 𝓑 (U ℓ ∪ X₀)) (hU : VortexOK U ℓ X₀ ζ)
    (hn1 : n8101 g M ζ ≤ Fintype.card V) (hn2 : n8102 g M ζ ≤ Fintype.card V) {τ : ℕ}
    (hp : 0 ≤ pt (Gab EH).card τ)
    (hτ : ∀ i ≤ ℓ, 3 * (τ : ℝ) ≤ (1 - ((U i).card : ℝ) ^ (-((Bq g : ℕ) : ℝ)⁻¹)) * (Gab EH).card) :
    pProb (unifP (Lini g EH) (Aab EH 𝓑).card.factorial) (fun ω =>
        ¬ IterTyp U 0 ℓ (uncov (Gab EH) (ini g EH 𝓑 τ ω)) (ini g EH 𝓑 τ ω).A (pt (Gab EH).card τ)
          (Real.exp (-rho g (Aab EH 𝓑).card (fun j => ((Jab g EH 𝓑 j).card : ℝ)) τ))
          (((Fintype.card V : ℝ) ^ ζ) ^ (-((Bq g : ℕ) : ℝ)⁻¹)) 4) ≤
      16 * ℓ * (Fintype.card V : ℝ) ^ 12 * DelI g s ζ (Fintype.card V) := by
  classical
  obtain ⟨hN1, -, -, -⟩ := N_facts (M := M) hg ((le_max_left _ _).trans hn1)
  have hNn : 1 ≤ Fintype.card V := by exact_mod_cast hN1
  obtain ⟨hB24, hB0⟩ := Bq_ge hg
  have hP4 := Pnib_ge hg
  set N : ℝ := (Fintype.card V : ℝ) with hN
  set E : ℝ := ((Gab EH).card : ℝ) with hE
  set p := pt E τ with hpdef
  set J : ℕ → ℝ := fun j => ((Jab g EH 𝓑 j).card : ℝ) with hJ
  set q := Real.exp (-rho g (Aab EH 𝓑).card J τ) with hq
  set B : ℝ := ((Bq g : ℕ) : ℝ) with hB
  have hBpos : 0 < B := by rw [hB]; exact_mod_cast hB0
  have hNζ : 1 ≤ N ^ ζ := Real.one_le_rpow hN1 hζ.le
  set ξ := (N ^ ζ) ^ (-B⁻¹) with hξ
  have hPM := isPMF_unifP (L := Lini g EH) (Nat.factorial_pos (Aab EH 𝓑).card)
  have hE0 : 0 ≤ E := Nat.cast_nonneg _
  -- the sets `W = U_{i+a}`
  have hWs : ∀ i ≤ ℓ, 1 ≤ ((U i).card : ℝ) := fun i hi => hNζ.trans (hU.size i hi)
  have hWξ : ∀ i ≤ ℓ, ((U i).card : ℝ) ^ (-B⁻¹) ≤ ξ := by
    intro i hi
    exact Real.rpow_le_rpow_of_nonpos (by linarith) (hU.size i hi) (by
      have : 0 < B⁻¹ := by positivity
      linarith)
  have hhalf : ∀ i ≤ 1, N ^ ((1 : ℝ) / 2) ≤ (U i).card := by
    intro i hi
    refine hU.one.trans ?_
    exact_mod_cast card_le_card (vortex_anti hU.vortex hi hU.pos)
  have hD0 : 0 ≤ DelI g s ζ N := by unfold DelI; positivity
  -- the two failure bounds
  have hmon : ∀ i ≤ ℓ, Real.exp (-(((U i).card : ℝ) ^ ((1 : ℝ) / 2))) ≤
      Real.exp (-((N ^ ζ) ^ ((1 : ℝ) / 2))) := fun i hi =>
    Real.exp_le_exp.2 (neg_le_neg (Real.rpow_le_rpow (by linarith) (hU.size i hi) (by norm_num)))
  let S1 : ℕ × ℕ × V → (Fin (Lini g EH) → Fin (Aab EH 𝓑).card.factorial) → Prop := fun x ω =>
    ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - ((U (x.1 + x.2.1)).card : ℝ) ^ (-((24 * Pnib g : ℕ) : ℝ)⁻¹)) * E ∧
      ((U (x.1 + x.2.1)).card : ℝ) ^ (-((8 * Pnib g : ℕ) : ℝ)⁻¹) *
          (pt E t * (U (x.1 + x.2.1)).card) <
        |(((U (x.1 + x.2.1)).filter (fun u => ({x.2.2, u} : Finset V) ∈ uncov (Gab EH)
          (ini g EH 𝓑 t ω))).card : ℝ) - pt E t * (U (x.1 + x.2.1)).card|
  let S2 : ℕ × ℕ × Finset (Finset V) → (Fin (Lini g EH) → Fin (Aab EH 𝓑).card.factorial) → Prop :=
    fun x ω => ∃ t : ℕ, 3 * (t : ℝ) ≤ (1 - ((U (x.1 + x.2.1)).card : ℝ) ^ (-B⁻¹)) * E ∧
      x.2.2 ⊆ uncov (Gab EH) (ini g EH 𝓑 t ω) ∧
      ((U (x.1 + x.2.1)).card : ℝ) ^ (-B⁻¹) * ((U (x.1 + x.2.1)).card *
          phiQ g (vset x.2.2).card x.2.2.card E (Aab EH 𝓑).card J t) <
        |((YQ x.2.2 (U (x.1 + x.2.1)) (ini g EH 𝓑 t ω)).card : ℝ) -
          (U (x.1 + x.2.1)).card * phiQ g (vset x.2.2).card x.2.2.card E (Aab EH 𝓑).card J t|
  let I1 : Finset (ℕ × ℕ × V) := (range ℓ ×ˢ (range 2 ×ˢ univ)).filter (fun x => x.2.2 ∈ U x.1)
  let I2 : Finset (ℕ × ℕ × Finset (Finset V)) := (range ℓ ×ˢ (range 2 ×ˢ
    ((univ : Finset V).powersetCard 2).powerset.filter (fun Q => Q.card ≤ 6))).filter
      (fun x => x.2.2 ⊆ Gab EH ∧ ∀ e ∈ x.2.2, e ⊆ U x.1 ∧ ¬ e ⊆ U (x.1 + 1))
  have hb1 : ∀ x ∈ I1, pProb (unifP (Lini g EH) (Aab EH 𝓑).card.factorial) (S1 x) ≤
      DelI g s ζ N := by
    rintro ⟨i, a, v⟩ hx
    obtain ⟨hx1, hv⟩ := mem_filter.1 hx
    simp only [mem_product, mem_range, mem_univ, and_true] at hx1 hv
    have hia : i + a ≤ ℓ := by omega
    have h1 := prop_8_10_1_gen g hg M hζ V 𝓑 EH (U ℓ ∪ X₀) X₀ h.ab2 h.B_sub h.EH_sub hs.B hs.H hn1
      v (U (i + a)) (by
        rcases Nat.eq_zero_or_pos i with hi | hi
        · exact Or.inl (hhalf _ (by omega))
        · refine Or.inr ⟨fun u hu => no_edge_in h hU ?_, hU.size _ hia⟩
          refine insert_subset (vortex_anti hU.vortex hi (by omega) hv) (singleton_subset_iff.2
            (vortex_anti hU.vortex (by omega) hia hu)))
    refine le_trans h1 ?_
    unfold DelI
    have h2 := mul_le_mul_of_nonneg_left (hmon _ hia) (show (0 : ℝ) ≤ N ^ 2 by positivity)
    have h3 : 0 ≤ 4 * N ^ 6 * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) /
        ((N ^ ζ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s) := by positivity
    have h4 : Real.exp (-(N ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) = Real.exp (-(N ^ alI g)) := rfl
    linarith
  have hb2 : ∀ x ∈ I2, pProb (unifP (Lini g EH) (Aab EH 𝓑).card.factorial) (S2 x) ≤
      DelI g s ζ N := by
    rintro ⟨i, a, Q⟩ hx
    obtain ⟨hx1, hQG, hQe⟩ := mem_filter.1 hx
    simp only [mem_product, mem_range, mem_filter, mem_powerset] at hx1 hQG hQe
    have hia : i + a ≤ ℓ := by omega
    have h1 := prop_8_10_2_gen g hg M hζ V 𝓑 EH (U ℓ ∪ X₀) X₀ h.ab2 h.B_sub h.EH_sub hs.B hs.H hn2
      Q hQG hx1.2.2.2 (U (i + a)) (by
        rcases Nat.eq_zero_or_pos i with hi | hi
        · exact Or.inl (hhalf _ (by omega))
        · have hsub : ∀ i', 1 ≤ i' → i' ≤ ℓ → U i' ⊆ U 1 := fun i' h1 h2 =>
            vortex_anti hU.vortex h1 h2
          refine Or.inr ⟨disjoint_of_subset_left (hsub _ (by omega) hia) hU.disj.symm,
            fun e he => ⟨disjoint_of_subset_left ((hQe e he).1.trans (hsub i hi (by omega)))
              hU.disj.symm, fun u hu hue => ?_⟩, hU.size _ hia⟩
          exact ext_avail h hU (mem_Gab.1 (hQG he)).1 ((hQe e he).1.trans (hsub i hi (by omega)))
            (fun hX => (hQe e he).2 (hX.trans (vortex_anti hU.vortex (by omega) le_rfl)))
            (hsub _ (by omega) hia hu) hue) s
    refine le_trans h1 ?_
    unfold DelI
    have h2 := mul_le_mul_of_nonneg_left (hmon _ hia) (show (0 : ℝ) ≤ N ^ 2 by positivity)
    have h3 : 4 * N ^ 6 * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) /
          (((U (i + a)).card : ℝ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s) ≤
        4 * N ^ 6 * (((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) /
          ((N ^ ζ) ^ ((Bq g : ℕ) : ℝ)⁻¹) ^ s) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact pow_le_pow_left₀ (by positivity)
        (Real.rpow_le_rpow (by linarith) (hU.size _ hia) (by positivity)) _
    have h4 : Real.exp (-(N ^ ((Dalpha g (Pnib g) 1 : ℕ) : ℝ)⁻¹)) = Real.exp (-(N ^ alI g)) := rfl
    linarith
  -- outside the failure events the data are typical
  have hgood : ∀ ω, ¬ IterTyp U 0 ℓ (uncov (Gab EH) (ini g EH 𝓑 τ ω)) (ini g EH 𝓑 τ ω).A p q ξ 4 →
      (∃ x ∈ I1, S1 x ω) ∨ ∃ x ∈ I2, S2 x ω := by
    intro ω hω
    by_contra hcon
    push Not at hcon
    obtain ⟨hc1, hc2⟩ := hcon
    refine hω ⟨?_, ?_⟩
    · intro i _ hi v hv
      have key : ∀ a < 2, |((nbrIn (uncov (Gab EH) (ini g EH 𝓑 τ ω)) v (U (i + a))).card : ℝ) -
          p * (U (i + a)).card| ≤ ξ * (p * (U (i + a)).card) := by
        intro a ha
        have hia : i + a ≤ ℓ := by omega
        have h1 := hc1 (i, a, v) (mem_filter.2 ⟨by simp [hi, ha], hv⟩)
        simp only [S1, not_exists, not_and, not_lt] at h1
        have h24 := rpow_D_le (hWs _ hia) (by omega : 0 < 24 * Pnib g) hB24
        have h8 := rpow_D_le (hWs _ hia) (by omega : 0 < 8 * Pnib g)
          (by omega : 8 * Pnib g ≤ Bq g)
        refine (h1 τ ((hτ _ hia).trans (mul_le_mul_of_nonneg_right (by linarith) hE0))).trans ?_
        exact mul_le_mul_of_nonneg_right (h8.trans (hWξ _ hia)) (mul_nonneg hp (Nat.cast_nonneg _))
      exact ⟨key 0 (by norm_num), key 1 (by norm_num)⟩
    · intro i _ hi i' hi' Q hQ hQ4
      obtain ⟨a, ha, rfl⟩ : ∃ a < 2, i' = i + a := by
        simp only [mem_insert, mem_singleton] at hi'
        rcases hi' with rfl | rfl
        · exact ⟨0, by norm_num, rfl⟩
        · exact ⟨1, by norm_num, rfl⟩
      have hia : i + a ≤ ℓ := by omega
      have hQu : Q ⊆ uncov (Gab EH) (ini g EH 𝓑 τ ω) := hQ.trans (filter_subset _ _)
      have hQG : Q ⊆ Gab EH := hQu.trans sdiff_subset
      have hQ2 : ∀ e ∈ Q, e.card = 2 := fun e he => (mem_Gab.1 (hQG he)).1
      have hQ6 : Q.card ≤ 6 := by
        have h1 : Q ⊆ (vset Q).powersetCard 2 := fun e he =>
          mem_powersetCard.2 ⟨subset_vset he, hQ2 e he⟩
        have h2 := card_le_card h1
        rw [card_powersetCard] at h2
        have h3 : (vset Q).card.choose 2 ≤ Nat.choose 4 2 := Nat.choose_le_choose 2 hQ4
        have h4 : Nat.choose 4 2 = 6 := rfl
        omega
      have h1 := hc2 (i, a, Q) (mem_filter.2 ⟨by
        simp only [mem_product, mem_range, mem_filter, mem_powerset]
        exact ⟨hi, ha, fun e he => mem_powersetCard.2 ⟨subset_univ _, hQ2 e he⟩, hQ6⟩,
        hQG, fun e he => (mem_filter.1 (hQ he)).2⟩)
      simp only [S2, not_exists, not_and, not_lt] at h1
      have h2 := h1 τ (hτ _ hia) hQu
      have hφ : phiQ g (vset Q).card Q.card E (Aab EH 𝓑).card J τ =
          p ^ (vset Q).card * q ^ Q.card := by
        unfold phiQ
        rw [hq, ← Real.exp_nat_mul]
        congr 2; ring
      rw [hφ, mul_comm ((U (i + a)).card : ℝ) (p ^ (vset Q).card * q ^ Q.card)] at h2
      have hYE : extIn (ini g EH 𝓑 τ ω).A Q (U (i + a)) = YQ Q (U (i + a)) (ini g EH 𝓑 τ ω) := by
        ext u
        simp only [extIn, mem_filter, mem_YQ]
      rw [hYE]
      refine h2.trans (mul_le_mul_of_nonneg_right (hWξ _ hia) ?_)
      have : 0 ≤ q := (Real.exp_pos _).le
      positivity
  refine (pProb_mono hPM hgood).trans ((pProb_or_le hPM _ _).trans ?_)
  have hs1 := (pProb_exists_le hPM I1 S1).trans (sum_le_card_nsmul _ _ _ hb1)
  have hs2 := (pProb_exists_le hPM I2 S2).trans (sum_le_card_nsmul _ _ _ hb2)
  rw [nsmul_eq_mul] at hs1 hs2
  have hc1 : (I1.card : ℝ) ≤ 2 * ℓ * N ^ 12 := by
    have h1 : I1.card ≤ ℓ * (2 * Fintype.card V) := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product, card_range, card_range, card_univ]
    have h2 : (I1.card : ℝ) ≤ ℓ * (2 * N) := by rw [hN]; exact_mod_cast h1
    have h3 : N ≤ N ^ 12 := le_self_pow₀ hN1 (by norm_num)
    have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    calc (I1.card : ℝ) ≤ ℓ * (2 * N) := h2
      _ ≤ ℓ * (2 * N ^ 12) := by gcongr
      _ = _ := by ring
  have hc2 : (I2.card : ℝ) ≤ 14 * ℓ * N ^ 12 := by
    have h1 : I2.card ≤ ℓ * (2 * (((univ : Finset V).powersetCard 2).powerset.filter
        (fun Q => Q.card ≤ 6)).card) := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_product, card_range, card_range]
    have h2 : (I2.card : ℝ) ≤ ℓ * (2 * (((univ : Finset V).powersetCard 2).powerset.filter
        (fun Q => Q.card ≤ 6)).card) := by exact_mod_cast h1
    have h3 := card_smallQ (V := V) hNn
    have h4 : (0 : ℝ) ≤ ℓ := Nat.cast_nonneg _
    calc (I2.card : ℝ) ≤ _ := h2
      _ ≤ ℓ * (2 * (7 * N ^ 12)) := by gcongr
      _ = _ := by ring
  have h1 := mul_le_mul_of_nonneg_right hc1 hD0
  have h2 := mul_le_mul_of_nonneg_right hc2 hD0
  have h3 : 2 * ℓ * N ^ 12 * DelI g s ζ N + 14 * ℓ * N ^ 12 * DelI g s ζ N =
      16 * ℓ * N ^ 12 * DelI g s ζ N := by ring
  linarith

end KSSS.Sec10
