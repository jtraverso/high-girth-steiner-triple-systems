/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QCrude
public import KSSS.Prop810Ext1

/-!
# Prop. 8.10(2): the data, the initial count and the arithmetic

* `three_A_ge`: `(N − 2 − |V(H)|)|E| ≤ 3|𝒜|` (degrees of the edges of `G`);
* `insert_mem_Aab`, `U_sdiff_YQ0_sub`, `U_sdiff_YQ0_sub'`: initially the vertices of `U` missing
  from `Y_Q` lie in `V(H) ∪ V(Q)` (case (i)) or in `V(Q)` (case (ii));
* `cQ_mono`, the constants `Kq`, `aq`, `Kt`, `Kz`, `Wk`, `W8102`;
* the arithmetic in plain variables: `cb_sb2_arith` (the constants of Freedman), `expo2_arith`
  (the Freedman exponent is at least `|U|^{1/2}`), `ov2_arith` (the overlap hypothesis of
  `ext2_whp`), `rel2_arith` (the final relative error).
-/

@[expose] public section

namespace KSSS.P810

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-! ### The data -/

section Data

variable {V : Type*} [Fintype V] [DecidableEq V] {EH 𝓑 : Finset (Finset V)} {VH : Finset V}

/-- `(N − 2 − |V(H)|)|E(G)| ≤ 3|𝒜|`. -/
theorem three_A_ge (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH) :
    ((Fintype.card V : ℝ) - 2 - VH.card) * (Gab EH).card ≤ 3 * ((Aab EH 𝓑).card : ℝ) := by
  have hE2 : ∀ e ∈ Gab EH, e.card = 2 := fun e he => (mem_Gab.1 he).1
  have hAt : ∀ T ∈ Aab EH 𝓑, T.card = 3 ∧ tEdges T ⊆ Gab EH :=
    fun T hT => ⟨(mem_Aab.1 hT).1, (mem_Aab.1 hT).2.1⟩
  have hs := sum_deg_edge (Gab EH) (Aab EH 𝓑) hE2 hAt
  have hs' : ∑ e ∈ Gab EH, ((((Aab EH 𝓑).filter (fun T => e ⊆ T)).card : ℕ) : ℝ) =
      3 * ((Aab EH 𝓑).card : ℝ) := by exact_mod_cast hs
  rw [← hs']
  have h1 : ∑ _e ∈ Gab EH, ((Fintype.card V : ℝ) - 2 - VH.card) ≤
      ∑ e ∈ Gab EH, ((((Aab EH 𝓑).filter (fun T => e ⊆ T)).card : ℕ) : ℝ) := by
    refine sum_le_sum fun e he => ?_
    have := deg_edge_lower (𝓑 := 𝓑) hB hEH he
    have : (Fintype.card V : ℝ) ≤ (((Aab EH 𝓑).filter (fun T => e ⊆ T)).card : ℝ) + 2 + VH.card := by
      exact_mod_cast this
    linarith
  rw [sum_const, nsmul_eq_mul] at h1
  linarith

/-- A triangle `eu` with `e ∈ E(G)`, `u ∉ e`, and `u ∉ V(H)` or `e ∩ V(H) = ∅` is available. -/
theorem insert_mem_Aab (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH) {e : Finset V} {u : V}
    (he : e ∈ Gab EH) (hue : u ∉ e) (hout : u ∉ VH ∨ Disjoint e VH) : insert u e ∈ Aab EH 𝓑 := by
  obtain ⟨he2, heH⟩ := mem_Gab.1 he
  -- a vertex of `eu` outside `V(H)`, other than... any vertex of `f ∋ u`
  have hkey : ∀ f : Finset V, f ⊆ insert u e → f.card = 2 → u ∈ f → ∃ y ∈ f, y ∉ VH := by
    intro f hf hf2 huf
    rcases hout with h | h
    · exact ⟨u, huf, h⟩
    · obtain ⟨y, hyf, hyu⟩ : ∃ y ∈ f, y ≠ u := by
        by_contra hc
        push_neg at hc
        have : f ⊆ {u} := fun y hy => mem_singleton.2 (hc y hy)
        have := card_le_card this
        rw [card_singleton] at this
        omega
      have hye : y ∈ e := by
        rcases mem_insert.1 (hf hyf) with h' | h'
        · exact absurd h' hyu
        · exact h'
      exact ⟨y, hyf, disjoint_left.1 h hye⟩
  refine mem_Aab_of_out hB (card_insert_edge he2 hue) (fun f hf => ?_) (fun hsub => ?_)
  · obtain ⟨hfs, hf2⟩ := mem_tEdges.1 hf
    refine mem_Gab.2 ⟨hf2, fun hfH => ?_⟩
    by_cases huf : u ∈ f
    · obtain ⟨y, hyf, hyV⟩ := hkey f hfs hf2 huf
      exact hyV (hEH f hfH hyf)
    · have hfe : f ⊆ e := fun y hy => by
        rcases mem_insert.1 (hfs hy) with h | h
        · exact absurd (h ▸ hy) huf
        · exact h
      have : f = e := eq_of_subset_of_card_le hfe (by rw [he2, hf2])
      exact heH (this ▸ hfH)
  · obtain ⟨x, hx⟩ := card_pos.1 (show 0 < e.card by omega)
    obtain ⟨y, hyf, hyV⟩ := hkey {u, x} (insert_subset (mem_insert_self _ _)
      (singleton_subset_iff.2 (mem_insert_of_mem hx))) (card_pair (fun h => hue (h ▸ hx)))
      (mem_insert_self _ _)
    rcases mem_insert.1 hyf with h | h
    · exact hyV (hsub (h ▸ mem_insert_self u e))
    · rw [mem_singleton] at h
      exact hyV (hsub (h ▸ mem_insert_of_mem hx))

theorem card_vset_le (Q : Finset (Finset V)) (hQ2 : ∀ e ∈ Q, e.card = 2) :
    (vset Q).card ≤ 2 * Q.card := by
  unfold vset
  calc (Q.biUnion id).card ≤ ∑ e ∈ Q, (id e).card := card_biUnion_le
    _ = ∑ _e ∈ Q, 2 := sum_congr rfl fun e he => hQ2 e he
    _ = 2 * Q.card := by rw [sum_const, smul_eq_mul, mul_comm]

/-- Case (i): initially the missing vertices lie in `V(H) ∪ V(Q)`. -/
theorem U_sdiff_YQ0_sub (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    {Q : Finset (Finset V)} (hQ : Q ⊆ Gab EH) (U : Finset V) :
    U \ YQ Q U ⟨∅, Aab EH 𝓑⟩ ⊆ VH ∪ vset Q := by
  intro u hu
  obtain ⟨huU, huY⟩ := mem_sdiff.1 hu
  by_contra hc
  rw [mem_union, not_or] at hc
  refine huY (mem_YQ.2 ⟨huU, fun e he => insert_mem_Aab hB hEH (hQ he) (fun hue => hc.2 ?_)
    (Or.inl hc.1)⟩)
  exact mem_biUnion.2 ⟨e, he, hue⟩

/-- Case (ii): if no edge of `Q` meets `V(H)`, initially the missing vertices lie in `V(Q)`. -/
theorem U_sdiff_YQ0_sub' (hB : ∀ K ∈ 𝓑, K ⊆ VH) (hEH : ∀ f ∈ EH, f ⊆ VH)
    {Q : Finset (Finset V)} (hQ : Q ⊆ Gab EH) (hQH : ∀ e ∈ Q, Disjoint e VH) (U : Finset V) :
    U \ YQ Q U ⟨∅, Aab EH 𝓑⟩ ⊆ vset Q := by
  intro u hu
  obtain ⟨huU, huY⟩ := mem_sdiff.1 hu
  by_contra hc
  refine huY (mem_YQ.2 ⟨huU, fun e he => insert_mem_Aab hB hEH (hQ he) (fun hue => hc ?_)
    (Or.inr (hQH e he))⟩)
  exact mem_biUnion.2 ⟨e, he, hue⟩

/-- If all triangles `eu`, `e ∈ Q`, `u ∈ U ∖ e`, are available at the start, initially the missing
vertices lie in `V(Q)`. -/
theorem U_sdiff_YQ0_subA {A0 Q : Finset (Finset V)} {U : Finset V}
    (hQ : ∀ e ∈ Q, ∀ u ∈ U, u ∉ e → insert u e ∈ A0) : U \ YQ Q U ⟨∅, A0⟩ ⊆ vset Q := by
  intro u hu
  obtain ⟨huU, huY⟩ := mem_sdiff.1 hu
  by_contra hc
  exact huY (mem_YQ.2 ⟨huU, fun e he => hQ e he u huU fun hue =>
    hc (mem_biUnion.2 ⟨e, he, hue⟩)⟩)

theorem card_U_sub_YQ0 {Q : Finset (Finset V)} (U : Finset V) (S : PState V) :
    (U.card : ℝ) - (YQ Q U S).card = (U \ YQ Q U S).card := by
  have hs : YQ Q U S ⊆ U := fun u hu => (mem_YQ.1 hu).1
  rw [card_sdiff_of_subset hs, Nat.cast_sub (card_le_card hs)]

end Data

/-! ### Constants -/

theorem cQ_mono {g m q m' q' : ℕ} {C : ℝ} (hC : 0 ≤ C) (hm : m ≤ m') (hq : q ≤ q') :
    cQ g m q C ≤ cQ g m' q' C := by
  unfold cQ
  have hm' : (m : ℝ) ≤ m' := by exact_mod_cast hm
  have hq' : (q : ℝ) ≤ q' := by exact_mod_cast hq
  have h1 : (0 : ℝ) ≤ (g : ℝ) ^ 3 * C := by positivity
  have h2 : (0 : ℝ) ≤ (g : ℝ) ^ 4 * C := by positivity
  have h3 : 3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C + 1 ≤
      3 * (m' : ℝ) + 6 * q' + q' * (g : ℝ) ^ 3 * C + q' * (g : ℝ) ^ 4 * C + 1 := by
    have := mul_le_mul_of_nonneg_right hq' h1
    have := mul_le_mul_of_nonneg_right hq' h2
    nlinarith
  have h0 : 0 ≤ 3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C + 1 := by
    positivity
  have := pow_le_pow_left₀ h0 h3 2
  have := mul_le_mul_of_nonneg_right hq' h2
  nlinarith

/-- `K` of Prop. 8.10(2) (`20 c_Q ≤ K` for `|V(Q)| ≤ 12`, `|Q| ≤ 6`). -/
noncomputable def Kq (g : ℕ) : ℕ := ⌈20 * cQ g 12 6 (Cg g)⌉₊

/-- The exponent `a` of the error `e₀ = |U| w^{−a}`. -/
noncomputable def aq (g : ℕ) : ℕ := Kq g + 14

/-- `e^{−g² C}` with `C = Cg g`. -/
noncomputable def rlg (g : ℕ) : ℝ := rlow g (Cg g)

/-- The constant of Lemma 7.3 (for `|U| ≤ N^{1/2}`). -/
noncomputable def Kt (g M : ℕ) : ℝ :=
  (g : ℝ) * (3 * ((g : ℝ) + M) + 2 ^ g * (3 * 2 ^ (g.choose 3) * (2 ^ M + 2)))

/-- The constant of the per-step counts `θ ≤ K_z w^{48a + 3g + 1}`. -/
noncomputable def Kz (g M : ℕ) : ℝ := 2 * (8 / rlg g) ^ g * ((g : ℝ) * 2 ^ g + Kt g M + 1)

/-- The constant of the common configuration threats `θ₃ ≤ W_k x^{49 + 6g}`. -/
noncomputable def Wk (g : ℕ) : ℝ := 2 * ((g : ℝ) ^ 3 * 2 ^ (5 * g + 4)) * (8 / rlg g) ^ (2 * g)

/-- The lower bound on `w = |U|^{1/B̃}`. -/
noncomputable def W8102 (g M : ℕ) : ℝ :=
  6960 * (Kq g : ℝ) * Kz g M + ((rlg g) ^ 6)⁻¹ + 2 * (6840 + 720 * Wk g) / rlg g +
    16 * (Kq g : ℝ) + 32

theorem rlg_pos (g : ℕ) : 0 < rlg g := Real.exp_pos _

theorem rlg_le_one (g : ℕ) : rlg g ≤ 1 := by
  unfold rlg rlow
  rw [Real.exp_le_one_iff, neg_nonpos]
  have := Cg_ge g
  have : (0 : ℝ) ≤ Cg g := by unfold Cg; positivity
  positivity

theorem Kq_ge (g : ℕ) : 20 * cQ g 12 6 (Cg g) ≤ Kq g := Nat.le_ceil _

theorem cQ_ge_one (g m q : ℕ) {C : ℝ} (hC : 0 ≤ C) : 1 ≤ cQ g m q C := by
  unfold cQ
  have h0 : 0 ≤ 3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C := by positivity
  have : (1 : ℝ) ≤ (3 * (m : ℝ) + 6 * q + q * (g : ℝ) ^ 3 * C + q * (g : ℝ) ^ 4 * C + 1) ^ 2 :=
    one_le_pow₀ (by linarith)
  have : (0 : ℝ) ≤ q * (g : ℝ) ^ 4 * C := by positivity
  linarith

theorem Kq_one (g : ℕ) : (1 : ℝ) ≤ Kq g := by
  have h := Kq_ge g
  have : (1 : ℝ) ≤ cQ g 12 6 (Cg g) := cQ_ge_one g 12 6 (by unfold Cg; positivity)
  linarith

theorem Kt_nonneg (g M : ℕ) : 0 ≤ Kt g M := by unfold Kt; positivity

theorem Kz_one (g M : ℕ) : 1 ≤ Kz g M := by
  unfold Kz
  have hr := rlg_pos g
  have h8 : 1 ≤ 8 / rlg g := by rw [le_div_iff₀ hr]; linarith [rlg_le_one g]
  have h1 : 1 ≤ (8 / rlg g) ^ g := one_le_pow₀ h8
  have h2 : 1 ≤ (g : ℝ) * 2 ^ g + Kt g M + 1 := by
    have := Kt_nonneg g M; have : (0 : ℝ) ≤ (g : ℝ) * 2 ^ g := by positivity
    linarith
  nlinarith

theorem Wk_nonneg (g : ℕ) : 0 ≤ Wk g := by
  unfold Wk; have := rlg_pos g; positivity

theorem W8102_ge (g M : ℕ) :
    6960 * (Kq g : ℝ) * Kz g M ≤ W8102 g M ∧ ((rlg g) ^ 6)⁻¹ ≤ W8102 g M ∧
      2 * (6840 + 720 * Wk g) / rlg g ≤ W8102 g M ∧ 16 * (Kq g : ℝ) ≤ W8102 g M ∧
      32 ≤ W8102 g M := by
  have hr := rlg_pos g
  have h1 : 0 ≤ 6960 * (Kq g : ℝ) * Kz g M := by
    have := Kz_one g M; positivity
  have h2 : 0 ≤ ((rlg g) ^ 6)⁻¹ := by positivity
  have h3 : 0 ≤ 2 * (6840 + 720 * Wk g) / rlg g := by have := Wk_nonneg g; positivity
  have h4 : 0 ≤ 16 * (Kq g : ℝ) := by positivity
  unfold W8102
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Arithmetic in plain variables -/

/-- The increment bound and the variance of Freedman for Prop. 8.10(2). -/
theorem cb_sb2_arith {u w E L c Kr Zc : ℝ} {K a : ℕ} (hw : 1 ≤ w) (hE1 : 1 ≤ E) (hu : 0 ≤ u)
    (hc0 : 0 ≤ c) (hcK : c ≤ Kr) (hL0 : 0 ≤ L) (hLE : L ≤ E / 2) (hwE : w ≤ E)
    (huE : 4 * Kr * u * w ^ 2 ≤ E) (ha : K + 1 ≤ a) :
    CbQ Zc u c E w⁻¹ (3 * Kr * (u / w ^ a) / (E * w⁻¹ ^ (K + 1))) ≤ Zc + 2 ∧
      L * sbQ u c Kr E w⁻¹ (3 * Kr * (u / w ^ a) / (E * w⁻¹ ^ (K + 1))) ≤ 7 * Kr * u * w := by
  have hw0 : 0 < w := by linarith
  have hE : 0 < E := by linarith
  have hKr : 0 ≤ Kr := hc0.trans hcK
  -- the four terms
  have e1 : u * c / (E * w⁻¹) = u * c * w / E := by field_simp
  have e2 : u * c / (E * w⁻¹) ^ 2 = u * c * w ^ 2 / E ^ 2 := by field_simp
  have e3 : 3 * Kr * (u / w ^ a) / (E * w⁻¹ ^ (K + 1)) = 3 * Kr * u * (w ^ (K + 1) / w ^ a) / E := by
    rw [inv_pow]; field_simp
  have e4 : 4 * u * (c + Kr) / (E * w⁻¹) = 4 * u * (c + Kr) * w / E := by field_simp
  have hwa : w ^ (K + 1) / w ^ a ≤ 1 := by
    rw [div_le_one (by positivity)]; exact pow_le_pow_right₀ hw ha
  have hwa0 : 0 ≤ w ^ (K + 1) / w ^ a := by positivity
  have hKuw : Kr * u * w ≤ E / 4 := by
    have : Kr * u * w ≤ Kr * u * w ^ 2 := by
      have : w ≤ w ^ 2 := by nlinarith
      exact mul_le_mul_of_nonneg_left this (by positivity)
    linarith
  have hucw : u * c * w ≤ Kr * u * w := by
    have : u * c ≤ u * Kr := mul_le_mul_of_nonneg_left hcK hu
    nlinarith [mul_le_mul_of_nonneg_right this hw0.le]
  have t1 : u * c * w / E ≤ Kr * u * w / E := div_le_div_of_nonneg_right hucw hE.le
  have t2 : u * c * w ^ 2 / E ^ 2 ≤ Kr * u * w / E := by
    rw [div_le_div_iff₀ (by positivity) hE]
    have h1 : u * c * w ^ 2 ≤ Kr * u * w * w := by nlinarith
    have h2 : Kr * u * w * w * E ≤ Kr * u * w * E ^ 2 := by
      have : w * E ≤ E ^ 2 := by nlinarith
      have h0 : 0 ≤ Kr * u * w := by positivity
      nlinarith
    nlinarith
  have t3 : 3 * Kr * u * (w ^ (K + 1) / w ^ a) / E ≤ 3 * (Kr * u * w / E) := by
    have h0 : 0 ≤ 3 * Kr * u := by positivity
    have : 3 * Kr * u * (w ^ (K + 1) / w ^ a) ≤ 3 * Kr * u * w :=
      mul_le_mul_of_nonneg_left (hwa.trans hw) h0
    calc 3 * Kr * u * (w ^ (K + 1) / w ^ a) / E ≤ 3 * Kr * u * w / E :=
          div_le_div_of_nonneg_right this hE.le
      _ = 3 * (Kr * u * w / E) := by ring
  have hq : Kr * u * w / E ≤ 1 / 4 := by
    rw [div_le_iff₀ hE]; linarith
  have hq0 : 0 ≤ Kr * u * w / E := by positivity
  have t4 : 4 * u * (c + Kr) * w / E ≤ 8 * (Kr * u * w / E) := by
    have : 4 * u * (c + Kr) * w ≤ 8 * (Kr * u * w) := by
      have h1 : c + Kr ≤ 2 * Kr := by linarith
      have h2 : 0 ≤ 4 * u * w := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h1 h2]
    calc 4 * u * (c + Kr) * w / E ≤ 8 * (Kr * u * w) / E := div_le_div_of_nonneg_right this hE.le
      _ = 8 * (Kr * u * w / E) := by ring
  constructor
  · unfold CbQ
    rw [e1, e2, e3]
    linarith
  · unfold sbQ
    rw [e4, e1, e2, e3]
    have hs : 4 * u * (c + Kr) * w / E + u * c * w / E + u * c * w ^ 2 / E ^ 2 +
        3 * Kr * u * (w ^ (K + 1) / w ^ a) / E ≤ 13 * (Kr * u * w / E) := by linarith
    have hs0 : 0 ≤ 4 * u * (c + Kr) * w / E + u * c * w / E + u * c * w ^ 2 / E ^ 2 +
        3 * Kr * u * (w ^ (K + 1) / w ^ a) / E := by positivity
    calc L * (4 * u * (c + Kr) * w / E + u * c * w / E + u * c * w ^ 2 / E ^ 2 +
          3 * Kr * u * (w ^ (K + 1) / w ^ a) / E) ≤ (E / 2) * (13 * (Kr * u * w / E)) :=
          mul_le_mul hLE hs hs0 (by positivity)
      _ = 13 / 2 * (Kr * u * w) := by field_simp
      _ ≤ 7 * Kr * u * w := by have : 0 ≤ Kr * u * w := by positivity
                               linarith

/-- **The Freedman exponent of Prop. 8.10(2) is at least `|U|^{1/2} = w^H`** (`|U| = w^{2H}`). -/
theorem expo2_arith {w Kr Kz Cb Zc Lsb : ℝ} {a e H : ℕ} (hw : 1 ≤ w) (hK1 : 1 ≤ Kr)
    (hKz : 1 ≤ Kz) (hwK : 6960 * Kr * Kz ≤ w) (hH : 2 * a + e + 2 ≤ H) (hCb0 : 0 < Cb)
    (hCb : Cb ≤ Zc + 2) (hZc : Zc + 2 ≤ 29 * Kz * w ^ e) (hLsb0 : 0 ≤ Lsb)
    (hLsb : Lsb ≤ 7 * Kr * w ^ (2 * H) * w) :
    w ^ H ≤ (w ^ (2 * H) / w ^ a / 2) ^ 2 /
      (2 * (2 * Cb) * (w ^ (2 * H) / w ^ a / 2 + 2 * Lsb)) := by
  have hw0 : 0 < w := by linarith
  set u := w ^ (2 * H) with hu
  have hu0 : 0 < u := by positivity
  have hwa1 : 1 ≤ w ^ a := one_le_pow₀ hw
  have hlam : u / w ^ a / 2 ≤ u := by
    rw [div_div, div_le_iff₀ (by positivity)]; nlinarith
  have hlam0 : 0 < u / w ^ a / 2 := by positivity
  have hKuw : u ≤ Kr * u * w := by
    have : 1 ≤ Kr * w := by nlinarith
    nlinarith
  have hden : 2 * (2 * Cb) * (u / w ^ a / 2 + 2 * Lsb) ≤
      4 * (29 * Kz * w ^ e) * (15 * Kr * u * w) := by
    have h1 : u / w ^ a / 2 + 2 * Lsb ≤ 15 * Kr * u * w := by linarith
    have h2 : 2 * (2 * Cb) ≤ 4 * (29 * Kz * w ^ e) := by linarith
    have : 0 ≤ u / w ^ a / 2 + 2 * Lsb := by positivity
    calc 2 * (2 * Cb) * (u / w ^ a / 2 + 2 * Lsb) ≤ 4 * (29 * Kz * w ^ e) * (u / w ^ a / 2 + 2 * Lsb) :=
          mul_le_mul_of_nonneg_right h2 this
      _ ≤ 4 * (29 * Kz * w ^ e) * (15 * Kr * u * w) :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
  have hden0 : 0 < 2 * (2 * Cb) * (u / w ^ a / 2 + 2 * Lsb) := by
    have : 0 ≤ Lsb := hLsb0
    positivity
  rw [le_div_iff₀ hden0]
  -- `w^H · 1740 Kr Kz u w^{e+1} ≤ u²/(4 w^{2a})`
  have hsplit : w ^ (2 * H) = w ^ (H + e + 1 + 2 * a) * w ^ (H - e - 1 - 2 * a) := by
    rw [← pow_add]; congr 1; omega
  have hbig : 6960 * Kr * Kz ≤ w ^ (H - e - 1 - 2 * a) :=
    hwK.trans (by
      calc w = w ^ 1 := (pow_one w).symm
        _ ≤ w ^ (H - e - 1 - 2 * a) := pow_le_pow_right₀ hw (by omega))
  have hkey : w ^ H * (1740 * Kr * Kz * u * w ^ (e + 1)) * (4 * w ^ (2 * a)) ≤ u ^ 2 := by
    have e1 : w ^ H * (1740 * Kr * Kz * u * w ^ (e + 1)) * (4 * w ^ (2 * a)) =
        u * (6960 * Kr * Kz) * w ^ (H + e + 1 + 2 * a) := by
      rw [show H + e + 1 + 2 * a = H + (e + 1) + 2 * a by ring, pow_add, pow_add]; ring
    rw [e1, sq, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hu0.le
    calc 6960 * Kr * Kz * w ^ (H + e + 1 + 2 * a) ≤
        w ^ (H - e - 1 - 2 * a) * w ^ (H + e + 1 + 2 * a) :=
          mul_le_mul_of_nonneg_right hbig (by positivity)
      _ = u := by rw [hu, hsplit]; ring
  have hlam2 : (u / w ^ a / 2) ^ 2 = u ^ 2 / (4 * w ^ (2 * a)) := by
    rw [pow_mul]; field_simp; ring
  rw [hlam2, le_div_iff₀ (by positivity)]
  calc w ^ H * (2 * (2 * Cb) * (u / w ^ a / 2 + 2 * Lsb)) * (4 * w ^ (2 * a)) ≤
      w ^ H * (4 * (29 * Kz * w ^ e) * (15 * Kr * u * w)) * (4 * w ^ (2 * a)) := by
        gcongr
    _ = w ^ H * (1740 * Kr * Kz * u * w ^ (e + 1)) * (4 * w ^ (2 * a)) := by ring
    _ ≤ u ^ 2 := hkey

/-- The overlap hypothesis of `ext2_whp`: `20(3q + ov_Q) ≤ K p_min² e^{−g²C}(3|𝒜|/|E|) w^{−a}`
(divided by `|U|`), when `N = x^{24P}`, `h = x^{12P}`, `W ≤ W_k x^f`, `w^a ≤ x`. -/
theorem ov2_arith {x w rl Kr Wk Wv A3 : ℝ} {m q P a f : ℕ} (hx : 1 ≤ x) (hw : 1 ≤ w) (hwx : w ≤ x)
    (hwa : w ^ a ≤ x) (hrl : 0 < rl) (hK1 : 1 ≤ Kr) (hWk : 0 ≤ Wk) (hWv0 : 0 ≤ Wv)
    (hWv : Wv ≤ Wk * x ^ f) (hf : f ≤ 12 * P) (hP : 4 ≤ 12 * P) (hm : m ≤ 12) (hq : q ≤ 6)
    (hA3 : x ^ (24 * P) / 2 ≤ A3) (hxc : 2 * (6840 + 720 * Wk) / rl ≤ x) :
    20 * (3 * (q : ℝ) + ovQ m q (x ^ (12 * P)) Wv) ≤ Kr * (w⁻¹ ^ 2 * rl * A3) / w ^ a := by
  have hx0 : 0 < x := by linarith
  have hw0 : 0 < w := by linarith
  have hmr : (m : ℝ) ≤ 12 := by exact_mod_cast hm
  have hqr : (q : ℝ) ≤ 6 := by exact_mod_cast hq
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  set h := x ^ (12 * P) with hh
  have hh1 : 1 ≤ h := one_le_pow₀ hx
  have hxf : x ^ f ≤ h := pow_le_pow_right₀ hx hf
  have hWvh : Wv ≤ Wk * h := hWv.trans (mul_le_mul_of_nonneg_left hxf hWk)
  -- the left side
  have hov : ovQ m q h Wv ≤ 216 + 36 * Wv + 108 * h := by
    unfold ovQ
    have h1 : (m : ℝ) ^ 2 ≤ 144 := by nlinarith
    have hq2 : (q : ℝ) ^ 2 ≤ 36 := by nlinarith
    have h2 : (q : ℝ) ^ 2 * Wv ≤ 36 * Wv := mul_le_mul_of_nonneg_right hq2 hWv0
    have h4 : (m : ℝ) * q ≤ 72 := by nlinarith
    have h3 : (m : ℝ) * q * h ≤ 72 * h := mul_le_mul_of_nonneg_right h4 (by linarith)
    have h5 : (q : ℝ) ^ 2 * h ≤ 36 * h := mul_le_mul_of_nonneg_right hq2 (by linarith)
    linarith
  have hL : 20 * (3 * (q : ℝ) + ovQ m q h Wv) ≤ (6840 + 720 * Wk) * h := by
    have : 20 * (3 * (q : ℝ) + ovQ m q h Wv) ≤ 4680 + 720 * Wv + 2160 * h := by nlinarith
    have : 720 * Wv ≤ 720 * Wk * h := by nlinarith
    nlinarith
  -- the right side
  have hwa2 : w ^ a * w ^ 2 ≤ x ^ 3 := by
    have : w ^ 2 ≤ x ^ 2 := pow_le_pow_left₀ hw0.le hwx 2
    calc w ^ a * w ^ 2 ≤ x * x ^ 2 := mul_le_mul hwa this (by positivity) hx0.le
      _ = x ^ 3 := by ring
  have hR : rl * (x ^ (24 * P) / 2) / x ^ 3 ≤ Kr * (w⁻¹ ^ 2 * rl * A3) / w ^ a := by
    have e : Kr * (w⁻¹ ^ 2 * rl * A3) / w ^ a = Kr * rl * A3 / (w ^ a * w ^ 2) := by
      field_simp
    rw [e]
    have hA30 : 0 ≤ A3 := le_trans (by positivity) hA3
    calc rl * (x ^ (24 * P) / 2) / x ^ 3 ≤ Kr * rl * A3 / x ^ 3 := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : rl * (x ^ (24 * P) / 2) ≤ rl * A3 := mul_le_mul_of_nonneg_left hA3 hrl.le
          have h2 : rl * A3 ≤ Kr * (rl * A3) := le_mul_of_one_le_left (by positivity) hK1
          linarith [show Kr * (rl * A3) = Kr * rl * A3 by ring]
      _ ≤ Kr * rl * A3 / (w ^ a * w ^ 2) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hwa2
  refine hL.trans (le_trans ?_ hR)
  -- `(6840 + 720 W_k) x^{12P} ≤ rl x^{24P}/(2x³)`
  have hsp : x ^ (24 * P) = x ^ (12 * P) * x ^ 3 * x ^ (12 * P - 3) := by
    rw [← pow_add, ← pow_add]; congr 1; omega
  have hx3 : x ≤ x ^ (12 * P - 3) := by
    calc x = x ^ 1 := (pow_one x).symm
      _ ≤ x ^ (12 * P - 3) := pow_le_pow_right₀ hx (by omega)
  have hc : (6840 + 720 * Wk) ≤ rl * x ^ (12 * P - 3) / 2 := by
    rw [div_le_iff₀ hrl] at hxc
    nlinarith
  rw [hsp, le_div_iff₀ (by positivity)]
  have h0 : 0 ≤ h := by positivity
  calc (6840 + 720 * Wk) * h * x ^ 3 ≤ (rl * x ^ (12 * P - 3) / 2) * h * x ^ 3 := by gcongr
    _ = rl * (x ^ (12 * P) * x ^ 3 * x ^ (12 * P - 3) / 2) := by rw [hh]; ring

/-- The final relative error: `e₀/p^K ≤ w^{−1} |U| φ` when `p ≥ w^{−1}`, `φ ≥ p^m r₆`,
`a = K + 14`, `m ≤ 12` and `w ≥ 1/r₆`. -/
theorem rel2_arith {u w p φ r6 : ℝ} {m K a : ℕ} (hw : 1 ≤ w) (hu : 0 ≤ u) (hp : w⁻¹ ≤ p)
    (hφ : p ^ m * r6 ≤ φ) (hm : m ≤ 12) (ha : a = K + 14) (hr6 : 0 < r6) (hwr : r6⁻¹ ≤ w) :
    u / w ^ a / p ^ K ≤ w⁻¹ * (u * φ) := by
  have hw0 : 0 < w := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (by positivity) hp
  have hwp : 1 ≤ w * p := by rw [inv_le_iff_one_le_mul₀ hw0] at hp; linarith
  have hpK : (w⁻¹) ^ K ≤ p ^ K := pow_le_pow_left₀ (by positivity) hp K
  have hpm : (w⁻¹) ^ 12 ≤ p ^ m := by
    calc (w⁻¹) ^ 12 ≤ (w⁻¹) ^ m := pow_le_pow_of_le_one (by positivity)
          (inv_le_one_of_one_le₀ hw) hm
      _ ≤ p ^ m := pow_le_pow_left₀ (by positivity) hp m
  -- left side `≤ u / w^{14}`
  have hL : u / w ^ a / p ^ K ≤ u / w ^ 14 := by
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have : w ^ a = w ^ K * w ^ 14 := by rw [ha, pow_add]
    rw [this]
    have h1 : 1 ≤ w ^ K * p ^ K := by rw [← mul_pow]; exact one_le_pow₀ hwp
    have h2 : 0 ≤ u * w ^ 14 := by positivity
    nlinarith
  refine hL.trans ?_
  have hR : u * (w⁻¹) ^ 12 * r6 ≤ u * φ := by
    have : (w⁻¹) ^ 12 * r6 ≤ φ := le_trans (mul_le_mul_of_nonneg_right hpm hr6.le) hφ
    nlinarith
  have hr6w : w⁻¹ ≤ r6 := by
    rw [inv_le_comm₀ hw0 hr6]; exact hwr
  calc u / w ^ 14 = w⁻¹ * (u * (w⁻¹) ^ 12 * w⁻¹) := by field_simp
    _ ≤ w⁻¹ * (u * (w⁻¹) ^ 12 * r6) := by gcongr
    _ ≤ w⁻¹ * (u * φ) := mul_le_mul_of_nonneg_left hR (by positivity)

end KSSS.P810
