/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CrudeDom4
public import KSSS.ProcessCore

/-!
# §8, Lemma 8.6: the crude bounds from bounds on the counts `X(𝔎^{(i)})(ℛ)`

Deterministic half of the assembly of Lemma 8.6. At a state `S` of the process with
`𝒟 ∪ 𝒞 ⊆ ℛ`, if the counts of the four multisets of Lemma 7.2 in `ℛ` are below thresholds
`θ₁(j − c)` (`𝔎^{(1)}_{T,T',j,c}`; the exponent of `n` in Lemma 7.2(1) depends only on `j − c`),
`θ₂` (`𝔎^{(2)}_{e,T}`), `θ₃` (`𝔎^{(3)}_{T,T'}`), `θ₄(j − c)` (`𝔎^{(4)}_{T,j,c}`), then

* **`crudeA_of_X`**: `CrudeA` holds (the overlap/collision error of (8.4) `≤ θ₃ ≤ ε`, the pair
  errors `≤ g²(12 + 6θ₂ + θ₃) ≤ W_n`, the failed gains `≤ 2gθ₄(j − c)`);
* **`crudeC_of_X`**: `CrudeC` holds with `W_e ≥ 3 + θ₂` and
  `W_{j,c} ≥ gθ₁(j−c+1) + (1 + Thr) gθ₁(j−c)` (`c ≤ j − 5`), resp.
  `≥ gθ₁(j−c+1) + 9 + 6θ₂ + 2θ₃` (`c = j − 4`), where `Thr` bounds all threat counts.
-/

@[expose] public section

namespace KSSS.Crude

open Finset KSSS.Weight KSSS.Process KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {Jf : ℕ → Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

omit [Fintype V] in
theorem keepT_facts {𝔍 : Finset (Finset (Finset V))} {S : PState V} {T Ts : Finset V}
    (hTs : Ts ∈ keepT 𝔍 S T) : Ts ∈ S.A ∧ T ≠ Ts ∧ (T ∩ Ts).card ≤ 1 := by
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have hTsT : T ≠ Ts := by
    intro he
    exact (mem_sdiff.1 hTs).2 (he ▸ mem_insert_self _ _)
  refine ⟨hTsA, hTsT, ?_⟩
  by_contra hc
  exact (mem_sdiff.1 hTs).2 (mem_insert_of_mem (mem_filter.2 ⟨hTsA, Ne.symm hTsT,
    Or.inl (by omega)⟩))

/-- The three edges of `T_a` against `T_b`: `Σ_{e ⊆ T_a} X(𝔎^{(2)}_{e,T_b})(ℛ) ≤ 3θ₂`. -/
theorem sumK2_le {𝔍 : Finset (Finset (Finset V))} (h : Induced U k g F D A0 𝔍 jl Sl)
    {S : PState V} (hAA : S.A ⊆ A0) {R : Finset (Finset V)} {θ2 : ℝ}
    (hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
      Xc (K2 U k g F e T) R ≤ θ2)
    {Ta Tb : Finset V} (hTa : Ta ∈ S.A) (hTb : Tb ∈ S.A) (hl : (Ta ∩ Tb).card ≤ 1) :
    ∑ e ∈ tEdges Ta, Xc (K2 U k g F e Tb) R ≤ 3 * θ2 := by
  have hTa3 := h.htri Ta (hAA hTa)
  calc ∑ e ∈ tEdges Ta, Xc (K2 U k g F e Tb) R ≤ ∑ _e ∈ tEdges Ta, θ2 := by
        refine sum_le_sum fun e he => ?_
        obtain ⟨heT, he2⟩ := mem_powersetCard.1 he
        refine hX2 e he2 (heT.trans hTa3.2) Tb hTb fun hsub => ?_
        have := card_le_card (subset_inter heT hsub)
        omega
    _ = 3 * θ2 := by rw [sum_const, card_tEdges_three hTa3.1, nsmul_eq_mul]; norm_num

/-- `Σ_{j ≤ j'' ≤ g} θ ≤ g θ`. -/
theorem sum_Icc_const_le {j : ℕ} (hj : 1 ≤ j) {θ : ℝ} (hθ : 0 ≤ θ) :
    ∑ _j'' ∈ Icc j g, θ ≤ (g : ℝ) * θ := by
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show g + 1 - j ≤ g by omega)) hθ

/-- **`CrudeA` from the counts.** -/
theorem crudeA_of_X (h : Induced U k g F D A0 ((Icc 4 g).biUnion Jf) jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    (hanti : ∀ E ∈ (Icc 4 g).biUnion Jf, ∀ E' ∈ (Icc 4 g).biUnion Jf, E' ⊆ E → E' = E)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    {S : PState V} (hI : Inv ((Icc 4 g).biUnion Jf) S) (hAA : S.A ⊆ A0)
    {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R)
    {E0r A0r C eps Wn θ2 θ3 : ℝ} {θ4 : ℕ → ℝ}
    (hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
      Xc (K2 U k g F e T) R ≤ θ2)
    (hX3 : ∀ T ∈ S.A, ∀ T' ∈ S.A, Xc (K3 U k g F T T') R ≤ θ3)
    (hX4 : ∀ T ∈ S.A, ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
      Xc (K4 U k g F T j c) R ≤ θ4 (j - c))
    (hθ2 : 0 ≤ θ2) (hθ3 : 0 ≤ θ3) (hθ4 : ∀ m, 0 ≤ θ4 m)
    (h3eps : θ3 ≤ eps) (hWn : (g : ℝ) ^ 2 * (12 + 6 * θ2 + θ3) ≤ Wn)
    (hbad : ∀ j ∈ Icc 4 g, ∀ c, 1 ≤ c → c + 4 ≤ j →
      2 * ((g : ℝ) * θ4 (j - c)) ≤ 3 * rlow g C * eps * (A0r / E0r) ^ (j - 3 - c)) :
    CrudeA Jf g E0r A0r C eps Wn S := by
  classical
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => (h.htri T (hAA hT)).1
  have hA2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA : CADisj S := cADisj_of_inv hI hA2
  have hJsub : ∀ j ∈ Icc 4 g, Jf j ⊆ 𝔍 := fun j hj => subset_biUnion_of_mem Jf hj
  refine ⟨fun T hT => ?_, fun T hT j hj c hcj E hE => ?_, fun T hT j hj c hc1 hcj => ?_⟩
  · rw [edgeThr_inter_cfgThr h S T, card_empty, zero_add]
    exact (collide_le h hAA hDR hCR hT).trans ((hX3 T hT T hT).trans h3eps)
  · have hEJ' : E ∈ Jf j := (mem_XT_iff.1 hE).1
    have hEJ : E ∈ 𝔍 := hJsub j hj hEJ'
    have hlinE := h.linear hEJ
    have hc0 : (0 : ℝ) ≤ 9 + 6 * θ2 + θ3 := by linarith
    have hfa : ((freeA S E).card : ℝ) ≤ g := by
      have h1 : (freeA S E).card ≤ E.card := card_le_card (filter_subset _ _)
      have h2 := hsize j hj E hEJ'
      have h3 := (mem_Icc.1 hj).2
      exact_mod_cast (show (freeA S E).card ≤ g by omega)
    have hpe : (pairErr 𝔍 S E : ℝ) ≤
        ((freeA S E).card : ℝ) * (((freeA S E).card : ℝ) * (9 + 6 * θ2 + θ3)) := by
      unfold pairErr
      push_cast
      calc ∑ T' ∈ freeA S E, ∑ T'' ∈ (freeA S E).erase T',
            ((threats 𝔍 S T' ∩ threats 𝔍 S T'').card : ℝ)
          ≤ ∑ T' ∈ freeA S E, ∑ _T'' ∈ (freeA S E).erase T', (9 + 6 * θ2 + θ3) := by
            refine sum_le_sum fun T' hT' => sum_le_sum fun T'' hT'' => ?_
            obtain ⟨hne, hT''f⟩ := mem_erase.1 hT''
            have hT'A := (mem_freeA.1 hT').2
            have hT''A := (mem_freeA.1 hT''f).2
            have hl := hlinE T' (mem_freeA.1 hT').1 T'' (mem_freeA.1 hT''f).1 (Ne.symm hne)
            have hb := card_threats_inter_le h hI hCA hAA hDR hCR hT'A hT''A (Ne.symm hne) hl
            have s1 := sumK2_le h hAA hX2 hT'A hT''A hl
            have s2 := sumK2_le h hAA hX2 hT''A hT'A (by rwa [inter_comm])
            have s3 := hX3 T' hT'A T'' hT''A
            linarith
        _ ≤ ∑ _T' ∈ freeA S E, ((freeA S E).card : ℝ) * (9 + 6 * θ2 + θ3) := by
            refine sum_le_sum fun T' _ => ?_
            rw [sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_erase_le) hc0
        _ = _ := by rw [sum_const, nsmul_eq_mul]
    have hf0 : (0 : ℝ) ≤ (freeA S E).card := Nat.cast_nonneg _
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
    have hsq : ((freeA S E).card : ℝ) * ((freeA S E).card : ℝ) ≤ (g : ℝ) * g :=
      mul_le_mul hfa hfa hf0 hg0
    have e1 : ((freeA S E).card : ℝ) * (((freeA S E).card : ℝ) * (9 + 6 * θ2 + θ3)) =
        (((freeA S E).card : ℝ) * ((freeA S E).card : ℝ)) * (9 + 6 * θ2 + θ3) := by ring
    have h2 := mul_le_mul_of_nonneg_right hsq hc0
    push_cast
    have e2 : (g : ℝ) ^ 2 * (12 + 6 * θ2 + θ3) = (g : ℝ) * g * (9 + 6 * θ2 + θ3) + 3 * (g * g) := by
      ring
    have e3 : ((freeA S E).card : ℝ) ^ 2 =
        ((freeA S E).card : ℝ) * ((freeA S E).card : ℝ) := by ring
    rw [e3]
    linarith
  · have hb := badSet_sum_le h hcard hanti hI hCA hAA hDR hCR hT (hJsub j hj) (hsize j hj) hc1 hcj
    refine hb.trans (le_trans ?_ (hbad j hj c hc1 hcj))
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    calc ∑ j'' ∈ Icc j g, Xc (K4 U k g F T j'' (c + j'' - j)) R
        ≤ ∑ _j'' ∈ Icc j g, θ4 (j - c) := by
          refine sum_le_sum fun j'' hj'' => ?_
          have hjj := mem_Icc.1 hj''
          have hj4 := mem_Icc.1 hj
          have := hX4 T hT j'' (mem_Icc.2 ⟨by omega, hjj.2⟩) (c + j'' - j) (by omega) (by omega)
          rwa [show j'' - (c + j'' - j) = j - c by omega] at this
      _ ≤ (g : ℝ) * θ4 (j - c) := sum_Icc_const_le (by have := (mem_Icc.1 hj).1; omega) (hθ4 _)

/-- **`CrudeC` from the counts** (`Thr` bounds the threat counts). -/
theorem crudeC_of_X (h : Induced U k g F D A0 ((Icc 4 g).biUnion Jf) jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    (hsize : ∀ j ∈ Icc 4 g, ∀ E ∈ Jf j, E.card = j - 2)
    {E0 : Finset (Finset V)} (hE0 : ∀ e ∈ E0, e.card = 2) (hE0U : ∀ e ∈ E0, e ⊆ U k)
    {S : PState V} (hI : Inv ((Icc 4 g).biUnion Jf) S) (hAA : S.A ⊆ A0)
    {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R)
    {We θ2 θ3 Thr : ℝ} {θ1 : ℕ → ℝ} {Wc : ℕ → ℕ → ℝ}
    (hX1 : ∀ T ∈ S.A, ∀ T' ∈ S.A, T ≠ T' → ∀ j ∈ Icc 4 g, ∀ c, c + 5 ≤ j →
      Xc (K1 U k (F j) T T' j c) R ≤ θ1 (j - c))
    (hX2 : ∀ e : Finset V, e.card = 2 → e ⊆ U k → ∀ T ∈ S.A, ¬ e ⊆ T →
      Xc (K2 U k g F e T) R ≤ θ2)
    (hX3 : ∀ T ∈ S.A, ∀ T' ∈ S.A, Xc (K3 U k g F T T') R ≤ θ3)
    (hθ1 : ∀ m, 0 ≤ θ1 m) (hθ2 : 0 ≤ θ2) (hθ3 : 0 ≤ θ3) (hThr0 : 0 ≤ Thr)
    (hThr : ∀ T ∈ S.A, ((threats ((Icc 4 g).biUnion Jf) S T).card : ℝ) ≤ Thr)
    (hWe : 3 + θ2 ≤ We)
    (hWc : ∀ j ∈ Icc 4 g, ∀ c, c + 4 ≤ j → (g : ℝ) * θ1 (j - c + 1) +
      (if c + 5 ≤ j then (1 + Thr) * ((g : ℝ) * θ1 (j - c)) else 9 + 6 * θ2 + 2 * θ3) ≤ Wc j c) :
    CrudeC Jf E0 g We Wc S := by
  classical
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => (h.htri T (hAA hT)).1
  have hA2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by rw [hA3 T hT]; omega
  have hCA : CADisj S := cADisj_of_inv hI hA2
  have hJsub : ∀ j ∈ Icc 4 g, Jf j ⊆ 𝔍 := fun j hj => subset_biUnion_of_mem Jf hj
  refine ⟨fun e he Ts hTs => ?_, fun T hT j hj c hcj Ts hTs => ?_⟩
  · have he0 := (mem_sdiff.1 he).1
    have hd := Xe_drop_le h hI hAA hDR hCR (hE0 e he0) hTs
    obtain ⟨hTsA, hTsX⟩ := mem_sdiff.1 hTs
    have hnot : ¬ e ⊆ Ts := fun hs => hTsX (mem_filter.2 ⟨hTsA, hs⟩)
    have := hX2 e (hE0 e he0) (hE0U e he0) Ts hTsA hnot
    linarith
  · obtain ⟨hTsA, hTsT, hlin⟩ := keepT_facts hTs
    have hj4 := mem_Icc.1 hj
    have hg := cfg_gain_le h hcard hCA hAA hDR hCR hT hTs (hJsub j hj) (hsize j hj) hcj
    have hG : (if 1 ≤ c then ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T Ts j'' (c - 1 + j'' - j)) R
        else 0) ≤ (g : ℝ) * θ1 (j - c + 1) := by
      split_ifs with hc1
      · calc _ ≤ ∑ _j'' ∈ Icc j g, θ1 (j - c + 1) := by
              refine sum_le_sum fun j'' hj'' => ?_
              have hjj := mem_Icc.1 hj''
              have := hX1 T hT Ts hTsA hTsT j'' (mem_Icc.2 ⟨by omega, hjj.2⟩) (c - 1 + j'' - j)
                (by omega)
              rwa [show j'' - (c - 1 + j'' - j) = j - c + 1 by omega] at this
          _ ≤ _ := sum_Icc_const_le (by have := hj4.1; omega) (hθ1 _)
      · exact mul_nonneg (Nat.cast_nonneg _) (hθ1 _)
    have hLo : ((XT (Jf j) S T c).card : ℝ) - (XT (Jf j) (stepT 𝔍 S Ts) T c).card ≤
        if c + 5 ≤ j then (1 + Thr) * ((g : ℝ) * θ1 (j - c)) else 9 + 6 * θ2 + 2 * θ3 := by
      split_ifs with hc5
      · have hM : ∀ T' ∈ S.A, T' ≠ T →
            ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R ≤ (g : ℝ) * θ1 (j - c) := by
          intro T' hT' hne
          calc _ ≤ ∑ _j'' ∈ Icc j g, θ1 (j - c) := by
                refine sum_le_sum fun j'' hj'' => ?_
                have hjj := mem_Icc.1 hj''
                have := hX1 T hT T' hT' (Ne.symm hne) j'' (mem_Icc.2 ⟨by omega, hjj.2⟩)
                  (c + j'' - j) (by omega)
                rwa [show j'' - (c + j'' - j) = j - c by omega] at this
            _ ≤ _ := sum_Icc_const_le (by have := hj4.1; omega) (hθ1 _)
        have hl := cfg_loss_le_max h hcard hCA hA2 hAA hDR hCR hT hTs (hJsub j hj) (hsize j hj)
          hc5 (mul_nonneg (Nat.cast_nonneg _) (hθ1 _)) hM
        have ht := hThr Ts hTsA
        have : (1 + ((threats 𝔍 S Ts).card : ℝ)) * ((g : ℝ) * θ1 (j - c)) ≤
            (1 + Thr) * ((g : ℝ) * θ1 (j - c)) :=
          mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (Nat.cast_nonneg _) (hθ1 _))
        linarith
      · obtain rfl : c = j - 4 := by omega
        have hl := cfg_loss_top_K h hI hCA hAA hDR hCR hT hTs (hJsub j hj) (hsize j hj) hj4.1
        have s1 := sumK2_le h hAA hX2 hT hTsA hlin
        have s2 := sumK2_le h hAA hX2 hTsA hT (by rwa [inter_comm])
        have s3 := hX3 T hT Ts hTsA
        have s4 := hX3 T hT T hT
        linarith
    have hW := hWc j hj c hcj
    have hG0 : 0 ≤ (g : ℝ) * θ1 (j - c + 1) := mul_nonneg (Nat.cast_nonneg _) (hθ1 _)
    have hL0 : 0 ≤ (if c + 5 ≤ j then (1 + Thr) * ((g : ℝ) * θ1 (j - c)) else
        9 + 6 * θ2 + 2 * θ3) := by
      split_ifs
      · exact mul_nonneg (by linarith) (mul_nonneg (Nat.cast_nonneg _) (hθ1 _))
      · linarith
    rw [abs_le]
    constructor <;> linarith

end KSSS.Crude
