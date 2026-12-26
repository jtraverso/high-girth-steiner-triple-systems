/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Ext810QProb
public import KSSS.Lemma73
public import KSSS.Crude34

/-!
# §8.4, Prop. 8.10(2): the crude bounds `CrudeQ` with high probability

In the frame of Prop. 8.10 (`U_0 = V(K_N)`, `k = 0`, `𝒟 = ∅`, one outcome of the initial data):

* `kappa_scale_le`: `κ(𝔛)(cπ) ≤ c^d κ(𝔛)(π)` for `c ≥ 1` and configurations of size `≤ d`;
* `card_YQ_threats_le_Ktil`: in case (ii) the per-step count of `CrudeQ` is at most
  `3 + X(𝔎̃_{e,T,U})(ℛ)` (the multiset of Lemma 7.3), for `𝒞 ⊆ ℛ`;
* `card_A_ge_concl`: at a time `t` with `3(t + 1) ≤ (1 − p_min)|E|` at which the conclusion of
  Theorem 8.4 holds, `|𝒜(t)| ≥ (3/4) p_min³ e^{−g²C} |𝒜(0)|`;
* **`crudeQ_whp`**: if the per-step counts are dominated by counts `3 + X(𝔛_i)(ℛ)` of multisets
  with `2γ κ(𝔛_i) ≤ θ`, then the conclusion of Theorem 8.4 holds but `CrudeQ(θ₃, 3 + θ)` fails at
  some `t ≤ L` with `3(t + 1) ≤ (1 − p_min)|E|` with probability at most
  `(|I₃| + |I|) · 2(2gs)^{2gs}/γ^s`, for every `s` (`θ₃` the threshold of `𝔎^{(3)}`).
-/

@[expose] public section

namespace KSSS.P810

open Finset Pseudorandom KSSS.Weight KSSS.Process KSSS.Sec7 KSSS.Traj KSSS.Crude

/-! ### Scaling of `κ` -/

section Scale

variable {W : Type*} [Fintype W] [DecidableEq W]

theorem psi_scale_le {x : Finset W → ℕ} {π : W → ℝ} {c : ℝ} {d : ℕ}
    (hx : ∀ S, d < S.card → x S = 0) (hc : 1 ≤ c) (hπ : ∀ T, 0 ≤ π T) (H : Finset W) :
    psi x (fun T => c * π T) H ≤ c ^ d * psi x π H := by
  unfold psi
  rw [mul_sum]
  refine sum_le_sum fun S _ => ?_
  rcases Nat.eq_zero_or_pos (x S) with h0 | hpos
  · rw [h0]; simp
  have hSd : S.card ≤ d := by
    by_contra hc'
    exact (Nat.pos_iff_ne_zero.1 hpos) (hx S (by omega))
  rw [prod_mul_distrib, prod_const]
  have h1 : c ^ (S \ H).card ≤ c ^ d :=
    pow_le_pow_right₀ hc ((card_le_card sdiff_subset).trans hSd)
  have h2 : 0 ≤ ∏ T ∈ S \ H, π T := prod_nonneg fun T _ => hπ T
  have h3 : (0 : ℝ) ≤ x S := Nat.cast_nonneg _
  calc (x S : ℝ) * (c ^ (S \ H).card * ∏ T ∈ S \ H, π T)
      ≤ (x S : ℝ) * (c ^ d * ∏ T ∈ S \ H, π T) := by gcongr
    _ = c ^ d * ((x S : ℝ) * ∏ T ∈ S \ H, π T) := by ring

/-- `κ(𝔛)(cπ) ≤ c^d κ(𝔛)(π)` for `c ≥ 1` when all configurations have size at most `d`. -/
theorem kappa_scale_le {x : Finset W → ℕ} {π : W → ℝ} {c : ℝ} {d : ℕ}
    (hx : ∀ S, d < S.card → x S = 0) (hc : 1 ≤ c) (hπ : ∀ T, 0 ≤ π T) :
    kappa x (fun T => c * π T) ≤ c ^ d * kappa x π :=
  kappa_le fun H => (psi_scale_le hx hc hπ H).trans
    (mul_le_mul_of_nonneg_left (psi_le_kappa x π H) (pow_nonneg (by linarith) _))

end Scale

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Case (ii): domination by the multiset of Lemma 7.3 -/

open Classical in
theorem Ktil_eq (g : ℕ) (𝓑 : Finset (Finset V)) (e T W : Finset V) :
    Ktil g 𝓑 e T W = fun 𝓚 => ∑ j ∈ Icc 4 g,
      ((fan e W ×ˢ univ.filter (IsAbsConfig g j 𝓑)).filter (fun d =>
        (d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) ∧ d.2 \ {T, d.1} = 𝓚)).card := by
  funext 𝓚
  unfold Ktil
  rfl

/-- The configurations of `𝔎̃` have at most `g` triangles. -/
theorem Ktil_size (g : ℕ) (𝓑 : Finset (Finset V)) (e T W : Finset V) (S : Finset (Finset V))
    (hS : g < S.card) : Ktil g 𝓑 e T W S = 0 := by
  classical
  rw [Ktil_eq]
  refine sum_eq_zero fun j hj => card_eq_zero.2 (filter_eq_empty_iff.2 fun d hd => ?_)
  rintro ⟨-, hdS⟩
  obtain ⟨-, h2⟩ := mem_product.1 hd
  have hc := (mem_filter.1 h2).2.1
  have hj := (mem_Icc.1 hj).2
  have := card_le_card (sdiff_subset (s := d.2) (t := {T, d.1}))
  rw [hdS] at this
  omega

open Classical in
/-- **Case (ii) of Prop. 8.10(2)**: the per-step count of `CrudeQ` is at most
`3 + X(𝔎̃_{e,T,U})(ℛ)` when every configuration of `𝔍` lies in some `𝔉_j^𝓑` and `𝒞 ⊆ ℛ`. -/
theorem card_YQ_threats_le_Ktil (g : ℕ) (𝓑 : Finset (Finset V)) (𝔍 : Finset (Finset (Finset V)))
    (h𝔍 : ∀ 𝓔 ∈ 𝔍, ∃ j ∈ Icc 4 g, IsAbsConfig g j 𝓑 𝓔)
    {Q : Finset (Finset V)} {U : Finset V} {S : PState V} (hI : Inv 𝔍 S)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hQ2 : ∀ e ∈ Q, e.card = 2)
    {e : Finset V} (he : e ∈ Q) {T : Finset V} (hT : T ∈ S.A) (heT : ¬ e ⊆ T)
    {R : Finset (Finset V)} (hCR : S.C ⊆ R) :
    (((YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e))).card : ℝ) ≤
      3 + Xc (Ktil g 𝓑 e T U) R := by
  set Y := (YQ Q U S).filter (fun u => T ∈ threats 𝔍 S (insert u e)) with hY
  have hsplit := card_filter_add_card_filter_not (s := Y) (fun u => u ∈ T)
  have hin : (Y.filter (fun u => u ∈ T)).card ≤ 3 := by
    rw [← hA3 T hT]
    exact card_le_card fun u hu => (mem_filter.1 hu).2
  -- the vertices outside `T`
  set O := Y.filter (fun u => u ∉ T) with hO
  have hw : ∀ u ∈ O, ∃ 𝓔 ∈ 𝔍, T ∈ 𝓔 ∧ insert u e ∈ 𝓔 ∧ 𝓔 \ {T, insert u e} ⊆ R := by
    intro u hu
    obtain ⟨hY', huT⟩ := mem_filter.1 hu
    obtain ⟨huY, hthr⟩ := mem_filter.1 hY'
    have heu := (mem_YQ.1 huY).2 e he
    have hue := not_mem_edge_of_YQ hA3 hQ2 huY he
    unfold threats at hthr
    obtain ⟨-, -, hor⟩ := mem_filter.1 hthr
    rcases hor with h2 | ⟨𝓔, h𝓔, hsub⟩
    · exfalso
      have hsub' : insert u e ∩ T ⊆ e := by
        intro v hv
        obtain ⟨hv1, hv2⟩ := mem_inter.1 hv
        rcases mem_insert.1 hv1 with h | h
        · exact absurd (h ▸ hv2) huT
        · exact h
      have h3 := card_le_card hsub'
      have h4 : insert u e ∩ T = e := eq_of_subset_of_card_le hsub' (by rw [hQ2 e he]; omega)
      exact heT (h4 ▸ inter_subset_right)
    · have hT𝓔 : T ∈ 𝓔 := by
        by_contra hc
        refine hI.2.1 _ heu 𝓔 h𝓔 fun X hX => ?_
        rcases mem_insert.1 (hsub hX) with h | h
        · rw [h]; exact mem_insert_self _ _
        · rcases mem_insert.1 h with h' | h'
          · rw [h'] at hX; exact absurd hX hc
          · exact mem_insert_of_mem h'
      have hu𝓔 : insert u e ∈ 𝓔 := by
        by_contra hc
        refine hI.2.1 _ hT 𝓔 h𝓔 fun X hX => ?_
        rcases mem_insert.1 (hsub hX) with h | h
        · rw [h] at hX; exact absurd hX hc
        · exact h
      refine ⟨𝓔, h𝓔, hT𝓔, hu𝓔, fun X hX => ?_⟩
      obtain ⟨hX1, hX2⟩ := mem_sdiff.1 hX
      rcases mem_insert.1 (hsub hX1) with h | h
      · exact absurd (by rw [h]; simp) hX2
      · rcases mem_insert.1 h with h' | h'
        · exact absurd (by rw [h']; simp) hX2
        · exact hCR h'
  choose! 𝓔f h𝓔f hT𝓔f hu𝓔f hR𝓔f using hw
  have hjw : ∀ u ∈ O, ∃ j ∈ Icc 4 g, IsAbsConfig g j 𝓑 (𝓔f u) := fun u hu => h𝔍 _ (h𝓔f u hu)
  choose! jf hjf hjfA using hjw
  have hdom : (O.card : ℝ) ≤ Xc (Ktil g 𝓑 e T U) R := by
    rw [Ktil_eq]
    refine Xc_ge_card (Icc 4 g) (fun j => fan e U ×ˢ univ.filter (IsAbsConfig g j 𝓑))
      (fun _ d => d.1 ≠ T ∧ T ∈ d.2 ∧ d.1 ∈ d.2) (fun _ d => d.2 \ {T, d.1}) R O
      (fun u => (jf u, (insert u e, 𝓔f u))) (fun u hu => ?_) (fun u hu u' hu' heq => ?_)
    · obtain ⟨hY', _⟩ := mem_filter.1 hu
      obtain ⟨huY, _⟩ := mem_filter.1 hY'
      have hue := not_mem_edge_of_YQ hA3 hQ2 huY he
      refine ⟨hjf u hu, mem_product.2 ⟨mem_fan.2 ⟨u, (mem_YQ.1 huY).1, hue, rfl⟩,
        mem_filter.2 ⟨mem_univ _, hjfA u hu⟩⟩, ⟨fun h => heT (h ▸ subset_insert u e), hT𝓔f u hu,
        hu𝓔f u hu⟩, hR𝓔f u hu⟩
    · have h1 : insert u e = insert u' e := (Prod.ext_iff.1 (Prod.ext_iff.1 heq).2).1
      have hu1 := not_mem_edge_of_YQ hA3 hQ2 (mem_filter.1 (mem_filter.1 hu).1).1 he
      have hmem : u ∈ insert u' e := h1 ▸ mem_insert_self u e
      rcases mem_insert.1 hmem with h' | h'
      · exact h'
      · exact absurd h' hu1
  have hc : (Y.card : ℝ) = ((Y.filter (fun u => u ∈ T)).card : ℝ) + O.card := by
    rw [hO]; exact_mod_cast hsplit.symm
  have hin' : ((Y.filter (fun u => u ∈ T)).card : ℝ) ≤ 3 := by exact_mod_cast hin
  linarith

/-! ### The number of available triangles at a good time -/

theorem a_arith {E A0 t p r rl pmin δ : ℝ} (hE : 0 < E) (hA : 0 < A0) (hp : p = (E - 3 * t) / E)
    (hpm : pmin ≤ p) (hpmin : 0 < pmin) (hr : rl ≤ r) (hrl : 0 < rl) (hδ : δ ≤ 1 / 4) :
    3 / 4 * A0 * pmin ^ 3 * rl ≤ (1 - δ) * ((E / 3 - t) * (3 * (A0 / E) * p ^ 2 * r)) := by
  have hp0 : 0 < p := lt_of_lt_of_le hpmin hpm
  have e1 : (E / 3 - t) * (3 * (A0 / E) * p ^ 2 * r) = A0 * p ^ 3 * r := by
    rw [hp]; field_simp
  rw [e1]
  have h1 : pmin ^ 3 ≤ p ^ 3 := pow_le_pow_left₀ hpmin.le hpm 3
  have h2 : A0 * pmin ^ 3 * rl ≤ A0 * p ^ 3 * r :=
    mul_le_mul (mul_le_mul_of_nonneg_left h1 hA.le) hr hrl.le (by positivity)
  have h3 : 0 ≤ A0 * p ^ 3 * r := by have : 0 < r := lt_of_lt_of_le hrl hr; positivity
  nlinarith

omit [Fintype V] in
/-- At a time with `3(t + 1) ≤ (1 − p_min)|E|` at which the conclusion of Theorem 8.4 holds,
`|𝒜(t)| ≥ (3/4) p_min³ e^{−g²C} |𝒜(0)|`. -/
theorem card_A_ge_concl {Jf : ℕ → Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {g : ℕ}
    {δ h pmin C : ℝ} (hE2 : ∀ e ∈ E0, e.card = 2) (hA03 : ∀ T ∈ A0, T.card = 3)
    (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0) (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hC : 0 ≤ C)
    (hδ : δ ≤ 1 / 4) (hpmin : 0 < pmin)
    (hJ : ∀ j ∈ Icc 4 g, ((Jf j).card : ℝ) ≤ C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    {t : ℕ} {S : PState V} (hI : Inv ((Icc 4 g).biUnion Jf) S) (hAA : S.A ⊆ A0)
    (hcl : ConclAt Jf E0 A0 g δ h t S) (hU : (uncov E0 S).card + 3 * t = E0.card)
    (hcut : 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card) :
    3 / 4 * (A0.card : ℝ) * pmin ^ 3 * rlow g C ≤ S.A.card := by
  have hE : (0 : ℝ) < E0.card := by exact_mod_cast hE0
  have hA : (0 : ℝ) < A0.card := by exact_mod_cast hA0
  have hA3 : ∀ T ∈ S.A, T.card = 3 := fun T hT => hA03 T (hAA hT)
  have h3 := three_card_A_eq E0 hE2 hA3 (fun T hT => hA0E T (hAA hT)) hI.1
  obtain ⟨hAlo, -⟩ := card_A_near h3 hU hcl.1
  have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h3t : 3 * (t : ℝ) ≤ E0.card := by
    have : 0 ≤ pmin * E0.card := by positivity
    linarith
  have hr := exp_neg_rho_ge (g := g) (J := fun j => ((Jf j).card : ℝ)) hE hA hC
    (fun j _ => Nat.cast_nonneg _) hJ ht0 h3t
  rw [fedge_eq] at hAlo
  have hpm : pmin ≤ pt (E0.card : ℝ) t := by
    unfold pt; rw [le_div_iff₀ hE]; linarith
  have key := a_arith hE hA rfl hpm hpmin hr (Real.exp_pos _) hδ
  exact key.trans hAlo

/-! ### `CrudeQ` with high probability -/

open Classical in
/-- **`CrudeQ` with high probability** in the frame of Prop. 8.10 (`U_0 = V(K_N)`, `𝒟 = ∅`): if
the per-step counts of `CrudeQ` are dominated by `3 + X(𝔛_i)(ℛ)` with `2γ κ(𝔛_i)(2wλ) ≤ θ`, then
`Pr[Concl84 ∧ ∃ t ≤ L, 3(t + 1) ≤ (1 − p_min)|E| ∧ ¬CrudeQ(θ₃, 3 + θ) at t] ≤
(|I₃| + |I|) · 2(2gs)^{2gs}/γ^s`. -/
theorem crudeQ_whp {Jf : ℕ → Finset (Finset (Finset V))} {E0 A0 : Finset (Finset V)} {g : ℕ}
    {δ h pmin C : ℝ} {L : ℕ} (Q : Finset (Finset V)) (Us : Finset V)
    {F : ℕ → Finset (Finset (Finset V))} {jl : Finset (Finset V) → ℕ}
    {Sl : Finset (Finset V) → Finset (Finset V)} {y z : ℝ}
    (hind : Induced (fun _ => (univ : Finset V)) 0 g F ∅ A0 ((Icc 4 g).biUnion Jf) jl Sl)
    (hg : 4 ≤ g) (hz : 1 ≤ z)
    (hF : ∀ j, 4 ≤ j → j ≤ g → IsWellSpread (fun _ => (univ : Finset V)) 0 j y z (F j))
    (hE2 : ∀ e ∈ E0, e.card = 2) (hA0E : ∀ T ∈ A0, tEdges T ⊆ E0)
    (hJ2 : ∀ 𝓔 ∈ (Icc 4 g).biUnion Jf, 2 ≤ 𝓔.card)
    (hE0 : 0 < E0.card) (hA0 : 0 < A0.card) (hC : 0 ≤ C) (hδ : δ ≤ 1 / 4) (hpmin : 0 < pmin)
    (hJ : ∀ j ∈ Icc 4 g, ((Jf j).card : ℝ) ≤ C * (A0.card : ℝ) ^ (j - 2) / (E0.card : ℝ) ^ (j - 3))
    {w γ : ℝ} (hw : 1 ≤ 2 * w) (hγ : 0 < γ)
    (hwL : (L : ℝ) * Fintype.card V ≤ w * (3 / 4 * (A0.card : ℝ) * pmin ^ 3 * rlow g C))
    {ι : Type*} (I : Finset ι) (x : ι → Finset (Finset V) → ℕ) {th : ℝ} (hth0 : 0 ≤ th)
    (hxd : ∀ i ∈ I, ∀ S, 2 * g < S.card → x i S = 0)
    (hth : ∀ i ∈ I, 2 * γ * kappa (x i) (fun T => 2 * w * lamU (fun _ => (univ : Finset V)) 0 T) ≤ th)
    (hdom : ∀ (S : PState V) (R : Finset (Finset V)), Inv ((Icc 4 g).biUnion Jf) S → S.A ⊆ A0 →
      S.C ⊆ R → ∀ e ∈ Q, ∀ T ∈ S.A, ¬ e ⊆ T → ∃ i ∈ I,
        (((YQ Q Us S).filter (fun u => T ∈ threats ((Icc 4 g).biUnion Jf) S (insert u e))).card : ℝ) ≤
          3 + Xc (x i) R)
    (s : ℕ) :
    pProb (unifP L A0.card.factorial) (fun ω => Concl84 Jf E0 A0 g δ h ω ∧
      ∃ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card ∧
        ¬ CrudeQ ((Icc 4 g).biUnion Jf) Q Us (th3 g 0 z w γ) (3 + th)
          (run ((Icc 4 g).biUnion Jf) A0 t ω)) ≤
      (((idx3 (fun _ => (univ : Finset V)) 0).card + I.card : ℕ) : ℝ) *
        (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) := by
  set 𝔍 := (Icc 4 g).biUnion Jf with h𝔍
  set Uv : ℕ → Finset V := fun _ => (univ : Finset V) with hUv
  set Good : ℕ → PState V → Prop := fun t S => ConclAt Jf E0 A0 g δ h t S ∧
    (uncov E0 S).card + 3 * t = E0.card ∧ 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card with hGood
  set a : ℝ := 3 / 4 * (A0.card : ℝ) * pmin ^ 3 * rlow g C with ha_def
  have hA03 : ∀ T ∈ A0, T.card = 3 := fun T hT => (hind.htri T hT).1
  have hNpos : 0 < Fintype.card V := by
    obtain ⟨T, hT⟩ := card_pos.1 hA0
    have := hA03 T hT
    have := card_le_univ T
    omega
  have hN1 : 1 ≤ (Uv 0).card := by rw [hUv, card_univ]; exact hNpos
  have hNr : (0 : ℝ) < Fintype.card V := by exact_mod_cast hNpos
  have ha : 0 < a := by
    have : (0 : ℝ) < A0.card := by exact_mod_cast hA0
    have : 0 < rlow g C := Real.exp_pos _
    rw [ha_def]; positivity
  have hP : IsPMF (unifP L A0.card.factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hgood : ∀ θ : Unit, ∀ (t : ℕ) (ω : Fin ((fun _ : Unit => L) θ) →
      Fin ((fun _ : Unit => A0) θ).card.factorial),
      (fun _ : Unit => Good) θ t (run ((fun _ : Unit => 𝔍) θ) ((fun _ : Unit => A0) θ) t ω) →
      (fun _ : Unit => a) θ ≤ (run ((fun _ : Unit => 𝔍) θ) ((fun _ : Unit => A0) θ) t ω).A.card := by
    intro _ t ω hG
    obtain ⟨hcl, hU, hcut⟩ := hG
    exact card_A_ge_concl hE2 hA03 hA0E hE0 hA0 hC hδ hpmin hJ (inv_run 𝔍 A0 hJ2 ω t)
      (run_A_subset 𝔍 A0 ω t) hcl hU hcut
  have hlam : ∀ T : Finset V, lamU Uv 0 T = 1 / (Fintype.card V : ℝ) := fun T => by
    rw [lamU_of_sub (subset_univ T), hUv, card_univ]
  have hLa : ∀ θ : Unit, ∀ T ∈ (fun _ : Unit => A0) θ,
      ((fun _ : Unit => L) θ : ℝ) / (fun _ : Unit => a) θ ≤ w * lamU Uv 0 T := by
    intro _ T _
    show (L : ℝ) / a ≤ w * lamU Uv 0 T
    rw [hlam, div_le_iff₀ ha, mul_one_div, div_mul_eq_mul_div, le_div_iff₀ hNr]
    exact hwL
  have hw0 : 0 ≤ w := by linarith
  have hD : ∀ U' : Finset (Finset V), ∑ θ : Unit, (fun _ : Unit => (1 : ℝ)) θ *
      (if U' ⊆ (fun _ : Unit => (∅ : Finset (Finset V))) θ then 1 else 0) ≤
      w ^ U'.card * (∏ T ∈ U', lamU Uv 0 T + 0) := by
    intro U'
    simp only [Fintype.univ_unit, sum_singleton, one_mul, add_zero, subset_empty]
    split_ifs with h0
    · subst h0; simp
    · exact mul_nonneg (pow_nonneg hw0 _) (prod_nonneg fun T _ => lamU_nonneg T)
  have hd : 1 ≤ 2 * g := by omega
  have hbε : ∀ m ≤ 2 * g * s, (2 * w) ^ m * (0 : ℝ) ≤ (0 : ℝ) ^ m := fun m _ => by
    rw [mul_zero]; exact pow_nonneg le_rfl _
  have hε : (0 : ℝ) * (((univ : Finset (Finset V)).card + 1 : ℕ) : ℝ) ^ (2 * g) ≤ 1 := by
    rw [zero_mul]; norm_num
  have hFall := wellSpread_tri hF
  have hth3 : 0 ≤ th3 g 0 z w γ := by unfold th3; positivity
  -- the two union bounds
  have u3 := joint_union (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ : Unit => (∅ : Finset (Finset V))) (fun _ => 𝔍) (fun _ => A0) (fun _ => L)
    (fun _ => Good) (fun _ => a) (fun _ => ha) hgood (lamU Uv 0) hw0 le_rfl le_rfl
    lamU_nonneg lamU_le_one hLa hD (idx3 Uv 0) (fun i => K3 Uv 0 g F i.1 i.2)
    (fun _ => th3 g 0 z w γ) (d := 2 * g) (s := s) (Ws := univ)
    (fun _ _ _ _ => subset_univ _) hd
    (fun i _ S hS => by
      by_contra hne
      have := (K3_supp hFall hne).2
      omega) hε hbε hγ (fun _ _ => hth3)
    (fun i _ => kappa_K3_le isVortex_univ hN1 hw hγ hz hF i.1 i.2)
  have ux := joint_union (fun _ : Unit => (1 : ℝ)) (fun _ => zero_le_one)
    (fun _ : Unit => (∅ : Finset (Finset V))) (fun _ => 𝔍) (fun _ => A0) (fun _ => L)
    (fun _ => Good) (fun _ => a) (fun _ => ha) hgood (lamU Uv 0) hw0 le_rfl le_rfl
    lamU_nonneg lamU_le_one hLa hD I x (fun _ => th) (d := 2 * g) (s := s) (Ws := univ)
    (fun _ _ _ _ => subset_univ _) hd hxd hε hbε hγ (fun _ _ => hth0) hth
  simp only [Fintype.univ_unit, sum_singleton, one_mul] at u3 ux
  -- the excess events
  set R : (Fin L → Fin A0.card.factorial) → Finset (Finset V) := fun ω =>
    ∅ ∪ cStop 𝔍 A0 Good ω with hR
  have hsub : ∀ ω : Fin L → Fin A0.card.factorial, (Concl84 Jf E0 A0 g δ h ω ∧
      ∃ t ≤ L, 3 * ((t : ℝ) + 1) ≤ (1 - pmin) * E0.card ∧
        ¬ CrudeQ 𝔍 Q Us (th3 g 0 z w γ) (3 + th) (run 𝔍 A0 t ω)) →
      (∃ i ∈ idx3 Uv 0, th3 g 0 z w γ < Xc (K3 Uv 0 g F i.1 i.2) (R ω)) ∨
        (∃ i ∈ I, th < Xc (x i) (R ω)) := by
    rintro ω ⟨hC84, t, ht, hcut, hnot⟩
    have hG : ∀ i < t, Good i (run 𝔍 A0 i ω) := by
      intro i hi
      have hiL : i ≤ L := by omega
      refine ⟨hC84.2 i hiL, card_uncov_run 𝔍 A0 E0 hA03 hA0E hJ2 ω i
        ⟨hiL, fun s' hs' => card_pos.2 (hC84.1 s' (by omega))⟩, ?_⟩
      have : (i : ℝ) + 1 ≤ t := by exact_mod_cast hi
      linarith
    set S := run 𝔍 A0 t ω with hS
    have hCR : S.C ⊆ R ω := (C_subset_cStop 𝔍 A0 Good ω ht hG).trans subset_union_right
    have hDR : (∅ : Finset (Finset V)) ⊆ R ω := empty_subset _
    have hI : Inv 𝔍 S := inv_run 𝔍 A0 hJ2 ω t
    have hAA : S.A ⊆ A0 := run_A_subset 𝔍 A0 ω t
    unfold CrudeQ at hnot
    rw [not_and_or] at hnot
    rcases hnot with h1 | h1
    · left
      push_neg at h1
      obtain ⟨T, hT, T', hT', hne, hlt⟩ := h1
      have hb := card_cfgThr_inter_le hind hAA hDR hCR hT hT' hne
      have hmem : (T, T') ∈ idx3 Uv 0 := by
        unfold idx3 triU
        exact mem_product.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hA03 T (hAA hT)⟩,
          mem_powersetCard.2 ⟨subset_univ _, hA03 T' (hAA hT')⟩⟩
      exact ⟨(T, T'), hmem, lt_of_lt_of_le hlt hb⟩
    · right
      push_neg at h1
      obtain ⟨e, he, T, hT, heT, hlt⟩ := h1
      obtain ⟨i, hi, hle⟩ := hdom S (R ω) hI hAA hCR e he T hT heT
      exact ⟨i, hi, by linarith⟩
  refine (pProb_mono hP hsub).trans ((pProb_or_le hP _ _).trans ?_)
  have e1 := u3
  have e2 := ux
  calc _ ≤ ((idx3 Uv 0).card : ℝ) * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) +
        (I.card : ℝ) * (2 * ((2 * g * s : ℕ) : ℝ) ^ (2 * g * s) / γ ^ s) := add_le_add e1 e2
    _ = _ := by push_cast; ring

end KSSS.P810
