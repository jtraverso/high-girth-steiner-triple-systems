/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9B2W

/-!
# §9.1: property A4 (link overlaps)

Proof of Prop. 9.6, §9.1, "Counting extensions of edges": for `u ≠ w` in `U_{k+1}`, the number of
`v ∈ U_k ∖ U_{k+1}` with `vu, vw ∈ G ∖ E(𝓜*)` (`linkOv`) is small with high probability.

For a set `𝒱` of such `v`, the `2|𝒱|` edges `Y = {vu, vw : v ∈ 𝒱}` are crossing; each is either in
the reserve `R` (probability `r`, independently) or in `G*` and uncovered by `𝓜*` (A3 with
`Ds = ∅`): `Pr[𝒱 ⊆ linkOv] ≤ E_R[a₂^{|Y ∖ R|}] + 2h₈₁ ≤ (r + a₂)^{2|𝒱|} + 2h₈₁` (`a2_link_joint`),
and Corollary 2.7 (`tail_rand`, on the composed space `Σ_R Ω_proc(R)`) gives

* **`a4_whp`**: `Pr_{R, proc}[good ∧ |linkOv| ≥ 2γ max((r + a₂)²|U_k ∖ U_{k+1}|, 1)] ≤ s^s/γ^s`.

In the paper: `r = n^{−θ}`, `a₂ = n^{−β+o(1)}`, so the threshold is `n^{1−2θ+o(1)}` (with
`γ = n^{o(1)}`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The vertices `v ∈ U_k ∖ U_{k+1}` with `vu, vw ∈ G` both uncovered by `𝓜*`. -/
def linkOv (U : ℕ → Finset V) (k : ℕ) (G Ms : Finset (Finset V)) (u w : V) : Finset V :=
  (U k \ U (k + 1)).filter (fun v => ({v, u} : Finset V) ∈ G ∧ ({v, w} : Finset V) ∈ G ∧
    ({v, u} : Finset V) ∉ edgesOf Ms ∧ ({v, w} : Finset V) ∉ edgesOf Ms)

/-- The edges `vu, vw` of a set of vertices `v`. -/
def linkY (S : Finset V) (u w : V) : Finset (Finset V) :=
  S.biUnion (fun v => {({v, u} : Finset V), {v, w}})

theorem card_filter_sub {T S : Finset V} (h : S ⊆ T) :
    ((univ : Finset ↥T).filter (fun v => v.1 ∈ S)).card = S.card :=
  card_bij (fun v _ => v.1) (fun v hv => (mem_filter.1 hv).2)
    (fun _ _ _ _ hab => Subtype.ext hab)
    (fun x hx => ⟨⟨x, h hx⟩, mem_filter.2 ⟨mem_univ _, hx⟩, rfl⟩)

theorem pair_eq_left {v v' u : V} (hv : v ≠ u) (hv' : v' ≠ u)
    (h : ({v, u} : Finset V) = {v', u}) : v = v' := by
  have : v ∈ ({v', u} : Finset V) := h ▸ (by simp)
  simp only [mem_insert, mem_singleton] at this
  rcases this with h1 | h1
  · exact h1
  · exact absurd h1 hv

/-- `|Y| = 2|S|` for `S ⊆ U_k ∖ U_{k+1}` and distinct `u, w ∈ U_{k+1}`. -/
theorem card_linkY {U : ℕ → Finset V} {k : ℕ} {S : Finset V} (hS : S ⊆ U k \ U (k + 1)) {u w : V}
    (huw : u ≠ w) (hu : u ∈ U (k + 1)) (hw : w ∈ U (k + 1)) : (linkY S u w).card = 2 * S.card := by
  have hne : ∀ v ∈ S, v ≠ u ∧ v ≠ w := fun v hv => by
    have := (mem_sdiff.1 (hS hv)).2
    exact ⟨fun h => this (h ▸ hu), fun h => this (h ▸ hw)⟩
  unfold linkY
  rw [card_biUnion]
  · rw [sum_congr rfl fun v hv => ?_, sum_const, smul_eq_mul, mul_comm]
    rw [card_pair]
    intro h
    have : w ∈ ({v, u} : Finset V) := h ▸ (by simp)
    simp only [mem_insert, mem_singleton] at this
    rcases this with h1 | h1
    · exact (hne v hv).2 h1.symm
    · exact huw h1.symm
  · intro v hv v' hv' hvv'
    change Disjoint ({{v, u}, {v, w}} : Finset (Finset V)) {{v', u}, {v', w}}
    rw [disjoint_left]
    intro e he he'
    simp only [mem_insert, mem_singleton] at he he'
    have hv1 := hne v hv
    have hv2 := hne v' hv'
    have key : ∀ x y : V, x ≠ u → x ≠ w → y ≠ u → y ≠ w → ∀ z ∈ ({u, w} : Finset V),
        ∀ z' ∈ ({u, w} : Finset V), ({x, z} : Finset V) = {y, z'} → x = y := by
      intro x y hxu hxw hyu hyw z hz z' hz' h
      have : x ∈ ({y, z'} : Finset V) := h ▸ (by simp)
      simp only [mem_insert, mem_singleton] at this hz hz'
      rcases this with h1 | h1
      · exact h1
      · rcases hz' with rfl | rfl
        · exact absurd h1 hxu
        · exact absurd h1 hxw
    rcases he with rfl | rfl <;> rcases he' with h2 | h2
    · exact hvv' (key v v' hv1.1 hv1.2 hv2.1 hv2.2 u (by simp) u (by simp) h2)
    · exact hvv' (key v v' hv1.1 hv1.2 hv2.1 hv2.2 u (by simp) w (by simp) h2)
    · exact hvv' (key v v' hv1.1 hv1.2 hv2.1 hv2.2 w (by simp) u (by simp) h2)
    · exact hvv' (key v v' hv1.1 hv1.2 hv2.1 hv2.2 w (by simp) w (by simp) h2)

/-- `E_R[a^{|Y ∖ R|}] ≤ (r + a)^{|Y|}` for the reserve coins. -/
theorem resR_pow_le {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V)) {r a : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (Y : Finset (Finset V)) :
    ∑ R, pw (bernLaw (resPi U k r)) R * a ^ (Y \ resR U k G R).card ≤ (r + a) ^ Y.card := by
  classical
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hπr : ∀ e, resPi U k r e ≤ r := fun e => by unfold resPi; split_ifs <;> linarith
  have hpmf := isPMF_bernLaw hπ
  set gf : Finset V → Bool → ℝ := fun y b => if y ∈ Y ∧ b = false then a else 1 with hgf
  have hpt : ∀ R : Finset V → Bool, a ^ (Y \ resR U k G R).card ≤ ∏ y, gf y (R y) := by
    intro R
    have hprod : ∏ y, gf y (R y) = a ^ (univ.filter (fun y => y ∈ Y ∧ R y = false)).card := by
      simp only [hgf]
      rw [prod_ite, prod_const, prod_const_one, mul_one]
    rw [hprod]
    refine pow_le_pow_of_le_one ha0 ha1 (card_le_card fun y hy => ?_)
    obtain ⟨-, hyY, hyR⟩ := mem_filter.1 hy
    refine mem_sdiff.2 ⟨hyY, fun hR => ?_⟩
    have := (mem_filter.1 hR).2.2
    rw [hyR] at this
    exact Bool.false_ne_true this
  have hE := pE_prod (P := bernLaw (resPi U k r)) gf
  unfold pE at hE
  calc ∑ R, pw (bernLaw (resPi U k r)) R * a ^ (Y \ resR U k G R).card
      ≤ ∑ R, pw (bernLaw (resPi U k r)) R * ∏ y, gf y (R y) :=
        sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hpt R) (pw_nonneg hpmf R)
    _ = ∏ y, ∑ b, bernLaw (resPi U k r) y b * gf y b := hE
    _ ≤ ∏ y, (if y ∈ Y then r + a else 1) := by
        refine prod_le_prod₀ (fun y _ => ?_) fun y _ => ?_
        · exact sum_nonneg fun b _ => mul_nonneg (hpmf.1 y b) (by
            simp only [hgf]; split_ifs <;> linarith)
        · rw [Fintype.sum_bool]
          simp only [hgf, bernLaw]
          by_cases hy : y ∈ Y
          · simp only [hy, true_and, if_true]
            norm_num
            have := hπ y
            nlinarith [hπr y]
          · simp only [hy, false_and, if_false, mul_one]
            norm_num
    _ = (r + a) ^ Y.card := by
        rw [prod_ite, prod_const, prod_const_one, mul_one, filter_mem_eq_inter, univ_inter]

/-- **The joint bound for A4** at one outcome of `R` on the good event. -/
theorem a4_joint_R {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)} {p q β8 K8 b α8 a2 : ℝ}
    {Jf : ℕ → Finset (Finset (Finset V))} (R : Finset V → Bool)
    (hA3 : ¬ A3fail g U k β8 K8 b α8 (GsOf U k G R) (AsOf U k G A p q R) Jf)
    (hρ0 : 0 ≤ K8 * ((((GsOf U k G R).card : ℝ) - 3 * Lp U k β8 (GsOf U k G R)) /
      (GsOf U k G R).card))
    (hρ : K8 * ((((GsOf U k G R).card : ℝ) - 3 * Lp U k β8 (GsOf U k G R)) /
      (GsOf U k G R).card) ≤ a2)
    {S : Finset V} (hS : S ⊆ U k \ U (k + 1)) {u w : V} (hu : u ∈ U (k + 1))
    (hw : w ∈ U (k + 1)) :
    ∑ ω : Fin (Lp U k β8 (GsOf U k G R)) → Fin (AsOf U k G A p q R).card.factorial,
      pw (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) ω *
      (if S ⊆ linkOv U k G (MsOf g U k β8 Jf (GsOf U k G R) (AsOf U k G A p q R) ω) u w
        then 1 else 0) ≤
      a2 ^ (linkY S u w \ resR U k G R).card + 2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
  classical
  set E0 := GsOf U k G R
  set A0 := AsOf U k G A p q R
  set ρ := K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card)
  set Y := linkY S u w
  have hpmf : IsPMF (unifP (Lp U k β8 E0) A0.card.factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hh0 := h81_nonneg (Fintype.card V) (U k).card b α8 β8
  by_cases hYG : Y ⊆ G
  · -- the edges of `Y` outside `R` are in `G*`
    have hEs : Y \ resR U k G R ⊆ E0 := by
      intro e he
      obtain ⟨heY, heR⟩ := mem_sdiff.1 he
      refine mem_Gstar.2 ⟨hYG heY, heR, fun hsub => ?_⟩
      obtain ⟨v, hv, he'⟩ := mem_biUnion.1 heY
      have hvU := (mem_sdiff.1 (hS hv)).2
      simp only [mem_insert, mem_singleton] at he'
      rcases he' with rfl | rfl <;> exact hvU (hsub (by simp))
    unfold A3fail at hA3
    push_neg at hA3
    have h3 := hA3 (Lp U k β8 E0) le_rfl ∅ (empty_subset _) (Y \ resR U k G R) hEs
    rw [card_empty, pow_zero, one_mul] at h3
    have hpow : ρ ^ (Y \ resR U k G R).card ≤ a2 ^ (Y \ resR U k G R).card :=
      pow_le_pow_left₀ hρ0 hρ _
    refine le_trans ?_ (h3.trans (by linarith))
    unfold pProb pE
    refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf ω)
    by_cases c1 : S ⊆ linkOv U k G (MsOf g U k β8 Jf E0 A0 ω) u w
    · have hd : Disjoint (Y \ resR U k G R) (edgesOf (MsOf g U k β8 Jf E0 A0 ω)) := by
        refine disjoint_left.2 fun e he heM => ?_
        obtain ⟨heY, -⟩ := mem_sdiff.1 he
        obtain ⟨v, hv, he'⟩ := mem_biUnion.1 heY
        obtain ⟨-, -, -, h1, h2⟩ := mem_filter.1 (c1 hv)
        simp only [mem_insert, mem_singleton] at he'
        rcases he' with rfl | rfl
        · exact h1 heM
        · exact h2 heM
      unfold MsOf at hd
      rw [if_pos c1]
      beta_reduce
      rw [if_pos ⟨empty_subset _, hd⟩]
    · rw [if_neg c1]
      beta_reduce
      split_ifs <;> norm_num
  · -- the event is impossible
    refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_))
      (add_nonneg (pow_nonneg (hρ0.trans hρ) _) (by linarith))
    rw [if_neg, mul_zero]
    intro hsub
    apply hYG
    intro e heY
    obtain ⟨v, hv, he'⟩ := mem_biUnion.1 heY
    obtain ⟨-, h1, h2, -⟩ := mem_filter.1 (hsub hv)
    simp only [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact h1
    · exact h2

open Classical in
/-- **A4 (link overlaps)**: for `u ≠ w` in `U_{k+1}`, on the good event the number of
`v ∈ U_k ∖ U_{k+1}` with `vu, vw` uncovered by `𝓜*` is below `2γ max((r + a₂)²|U_k ∖ U_{k+1}|, 1)`
with probability `≥ 1 − s^s/γ^s` over `(R, process)`. -/
theorem a4_whp {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {G A : Finset (Finset V)}
    {p q r β8 K8 b α8 a2 ε γ : ℝ} {s : ℕ}
    (Jf : (Finset V → Bool) → ℕ → Finset (Finset (Finset V))) (gd : (Finset V → Bool) → Prop)
    (hgd : ∀ R, gd R → ¬ A3fail g U k β8 K8 b α8 (GsOf U k G R) (AsOf U k G A p q R) (Jf R) ∧
      0 ≤ K8 * ((((GsOf U k G R).card : ℝ) - 3 * Lp U k β8 (GsOf U k G R)) /
        (GsOf U k G R).card) ∧
      K8 * ((((GsOf U k G R).card : ℝ) - 3 * Lp U k β8 (GsOf U k G R)) /
        (GsOf U k G R).card) ≤ a2)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) {u w : V} (huw : u ≠ w)
    (hu : u ∈ U (k + 1)) (hw : w ∈ U (k + 1)) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hεW : ε * (((U k \ U (k + 1)).card + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α8 β8 ≤ ε ^ s) (hγ : 0 < γ) :
    ∑ R, pw (bernLaw (resPi U k r)) R *
      ∑ ω : Fin (Lp U k β8 (GsOf U k G R)) → Fin (AsOf U k G A p q R).card.factorial,
        pw (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) ω *
        (if gd R ∧ 2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤
          ((linkOv U k G (MsOf g U k β8 (Jf R) (GsOf U k G R) (AsOf U k G A p q R) ω) u w).card : ℝ)
          then 1 else 0) ≤
      (s : ℝ) ^ s / γ ^ s := by
  have hRHS : 0 ≤ (s : ℝ) ^ s / γ ^ s := by positivity
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hpmfR := isPMF_bernLaw hπ
  have hpmfp : ∀ R : Finset V → Bool,
      IsPMF (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) :=
    fun R => isPMF_unifP (Nat.factorial_pos _)
  set Ms : (R : Finset V → Bool) →
      (Fin (Lp U k β8 (GsOf U k G R)) → Fin (AsOf U k G A p q R).card.factorial) →
        Finset (Finset V) :=
    fun R ω => MsOf g U k β8 (Jf R) (GsOf U k G R) (AsOf U k G A p q R) ω with hMs
  have hthr : 0 < 2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 :=
    mul_pos (by linarith) (lt_of_lt_of_le one_pos (le_max_right _ _))
  by_cases hW : Nonempty ↥(U k \ U (k + 1))
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun R _ => ?_)) hRHS
    rw [sum_eq_zero fun ω _ => ?_, mul_zero]
    rw [if_neg, mul_zero]
    rintro ⟨-, h⟩
    have h0 : (linkOv U k G (Ms R ω) u w).card = 0 := by
      refine card_eq_zero.2 (eq_empty_of_forall_notMem fun v hv => hW ⟨⟨v, ?_⟩⟩)
      exact (mem_filter.1 hv).1
    rw [h0, Nat.cast_zero] at h
    linarith
  set W := ↥(U k \ U (k + 1))
  set Ω := Σ R : Finset V → Bool,
    (Fin (Lp U k β8 (GsOf U k G R)) → Fin (AsOf U k G A p q R).card.factorial)
  set μ : Ω → ℝ := fun x => pw (bernLaw (resPi U k r)) x.1 *
    pw (unifP (Lp U k β8 (GsOf U k G x.1)) (AsOf U k G A p q x.1).card.factorial) x.2 with hμd
  set Rs : Ω → Finset W := fun x =>
    if gd x.1 then (univ : Finset W).filter (fun v => v.1 ∈ linkOv U k G (Ms x.1 x.2) u w)
    else ∅ with hRsd
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (pw_nonneg hpmfR _) (pw_nonneg (hpmfp _) _)
  have hμ1 : ∑ x, μ x = 1 :=
    sigma_mass (fun R => pw (bernLaw (resPi U k r)) R)
      (fun R ω => pw (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) ω)
      (sum_pw hpmfR) fun R => sum_pw (hpmfp R)
  have hcardW : Fintype.card W = (U k \ U (k + 1)).card := Fintype.card_coe _
  have hεW' : ε * ((Fintype.card W + 1 : ℕ) : ℝ) ≤ 1 := by rw [hcardW]; exact hεW
  have hpr : ∀ U' : Finset W, 1 ≤ U'.card → U'.card ≤ s →
      ∑ x, μ x * (if U' ⊆ Rs x then 1 else 0) ≤
        ((r + a2) ^ 2) ^ U'.card + 2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
    intro U' hU1 _
    set S : Finset V := U'.map (Function.Embedding.subtype _) with hSd
    have hS : S ⊆ U k \ U (k + 1) := fun v hv => by
      obtain ⟨v', -, rfl⟩ := mem_map.1 hv; exact v'.2
    have hSc : S.card = U'.card := card_map _
    have hY := card_linkY hS huw hu hw
    have h1 := sum_sigma_weight (fun R => pw (bernLaw (resPi U k r)) R)
      (fun R ω => pw (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) ω)
      (fun x => if U' ⊆ Rs x then (1 : ℝ) else 0)
    rw [h1]
    have hle : ∀ R, ∑ ω, pw (unifP (Lp U k β8 (GsOf U k G R))
        (AsOf U k G A p q R).card.factorial) ω * (if U' ⊆ Rs ⟨R, ω⟩ then (1 : ℝ) else 0) ≤
        a2 ^ (linkY S u w \ resR U k G R).card + 2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
      intro R
      by_cases hg : gd R
      · obtain ⟨hA3, hρ0, hρ⟩ := hgd R hg
        refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_
          (pw_nonneg (hpmfp R) ω)) (a4_joint_R (Jf := Jf R) R hA3 hρ0 hρ hS hu hw)
        simp only [hRsd, if_pos hg]
        split_ifs with c1 c2 <;> try norm_num
        exfalso; apply c2
        intro v hv
        obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
        exact (mem_filter.1 (c1 hv')).2
      · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by
          have := h81_nonneg (Fintype.card V) (U k).card b α8 β8; positivity)
        simp only [hRsd, if_neg hg]
        rw [if_neg, mul_zero]
        intro h
        obtain ⟨v, hv⟩ := card_pos.1 (by omega : 0 < U'.card)
        exact notMem_empty _ (h hv)
    calc ∑ R, pw (bernLaw (resPi U k r)) R * ∑ ω, pw (unifP (Lp U k β8 (GsOf U k G R))
          (AsOf U k G A p q R).card.factorial) ω * (if U' ⊆ Rs ⟨R, ω⟩ then (1 : ℝ) else 0)
        ≤ ∑ R, pw (bernLaw (resPi U k r)) R * (a2 ^ (linkY S u w \ resR U k G R).card +
          2 * h81 (Fintype.card V) (U k).card b α8 β8) :=
          sum_le_sum fun R _ => mul_le_mul_of_nonneg_left (hle R) (pw_nonneg hpmfR R)
      _ = ∑ R, pw (bernLaw (resPi U k r)) R * a2 ^ (linkY S u w \ resR U k G R).card +
          2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
          simp only [mul_add, sum_add_distrib]
          rw [← sum_mul, sum_pw hpmfR, one_mul]
      _ ≤ ((r + a2) ^ 2) ^ U'.card + 2 * h81 (Fintype.card V) (U k).card b α8 β8 := by
          have := resR_pow_le (U := U) (k := k) G hr0 hr1 ha20 ha21 (linkY S u w)
          rw [hY, hSc, pow_mul] at this
          linarith
  have ht := tail_rand μ hμ0 hμ1 Rs (pow_nonneg (by linarith) 2) hε0 hε1 hεW' hh hγ hpr
  refine le_trans ?_ ht
  rw [← sum_sigma_weight (fun R => pw (bernLaw (resPi U k r)) R)
      (fun R ω => pw (unifP (Lp U k β8 (GsOf U k G R)) (AsOf U k G A p q R).card.factorial) ω)
      (fun x => if gd x.1 ∧ 2 * γ * max ((r + a2) ^ 2 * ((U k \ U (k + 1)).card : ℝ)) 1 ≤
          ((linkOv U k G (Ms x.1 x.2) u w).card : ℝ) then (1 : ℝ) else 0)]
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (hμ0 x)
  by_cases hg : gd x.1
  · have hc : ((Rs x).card : ℝ) = ((linkOv U k G (Ms x.1 x.2) u w).card : ℝ) := by
      simp only [hRsd, if_pos hg]
      exact_mod_cast card_filter_sub (S := linkOv U k G (Ms x.1 x.2) u w)
        (fun v hv => (mem_filter.1 hv).1)
    rw [hc, hcardW]
    split_ifs with c1 c2 <;> first | exact absurd c1.2 c2 | norm_num
  · rw [if_neg (fun h => hg h.1)]
    exact ite_nonneg01 _

end KSSS.Sec9
