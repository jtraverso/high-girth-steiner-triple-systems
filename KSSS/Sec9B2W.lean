/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9A2

/-!
# §9.2: property B2, the pointwise split and the single failure terms

* **`b2_split`**: at one outcome, `1[¬B2]` is at most the sum of four failure indicators: the
  good event of A3 fails; some internal edge `f ∈ G` has fewer than `c₀` basic candidates; some
  vertex meets more than `D₁` leftover edges (on the good event); some `X(𝔏_{f,j})(ℛ)` exceeds its
  threshold `thr j`. This is `b2_det` read contrapositively, with `D₂ = Σ_j thr j`.
* `nest_add`, `nest_dep1`, `nest_dep2`: the nested expectation of a sum, and of functions that do
  not depend on the last coordinates;
* `sum2_le`: averaging a uniformly bounded quantity over two probability measures;
* **`basic_term`**: the basic-candidate failure for one pair `f` (`basic_lower` over `R`);
* **`deg_term`**: the leftover-degree failure at one vertex (`degL_tail` over the process).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem ite_nonneg01 (P : Prop) [Decidable P] : 0 ≤ (if P then (1 : ℝ) else 0) := by
  split_ifs <;> norm_num

theorem ite_nonneg10 (P : Prop) [Decidable P] : 0 ≤ (if P then (0 : ℝ) else 1) := by
  split_ifs <;> norm_num

theorem leftE_sub {U : ℕ → Finset V} {k : ℕ} {G Ms : Finset (Finset V)} :
    leftE U k G Ms ⊆ G := fun _ hf => (mem_filter.1 (mem_sdiff.1 hf).1).1

open Classical in
/-- **B2, pointwise split** (`b2_det` read contrapositively). -/
theorem b2_split {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D Ms : Finset (Finset V)} (ω : Finset V → Bool) {c m : ℕ} (hc : 0 < c)
    (ωg : Fin m → Fin (Fintype.card V).factorial)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hGID : Disjoint G (edgesOf (I ∪ D))) (hIG4 : ∀ T ∈ A, AvoidsF g F (insert T (I ∪ D)))
    (hAv : AvoidsF g F (I ∪ D ∪ Ms)) (hm : G.card ≤ m) (P : Finset (Finset V))
    (hP : ∀ f ∈ G, f ⊆ U k \ U (k + 1) → f ∈ P) (gd : Prop) [Decidable gd] {c0 D1 : ℝ} (thr : ℕ → ℝ)
    (hcc : (c : ℝ) ≤ c0 - ∑ j ∈ Icc 4 g, thr j - 2 * D1) :
    (if leftE U k G Ms ⊆ edgesOf (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg) then (0 : ℝ)
      else 1) ≤
      (if gd then 0 else 1) +
      ∑ f ∈ P, (if f ∈ G ∧ ((basicG A (resR U k G ω) f).card : ℝ) < c0 then 1 else 0) +
      ∑ v : V, (if gd ∧ D1 < ((degL (leftE U k G Ms) v).card : ℝ) then 1 else 0) +
      ∑ f ∈ P, ∑ j ∈ Icc 4 g, (if thr j < Xc (Lcfg U k (F j) f)
        (rSet I D (resR U k G ω) Ms (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg))
        then 1 else 0) := by
  have hMd : MdOf U k g F G A (resR U k G ω) I D Ms c m ωg =
      Mdag g F A (resR U k G ω) (I ∪ D ∪ Ms) (leftE U k G Ms) c m ωg := by
    unfold MdOf MdS; rw [if_pos (grAmb_inst hG hA ω)]
  have n1 := ite_nonneg10 gd
  have n2 := sum_nonneg fun f (_ : f ∈ P) =>
    ite_nonneg01 (f ∈ G ∧ ((basicG A (resR U k G ω) f).card : ℝ) < c0)
  have n3 := sum_nonneg fun v (_ : v ∈ (univ : Finset V)) =>
    ite_nonneg01 (gd ∧ D1 < ((degL (leftE U k G Ms) v).card : ℝ))
  have n4 := sum_nonneg fun f (_ : f ∈ P) => sum_nonneg fun j (_ : j ∈ Icc 4 g) =>
    ite_nonneg01 (thr j < Xc (Lcfg U k (F j) f)
      (rSet I D (resR U k G ω) Ms (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg)))
  by_cases hB2 : leftE U k G Ms ⊆ edgesOf (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg)
  · rw [if_pos hB2]; linarith
  rw [if_neg hB2]
  by_cases hgd : gd
  swap
  · rw [if_neg hgd]; linarith
  by_cases hbas : ∃ f ∈ P, f ∈ G ∧ ((basicG A (resR U k G ω) f).card : ℝ) < c0
  · obtain ⟨f, hf, hf'⟩ := hbas
    have h := single_le_sum (f := fun f => if f ∈ G ∧ ((basicG A (resR U k G ω) f).card : ℝ) < c0
      then (1 : ℝ) else 0) (fun f _ => ite_nonneg01 _) hf
    simp only [if_pos hf'] at h
    linarith
  by_cases hdg : ∃ v, gd ∧ D1 < ((degL (leftE U k G Ms) v).card : ℝ)
  · obtain ⟨v, hv⟩ := hdg
    have h := single_le_sum (f := fun v => if gd ∧ D1 < ((degL (leftE U k G Ms) v).card : ℝ)
      then (1 : ℝ) else 0) (fun v _ => ite_nonneg01 _) (mem_univ v)
    simp only [if_pos hv] at h
    linarith
  by_cases hfb : ∃ f ∈ P, ∃ j ∈ Icc 4 g, thr j < Xc (Lcfg U k (F j) f)
      (rSet I D (resR U k G ω) Ms (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg))
  · obtain ⟨f, hf, j, hj, hfj⟩ := hfb
    have h1 := single_le_sum (f := fun j => if thr j < Xc (Lcfg U k (F j) f)
      (rSet I D (resR U k G ω) Ms (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg))
      then (1 : ℝ) else 0) (fun j _ => ite_nonneg01 _) hj
    simp only [if_pos hfj] at h1
    have h2 := single_le_sum (f := fun f => ∑ j ∈ Icc 4 g, if thr j < Xc (Lcfg U k (F j) f)
      (rSet I D (resR U k G ω) Ms (MdOf U k g F G A (resR U k G ω) I D Ms c m ωg))
      then (1 : ℝ) else 0) (fun f _ => sum_nonneg fun j _ => ite_nonneg01 _) hf
    linarith
  exfalso
  apply hB2
  push_neg at hbas hdg hfb
  rw [hMd]
  refine b2_det (D2 := ∑ j ∈ Icc 4 g, thr j) ω hc ωg hG hA hGID hIG4 hAv
    ((card_le_card leftE_sub).trans hm) ?_ ?_ (fun v => hdg v hgd) hcc
  · intro f hf
    obtain ⟨hfG, hfU⟩ := mem_filter.1 (mem_sdiff.1 hf).1
    exact hbas f (hP f hfG hfU) hfG
  · intro f hf
    obtain ⟨hfG, hfU⟩ := mem_filter.1 (mem_sdiff.1 hf).1
    refine sum_le_sum fun j hj => ?_
    have h := hfb f (hP f hfG hfU) j hj
    rw [hMd] at h
    exact h

section NestTools

variable {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
  [∀ x, Fintype (Ωp x)]

theorem nest_add (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) (μg : Ωg → ℝ)
    (f g : E → ∀ x, Ωp x → Ωg → ℝ) :
    nest Pe μ μp μg (fun e x ω ω' => f e x ω ω' + g e x ω ω') =
      nest Pe μ μp μg f + nest Pe μ μp μg g := by
  unfold nest
  simp only [mul_add, sum_add_distrib]

theorem nest_dep2 (Pe : E → ℝ) (μ : X → ℝ) (μp : ∀ x, Ωp x → ℝ) {μg : Ωg → ℝ}
    (hμg : ∑ ω', μg ω' = 1) (h : E → ∀ x, Ωp x → ℝ) :
    nest Pe μ μp μg (fun e x ω _ => h e x ω) = ∑ e, Pe e * ∑ x, μ x * ∑ ω, μp x ω * h e x ω := by
  unfold nest
  simp only [← sum_mul, hμg, one_mul]

theorem nest_dep1 (Pe : E → ℝ) (μ : X → ℝ) {μp : ∀ x, Ωp x → ℝ} {μg : Ωg → ℝ}
    (hμp : ∀ x, ∑ ω, μp x ω = 1) (hμg : ∑ ω', μg ω' = 1) (h : E → X → ℝ) :
    nest Pe μ μp μg (fun e x _ _ => h e x) = ∑ e, Pe e * ∑ x, μ x * h e x := by
  rw [nest_dep2 Pe μ μp hμg (fun e x _ => h e x)]
  simp only [← sum_mul, hμp, one_mul]

/-- Averaging a quantity bounded on the support over two probability measures. -/
theorem sum2_le {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1) {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hμ1 : ∑ x, μ x = 1) (H : E → X → ℝ) {B : ℝ}
    (h : ∀ e x, μ x ≠ 0 → H e x ≤ B) : ∑ e, Pe e * ∑ x, μ x * H e x ≤ B := by
  have h1 : ∀ e, ∑ x, μ x * H e x ≤ B := fun e => by
    calc ∑ x, μ x * H e x ≤ ∑ x, μ x * B := sum_le_sum fun x _ => by
          by_cases hx : μ x = 0
          · rw [hx, zero_mul, zero_mul]
          · exact mul_le_mul_of_nonneg_left (h e x hx) (hμ x)
      _ = B := by rw [← sum_mul, hμ1, one_mul]
  calc ∑ e, Pe e * ∑ x, μ x * H e x ≤ ∑ e, Pe e * B :=
        sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (h1 e) (hPe e)
    _ = B := by rw [← sum_mul, hPe1, one_mul]

end NestTools

/-- The law of `(θ, R)` has total mass one. -/
theorem sum_mu_one {Θ : Type*} [Fintype Θ] {ν : Θ → ℝ} (hν1 : ∑ θ, ν θ = 1) {π : Finset V → ℝ}
    (hπ : ∀ x, 0 ≤ π x ∧ π x ≤ 1) :
    ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw π) x.2 = 1 := by
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, sum_pw (isPMF_bernLaw hπ), mul_one, hν1]

open Classical in
/-- **The basic-candidate failure for one internal pair `f`**: at most `e^{−r³s₀/20}`. -/
theorem basic_term {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k : ℕ} {ν : Θ → ℝ}
    (hν0 : ∀ θ, 0 ≤ ν θ) (hν1 : ∑ θ, ν θ = 1) (G A : Θ → Finset (Finset V)) {r s0 c0 : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hA : ∀ θ, ν θ ≠ 0 → ∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ)
    (hs0 : ∀ θ, ν θ ≠ 0 → ∀ f ∈ G θ, f ⊆ U k \ U (k + 1) →
      s0 ≤ ((extIn (A θ) {f} (U (k + 1))).card : ℝ))
    (hc0 : c0 ≤ r ^ 2 * s0 / 2) {f : Finset V} (hf2 : f.card = 2) (hfU : f ⊆ U k \ U (k + 1)) :
    ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if f ∈ G x.1 ∧ ((basicG (A x.1) (resR U k (G x.1) x.2) f).card : ℝ) < c0 then 1 else 0) ≤
      Real.exp (-(r ^ 3 * s0 / 20)) := by
  have hth : ∀ x, 0 ≤ resPi U k r x ∧ resPi U k r x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hpmf := isPMF_bernLaw hth
  rw [Fintype.sum_prod_type]
  simp only [mul_assoc, ← mul_sum]
  calc ∑ θ, ν θ * ∑ R, pw (bernLaw (resPi U k r)) R *
        (if f ∈ G θ ∧ ((basicG (A θ) (resR U k (G θ) R) f).card : ℝ) < c0 then 1 else 0)
      ≤ ∑ θ, ν θ * Real.exp (-(r ^ 3 * s0 / 20)) := sum_le_sum fun θ _ => by
        by_cases hθ : ν θ = 0
        · rw [hθ, zero_mul, zero_mul]
        refine mul_le_mul_of_nonneg_left ?_ (hν0 θ)
        by_cases hfG : f ∈ G θ
        · obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.1 hf2
          have hs := hs0 θ hθ _ hfG hfU
          have hb := basic_lower (hA θ hθ) hxy hfU hr0 hr1
          have hmono : r ^ 2 * s0 / 2 ≤
              r ^ 2 * ((extIn (A θ) {{x, y}} (U (k + 1))).card : ℝ) / 2 := by
            have := mul_le_mul_of_nonneg_left hs (pow_nonneg hr0 2); linarith
          have hexp : Real.exp (-(r ^ 3 * ((extIn (A θ) {{x, y}} (U (k + 1))).card : ℝ) / 20)) ≤
              Real.exp (-(r ^ 3 * s0 / 20)) := by
            refine Real.exp_le_exp.2 ?_
            have := mul_le_mul_of_nonneg_left hs (pow_nonneg hr0 3); linarith
          refine le_trans ?_ (hb.trans hexp)
          unfold pProb pE
          refine sum_le_sum fun R _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf R)
          split_ifs with h1
          · beta_reduce
            rw [if_pos (le_trans h1.2.le (hc0.trans hmono))]
          · exact ite_nonneg01 _
        · refine le_trans (le_of_eq (sum_eq_zero fun R _ => ?_)) (Real.exp_pos _).le
          rw [if_neg (fun h => hfG h.1), mul_zero]
    _ = Real.exp (-(r ^ 3 * s0 / 20)) := by rw [← sum_mul, hν1, one_mul]

/-- Internal edges of `G` lie in `G*` (they are not crossing, hence not in the reserve). -/
theorem internal_mem_Gs {U : ℕ → Finset V} {k : ℕ} {G : Finset (Finset V)} (ω : Finset V → Bool)
    (hG : ∀ e ∈ G, e.card = 2) : ∀ e ∈ G, e ⊆ U k \ U (k + 1) → e ∈ GsOf U k G ω := by
  classical
  intro e he heU
  refine mem_Gstar.2 ⟨he, fun hR => cross_not_internal (mem_filter.1 hR).2.1 heU, fun hsub => ?_⟩
  obtain ⟨a, ha⟩ := card_pos.1 (by rw [hG e he]; norm_num : 0 < e.card)
  exact (mem_sdiff.1 (heU ha)).2 (hsub ha)

open Classical in
/-- **The leftover-degree failure at one vertex** (on the good event, over the process). -/
theorem deg_term {g : ℕ} {U : ℕ → Finset V} {k : ℕ} {β8 K8 b α8 : ℝ} {G E0 A0 : Finset (Finset V)}
    {Jf : ℕ → Finset (Finset (Finset V))} (gd : Prop) [Decidable gd] {a2 : ℝ}
    (hgd : gd → ¬ A3fail g U k β8 K8 b α8 E0 A0 Jf ∧
      0 ≤ K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ∧
      K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) ≤ a2) (v : V)
    (hG : ∀ e ∈ G, e.card = 2) (hE0 : ∀ e ∈ G, e ⊆ U k \ U (k + 1) → e ∈ E0)
    (hE0U : ∀ e ∈ E0, e ⊆ U k) {ε γ : ℝ} {s : ℕ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hεW : ε * ((Fintype.card V + 1 : ℕ) : ℝ) ≤ 1)
    (hh : 2 * h81 (Fintype.card V) (U k).card b α8 β8 ≤ ε ^ s) (hγ : 0 < γ) :
    ∑ ω : Fin (Lp U k β8 E0) → Fin A0.card.factorial, pw (unifP (Lp U k β8 E0) A0.card.factorial) ω *
      (if gd ∧ 2 * γ * max (a2 * (U k).card) 1 <
        ((degL (leftE U k G (MsOf g U k β8 Jf E0 A0 ω)) v).card : ℝ) then 1 else 0) ≤
      (s : ℝ) ^ s / γ ^ s := by
  have hRHS : 0 ≤ (s : ℝ) ^ s / γ ^ s := by positivity
  have hpmf : IsPMF (unifP (Lp U k β8 E0) A0.card.factorial) :=
    isPMF_unifP (Nat.factorial_pos _)
  by_cases hg : gd
  swap
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) hRHS
    rw [if_neg (fun h => hg h.1), mul_zero]
  obtain ⟨hA3, hρ, hρa⟩ := hgd hg
  have ht := degL_tail (G := G) hA3 (τ := Lp U k β8 E0) le_rfl v hG hE0 hE0U hρ hε0 hε1 hεW hh hγ
  refine le_trans ?_ ht
  unfold pProb pE
  refine sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_ (pw_nonneg hpmf ω)
  have hmono : 2 * γ * max (K8 * (((E0.card : ℝ) - 3 * Lp U k β8 E0) / E0.card) *
      (U k).card) 1 ≤ 2 * γ * max (a2 * (U k).card) 1 :=
    mul_le_mul_of_nonneg_left (max_le_max (mul_le_mul_of_nonneg_right hρa (Nat.cast_nonneg _))
      le_rfl) (by positivity)
  unfold MsOf
  split_ifs with h1
  · beta_reduce
    split_ifs with h2
    · exact le_rfl
    · exact absurd (hmono.trans h1.2.le) h2
  · exact ite_nonneg01 _

end KSSS.Sec9
