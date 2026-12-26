/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchC

/-!
# §9.4: strong well-distributedness of the output

The paper bounds the probability that `I₁, …, I_s ∈ 𝓘`, `D₁, …, D_t ∈ 𝓓 ∪ 𝓜* ∪ 𝓜† ∪ 𝓜‡` and
`e₁, …, e_r` are uncovered by `𝓘`, by a sum over the `4^t` partitions `𝒯⁰ ∪ 𝒯* ∪ 𝒯† ∪ 𝒯‡`. Here the
part `𝒯‡ ⊆ 𝓜‡` is split off first (`2^t` ways); its triangles contribute their three edges to the
marked set of `consist_gen` (the inside edge uncovered by `𝓘`, the two crossing edges uncovered by `𝓘` and
either in `R` or uncovered by `𝓜*`) and one sparsification coin each (C4). The partition of the rest is
the one of `consist_gen`.

* `SuppDD`: the support facts of `𝓜‡`;
* `lam_le_lamU`: `1/|U_{lev_k T}| ≤ 1/|U_{lev_{k+1} T}|`;
* **`wd_out`**: `Pr[Is ⊆ 𝓘, Ds ⊆ 𝓓 ∪ 𝓜* ∪ 𝓜† ∪ 𝓜‡, Es uncovered by 𝓘] ≤
  C'^{|Is| + |Ds| + |Es|}(p^{|Es|} N^{−|Is|} ∏_{Ds} p/|U_{lev}| + β)` when no edge of `Es` is an edge of a
  triangle of `Ds` (issue 64).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- The support facts of `𝓜‡` (`E0 = G*`): triangles of `U_k` with one edge inside `U_{k+1}`, all edges
uncovered by `𝓘 ∪ 𝓓 ∪ 𝓜*`, the crossing edges in `R` or in `G*`; pairwise edge-disjoint. -/
def SuppDD (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (I D R E0 Ms Mdd : Finset (Finset V)) : Prop :=
  (∀ T ∈ Mdd, T.card = 3 ∧ T ⊆ U k ∧ ((tEdges T).filter (fun f => f ⊆ U (k + 1))).card = 1 ∧
    ∀ f ∈ tEdges T, (f ∈ EG ∧ f ∉ edgesOf (I ∪ D)) ∧ f ∉ edgesOf Ms ∧
      (f ⊆ U (k + 1) ∨ f ∈ R ∨ (IsCross U k f ∧ f ∈ E0))) ∧
  (∀ T ∈ Mdd, ∀ T' ∈ Mdd, T ≠ T' → Disjoint (tEdges T) (tEdges T'))

theorem lev_mono_succ {U : ℕ → Finset V} {k : ℕ} (T : Finset V) : lev U k T ≤ lev U (k + 1) T :=
  Finset.sup_mono (filter_subset_filter _ (range_subset_range.2 (by omega)))

theorem lam_le_lamU {U : ℕ → Finset V} {k : ℕ} (hU : IsVortex U (k + 1))
    (hm : 0 < (U (k + 1)).card) (T : Finset V) : lam U k T ≤ lamU U (k + 1) T := by
  have h1 : (U (lev U (k + 1) T)).card ≤ (U (lev U k T)).card :=
    card_le_card (hU.anti (lev_mono_succ T) (lev_le T))
  have h2 : 0 < (U (lev U (k + 1) T)).card := lt_of_lt_of_le hm (card_U_le_lev hU T)
  unfold lam lamU
  exact one_div_le_one_div_of_le (by exact_mod_cast h2) (by exact_mod_cast h1)

/-- The marked set of a choice `(Is, Ds ∖ 𝒯‡, Es, 𝒯‡)`. -/
def mkU (Is D' Es' : Finset (Finset V)) : Finset (Finset V × Fin 3) :=
  Es'.image (fun e => (e, 0)) ∪ Is.image (fun T => (T, 1)) ∪ D'.image (fun T => (T, 2))

theorem mem_mkU {Is D' Es' : Finset (Finset V)} {z : Finset V × Fin 3} :
    z ∈ mkU Is D' Es' ↔ (z.2 = 0 ∧ z.1 ∈ Es') ∨ (z.2 = 1 ∧ z.1 ∈ Is) ∨ (z.2 = 2 ∧ z.1 ∈ D') := by
  obtain ⟨x, i⟩ := z
  unfold mkU
  simp only [mem_union, mem_image, Prod.mk.injEq]
  constructor
  · rintro ((⟨a, ha, rfl, rfl⟩ | ⟨a, ha, rfl, rfl⟩) | ⟨a, ha, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, ha⟩
    · exact Or.inr (Or.inl ⟨rfl, ha⟩)
    · exact Or.inr (Or.inr ⟨rfl, ha⟩)
  · rintro (⟨h, hx⟩ | ⟨h, hx⟩ | ⟨h, hx⟩)
    · exact Or.inl (Or.inl ⟨x, hx, rfl, h.symm⟩)
    · exact Or.inl (Or.inr ⟨x, hx, rfl, h.symm⟩)
    · exact Or.inr ⟨x, hx, rfl, h.symm⟩

theorem mk_mkU (Is D' Es' : Finset (Finset V)) :
    mk 0 (mkU Is D' Es') = Es' ∧ mk 1 (mkU Is D' Es') = Is ∧ mk 2 (mkU Is D' Es') = D' := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;> rw [mem_mk, mem_mkU] <;> simp

/-- The plain edges for the output: those inside `U_{k+1}` and those of `Es`. -/
def plOut (U : ℕ → Finset V) (k : ℕ) (Es : Finset (Finset V)) : Finset (Finset V) :=
  univ.filter (fun e => e ⊆ U (k + 1) ∨ e ∈ Es)

theorem mem_plOut {U : ℕ → Finset V} {k : ℕ} {Es : Finset (Finset V)} {e : Finset V} :
    e ∈ plOut U k Es ↔ e ⊆ U (k + 1) ∨ e ∈ Es := by
  unfold plOut; simp only [mem_filter, mem_univ, true_and]

/-- The shape of `𝒯‡`. -/
def ShapeDD (U : ℕ → Finset V) (k : ℕ) (Es T3 : Finset (Finset V)) : Prop :=
  (∀ T ∈ T3, T.card = 3 ∧ T ⊆ U k ∧ ((tEdges T).filter (fun f => f ⊆ U (k + 1))).card = 1) ∧
  (∀ T ∈ T3, ∀ T' ∈ T3, T ≠ T' → Disjoint (tEdges T) (tEdges T')) ∧
  Disjoint Es (edgesOf T3)

/-- The product of the weights of the edges of `𝒯‡`. -/
theorem prod_edges_dd {U : ℕ → Finset V} {k : ℕ} {Es T3 : Finset (Finset V)} {r p : ℝ}
    (h : ShapeDD U k Es T3) :
    ∏ f ∈ edgesOf T3, piG U k (plOut U k Es) r p (f, 0) = (p ^ 3 * r ^ 2) ^ T3.card := by
  obtain ⟨h1, h2, h3⟩ := h
  unfold edgesOf
  rw [prod_biUnion (fun T hT T' hT' hne => h2 T hT T' hT' hne), ← prod_const]
  refine prod_congr rfl fun T hT => ?_
  obtain ⟨hc, -, hin⟩ := h1 T hT
  have hval : ∀ f ∈ tEdges T, piG U k (plOut U k Es) r p (f, 0) =
      if f ⊆ U (k + 1) then p else r * p := by
    intro f hf
    have hfE : f ∉ Es := fun h' => disjoint_left.1 h3 h' (mem_biUnion.2 ⟨T, hT, hf⟩)
    unfold piG
    by_cases hfU : f ⊆ U (k + 1)
    · rw [if_pos ⟨rfl, mem_plOut.2 (Or.inl hfU)⟩, if_pos hfU]
    · rw [if_neg (fun h' => (mem_plOut.1 h'.2).elim hfU hfE), if_neg hfU, piL_zero]
  have hnot : ((tEdges T).filter (fun f => ¬ f ⊆ U (k + 1))).card = 2 := by
    have := card_filter_add_card_filter_not (s := tEdges T) (fun f => f ⊆ U (k + 1))
    rw [hin, card_tEdges_three hc] at this
    omega
  rw [prod_congr rfl hval, prod_ite, prod_const, prod_const, hin, hnot]
  ring

/-- The arithmetic of one choice of `𝒯‡`. -/
theorem out_arith {K Q pb P0 PD x β : ℝ} {a t m tot : ℕ} (hK : 1 ≤ K) (hQ : 1 ≤ Q) (hpb0 : 0 ≤ pb)
    (hpb1 : pb ≤ 1) (hP0 : 0 ≤ P0) (hx : 0 ≤ x) (hβ : 0 ≤ β) (h : pb * x ≤ Q * PD) (hPD : 0 ≤ PD)
    (ha : a ≤ 3 * tot) (ht : t ≤ tot) (hm : m = t) :
    pb ^ t * (K ^ a * (P0 * x ^ m + β)) ≤ (K ^ 3 * Q) ^ tot * (P0 * PD ^ t + β) := by
  subst hm
  have h1 : pb ^ m * x ^ m ≤ Q ^ m * PD ^ m := by
    rw [← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hpb0 hx) h _
  have hQm : Q ^ m ≤ Q ^ tot := pow_le_pow_right₀ hQ ht
  have hQ1 : 1 ≤ Q ^ tot := one_le_pow₀ hQ
  have hPDm : 0 ≤ PD ^ m := pow_nonneg hPD _
  have h2 : pb ^ m * (P0 * x ^ m + β) ≤ Q ^ tot * (P0 * PD ^ m + β) := by
    have e1 : pb ^ m * β ≤ Q ^ tot * β :=
      mul_le_mul_of_nonneg_right ((pow_le_one₀ hpb0 hpb1).trans hQ1) hβ
    have e2 : P0 * (pb ^ m * x ^ m) ≤ P0 * (Q ^ tot * PD ^ m) :=
      mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right hQm hPDm)) hP0
    calc pb ^ m * (P0 * x ^ m + β) = P0 * (pb ^ m * x ^ m) + pb ^ m * β := by ring
      _ ≤ P0 * (Q ^ tot * PD ^ m) + Q ^ tot * β := add_le_add e2 e1
      _ = Q ^ tot * (P0 * PD ^ m + β) := by ring
  have hKa : K ^ a ≤ K ^ (3 * tot) := pow_le_pow_right₀ hK ha
  have hR : 0 ≤ Q ^ tot * (P0 * PD ^ m + β) := by positivity
  calc pb ^ m * (K ^ a * (P0 * x ^ m + β)) = K ^ a * (pb ^ m * (P0 * x ^ m + β)) := by ring
    _ ≤ K ^ (3 * tot) * (Q ^ tot * (P0 * PD ^ m + β)) :=
        mul_le_mul hKa h2 (by positivity) (pow_nonneg (by linarith) _)
    _ = (K ^ 3 * Q) ^ tot * (P0 * PD ^ m + β) := by rw [mul_pow, ← pow_mul]; ring

section Out

variable {E Θ Ωg Ωs : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg] [Fintype Ωs]
  {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]

open Classical in
/-- **IG1 for the output** (with levels up to `k`; `lam_le_lamU` passes to `k + 1`). -/
theorem wd_out {U : ℕ → Finset V} {k : ℕ}
    (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (μs : E → ∀ x, Ωp x → Ωg → Ωs → ℝ) (hμs0 : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (I D G : Θ → Finset (Finset V)) (E0 A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    (Mdd : E → ∀ x, Ωp x → Ωg → Ωs → Finset (Finset V))
    {p Cw b a1 a2 c' h η Q pb : ℝ} (hwd : StrongWD EG U k p Cw b ν I D)
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (hdd : ∀ e x ω ω' ω'', ν x.1 ≠ 0 →
      SuppDD EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x) (Ms e x ω) (Mdd e x ω ω' ω''))
    (hsp : ∀ e x ω ω' (S : Finset (Finset V)),
      ∑ ω'', μs e x ω ω' ω'' * (if S ⊆ Mdd e x ω ω' ω'' then 1 else 0) ≤ pb ^ S.card)
    (hG : ∑ e, Pe e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ E0 x, ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h) then 0 else 1) ≤ η)
    (hB4 : ∀ e x ω (S : Finset (Finset V)),
      ∑ ω', μg ω' * (if S ⊆ Md e x ω ω' then 1 else 0) ≤ c' ^ S.card)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCw : 0 ≤ Cw) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (hrr : r ≤ r') (har : a2 ≤ r')
    (hQ : 1 ≤ Q) (hq1 : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2 : a2 * c' ≤ Q * (p / (U k).card)) (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1)
    (hq3 : pb * (p ^ 3 * r' ^ 2) ≤ Q * (p / (U k).card))
    (Is Ds Es : Finset (Finset V)) (hEs2 : ∀ e ∈ Es, e.card = 2 ∧ e ∈ EG)
    (hED : Disjoint Es (edgesOf Ds)) :
    nest5 Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg μs
      (fun e x ω ω' ω'' => if Is ⊆ I x.1 ∧
        Ds ⊆ D x.1 ∪ Ms e x ω ∪ Md e x ω ω' ∪ Mdd e x ω ω' ω'' ∧ Disjoint Es (edgesOf (I x.1))
        then 1 else 0) ≤
      (2 * ((4 * max Cw 1 ^ 3 * Q) ^ 3 * Q)) ^ (Is.card + Ds.card + Es.card) *
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ Ds, (p * lam U k T) +
          (b + h + b * h + η)) := by
  set K := 4 * max Cw 1 ^ 3 * Q with hKd
  set β := b + h + b * h + η with hβd
  set tot := Is.card + Ds.card + Es.card with htot
  set μ : Θ × (Finset V → Bool) → ℝ := fun x => ν x.1 * pw (bernLaw (resPi U k r)) x.2 with hμd
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (hν0 x.1) (pw_nonneg (isPMF_bernLaw hπ) x.2)
  have hK1 : 1 ≤ K := by
    have : 1 ≤ max Cw 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
    rw [hKd]; nlinarith only [this, hQ]
  have hη : 0 ≤ η := le_trans (sum_nonneg fun e _ => mul_nonneg (hPe0 e)
    (sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num))) hG
  have hβ : 0 ≤ β := by positivity
  have hlam0 : ∀ T, 0 ≤ lam U k T := fun T => by unfold lam; positivity
  set RHS1 := (K ^ 3 * Q) ^ tot * (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ *
    ∏ T ∈ Ds, (p * lam U k T) + β) with hR1
  have hPD0 : 0 ≤ ∏ T ∈ Ds, (p * lam U k T) := prod_nonneg fun T _ => mul_nonneg hp0 (hlam0 T)
  have hR10 : 0 ≤ RHS1 := by
    have : 0 ≤ K := by linarith
    positivity
  -- the events of the choices of `𝒯‡`
  set ev : Finset (Finset V) → E → ∀ x, Ωp x → Ωg → Ωs → ℝ := fun T3 e x ω ω' ω'' =>
    if (Is ⊆ I x.1 ∧ Ds \ T3 ⊆ D x.1 ∪ Ms e x ω ∪ Md e x ω ω' ∧ Disjoint Es (edgesOf (I x.1))) ∧
      T3 ⊆ Mdd e x ω ω' ω'' then 1 else 0 with hev
  have step1 : nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => if Is ⊆ I x.1 ∧
        Ds ⊆ D x.1 ∪ Ms e x ω ∪ Md e x ω ω' ∪ Mdd e x ω ω' ω'' ∧ Disjoint Es (edgesOf (I x.1))
        then 1 else 0) ≤ ∑ T3 ∈ Ds.powerset, nest5 Pe μ μp μg μs (ev T3) := by
    rw [← nest5_sum]
    refine nest5_mono hPe0 hμ0 hμp0 hμg0 hμs0 fun e x ω ω' ω'' _ => ?_
    have hnn : ∀ T3 ∈ Ds.powerset, 0 ≤ ev T3 e x ω ω' ω'' := fun T3 _ => by
      rw [hev]; exact ind_nonneg'
    by_cases hE : Is ⊆ I x.1 ∧ Ds ⊆ D x.1 ∪ Ms e x ω ∪ Md e x ω ω' ∪ Mdd e x ω ω' ω'' ∧
        Disjoint Es (edgesOf (I x.1))
    swap
    · rw [if_neg hE]; exact sum_nonneg hnn
    rw [if_pos hE]
    refine le_trans (le_of_eq ?_) (single_le_sum hnn
      (mem_powerset.2 (sdiff_subset : Ds \ (D x.1 ∪ Ms e x ω ∪ Md e x ω ω') ⊆ Ds)))
    rw [hev]
    refine (if_pos ⟨⟨hE.1, ?_, hE.2.2⟩, ?_⟩).symm
    · rw [Finset.sdiff_sdiff_self_left]; exact inter_subset_right
    · intro T hT
      obtain ⟨hTD, hT'⟩ := mem_sdiff.1 hT
      exact (mem_union.1 (hE.2.1 hTD)).resolve_left hT'
  -- one choice
  have step2 : ∀ T3 ∈ Ds.powerset, nest5 Pe μ μp μg μs (ev T3) ≤ RHS1 := by
    intro T3 hT3
    rw [mem_powerset] at hT3
    by_cases hsh : ShapeDD U k Es T3
    swap
    · refine le_trans (nest5_mono hPe0 hμ0 hμp0 hμg0 hμs0 (g := fun _ _ _ _ _ => 0)
        fun e x ω ω' ω'' hx => ?_) (le_trans (le_of_eq ?_) hR10)
      · have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμd, h0])
        rw [hev]
        refine le_of_eq (if_neg fun hE => hsh ?_)
        obtain ⟨hd1, hd2⟩ := hdd e x ω ω' ω'' hν
        exact ⟨fun T hT => ⟨(hd1 T (hE.2 hT)).1, (hd1 T (hE.2 hT)).2.1, (hd1 T (hE.2 hT)).2.2.1⟩,
          fun T hT T' hT' hne => hd2 T (hE.2 hT) T' (hE.2 hT') hne,
          disjoint_of_subset_right (edgesOf_mono hT3) hED⟩
      · unfold nest5; simp
    set D' := Ds \ T3 with hD'
    set Es' := Es ∪ edgesOf T3 with hEs'
    set 𝒰 := mkU Is D' Es' with h𝒰
    obtain ⟨hm0, hm1, hm2⟩ := mk_mkU Is D' Es'
    have hgen := consist_gen Pe hPe0 hPe1 ν hν0 hr0 hr1 μp hμp0 hμp1 μg hμg0 hμg1 I D G E0 A0 Ms Md
      hwd hsupp (plOut U k Es) hG hB4 hp0 hp1 hCw hb hh ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1
      hq2 𝒰
    have hlay := nest5_le hPe0 hμ0 hμp0 hμg0 μs (ev T3)
      (fun e x ω ω' => if 𝒰 ⊆ rSetG EG U k (plOut U k Es) (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x)
        (Ms e x ω) (Md e x ω ω') ∧ Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰 ∩ (D x.1 ∪ Ms e x ω)))
        then 1 else 0) (c := pb ^ T3.card) (fun e x ω ω' hx => by
      have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμd, h0])
      by_cases hE : 𝒰 ⊆ rSetG EG U k (plOut U k Es) (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x)
        (Ms e x ω) (Md e x ω ω') ∧ Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰 ∩ (D x.1 ∪ Ms e x ω)))
      · rw [if_pos hE, mul_one]
        refine le_trans (sum_le_sum fun ω'' _ => mul_le_mul_of_nonneg_left ?_
          (hμs0 e x ω ω' ω'')) (hsp e x ω ω' T3)
        rw [hev]
        exact ite_one_zero_mono fun h' => h'.2
      · rw [if_neg hE, mul_zero]
        refine le_of_eq (sum_eq_zero fun ω'' _ => ?_)
        rw [hev]
        simp only
        rw [if_neg, mul_zero]
        rintro ⟨⟨hI, hD1, hEI⟩, hT3M⟩
        obtain ⟨hd1, hd2⟩ := hdd e x ω ω' ω'' hν
        refine hE ⟨fun z hz => ?_, ?_⟩
        · refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rcases mem_mkU.1 hz with ⟨hz2, hz1⟩ | ⟨hz2, hz1⟩ | ⟨hz2, hz1⟩
          · refine Or.inl ⟨hz2, ?_⟩
            rcases mem_union.1 hz1 with hz1 | hz1
            · exact ⟨hEs2 _ hz1, disjoint_left.1 hEI hz1, Or.inl (mem_plOut.2 (Or.inr hz1))⟩
            · obtain ⟨T, hT, hzT⟩ := mem_biUnion.1 hz1
              obtain ⟨⟨h2, h3⟩, h4, h5⟩ := (hd1 T (hT3M hT)).2.2.2 _ hzT
              refine ⟨⟨(mem_tEdges.1 hzT).2, h2⟩,
                fun h' => h3 (edgesOf_mono subset_union_left h'), ?_⟩
              rcases h5 with h5 | h5 | h5
              · exact Or.inl (mem_plOut.2 (Or.inl h5))
              · exact Or.inr (Or.inl h5)
              · exact Or.inr (Or.inr ⟨h5.1, h5.2, h4⟩)
          · exact Or.inr (Or.inl ⟨hz2, hI hz1⟩)
          · exact Or.inr (Or.inr ⟨hz2, hD1 hz1⟩)
        · rw [h𝒰, hm0, hm2]
          refine disjoint_left.2 fun f hf hf' => ?_
          obtain ⟨T', hT', hfT'⟩ := mem_biUnion.1 hf'
          obtain ⟨hT'1, hT'2⟩ := mem_inter.1 hT'
          rcases mem_union.1 hf with hf | hf
          · exact disjoint_left.1 hED hf (mem_biUnion.2 ⟨T', (mem_sdiff.1 hT'1).1, hfT'⟩)
          · obtain ⟨T, hT, hfT⟩ := mem_biUnion.1 hf
            obtain ⟨⟨-, h3⟩, h4, -⟩ := (hd1 T (hT3M hT)).2.2.2 _ hfT
            rcases mem_union.1 hT'2 with h5 | h5
            · exact h3 (mem_biUnion.2 ⟨T', mem_union_right _ h5, hfT'⟩)
            · exact h4 (mem_biUnion.2 ⟨T', h5, hfT'⟩))
    refine hlay.trans ((mul_le_mul_of_nonneg_left hgen (pow_nonneg hpb0 _)).trans ?_)
    -- the product of the weights
    have hdE : Disjoint Es (edgesOf T3) := hsh.2.2
    have hprod : ∏ z ∈ 𝒰, piG U k (plOut U k Es) r' p z =
        (p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ D', (p * lam U k T)) *
          (p ^ 3 * r' ^ 2) ^ T3.card := by
      rw [prod_mk, h𝒰, hm0, hm1, hm2, hEs', prod_union hdE, prod_edges_dd hsh]
      have e0 : ∏ x ∈ Es, piG U k (plOut U k Es) r' p (x, 0) = p ^ Es.card := by
        rw [prod_congr rfl fun x hx => (show piG U k (plOut U k Es) r' p (x, 0) = p by
          unfold piG; exact if_pos ⟨rfl, mem_plOut.2 (Or.inr hx)⟩), prod_const]
      have e1 : ∏ x ∈ Is, piG U k (plOut U k Es) r' p (x, 1) =
          ((Fintype.card V : ℝ) ^ Is.card)⁻¹ := by
        rw [prod_congr rfl fun x _ => (show piG U k (plOut U k Es) r' p (x, 1) =
          1 / (Fintype.card V : ℝ) by
            unfold piG; rw [if_neg (fun h' => by simp at h'), piL_one]), prod_const, one_div,
          inv_pow]
      have e2 : ∏ x ∈ D', piG U k (plOut U k Es) r' p (x, 2) = ∏ T ∈ D', p * lam U k T :=
        prod_congr rfl fun x _ => by
          unfold piG; rw [if_neg (fun h' => by simp at h'), piL_two]
      rw [e0, e1, e2]; ring
    have hcard : 𝒰.card = Es.card + 3 * T3.card + Is.card + D'.card := by
      rw [card_mk 𝒰, h𝒰, hm0, hm1, hm2, hEs', card_union_of_disjoint hdE,
        card_edgesOf_disj (fun T hT => (hsh.1 T hT).1) hsh.2.1]
    have hsplit : ∏ T ∈ Ds, (p * lam U k T) =
        (∏ T ∈ D', (p * lam U k T)) * (p / (U k).card) ^ T3.card := by
      rw [← prod_sdiff hT3, ← prod_const]
      congr 1
      refine prod_congr rfl fun T hT => ?_
      unfold lam; rw [lev_eq_k (hsh.1 T hT).2.1]; ring
    have hD'c : D'.card + T3.card = Ds.card := card_sdiff_add_card_eq_card hT3
    have hP0 : 0 ≤ p ^ Es.card * ((Fintype.card V : ℝ) ^ Is.card)⁻¹ * ∏ T ∈ D', (p * lam U k T) := by
      have : 0 ≤ ∏ T ∈ D', (p * lam U k T) := prod_nonneg fun T _ => mul_nonneg hp0 (hlam0 T)
      positivity
    have harith := out_arith (K := K) (Q := Q) (pb := pb) (β := β) (x := p ^ 3 * r' ^ 2)
      (PD := p / (U k).card) (a := 𝒰.card) (t := T3.card) (m := T3.card) (tot := tot) hK1 hQ hpb0
      hpb1 hP0 (by positivity) hβ hq3 (by positivity) (by omega) (by omega) rfl
    rw [hprod]
    refine harith.trans (le_of_eq ?_)
    rw [hR1, hsplit]
    ring
  refine step1.trans ((sum_le_sum step2).trans ?_)
  rw [sum_const, card_powerset, nsmul_eq_mul]
  push_cast
  have h2 : (2 : ℝ) ^ Ds.card ≤ 2 ^ tot := pow_le_pow_right₀ (by norm_num) (by omega)
  refine (mul_le_mul_of_nonneg_right h2 hR10).trans (le_of_eq ?_)
  rw [hR1, mul_pow 2]
  ring

end Out

end KSSS.Sec9
