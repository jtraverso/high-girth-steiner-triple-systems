/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2A

/-!
# §9.3, `D₂`: the consistency bound (9.1) with the edges of the link graphs

For `D₂` (Lemma 7.8) the edges of the configurations are of two kinds: edges inside `U_{k+1}`
(weight `p`: uncovered by `𝓘`) and crossing edges `vu` with `u ∈ W_v` (weight `r'p`). A crossing edge
of `G` uncovered by `𝓜* ∪ 𝓜†` is either in the reserve `R` or an edge of `G*` left uncovered by the
process `𝓜*`; the paper only uses the first alternative ("the probability that `e'` is uncovered by
`𝓘` and appears in `R`"), which misses the edges of `W_v ∖ N_R(v)` (issue 60(a)). The extended marked
set `rSetX` (mark `0`: an edge of size `2` uncovered by `𝓘 ∪ 𝓓` that is inside `U_{k+1}`, or in `R`, or a
crossing edge of `G*` uncovered by `𝓜*`) satisfies the joint bound with the weights `piX`
(`p` inside `U_{k+1}`, `r'p` otherwise, `r' ≥ max(r, a₂)`):

* **`consist_ext`**: `Pr[𝒰 ⊆ rSetX] ≤ (4 max(C,1)³ Q)^{|𝒰|}(∏_{𝒰} piX + (b + h + bh + η))`,

proved as `consist_91` with one more split: the crossing edges of mark `0` are divided into the part
in `R` (factor `r` per edge, reserve coins) and the part uncovered by `𝓜*` (factor `a₂` per edge,
A3 with these edges added to `Es`). It is the case `Pl = plIn U k` of **`consist_gen`**, the same bound for
the marked set `rSetG` with a general family `Pl` of plain edges (used for IG1 of the output).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

open Classical in
/-- The marked set with a general family `Pl` of "plain" edges (only required to be uncovered by
`𝓘`); used with `Pl` = the edges inside `U_{k+1}` for `D₂` and with `Pl` ⊇ `{e₁, …, e_r}` for IG1 of the
output. -/
noncomputable def rSetG (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (Pl I D R E0 Ms Md : Finset (Finset V)) :
    Finset (Finset V × Fin 3) :=
  univ.filter (fun z => (z.2 = 0 ∧ (z.1.card = 2 ∧ z.1 ∈ EG) ∧ z.1 ∉ edgesOf I ∧
      (z.1 ∈ Pl ∨ z.1 ∈ R ∨ (IsCross U k z.1 ∧ z.1 ∈ E0 ∧ z.1 ∉ edgesOf Ms))) ∨
    (z.2 = 1 ∧ z.1 ∈ I) ∨ (z.2 = 2 ∧ z.1 ∈ D ∪ Ms ∪ Md))

/-- The weights of `rSetG`: `p` for plain edges, `piL` with `r'` otherwise. -/
noncomputable def piG (U : ℕ → Finset V) (k : ℕ) (Pl : Finset (Finset V)) (r p : ℝ)
    (z : Finset V × Fin 3) : ℝ :=
  if z.2 = 0 ∧ z.1 ∈ Pl then p else piL U k r p z

theorem sub_rSetG {U : ℕ → Finset V} {k : ℕ} {Pl I D R E0 Ms Md : Finset (Finset V)}
    {𝒰 : Finset (Finset V × Fin 3)} (h : 𝒰 ⊆ rSetG EG U k Pl I D R E0 Ms Md) :
    (∀ e ∈ mk 0 𝒰, (e.card = 2 ∧ e ∈ EG) ∧ e ∉ edgesOf I ∧
      (e ∈ Pl ∨ e ∈ R ∨ (IsCross U k e ∧ e ∈ E0 ∧ e ∉ edgesOf Ms))) ∧
    mk 1 𝒰 ⊆ I ∧ mk 2 𝒰 ⊆ D ∪ Ms ∪ Md := by
  classical
  have key : ∀ (j : Fin 3) (x : Finset V), (x, j) ∈ 𝒰 →
      (j = 0 ∧ (x.card = 2 ∧ x ∈ EG) ∧ x ∉ edgesOf I ∧
        (x ∈ Pl ∨ x ∈ R ∨ (IsCross U k x ∧ x ∈ E0 ∧ x ∉ edgesOf Ms))) ∨
      (j = 1 ∧ x ∈ I) ∨ (j = 2 ∧ x ∈ D ∪ Ms ∪ Md) := by
    intro j x hx
    have := h hx
    unfold rSetG at this
    exact (mem_filter.1 this).2
  refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases key 0 e (mem_mk.1 he) with h0 | h1 | h2
    · exact h0.2
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
  · rcases key 1 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact h1.2
    · exact absurd h2.1 (by decide)
  · rcases key 2 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2

open Classical in
/-- The extended marked set of `(9.1)` for `D₂`. -/
noncomputable def rSetX (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (I D R E0 Ms Md : Finset (Finset V)) :
    Finset (Finset V × Fin 3) :=
  univ.filter (fun z => (z.2 = 0 ∧ (z.1.card = 2 ∧ z.1 ∈ EG) ∧ z.1 ∉ edgesOf (I ∪ D) ∧
      (z.1 ⊆ U (k + 1) ∨ z.1 ∈ R ∨ (IsCross U k z.1 ∧ z.1 ∈ E0 ∧ z.1 ∉ edgesOf Ms))) ∨
    (z.2 = 1 ∧ z.1 ∈ I) ∨ (z.2 = 2 ∧ z.1 ∈ D ∪ Ms ∪ Md))

/-- The weights of `rSetX`: `p` for edges inside `U_{k+1}`, `piL` with `r'` otherwise. -/
noncomputable def piX (U : ℕ → Finset V) (k : ℕ) (r p : ℝ) (z : Finset V × Fin 3) : ℝ :=
  if z.2 = 0 ∧ z.1 ⊆ U (k + 1) then p else piL U k r p z

theorem sub_rSetX {U : ℕ → Finset V} {k : ℕ} {I D R E0 Ms Md : Finset (Finset V)}
    {𝒰 : Finset (Finset V × Fin 3)} (h : 𝒰 ⊆ rSetX EG U k I D R E0 Ms Md) :
    (∀ e ∈ mk 0 𝒰, (e.card = 2 ∧ e ∈ EG) ∧ e ∉ edgesOf (I ∪ D) ∧
      (e ⊆ U (k + 1) ∨ e ∈ R ∨ (IsCross U k e ∧ e ∈ E0 ∧ e ∉ edgesOf Ms))) ∧
    mk 1 𝒰 ⊆ I ∧ mk 2 𝒰 ⊆ D ∪ Ms ∪ Md := by
  classical
  have key : ∀ (j : Fin 3) (x : Finset V), (x, j) ∈ 𝒰 →
      (j = 0 ∧ (x.card = 2 ∧ x ∈ EG) ∧ x ∉ edgesOf (I ∪ D) ∧
        (x ⊆ U (k + 1) ∨ x ∈ R ∨ (IsCross U k x ∧ x ∈ E0 ∧ x ∉ edgesOf Ms))) ∨
      (j = 1 ∧ x ∈ I) ∨ (j = 2 ∧ x ∈ D ∪ Ms ∪ Md) := by
    intro j x hx
    have := h hx
    unfold rSetX at this
    exact (mem_filter.1 this).2
  refine ⟨fun e he => ?_, fun x hx => ?_, fun x hx => ?_⟩
  · rcases key 0 e (mem_mk.1 he) with h0 | h1 | h2
    · exact h0.2
    · exact absurd h1.1 (by decide)
    · exact absurd h2.1 (by decide)
  · rcases key 1 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact h1.2
    · exact absurd h2.1 (by decide)
  · rcases key 2 x (mem_mk.1 hx) with h0 | h1 | h2
    · exact absurd h0.1 (by decide)
    · exact absurd h1.1 (by decide)
    · exact h2.2

/-- The canonical shape for the extended set. -/
theorem shape_canonX {U : ℕ → Finset V} {k : ℕ} {I D R E0 A0 Ms Md Is Ds Es0 : Finset (Finset V)}
    (hs : Supp92 EG U k I D R E0 A0 Ms Md) (hIs : Is ⊆ I) (hEs2 : ∀ e ∈ Es0, e.card = 2 ∧ e ∈ EG)
    (hEsT : Disjoint Es0 (edgesOf (Ds ∩ (D ∪ Ms)))) (hDs : Ds ⊆ D ∪ Ms ∪ Md) :
    Shape92 EG U k Is Ds Es0 (Ds ∩ D) ((Ds \ (Ds ∩ D)) ∩ Ms) := by
  obtain ⟨h1, h2, h3, -, h5, h6, h7, h8⟩ := shape_canon (Es0 := ∅) hs hIs (empty_subset _) hDs
  refine ⟨h1, fun e he => (mem_union.1 he).elim (hEs2 e) fun h => h2 e (mem_union_right _ h), h3, ?_, h5, h6, h7, ?_⟩
  · exact disjoint_of_subset_right (edgesOf_mono fun T hT => mem_inter.2
      ⟨(mem_sdiff.1 (mem_inter.1 hT).1).1, mem_union_right _ (mem_inter.1 hT).2⟩) hEsT
  · rw [empty_union] at h8
    exact disjoint_union_left.2 ⟨disjoint_of_subset_right
      (edgesOf_mono (inter_subset_inter_left subset_union_left)) hEsT, h8⟩

theorem pow_split_le {r a r' : ℝ} (hr : 0 ≤ r) (ha : 0 ≤ a) (hrr : r ≤ r') (har : a ≤ r')
    {α : Type*} [DecidableEq α] {E1 Ec : Finset α} (h : E1 ⊆ Ec) :
    r ^ E1.card * a ^ (Ec \ E1).card ≤ r' ^ Ec.card := by
  rw [← card_sdiff_add_card_eq_card h, pow_add, mul_comm]
  exact mul_le_mul (pow_le_pow_left₀ ha har _) (pow_le_pow_left₀ hr hrr _) (pow_nonneg hr _)
    (pow_nonneg (ha.trans har) _)

open Classical in
/-- **The consistency bound (9.1) for the marked set** `rSetG` with a general family `Pl` of plain
edges, on the event that the edges of `𝒰` are not edges of the triangles of `𝒰` in `𝓓 ∪ 𝓜*`. -/
theorem consist_gen {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
    {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]
    {U : ℕ → Finset V} {k : ℕ}
    (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (I D G : Θ → Finset (Finset V)) (E0 A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    {p Cw b a1 a2 c' h η Q : ℝ} (hwd : StrongWD EG U k p Cw b ν I D)
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (Pl : Finset (Finset V))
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
    (hq2 : a2 * c' ≤ Q * (p / (U k).card)) (𝒰 : Finset (Finset V × Fin 3)) :
    nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω ω' => if 𝒰 ⊆ rSetG EG U k Pl (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x)
        (Ms e x ω) (Md e x ω ω') ∧
        Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰 ∩ (D x.1 ∪ Ms e x ω))) then 1 else 0) ≤
      (4 * max Cw 1 ^ 3 * Q) ^ 𝒰.card * (∏ z ∈ 𝒰, piG U k Pl r' p z + (b + h + b * h + η)) := by
  set P : (Finset V → Bool) → ℝ := pw (bernLaw (resPi U k r)) with hPdef
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => pw_nonneg (isPMF_bernLaw hπ) ω
  set μ : Θ × (Finset V → Bool) → ℝ := fun x => ν x.1 * P x.2 with hμdef
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (hν0 x.1) (hP0 x.2)
  set R : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => resR U k (G x.1) x.2 with hRdef
  have hr'0 : 0 ≤ r' := hr0.trans hrr
  set Es0 := mk 0 𝒰
  set Is := mk 1 𝒰
  set Ds := mk 2 𝒰
  set Ein := Es0.filter (fun e => e ∈ Pl) with hEin
  set Ec := Es0.filter (fun e => ¬ e ∈ Pl) with hEc
  have hEcin : Ein.card + Ec.card = Es0.card :=
    card_filter_add_card_filter_not (s := Es0) (fun e => e ∈ Pl)
  set m := 𝒰.card
  have hm : m = Es0.card + Is.card + Ds.card := card_mk 𝒰
  set Pz := ∏ z ∈ 𝒰, piG U k Pl r' p z with hPzdef
  have hPz : Pz = p ^ Ein.card * ((r' * p) ^ Ec.card * (1 / (Fintype.card V : ℝ)) ^ Is.card *
      ∏ T ∈ Ds, p * lam U k T) := by
    rw [hPzdef, prod_mk 𝒰 (piG U k Pl r' p)]
    have e0 : ∏ x ∈ Es0, piG U k Pl r' p (x, 0) = p ^ Ein.card * (r' * p) ^ Ec.card := by
      have : ∀ x ∈ Es0, piG U k Pl r' p (x, 0) = if x ∈ Pl then p else r' * p := by
        intro x _
        unfold piG
        by_cases hx : x ∈ Pl
        · rw [if_pos ⟨rfl, hx⟩, if_pos hx]
        · rw [if_neg (fun h' => hx h'.2), if_neg hx, piL_zero]
      rw [prod_congr rfl this, prod_ite, prod_const, prod_const]
    have e1 : ∏ x ∈ Is, piG U k Pl r' p (x, 1) = (1 / (Fintype.card V : ℝ)) ^ Is.card := by
      rw [prod_congr rfl fun x _ => (show piG U k Pl r' p (x, 1) = 1 / (Fintype.card V : ℝ) by
        unfold piG; rw [if_neg (fun h' => by simp at h'), piL_one]), prod_const]
    have e2 : ∏ x ∈ Ds, piG U k Pl r' p (x, 2) = ∏ T ∈ Ds, p * lam U k T :=
      prod_congr rfl fun x _ => by
        unfold piG; rw [if_neg (fun h' => by simp at h'), piL_two]
    rw [e0, e1, e2]; ring
  have hlam0 : ∀ T, 0 ≤ lam U k T := fun T => by unfold lam; positivity
  have hPz0 : 0 ≤ Pz := by
    rw [hPz]
    have : 0 ≤ ∏ T ∈ Ds, p * lam U k T := prod_nonneg fun T _ => mul_nonneg hp0 (hlam0 T)
    have : 0 ≤ r' * p := mul_nonneg hr'0 hp0
    positivity
  have hη : 0 ≤ η := le_trans (sum_nonneg fun e _ => mul_nonneg (hPe0 e)
    (sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num))) hG
  set Bb := b + h + b * h with hBb
  have hBb0 : 0 ≤ Bb := by positivity
  set Mb := max Cw 1 ^ (3 * m) * (Q ^ m * Pz + Bb) + η with hMb
  have hC1 : 1 ≤ max Cw 1 := le_max_right _ _
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ Q ^ m := pow_nonneg (by linarith) _
    have : 0 ≤ max Cw 1 ^ (3 * m) := pow_nonneg (by linarith) _
    positivity
  -- the per-partition events
  set ev : Finset (Finset V) → Finset (Finset V) → Finset (Finset V) → E → ∀ x, Ωp x → Ωg → ℝ :=
    fun E1 T0 T1 e x ω ω' => if (((E1 ⊆ Ec ∧ T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧
        Shape92 EG U k Is Ds Es0 T0 T1 ∧ (∀ f ∈ Ec \ E1, IsCross U k f)) ∧ Is ⊆ I x.1 ∧
        E1 ⊆ R x ∧ Disjoint Es0 (edgesOf (I x.1)) ∧ Ec \ E1 ⊆ E0 x ∧
        Disjoint (Ec \ E1) (edgesOf (Ms e x ω))) ∧ T0 ⊆ D x.1 ∧
      T1 ⊆ Ms e x ω ∧ (Ds \ T0) \ T1 ⊆ Md e x ω ω') then 1 else 0 with hev
  have hev0 : ∀ E1 T0 T1 e x ω ω', 0 ≤ ev E1 T0 T1 e x ω ω' := fun _ _ _ _ _ _ _ => by
    rw [hev]; exact ind_nonneg'
  -- step 1: pointwise decomposition
  have step1 : nest Pe μ μp μg (fun e x ω ω' => if 𝒰 ⊆ rSetG EG U k Pl (I x.1) (D x.1) (R x) (E0 x)
      (Ms e x ω) (Md e x ω ω') ∧ Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰 ∩ (D x.1 ∪ Ms e x ω)))
        then 1 else 0) ≤
      nest Pe μ μp μg (fun e x ω ω' => ∑ E1 ∈ Ec.powerset, ∑ T0 ∈ Ds.powerset,
        ∑ T1 ∈ (Ds \ T0).powerset, ev E1 T0 T1 e x ω ω') := by
    refine nest_mono hPe0 hμ0 hμp0 hμg0 fun e x ω ω' hx => ?_
    have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμdef, h0])
    by_cases hU : 𝒰 ⊆ rSetG EG U k Pl (I x.1) (D x.1) (R x) (E0 x) (Ms e x ω) (Md e x ω ω') ∧
        Disjoint (mk 0 𝒰) (edgesOf (mk 2 𝒰 ∩ (D x.1 ∪ Ms e x ω)))
    · rw [if_pos hU]
      obtain ⟨h0, h1, h2⟩ := sub_rSetG hU.1
      set E1 := Ec.filter (fun f => f ∈ R x) with hE1
      have hE1c : E1 ⊆ Ec := filter_subset _ _
      have hE2 : ∀ f ∈ Ec \ E1, IsCross U k f ∧ f ∈ E0 x ∧ f ∉ edgesOf (Ms e x ω) := by
        intro f hf
        obtain ⟨hfc, hf1⟩ := mem_sdiff.1 hf
        obtain ⟨hf0, hfU⟩ := mem_filter.1 hfc
        rcases (h0 f hf0).2.2 with h' | h' | h'
        · exact absurd h' hfU
        · exact absurd (mem_filter.2 ⟨hfc, h'⟩) hf1
        · exact h'
      have hEsI : Disjoint Es0 (edgesOf (I x.1)) := disjoint_left.2 fun f hf => (h0 f hf).2.1
      have hEsM : Disjoint Es0 (edgesOf (Ds ∩ (D x.1 ∪ Ms e x ω))) := hU.2
      have := ind_three_le Ds (D x.1) (Ms e x ω) (Md e x ω ω')
        (fun T0 T1 => ((E1 ⊆ Ec ∧ T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧ Shape92 EG U k Is Ds Es0 T0 T1 ∧
          (∀ f ∈ Ec \ E1, IsCross U k f)) ∧ Is ⊆ I x.1 ∧ E1 ⊆ R x ∧
          Disjoint Es0 (edgesOf (I x.1)) ∧ Ec \ E1 ⊆ E0 x ∧
          Disjoint (Ec \ E1) (edgesOf (Ms e x ω))))
        (fun hDs => ⟨⟨hE1c, inter_subset_left, inter_subset_left,
          shape_canonX (hsupp e x ω ω' hν) h1 (fun f hf => (h0 f hf).1) hEsM hDs,
          fun f hf => (hE2 f hf).1⟩, h1,
          fun f hf => (mem_filter.1 hf).2, hEsI, fun f hf => (hE2 f hf).2.1,
          disjoint_left.2 fun f hf => (hE2 f hf).2.2⟩)
      rw [if_pos h2] at this
      refine this.trans ?_
      refine le_trans (le_of_eq ?_) (single_le_sum (f := fun E1 => ∑ T0 ∈ Ds.powerset,
        ∑ T1 ∈ (Ds \ T0).powerset, ev E1 T0 T1 e x ω ω')
        (fun E1 _ => sum_nonneg fun T0 _ => sum_nonneg fun T1 _ => hev0 _ _ _ _ _ _ _)
        (mem_powerset.2 hE1c))
      refine sum_congr rfl fun T0 _ => sum_congr rfl fun T1 _ => ?_
      rw [hev]
    · rw [if_neg hU]
      exact sum_nonneg fun E1 _ => sum_nonneg fun T0 _ => sum_nonneg fun T1 _ =>
        hev0 _ _ _ _ _ _ _
  -- step 2: exchange the sums
  have step2 : nest Pe μ μp μg (fun e x ω ω' => ∑ E1 ∈ Ec.powerset, ∑ T0 ∈ Ds.powerset,
        ∑ T1 ∈ (Ds \ T0).powerset, ev E1 T0 T1 e x ω ω') =
      ∑ E1 ∈ Ec.powerset, ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset,
        nest Pe μ μp μg (ev E1 T0 T1) := by
    rw [nest_sum]
    refine sum_congr rfl fun E1 _ => ?_
    rw [nest_sum]
    exact sum_congr rfl fun T0 _ => nest_sum Pe μ μp μg _ (fun T1 => ev E1 T0 T1)
  -- step 3: one partition
  have step3 : ∀ E1 T0 T1, nest Pe μ μp μg (ev E1 T0 T1) ≤ Mb := by
    intro E1 T0 T1
    by_cases hsh : E1 ⊆ Ec ∧ T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧ Shape92 EG U k Is Ds Es0 T0 T1 ∧
      (∀ f ∈ Ec \ E1, IsCross U k f)
    swap
    · have h0 : nest Pe μ μp μg (ev E1 T0 T1) = 0 := by
        unfold nest
        refine sum_eq_zero fun e _ => ?_
        rw [sum_eq_zero fun x _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω' _ => ?_, mul_zero]
        rw [hev]; simp only; rw [if_neg (fun h => hsh h.1.1), mul_zero]
      rw [h0]; exact hMb0
    obtain ⟨hE1, hT0, hT1, ⟨hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩, hcr⟩ := hsh
    set T2 := (Ds \ T0) \ T1
    set E2 := Ec \ E1
    set Es := Es0 ∪ edgesOf T1
    set T2i := T2.image (fun T => T \ U (k + 1))
    set Es2 := T2i ∪ E2
    have hEs : Es.card = Es0.card + 3 * T1.card := by
      rw [card_union_of_disjoint hs4, hs5]
    have hEs2c : Es2.card = T2.card + E2.card := by
      rw [card_union_of_disjoint, hs6]
      refine disjoint_left.2 fun f hf hf2 => ?_
      obtain ⟨T, -, rfl⟩ := mem_image.1 hf
      obtain ⟨y, -, z, hz, hyz⟩ := hcr _ hf2
      have : z ∈ T \ U (k + 1) := by rw [hyz]; simp
      exact (mem_sdiff.1 this).2 hz
    -- the layered bound
    set α := Cw ^ (Is.card + T0.card + Es.card) * (p ^ Es.card *
      (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T) + b) with hα
    have hEsc2 : ∀ e' ∈ Es, e'.card = 2 ∧ e' ∈ EG := hs2
    have ha := prod_ind_le ν hν0 P hP0
      (fun θ => Is ⊆ I θ ∧ T0 ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)))
      (fun θ ω => E1 ⊆ resR U k (G θ) ω) (α := α) (β' := r ^ E1.card)
      (hwd Is T0 Es (fun T hT => hs1 T (mem_union_left _ hT))
          (fun T hT => hs1 T (mem_union_right _ (hT0 hT))) hs3 hEsc2 hs8)
      (pow_nonneg hr0 _) (fun θ => resR_sub_le (G θ) hr0 hr1 E1)
    have hlay := layer_bound Pe hPe0 hPe1 μ hμ0 μp hμp0 hμp1 μg hμg0 hμg1
      (fun x => (Is ⊆ I x.1 ∧ T0 ⊆ D x.1 ∧ Disjoint Es (edgesOf (I x.1))) ∧
        E1 ⊆ resR U k (G x.1) x.2)
      (fun e x ω => (T1 ⊆ A0 x ∧ Es2 ⊆ E0 x) ∧
        (T1 ⊆ Ms e x ω ∧ Disjoint Es2 (edgesOf (Ms e x ω))))
      (fun e x ω ω' => T2 ⊆ Md e x ω ω')
      (fun e x => ∀ Ds ⊆ A0 x, ∀ Es ⊆ E0 x, ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h)
      (a := α * r ^ E1.card) (δ := a1 ^ T1.card * a2 ^ Es2.card + h) (ε := c' ^ T2.card)
      (η := η)
      ha (by positivity) (pow_nonneg hc0 _)
      (fun e x hg => by
        by_cases hc : T1 ⊆ A0 x ∧ Es2 ⊆ E0 x
        · have h1 := hg T1 hc.1 Es2 hc.2
          refine le_trans (le_of_eq (sum_congr rfl fun ω _ => congrArg _
            (ite_one_zero_congr ?_))) h1
          exact ⟨fun h' => h'.2, fun h' => ⟨hc, h'⟩⟩
        · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity)
          rw [if_neg (fun h' => hc h'.1), mul_zero])
      (fun e x ω => hB4 e x ω T2) hG
    refine le_trans ?_ (hlay.trans ?_)
    · -- pointwise inclusion into the layered event
      unfold nest
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hPe0 e)
      by_cases hx : μ x = 0
      · rw [hx, zero_mul, zero_mul]
      have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμdef, h0])
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (hμg0 ω')) (hμp0 x ω)) (hμ0 x)
      obtain ⟨-, -, -, hMsA, hMs, -, hMd, -⟩ := hsupp e x ω ω' hν
      rw [hev]
      refine ite_one_zero_mono fun hE => ?_
      obtain ⟨⟨-, hIs, hE1R, hEs0I, hE2E0, hE2M⟩, hT0D, hT1M, hT2M⟩ := hE
      refine ⟨⟨⟨hIs, hT0D, disjoint_union_left.2 ⟨hEs0I, ?_⟩⟩, hE1R⟩,
        ⟨⟨hT1M.trans hMsA, union_subset ?_ hE2E0⟩, hT1M,
          disjoint_union_left.2 ⟨?_, hE2M⟩⟩, hT2M⟩
      · refine disjoint_left.2 fun e' he' he'' => ?_
        obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he'
        exact disjoint_left.1 (hMs T (hT1M hT)).2.2.1 heT (edgesOf_mono subset_union_left he'')
      · intro y hy
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
        exact (hMd T (hT2M hT)).2.2.1
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
        exact (hMd T (hT2M hT)).2.2.2.2 hy'
    -- arithmetic
    have hlU0 : 0 ≤ ∏ T ∈ T0, (p * lamU U k T) :=
      prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
    have hNi0 : 0 ≤ (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ := by positivity
    have hX0 : 0 ≤ p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        ∏ T ∈ T0, (p * lamU U k T) := by positivity
    have hX1 : p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        ∏ T ∈ T0, (p * lamU U k T) ≤ 1 := by
      have e1 : p ^ Es.card ≤ 1 := pow_le_one₀ hp0 hp1
      have e2 : (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
        · rw [h0]; rcases Nat.eq_zero_or_pos Is.card with h1 | h1
          · rw [h1]; simp
          · rw [Nat.cast_zero, zero_pow h1.ne', inv_zero]; norm_num
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h0))
      have e3 : ∏ T ∈ T0, (p * lamU U k T) ≤ 1 := prod_le_one₀
        (fun T _ => mul_nonneg hp0 (lamU_nonneg T))
        (fun T _ => by nlinarith [lamU_le_one (U := U) (k := k) T, lamU_nonneg (U := U) (k := k) T])
      calc p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T)
          ≤ 1 * 1 * 1 := by
            gcongr
        _ = 1 := by ring
    have hmain := main_le (Is := Is) (Es0 := Ec) hr'0 hp0 ha10 ha20 hc0 (by linarith) hT0 hT1
      hs7 hq1 hq2
    have ht12 : T1.card + T2.card ≤ m := by
      have h1 : T1.card + T2.card = (Ds \ T0).card := by
        rw [card_sdiff_of_subset hT1]; have := card_le_card hT1; omega
      have h2 : (Ds \ T0).card ≤ Ds.card := card_le_card sdiff_subset
      omega
    have hsplit := pow_split_le hr0 ha20 hrr har hE1
    have hEsc : Es.card = Ein.card + (Ec.card + 3 * T1.card) := by rw [hEs]; omega
    have hmain' : p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        (∏ T ∈ T0, (p * lamU U k T)) * r ^ E1.card * (a1 ^ T1.card * a2 ^ Es2.card) *
          c' ^ T2.card ≤ Q ^ m * Pz := by
      have hB0 : 0 ≤ p ^ (Ec.card + 3 * T1.card) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
          ∏ T ∈ T0, (p * lamU U k T) := by positivity
      have hC0 : 0 ≤ a1 ^ T1.card * a2 ^ T2.card := by positivity
      have hD0 : 0 ≤ c' ^ T2.card := pow_nonneg hc0 _
      have hP0' : 0 ≤ (r' * p) ^ Ec.card * (1 / (Fintype.card V : ℝ)) ^ Is.card *
          ∏ T ∈ Ds, p * lam U k T := by
        have : 0 ≤ ∏ T ∈ Ds, p * lam U k T := prod_nonneg fun T _ => mul_nonneg hp0 (hlam0 T)
        have : 0 ≤ r' * p := mul_nonneg hr'0 hp0
        positivity
      rw [hEs2c, hEsc]
      calc p ^ (Ein.card + (Ec.card + 3 * T1.card)) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
            (∏ T ∈ T0, (p * lamU U k T)) * r ^ E1.card *
              (a1 ^ T1.card * a2 ^ (T2.card + E2.card)) * c' ^ T2.card
          = p ^ Ein.card * ((p ^ (Ec.card + 3 * T1.card) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
              ∏ T ∈ T0, (p * lamU U k T)) * (r ^ E1.card * a2 ^ E2.card) *
                (a1 ^ T1.card * a2 ^ T2.card) * c' ^ T2.card) := by
            rw [pow_add p Ein.card (Ec.card + 3 * T1.card), pow_add a2 T2.card E2.card]; ring
        _ ≤ p ^ Ein.card * ((p ^ (Ec.card + 3 * T1.card) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
              ∏ T ∈ T0, (p * lamU U k T)) * r' ^ Ec.card *
                (a1 ^ T1.card * a2 ^ T2.card) * c' ^ T2.card) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsplit hB0) hC0) hD0) (pow_nonneg hp0 _)
        _ ≤ p ^ Ein.card * (Q ^ (T1.card + T2.card) * ((r' * p) ^ Ec.card *
              (1 / (Fintype.card V : ℝ)) ^ Is.card * ∏ T ∈ Ds, p * lam U k T)) :=
            mul_le_mul_of_nonneg_left hmain (pow_nonneg hp0 _)
        _ = Q ^ (T1.card + T2.card) * Pz := by rw [hPz]; ring
        _ ≤ Q ^ m * Pz := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ ht12) hPz0
    have hn1 : Is.card + T0.card + Es.card ≤ 3 * m := by
      have h1 : T0.card + T1.card ≤ Ds.card := by
        have := card_le_card hT1
        rw [card_sdiff_of_subset hT0] at this
        have := card_le_card hT0
        omega
      rw [hEs]; omega
    have harith := arith_part (Cw := Cw) (rU := r ^ E1.card)
      (A := a1 ^ T1.card * a2 ^ Es2.card)
      (cc := c' ^ T2.card) (h := h) (b := b) (Q := Q) (Pz := Pz) hCw hX0 hX1
      (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1) (by positivity)
      (mul_le_one₀ (pow_le_one₀ ha10 ha11) (pow_nonneg ha20 _) (pow_le_one₀ ha20 ha21))
      (pow_nonneg hc0 _) (pow_le_one₀ hc0 hc1) hh hb
      hmain' hn1
    rw [hMb]
    have : α * r ^ E1.card * ((a1 ^ T1.card * a2 ^ Es2.card + h) * c' ^ T2.card) =
        Cw ^ (Is.card + T0.card + Es.card) * (p ^ Es.card *
          (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T) + b) *
          r ^ E1.card * ((a1 ^ T1.card * a2 ^ Es2.card + h) * c' ^ T2.card) := by
      rw [hα]
    calc α * r ^ E1.card * ((a1 ^ T1.card * a2 ^ Es2.card + h) * c' ^ T2.card) + η
        ≤ max Cw 1 ^ (3 * m) * (Q ^ m * Pz + (b + h + b * h)) + η := by
          rw [this]; linarith
      _ = max Cw 1 ^ (3 * m) * (Q ^ m * Pz + Bb) + η := by rw [hBb]
  -- assembly
  have hfin : ∑ E1 ∈ Ec.powerset, ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset,
      nest Pe μ μp μg (ev E1 T0 T1) ≤ 2 ^ Ec.card * (4 ^ Ds.card * Mb) := by
    refine (sum_le_sum fun E1 _ => sum_pairs_le Ds _ (step3 E1) hMb0).trans (le_of_eq ?_)
    rw [sum_const, card_powerset, nsmul_eq_mul]
    push_cast; ring
  have hlast : 2 ^ Ec.card * (4 ^ Ds.card * Mb) ≤
      (4 * max Cw 1 ^ 3 * Q) ^ m * (Pz + (Bb + η)) := by
    have h24 : (2 : ℝ) ^ Ec.card ≤ 4 ^ Ec.card := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h1 : 2 ^ Ec.card * (4 ^ Ds.card * Mb) ≤ 4 ^ (Ec.card + Ds.card) * Mb := by
      rw [pow_add, mul_assoc]
      exact mul_le_mul_of_nonneg_right h24 (by positivity)
    refine h1.trans ?_
    rw [hMb]
    exact final_arith hC1 hQ hPz0 hBb0 hη (by omega)
  have hgoal := (step1.trans (le_of_eq step2)).trans (hfin.trans hlast)
  refine hgoal.trans (le_of_eq ?_)
  rw [hBb]

/-- The edges inside `U_{k+1}`, as a family of plain edges. -/
def plIn (U : ℕ → Finset V) (k : ℕ) : Finset (Finset V) :=
  univ.filter (fun e => e ⊆ U (k + 1))

theorem piG_plIn (U : ℕ → Finset V) (k : ℕ) (r p : ℝ) (z : Finset V × Fin 3) :
    piG U k (plIn U k) r p z = piX U k r p z := by
  unfold piG piX plIn
  simp only [mem_filter, mem_univ, true_and]

open Classical in
/-- **The consistency bound (9.1) for the extended marked set** `rSetX`. -/
theorem consist_ext {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
    {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]
    {U : ℕ → Finset V} {k : ℕ}
    (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (I D G : Θ → Finset (Finset V)) (E0 A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    {p Cw b a1 a2 c' h η Q : ℝ} (hwd : StrongWD EG U k p Cw b ν I D)
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (hsuppX : ∀ e x ω, ν x.1 ≠ 0 → ∀ T ∈ Ms e x ω, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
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
    (hq2 : a2 * c' ≤ Q * (p / (U k).card)) (𝒰 : Finset (Finset V × Fin 3)) :
    nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω ω' => if 𝒰 ⊆ rSetX EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x)
        (Ms e x ω) (Md e x ω ω') then 1 else 0) ≤
      (4 * max Cw 1 ^ 3 * Q) ^ 𝒰.card * (∏ z ∈ 𝒰, piX U k r' p z + (b + h + b * h + η)) := by
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hgen := consist_gen Pe hPe0 hPe1 ν hν0 hr0 hr1 μp hμp0 hμp1 μg hμg0 hμg1 I D G E0 A0 Ms Md
    hwd hsupp (plIn U k) hG hB4 hp0 hp1 hCw hb hh ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1 hq2 𝒰
  rw [prod_congr rfl fun z _ => piG_plIn U k r' p z] at hgen
  refine le_trans (nest_mono hPe0 (fun x => mul_nonneg (hν0 x.1)
    (pw_nonneg (isPMF_bernLaw hπ) x.2)) hμp0 hμg0 fun e x ω ω' hx => ?_) hgen
  have hν : ν x.1 ≠ 0 := fun h0 => hx (by rw [h0, zero_mul])
  refine ite_one_zero_mono fun hU => ?_
  obtain ⟨h0, h1, h2⟩ := sub_rSetX hU
  refine ⟨fun z hz => ?_, disjoint_left.2 fun f hf hfM => ?_⟩
  · have hz' := (mem_filter.1 (hU hz)).2
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hz' with ⟨h3, h4, h5, h6⟩ | h' | h'
    · refine Or.inl ⟨h3, h4, fun h7 => h5 (edgesOf_mono subset_union_left h7), ?_⟩
      rcases h6 with h6 | h6
      · exact Or.inl (mem_filter.2 ⟨mem_univ _, h6⟩)
      · exact Or.inr h6
    · exact Or.inr (Or.inl h')
    · exact Or.inr (Or.inr h')
  · obtain ⟨T, hT, hfT⟩ := mem_biUnion.1 hfM
    obtain ⟨-, h3, h4⟩ := h0 f hf
    rcases mem_union.1 (mem_inter.1 hT).2 with hTD | hTM
    · exact h3 (mem_biUnion.2 ⟨T, mem_union_right _ hTD, hfT⟩)
    · rcases h4 with h' | h' | h'
      · exact hsuppX e x ω hν T hTM f hfT h'
      · exact disjoint_left.1 ((hsupp e x ω ω' hν).2.2.2.2.1 T hTM).2.2.2 hfT h'
      · exact h'.2.2 (mem_biUnion.2 ⟨T, hTM, hfT⟩)

end KSSS.Sec9
