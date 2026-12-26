/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2E

/-!
# §9.3, `D₂` with high probability: assembly

**`d2_whp`**: for `v ∈ U_k ∖ U_{k+1}`, `w ∈ U_{k+1}` and one family `𝔉 = 𝔉_j`, on the five-layer
space (coupling coins, `(θ, R)`, process, greedy cover, sparsification), the number of
`D₂`-neighbours of `w` in `S_v` exceeds `2γ(2K)^{6j}(k+2)8^j(j+1)^k y`
(`K = 4 max(C, 1)³ Q`) with probability at most `2(6js)^{6js}/γ^s`. Proof: `d2nb_le` (pointwise,
on the support), then Corollary 2.7 with Lemma 7.8 (`tail_Mcfg`) for the law of the marked set
`lift4 rSetX SpAll`, whose joint bound is `consist_ext` (first four layers) + the coin bound
(`consist_lift`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

theorem piX_le_piM {U : ℕ → Finset V} {k : ℕ} (r p a : ℝ) (z : Finset V × Fin 3) :
    piX U k r p z ≤ piM U k r p a (z.1, Fin.castSucc z.2) := by
  obtain ⟨x, i⟩ := z
  fin_cases i
  · by_cases hx : x ⊆ U (k + 1)
    · simp [piX, piM, hx]
    · simp [piX, piM, piL, hx]
  · simp [piX, piM, piL]
  · simp [piX, piM, piL]

theorem piX_nonneg {U : ℕ → Finset V} {k : ℕ} {r p : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ p)
    (z : Finset V × Fin 3) : 0 ≤ piX U k r p z := by
  unfold piX
  split_ifs
  · exact hp
  · exact piL_nonneg hr hp z

open Classical in
/-- **`D₂` with high probability** at one vertex pair and one family. -/
theorem d2_whp {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
    {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]
    {U : ℕ → Finset V} {k : ℕ}
    (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) {r r' : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (μs : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → ℝ)
    (hμs0 : ∀ e x ω ω' ω'', 0 ≤ μs e x ω ω' ω'')
    (I D G A : Θ → Finset (Finset V)) (A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    (Wf : E → ∀ x, Ωp x → Ωg → V → Finset V) (w0 : ℕ) {𝔉 : Finset (Finset (Finset V))}
    {p Cw b a1 a2 c' h η Q pb ag y z γ ε : ℝ} {j g s : ℕ}
    (hwd : GWD EG U k p Cw b ν G I D)
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2)
        (Gstar U k (G x.1) (resR U k (G x.1) x.2)) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (hsuppX : ∀ e x ω, ν x.1 ≠ 0 → ∀ T ∈ Ms e x ω, ∀ f ∈ tEdges T, ¬ f ⊆ U (k + 1))
    (hG : ∑ e, Pe e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ Gstar U k (G x.1) (resR U k (G x.1) x.2), ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h) then 0 else 1) ≤ η)
    (hB4 : ∀ e x ω (S : Finset (Finset V)),
      ∑ ω', μg ω' * (if S ⊆ Md e x ω ω' then 1 else 0) ≤ c' ^ S.card)
    (hsp : ∀ e x ω ω', ν x.1 ≠ 0 → ∀ S : Finset (Finset V),
      ∑ ω'', μs e x ω ω' ω'' *
        (if S ⊆ SpAll (A x.1) (Wf e x ω ω') w0 ω'' (U k \ U (k + 1)) then 1 else 0) ≤
          pb ^ S.card)
    (hdet : ∀ e x ω ω', ν x.1 ≠ 0 → Disjoint (G x.1) (edgesOf (I x.1 ∪ D x.1)) ∧
      (∀ v' ∈ U k \ U (k + 1), Wf e x ω ω' v' ⊆ U (k + 1) ∧ ∀ a ∈ Wf e x ω ω' v',
        ({v', a} : Finset V) ∈ G x.1 ∧ ({v', a} : Finset V) ∉ edgesOf (Ms e x ω)) ∧
      (∀ T ∈ A x.1, tEdges T ⊆ G x.1) ∧
      (∀ T ∈ A x.1, ∀ 𝒮 ∈ 𝔉, ¬ 𝒮 ⊆ insert T (I x.1 ∪ D x.1)) ∧
      ∀ T ∈ Ms e x ω ∪ Md e x ω ω', T ⊆ U k)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCw : 0 ≤ Cw) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (hrr : r ≤ r') (har : a2 ≤ r')
    (hQ : 1 ≤ Q) (hq1 : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2 : a2 * c' ≤ Q * (p / (U k).card))
    (hpb0 : 0 ≤ pb) (hpb1 : pb ≤ 1) (hpbM : pb ≤ ag / (r' * p ^ 2 * (U (k + 1)).card))
    (hU : IsVortex U (k + 1)) (hUk : U (k + 1) ⊆ U k) (hn : 1 ≤ (U k).card)
    (hm : 0 < (U (k + 1)).card) (hr' : 0 < r') (hr'1 : r' ≤ 1) (hp : 0 < p) (ha : 1 ≤ ag)
    (hy : 1 ≤ y) (hz : 0 ≤ z) (hws : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) (hjg : j ≤ g)
    {v w : V} (hv : v ∈ U k \ U (k + 1)) (hw : w ∈ U (k + 1))
    (hzw : z * (ag * (U k).card / (r' * p ^ 2 * (U (k + 1)).card)) ^ (g + 1) ≤ y * (U k).card)
    (hra : r' * ag * (U k).card ≤ p * (U (k + 1)).card) (hpa : p * ag ≤ 1) (hε0 : 0 ≤ ε)
    (hεW : ε * ((4 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ (6 * j) ≤ 1)
    (hbε : ∀ m ≤ 6 * j * s, (2 * (4 * max Cw 1 ^ 3 * Q)) ^ m * (b + h + b * h + η) ≤ ε ^ m)
    (hγ : 0 < γ) :
    nest5 Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg μs
      (fun e x ω ω' ω'' => if 2 * γ * ((2 * (4 * max Cw 1 ^ 3 * Q)) ^ (6 * j) *
          (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y)) <
        ((d2nb (A x.1) (Wf e x ω ω') w0 ω'' 𝔉 (I x.1 ∪ (D x.1 ∪ Ms e x ω ∪ Md e x ω ω') ∪
          SpAll (A x.1) (Wf e x ω ω') w0 ω'' (U k \ U (k + 1))) v w).card : ℝ) then 1 else 0) ≤
      2 * ((6 * j * s : ℕ) : ℝ) ^ (6 * j * s) / γ ^ s := by
  set K := 4 * max Cw 1 ^ 3 * Q with hK
  set thr := 2 * γ * ((2 * K) ^ (6 * j) * (((k : ℝ) + 2) * 8 ^ j * ((j : ℝ) + 1) ^ k * y))
  set μ : Θ × (Finset V → Bool) → ℝ := fun x => ν x.1 * pw (bernLaw (resPi U k r)) x.2 with hμ
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (hν0 x.1) (pw_nonneg (isPMF_bernLaw hπ) x.2)
  set F5 : E → ∀ x, Ωp x → Ωg → (V × Sym2 V → Bool) → Finset (Finset V × Fin 4) :=
    fun e x ω ω' ω'' => lift4 (rSetX EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2)
      (Gstar U k (G x.1) (resR U k (G x.1) x.2)) (Ms e x ω) (Md e x ω ω'))
      (SpAll (A x.1) (Wf e x ω ω') w0 ω'' (U k \ U (k + 1))) with hF5
  have hK1 : 1 ≤ K := by
    have : 1 ≤ max Cw 1 ^ 3 := one_le_pow₀ (le_max_right _ _)
    nlinarith
  have hβ : 0 ≤ b + h + b * h + η := by
    have hη : 0 ≤ η := le_trans (sum_nonneg fun e _ => mul_nonneg (hPe0 e)
      (sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num))) hG
    positivity
  -- step 1: the deterministic bound on the support
  have step1 : nest5 Pe μ μp μg μs (fun e x ω ω' ω'' => if thr <
        ((d2nb (A x.1) (Wf e x ω ω') w0 ω'' 𝔉 (I x.1 ∪ (D x.1 ∪ Ms e x ω ∪ Md e x ω ω') ∪
          SpAll (A x.1) (Wf e x ω ω') w0 ω'' (U k \ U (k + 1))) v w).card : ℝ) then 1 else 0) ≤
      nest5 Pe μ μp μg μs (fun e x ω ω' ω'' =>
        if thr < Xc (Mcfg U k 𝔉 {v, w}) (F5 e x ω ω' ω'') then 1 else 0) := by
    refine nest5_mono hPe0 hμ0 hμp0 hμg0 hμs0 fun e x ω ω' ω'' hx => ?_
    have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμ, h0])
    obtain ⟨hGI, hW, hA, hIG4, hMU⟩ := hdet e x ω ω' hν
    refine ite_one_zero_mono fun hlt => lt_of_lt_of_le hlt ?_
    exact d2nb_le (R := resR U k (G x.1) x.2) hUk (hwd.1 x.1 hν) hGI hW hA hIG4 hMU hv
  refine step1.trans ?_
  rw [← sum_filter_law5 Pe μ μp μg μs F5 (fun R => thr < Xc (Mcfg U k 𝔉 {v, w}) R)]
  -- step 2: Lemma 7.8 + Corollary 2.7
  have hvw : v ≠ w := fun h' => (mem_sdiff.1 hv).2 (h' ▸ hw)
  have he : ({v, w} : Finset V).card = 2 := card_pair hvw
  have heU : ({v, w} : Finset V) ⊆ U k := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact (mem_sdiff.1 hv).1
    · exact hUk hw
  have he1 : (({v, w} : Finset V) ∩ U (k + 1)).card = 1 := by
    rw [show ({v, w} : Finset V) ∩ U (k + 1) = {w} by
      ext x; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨rfl | rfl, hx⟩
        · exact absurd hx (mem_sdiff.1 hv).2
        · rfl
      · rintro rfl; exact ⟨Or.inr rfl, hw⟩]
    exact card_singleton _
  refine tail_Mcfg hU hn hm hr' hr'1 hp hp1 ha hy hz hws hj hjg he heU he1 hzw hra hpa
    (by linarith) hβ hε0 hεW hbε hγ (law5_nonneg hPe0 hμ0 hμp0 hμg0 hμs0 F5) fun 𝒰 _ => ?_
  rw [prSub_law5]
  refine consist_lift hPe0 hμ0 hμp0 hμg0 μs hμs0 _ _ (π3 := piX U k r' p)
    (π4 := piM U k r' p ag) hK1 hβ hpb0 hpb1 (piX_nonneg hr'.le hp0) (piX_le_piM r' p ag)
    (fun T => by rw [piM_three]; exact hpbM) (fun 𝒱 => ?_) (fun e x ω ω' hx => ?_) 𝒰
  · exact consist_ext Pe hPe0 hPe1 ν hν0 hr0 hr1 μp hμp0 hμp1 μg hμg0 hμg1 I D G
      (fun x => Gstar U k (G x.1) (resR U k (G x.1) x.2)) A0 Ms Md hwd.2 hsupp hsuppX hG hB4 hp0 hp1
      hCw hb hh ha10 ha11 ha20 ha21 hc0 hc1 hrr har hQ hq1 hq2 𝒱
  · have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμ, h0])
    exact hsp e x ω ω' hν

end KSSS.Sec9
