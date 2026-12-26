/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9MatchI

/-!
# §9.3: C2 and C4 for `𝓜‡`

* `c2_all`: on the event of `mcond_inst` (`MCond` at every `v ∈ U_k ∖ U_{k+1}`), every edge `vu`,
  `u ∈ W_v`, is covered by `𝓜‡` (`Mdd_covers`);
* **`mdd_coin_le`** (C4): for the guarded law `muS` of the sparsification coins,
  `Pr[S ⊆ 𝓜‡] ≤ p_b^{|S|}` for every set `S` of triangles, whenever `spP(c, γ, w₀) ≤ p_b`
  (`Mdd_sub_SpAll` and `muS_sp`). The forbidden family `Bs` may depend on the coins.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **C2 at the crossing edges** on the event of `mcond_inst`. -/
theorem c2_all {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} (h : ∀ v ∈ Vs, MCond A Wf Vs w0 ω g F Bs d v)
    (hW : ∀ v ∈ Vs, v ∉ Wf v) :
    ∀ v ∈ Vs, ∀ u ∈ Wf v, ({v, u} : Finset V) ∈ edgesOf (Mdd A Wf Vs w0 ω g F Bs d) :=
  fun v hv u hu => Mdd_covers hv (h v hv) hu (fun h' => hW v hv (h' ▸ hu))

open Classical in
/-- **C4**: the coin bound for `𝓜‡`. -/
theorem mdd_coin_le {U : ℕ → Finset V} {k : ℕ} (Ty : Prop) (A : Finset (Finset V))
    (Wf : V → Finset V) {c γ : ℝ} (hc : 0 < c) (hγ1 : γ ≤ 1) {w0 : ℕ} (hw01 : 1 ≤ w0) {pb : ℝ}
    (hpb0 : 0 ≤ pb) (hpb : spP c γ w0 ≤ pb) (hW : ∀ v ∈ U k \ U (k + 1), Wf v ⊆ U (k + 1))
    (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (Bs : (V × Sym2 V → Bool) → Finset (Finset V))
    (d : V → ℝ) (S : Finset (Finset V)) :
    ∑ ω, muS Ty A Wf (U k \ U (k + 1)) c γ ω *
      (if S ⊆ Mdd A Wf (U k \ U (k + 1)) w0 ω g F (Bs ω) d then 1 else 0) ≤ pb ^ S.card := by
  refine le_trans (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left ?_
    (muS_nonneg Ty A Wf _ c γ ω)) (muS_sp Ty A Wf hc hγ1 hw01 hpb0 hpb hW S)
  by_cases h : S ⊆ Mdd A Wf (U k \ U (k + 1)) w0 ω g F (Bs ω) d
  · rw [if_pos h, if_pos (h.trans Mdd_sub_SpAll)]
  · rw [if_neg h]; split_ifs <;> norm_num

end KSSS.Sec9
