/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9TypM

/-!
# §9.3: the reserve counts at the link graphs, with high probability

`ResCnt v` collects the Chernoff counts used by `link_typ_det` at a vertex `v ∈ U_k ∖ U_{k+1}`:
`|N_R(v) ∩ X| ≈ r|X|` (additive error `t`) for `X = N_G(v) ∩ U_{k+1}`, `X = E_a` and
`X = E_a ∩ E_b` (`a, b ∈ U_{k+1}`).

**`res_counts_whp`** (`resLink_abs` and a union bound):
`Pr_R[∃ v ∈ Vs, ¬ ResCnt v] ≤ |Vs|(1 + n₁ + n₁²)·2e^{−t²/(2(r n₁ + t))}`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The reserve counts at `v`. -/
def ResCnt (U : ℕ → Finset V) (k : ℕ) (G A : Finset (Finset V)) (ω : Finset V → Bool) (r t : ℝ)
    (v : V) : Prop :=
  |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) - r * (nbrIn G v (U (k + 1))).card| ≤ t ∧
  (∀ a ∈ U (k + 1), |((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ) -
      r * (extIn A {{v, a}} (U (k + 1))).card| ≤ t) ∧
  ∀ a ∈ U (k + 1), ∀ b ∈ U (k + 1),
    |((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ) -
      r * (extIn A {{v, a}, {v, b}} (U (k + 1))).card| ≤ t

/-- One Chernoff count, with the uniform bound `|X| ≤ |U_{k+1}|`. -/
theorem res_one {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V)) {r t : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r ≤ 1) {v : V} (hv : v ∈ U k \ U (k + 1)) {X : Finset V} (hX : X ⊆ U (k + 1))
    (hXG : ∀ x ∈ X, ({v, x} : Finset V) ∈ G) (ht : 0 < t) :
    pProb (bernLaw (resPi U k r))
        (fun ω => t < |((resIn U k G ω v X).card : ℝ) - r * X.card|) ≤
      2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))) := by
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have h := resLink_abs G hr0 hr1 hv hX hXG ht
  have hm := pProb_mono (isPMF_bernLaw hπ)
    (S := fun ω => t < |((resIn U k G ω v X).card : ℝ) - r * X.card|)
    (T := fun ω => t ≤ |((resIn U k G ω v X).card : ℝ) - r * X.card|) (fun ω h => h.le)
  refine hm.trans (h.trans ?_)
  have hXV : (X.card : ℝ) ≤ (U (k + 1)).card := by exact_mod_cast card_le_card hX
  have hpos : 0 < 2 * (r * X.card + t) := by
    have : 0 ≤ r * X.card := mul_nonneg hr0 (Nat.cast_nonneg _)
    linarith
  have hle : 2 * (r * X.card + t) ≤ 2 * (r * (U (k + 1)).card + t) := by
    have := mul_le_mul_of_nonneg_left hXV hr0
    linarith
  have hdiv : t ^ 2 / (2 * (r * (U (k + 1)).card + t)) ≤ t ^ 2 / (2 * (r * X.card + t)) :=
    div_le_div_of_nonneg_left (sq_nonneg t) hpos hle
  have := Real.exp_le_exp.2 (neg_le_neg hdiv)
  linarith

/-- The vertices of `E_a`, `E_{ab}` are `G`-neighbours of `v`. -/
theorem extIn_nbr {A G : Finset (Finset V)} (hA : ∀ T ∈ A, tEdges T ⊆ G) {v : V} {Q : Finset (Finset V)}
    {f : Finset V} (hf : f ∈ Q) (hvf : v ∈ f) {Y : Finset V} {x : V} (hx : x ∈ extIn A Q Y)
    (hxv : x ≠ v) : ({v, x} : Finset V) ∈ G := by
  obtain ⟨-, hT⟩ := mem_filter.1 hx
  exact hA _ (hT f hf) (pair_mem_tEdges (mem_insert_of_mem hvf) (mem_insert_self x f) (Ne.symm hxv))

/-- **The reserve counts hold at every vertex with high probability.** -/
theorem res_counts_whp {U : ℕ → Finset V} {k : ℕ} (G A : Finset (Finset V))
    (hA : ∀ T ∈ A, tEdges T ⊆ G) {r t : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ht : 0 < t)
    (Vs : Finset V) (hVs : Vs ⊆ U k \ U (k + 1)) :
    pProb (bernLaw (resPi U k r)) (fun ω => ∃ v ∈ Vs, ¬ ResCnt U k G A ω r t v) ≤
      Vs.card * ((1 + (U (k + 1)).card + (U (k + 1)).card * (U (k + 1)).card) *
        (2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))))) := by
  classical
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP := isPMF_bernLaw hπ
  set B := 2 * Real.exp (-(t ^ 2 / (2 * (r * (U (k + 1)).card + t)))) with hB
  set n1 := (U (k + 1)).card
  refine (pProb_exists_le hP Vs _).trans ?_
  refine (sum_le_sum (g := fun _ => ((1 : ℝ) + n1 + n1 * n1) * B) fun v hv => ?_).trans
    (by rw [sum_const, nsmul_eq_mul])
  have hvU := hVs hv
  have hvn : ∀ x ∈ U (k + 1), x ≠ v := fun x hx h => (mem_sdiff.1 hvU).2 (h ▸ hx)
  -- the three families of counts
  have h0 : pProb (bernLaw (resPi U k r)) (fun ω => t < |((resIn U k G ω v
      (nbrIn G v (U (k + 1)))).card : ℝ) - r * (nbrIn G v (U (k + 1))).card|) ≤ B :=
    res_one G hr0 hr1 hvU (filter_subset _ _) (fun x hx => (mem_filter.1 hx).2) ht
  have h1 : ∀ a ∈ U (k + 1), pProb (bernLaw (resPi U k r)) (fun ω => t < |((resIn U k G ω v
      (extIn A {{v, a}} (U (k + 1)))).card : ℝ) - r * (extIn A {{v, a}} (U (k + 1))).card|) ≤ B :=
    fun a _ => res_one G hr0 hr1 hvU (filter_subset _ _) (fun x hx =>
      extIn_nbr hA (mem_singleton_self _) (mem_insert_self v _) hx
        (hvn x (mem_filter.1 hx).1)) ht
  have h2 : ∀ a ∈ U (k + 1), ∀ b ∈ U (k + 1), pProb (bernLaw (resPi U k r)) (fun ω =>
      t < |((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}, {v, b}} (U (k + 1))).card|) ≤ B :=
    fun a _ b _ => res_one G hr0 hr1 hvU (filter_subset _ _) (fun x hx =>
      extIn_nbr hA (mem_insert_self _ _) (mem_insert_self v _) hx
        (hvn x (mem_filter.1 hx).1)) ht
  have hsub : ∀ ω, ¬ ResCnt U k G A ω r t v →
      (t < |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) -
        r * (nbrIn G v (U (k + 1))).card| ∨
      ∃ a ∈ U (k + 1), t < |((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}} (U (k + 1))).card|) ∨
      ∃ a ∈ U (k + 1), ∃ b ∈ U (k + 1),
        t < |((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ) -
          r * (extIn A {{v, a}, {v, b}} (U (k + 1))).card| := by
    intro ω hn
    unfold ResCnt at hn
    by_contra hc
    push_neg at hc
    exact hn ⟨hc.1.1, hc.1.2, hc.2⟩
  refine (pProb_mono hP hsub).trans ?_
  refine (pProb_or_le hP _ _).trans ?_
  have hor := pProb_or_le hP
    (fun ω => t < |((resIn U k G ω v (nbrIn G v (U (k + 1)))).card : ℝ) -
        r * (nbrIn G v (U (k + 1))).card|)
    (fun ω => ∃ a ∈ U (k + 1), t < |((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}} (U (k + 1))).card|)
  have he1 := (pProb_exists_le hP (U (k + 1)) (fun a ω =>
    t < |((resIn U k G ω v (extIn A {{v, a}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}} (U (k + 1))).card|)).trans (sum_le_sum h1)
  have he2 := (pProb_exists_le hP (U (k + 1)) (fun a ω => ∃ b ∈ U (k + 1),
    t < |((resIn U k G ω v (extIn A {{v, a}, {v, b}} (U (k + 1)))).card : ℝ) -
        r * (extIn A {{v, a}, {v, b}} (U (k + 1))).card|)).trans
    (sum_le_sum fun a ha => (pProb_exists_le hP (U (k + 1)) _).trans (sum_le_sum (h2 a ha)))
  simp only [sum_const, nsmul_eq_mul] at he1 he2
  have hB0 : 0 ≤ B := by positivity
  have e : (1 + (n1 : ℝ) + n1 * n1) * B = B + n1 * B + n1 * (n1 * B) := by ring
  beta_reduce
  rw [e]
  linarith

end KSSS.Sec9
