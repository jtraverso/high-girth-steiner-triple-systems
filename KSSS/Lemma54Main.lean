/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma54

/-!
# Lemma 5.4 (assembly)

See `Lemma54.lean` for the statement and the outline.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom Filter

/-- `n · n · e^{−y} ≤ e^{2 log n − y}`-type estimate: `e^{−y} n² ≤ e^{−z}` when
`2 log n + z ≤ y`. -/
theorem sq_mul_exp_le {n y z : ℝ} (hn : 0 < n) (h : 2 * Real.log n + z ≤ y) :
    n * n * Real.exp (-y) ≤ Real.exp (-z) := by
  have := Real.exp_le_exp.2 (show Real.log n + Real.log n + -y ≤ -z by linarith)
  rwa [Real.exp_add, Real.exp_add, Real.exp_log hn] at this

theorem rpow_facts {n p : ℝ} (hn : 0 < n) (hp : n ^ (-(1 / 3 : ℝ)) ≤ p) :
    n ^ (2 / 3 : ℝ) ≤ p * n ∧ n ^ (1 / 3 : ℝ) ≤ p ^ 2 * n := by
  have ha : 0 ≤ n ^ (-(1 / 3 : ℝ)) := Real.rpow_nonneg hn.le _
  have h1 : n ^ (2 / 3 : ℝ) = n ^ (-(1 / 3 : ℝ)) * n := by
    rw [show (2 / 3 : ℝ) = -(1 / 3) + 1 by norm_num, Real.rpow_add hn, Real.rpow_one]
  have h2 : n ^ (1 / 3 : ℝ) = n ^ (-(1 / 3 : ℝ)) * n ^ (-(1 / 3 : ℝ)) * n := by
    have h : n ^ (-(1 / 3 : ℝ) + -(1 / 3 : ℝ) + 1) = n ^ (-(1 / 3 : ℝ)) * n ^ (-(1 / 3 : ℝ)) * n := by
      rw [Real.rpow_add hn, Real.rpow_add hn, Real.rpow_one]
    have e : (-(1 / 3 : ℝ) + -(1 / 3 : ℝ) + 1) = 1 / 3 := by norm_num
    rw [e] at h
    exact h
  constructor
  · rw [h1]; exact mul_le_mul_of_nonneg_right hp hn.le
  · rw [h2, sq]
    exact mul_le_mul_of_nonneg_right (mul_le_mul hp hp ha (ha.trans hp)) hn.le

/-- **Lemma 5.4** (Kwan–Sah–Sawhney–Simkin), with `ξ = 10⁻⁴` and failure probability
`e^{−n^γ/240}`. -/
theorem lemma_5_4_prob : ∃ ξ : ℝ, 0 < ξ ∧ ∀ γ : ℝ, 0 < γ → γ < 1 / 2 → ∃ n₀ : ℕ,
    ∀ (V : Type*) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : ℝ),
      n₀ ≤ Fintype.card V → Even (Fintype.card V) →
      (Fintype.card V : ℝ) ^ (-(1 / 3 : ℝ)) ≤ p → p ≤ 1 → IsTypical G p ξ →
      pProb (bernLaw (fun _ : G.edgeFinset => (Fintype.card V : ℝ) ^ γ / (p * Fintype.card V)))
        (fun ω => ¬ RobustPM (rsub G ω) (ξ * (Fintype.card V : ℝ) ^ γ)) ≤
        Real.exp (-((Fintype.card V : ℝ) ^ γ / 240)) := by
  refine ⟨1 / 10000, by norm_num, fun γ hγ0 hγ1 => ?_⟩
  have ev : ∀ᶠ x : ℝ in atTop, 40000 * Real.log x ≤ x ^ (1 / 3 : ℝ) ∧
      480 * Real.log x ≤ x ^ γ ∧ 400 ≤ x ^ (2 / 3 : ℝ) ∧ 3 ≤ x :=
    (eventually_mul_log_le_rpow (by norm_num) 40000).and
      ((eventually_mul_log_le_rpow hγ0 480).and
        ((eventually_const_le_rpow (by norm_num) 400).and (eventually_ge_atTop 3)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually ev)
  refine ⟨n₀, fun V _ _ G _ p hn hev hp hp1 hG => ?_⟩
  obtain ⟨f1, f2, f3, f4⟩ := hn₀ _ hn
  set n : ℝ := (Fintype.card V : ℝ) with hn_def
  have hn0 : 0 < n := by linarith
  have hn1 : 1 ≤ n := by linarith
  have hp0 : 0 < p := lt_of_lt_of_le (Real.rpow_pos_of_pos hn0 _) hp
  obtain ⟨hpn, hp2n⟩ := rpow_facts hn0 hp
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg hn1
  have hγn : n ^ γ ≤ n ^ (2 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hγpos : 0 < n ^ γ := Real.rpow_pos_of_pos hn0 γ
  -- the equipartition
  obtain ⟨k, hk⟩ := hev
  have hk2 : 2 * k = Fintype.card V := by omega
  have hkn : (k : ℝ) = n / 2 := by
    have : (2 * k : ℝ) = n := by rw [hn_def]; exact_mod_cast hk2
    linarith
  set t : ℝ := p * n / 100 with ht
  have ht0 : 0 < t := by positivity
  have hsmallB : 2 * (n + 1) * Real.exp (-(t ^ 2 / (2 * (n / 2 + t)))) < 1 := by
    have htn : t ≤ n / 2 := by
      have : p * n ≤ n := by nlinarith
      linarith
    have hy : 2 * Real.log n + 0 ≤ t ^ 2 / (2 * (n / 2 + t)) := by
      have h1 : t ^ 2 / (2 * n) ≤ t ^ 2 / (2 * (n / 2 + t)) :=
        div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) (by linarith)
      have h2 : t ^ 2 / (2 * n) = p ^ 2 * n / 20000 := by
        rw [ht]; field_simp; ring
      linarith
    have h3 := sq_mul_exp_le hn0 hy
    rw [neg_zero, Real.exp_zero] at h3
    have hE := Real.exp_pos (-(t ^ 2 / (2 * (n / 2 + t))))
    nlinarith
  obtain ⟨X, hXc, hXbal⟩ := exists_balanced G ht0 k hk2 hsmallB
  have hYc : (Xᶜ : Finset V).card = k := by
    rw [card_compl]; omega
  -- the degree conditions
  have hZX : ∀ v, (G.degree v : ℝ) / 2 - p * n / 50 ≤ degIn G X v := by
    intro v
    have := (abs_le.1 (hXbal v)).1
    linarith
  have hZY : ∀ v, (G.degree v : ℝ) / 2 - p * n / 50 ≤ degIn G Xᶜ v := by
    intro v
    have h1 := (abs_le.1 (hXbal v)).2
    have h2 : (G.degree v : ℝ) ≤ degIn G X v + degIn G Xᶜ v := by
      exact_mod_cast degree_le_degIn_compl G X v
    linarith
  have h400 : 400 ≤ p * n := f3.trans hpn
  have hcard : ∀ (A : Finset V) (m : ℕ), m = k → A.card ≤ (m + 1) / 2 →
      (A.card : ℝ) ≤ n / 4 + 1 / 2 := by
    intro A m hm hA
    subst hm
    have h1 : (A.card : ℝ) ≤ (((m + 1) / 2 : ℕ) : ℝ) := by exact_mod_cast hA
    have h2 : (((m + 1) / 2 : ℕ) : ℝ) ≤ ((m + 1 : ℕ) : ℝ) / 2 := Nat.cast_div_le
    push_cast at h2
    rw [hkn] at h2
    linarith
  set D : ℝ := p * n / 10 with hD
  set q : ℝ := n ^ γ / (p * n) with hq
  have hqD : q * D = n ^ γ / 10 := by
    rw [hq, hD]; field_simp
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := by
    rw [hq, div_le_one (by positivity)]; linarith
  have h1 : ∀ S ⊆ X, ∀ S' ⊆ Xᶜ, S'.card < S.card → S.card ≤ (k + 1) / 2 →
      D * S.card ≤ eRel (bipRel G) S (Xᶜ \ S') := by
    intro S _ S' _ hlt hle
    have := expand_side G hp0 hp1 hG h400 Xᶜ hZY S S' hlt (hcard S k rfl hle)
    have e1 : eRel (bipRel G) S (Xᶜ \ S') = ∑ s ∈ S, degIn G (Xᶜ \ S') s := eRel_eq_sum G S _
    rw [e1]
    push_cast
    exact this
  have h2 : ∀ T' ⊆ X, ∀ T ⊆ Xᶜ, T'.card < T.card → T.card ≤ (k + 1) / 2 →
      D * T.card ≤ eRel (fun b a => bipRel G a b) T (X \ T') := by
    intro T' _ T _ hlt hle
    have := expand_side G hp0 hp1 hG h400 X hZX T T' hlt (hcard T k rfl hle)
    have e1 : eRel (fun b a => bipRel G a b) T (X \ T') = ∑ s ∈ T, degIn G (X \ T') s :=
      eRel_flip_eq_sum G T _
    rw [e1]
    push_cast
    exact this
  have hexp : (k : ℝ) ^ 2 * Real.exp (-(q * D / 12)) ≤ n * n * Real.exp (-(n ^ γ / 120)) / 4 := by
    rw [hqD, hkn]
    have : n ^ γ / 10 / 12 = n ^ γ / 120 := by ring
    rw [this]; nlinarith [Real.exp_pos (-(n ^ γ / 120))]
  have hfin : n * n * Real.exp (-(n ^ γ / 120)) ≤ Real.exp (-(n ^ γ / 240)) :=
    sq_mul_exp_le hn0 (by linarith)
  have hsmall : (k : ℝ) ^ 2 * Real.exp (-(q * D / 12)) ≤ 1 / 2 := by
    have h5 : Real.exp (-(n ^ γ / 240)) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
    linarith
  have hsp := sparse_matching X Xᶜ (bipRel G) k hXc hYc hq0 hq1 (by positivity) h1 h2 hsmall
  -- transfer to the random subgraph of `G`
  have hP := isPMF_bernLaw (fun _ : G.edgeFinset => (⟨hq0.le, hq1⟩ : 0 ≤ q ∧ q ≤ 1))
  have hemb := pProb_embed (bipEmb G X) hP (fun ω' => ¬ ∀ (F : V → V → Prop)
        [∀ a b, Decidable (F a b)] (d : ℕ), (d : ℝ) < q * D / 2 →
        (∀ x ∈ X, (Xᶜ.filter (F x)).card ≤ d) →
        (∀ y ∈ Xᶜ, (X.filter (fun x => F x y)).card ≤ d) →
        ∃ f : X → (Xᶜ : Finset V), Function.Bijective f ∧
          ∀ x : X, kept X Xᶜ (bipRel G) ω' x (f x) ∧ ¬ F x (f x))
  calc pProb (bernLaw (fun _ : G.edgeFinset => q))
        (fun ω => ¬ RobustPM (rsub G ω) (1 / 10000 * n ^ γ))
      ≤ pProb (bernLaw (fun _ : G.edgeFinset => q)) (fun ω => ¬ ∀ (F : V → V → Prop)
          [∀ a b, Decidable (F a b)] (d : ℕ), (d : ℝ) < q * D / 2 →
          (∀ x ∈ X, (Xᶜ.filter (F x)).card ≤ d) →
          (∀ y ∈ Xᶜ, (X.filter (fun x => F x y)).card ≤ d) →
          ∃ f : X → (Xᶜ : Finset V), Function.Bijective f ∧
            ∀ x : X, kept X Xᶜ (bipRel G) (fun j => ω (bipEmb G X j)) x (f x) ∧ ¬ F x (f x)) := by
        refine pProb_mono hP fun ω hω hcon => hω fun F hF => ?_
        classical
        set d : ℕ := ⌊1 / 10000 * n ^ γ⌋₊
        have hd : (d : ℝ) < q * D / 2 := by
          have : (d : ℝ) ≤ 1 / 10000 * n ^ γ := Nat.floor_le (by positivity)
          rw [hqD]; linarith
        have hdeg : ∀ v (A : Finset V), (∀ u ∈ A, F.Adj v u) → A.card ≤ d := by
          intro v A hA
          refine Nat.le_floor ?_
          have : A.card ≤ (F.neighborSet v).ncard := by
            rw [← Set.ncard_coe_finset]
            exact Set.ncard_le_ncard (fun u hu => hA u hu) (Set.toFinite _)
          exact le_trans (by exact_mod_cast this) (hF v)
        obtain ⟨f, hf, hfR⟩ := hcon (fun a b => F.Adj a b) d hd
          (fun x _ => hdeg x _ fun u hu => (mem_filter.1 hu).2)
          (fun y _ => hdeg y _ fun u hu => (mem_filter.1 hu).2.symm)
        exact involution_of_bij X (fun a b h => rsub_symm G h) (fun a b h => h.symm) f hf
          fun x => ⟨rsub_of_kept G X ω _ _ (hfR x).1, (hfR x).2⟩
    _ = _ := hemb
    _ ≤ 4 * ((k : ℝ) ^ 2 * Real.exp (-(q * D / 12))) := hsp
    _ ≤ Real.exp (-(n ^ γ / 240)) := by linarith

end KSSS
