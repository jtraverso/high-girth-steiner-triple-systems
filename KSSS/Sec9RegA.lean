/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Defs
public import KSSS.RegSample
public import KSSS.Equipartition

/-!
# §9, stage A: the reserve graph `R` and the regularization of the available triangles

Proof of Prop. 9.6, §9.1, "Regularizing the available triangles". For one outcome of the random
data `(G, 𝒜)` at stage `k` (`n = |U_k|`):

* the reserve `R`: every crossing pair between `U_k ∖ U_{k+1}` and `U_{k+1}` is a coin of
  probability `r` (the paper's `n^{−θ}`), and `R` is the set of crossing edges of `G` whose coin
  succeeds (`resPi`, `resR`); w.h.p. every `y ∈ U_{k+1}` has at most `2rn` neighbours in `R`
  (`reserve_deg_whp`, Chernoff + union bound);
* `G* = G ∖ (R ∪ G[U_{k+1}])` (`Gstar`) and `𝒜₀* = {T ∈ 𝒜 : T ⊆ G*}` (`Astar0`);
* deterministic part (`stageA_hyps`): if `(G, 𝒜)` is iteration-typical (IG3) and the
  `R`-degrees are at most `Δ`, then `G*, 𝒜₀*` satisfy the hypotheses of Lemma 4.1 on `U_k` with
  `p_L = p√q` (every edge of `G*` is in `(1 ± o(1)) p²qn` triangles of `𝒜₀*`, and cliques of size
  `2..4` have `Θ(p^s q^{(s choose 2)} n)` common extensions);
* Lemma 4.1 on a subset `W` of the vertex type (`reg_triangles_on`, transport through `↥W`);
* `regA`: the chosen output `𝒜* ⊆ 𝒜₀*` of Lemma 4.1 (`RegOut`), and **`stage_A`**: for every
  outcome of `(G, 𝒜)` satisfying IG3, `P_R[𝒜* is not regular] ≤ |U_{k+1}| e^{−rn/4}`.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Reg

universe u

/-! ### Lemma 4.1 on a subset `W` of the vertex type -/

section Transport

variable {V : Type u} [Fintype V] [DecidableEq V] (W : Finset V)

/-- The embedding `↥W ↪ V`. -/
abbrev embW : W ↪ V := Function.Embedding.subtype (· ∈ W)

/-- The sets of `↥W` whose image lies in `𝓕`. -/
def liftF (𝓕 : Finset (Finset V)) : Finset (Finset W) :=
  univ.filter (fun T => T.map (embW W) ∈ 𝓕)

theorem mem_liftF {𝓕 : Finset (Finset V)} {T : Finset W} : T ∈ liftF W 𝓕 ↔ T.map (embW W) ∈ 𝓕 := by
  simp [liftF]

theorem exists_map_embW {T : Finset V} (h : T ⊆ W) : ∃ T' : Finset W, T'.map (embW W) = T :=
  ⟨T.subtype (· ∈ W), by rw [subtype_map]; exact filter_true_of_mem h⟩

theorem image_filter_liftF (𝓕 : Finset (Finset V)) (h𝓕 : ∀ T ∈ 𝓕, T ⊆ W)
    (P : Finset V → Prop) [DecidablePred P] :
    ((liftF W 𝓕).filter (fun T => P (T.map (embW W)))).image (fun T => T.map (embW W)) =
      𝓕.filter P := by
  ext T
  simp only [mem_image, mem_filter, mem_liftF]
  constructor
  · rintro ⟨T', ⟨h1, h2⟩, rfl⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    obtain ⟨T', rfl⟩ := exists_map_embW W (h𝓕 T h1)
    exact ⟨T', ⟨h1, h2⟩, rfl⟩

theorem card_filter_liftF (𝓕 : Finset (Finset V)) (h𝓕 : ∀ T ∈ 𝓕, T ⊆ W)
    (P : Finset V → Prop) [DecidablePred P] :
    ((liftF W 𝓕).filter (fun T => P (T.map (embW W)))).card = (𝓕.filter P).card := by
  rw [← image_filter_liftF W 𝓕 h𝓕 P, card_image_of_injective _ (map_injective _)]

theorem tri_subset_W {E 𝒯 : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2 ∧ e ⊆ W)
    (h𝒯 : IsTriOf E 𝒯) {T : Finset V} (hT : T ∈ 𝒯) : T ⊆ W := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by rw [(h𝒯 T hT).1]; norm_num) x
  exact (hE _ ((h𝒯 T hT).2 x hx y hy (Ne.symm hyx))).2 (by simp)

theorem map_ext_liftF {E 𝒯 : Finset (Finset V)} (hE : ∀ e ∈ E, e.card = 2 ∧ e ⊆ W)
    (h𝒯 : IsTriOf E 𝒯) {S : Finset W} (hS : 2 ≤ S.card) :
    (Reg.ext (liftF W 𝒯) S).map (embW W) = Reg.ext 𝒯 (S.map (embW W)) := by
  ext x
  constructor
  · intro hx
    obtain ⟨u, hu, rfl⟩ := mem_map.1 hx
    rw [Reg.mem_ext] at hu ⊢
    obtain ⟨huS, hu⟩ := hu
    refine ⟨fun h => huS ((mem_map' _).1 h), fun v hv w hw hvw => ?_⟩
    obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
    obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
    have := hu v' hv' w' hw' (fun h => hvw (h ▸ rfl))
    rw [mem_liftF] at this
    simpa [map_insert, map_singleton] using this
  · intro hx
    rw [Reg.mem_ext] at hx
    obtain ⟨hxS, hx⟩ := hx
    obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < S.card)
    have hT := hx _ (mem_map_of_mem _ ha) _ (mem_map_of_mem _ hb)
      (fun h => hab ((embW W).injective h))
    have hxW : x ∈ W := tri_subset_W W hE h𝒯 hT (by simp)
    refine mem_map.2 ⟨⟨x, hxW⟩, ?_, rfl⟩
    rw [Reg.mem_ext]
    refine ⟨fun h => hxS (mem_map_of_mem (embW W) h), fun v hv w hw hvw => ?_⟩
    rw [mem_liftF]
    have := hx _ (mem_map_of_mem _ hv) _ (mem_map_of_mem _ hw)
      (fun h => hvw ((embW W).injective h))
    simpa [map_insert, map_singleton] using this

/-- **Lemma 4.1 on a subset `W`** of the vertex type (with `n = |W|`), from `reg_triangles`
applied to the subtype `↥W`. -/
theorem reg_triangles_on : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (W : Finset V),
    n₀ ≤ W.card → ∀ C p : ℝ, 2 ≤ C → (W.card : ℝ) ^ (-(1 / 6 : ℝ)) < p → p < 1 →
    ∀ E 𝒯 : Finset (Finset V), (∀ e ∈ E, e.card = 2 ∧ e ⊆ W) → IsTriOf E 𝒯 →
      (∀ e ∈ E, |((triOf 𝒯 e).card : ℝ) - p ^ 2 * W.card| ≤ p ^ 2 * W.card / (12 * C ^ 5)) →
      (∀ S, Reg.IsClique E S → 2 ≤ S.card → S.card ≤ 4 →
        C⁻¹ * p ^ S.card * W.card ≤ (Reg.ext 𝒯 S).card ∧
          ((Reg.ext 𝒯 S).card : ℝ) ≤ C * p ^ S.card * W.card) →
      ∃ 𝒯' ⊆ 𝒯, ∀ e ∈ E, |((triOf 𝒯' e).card : ℝ) - p ^ 2 * W.card / 4| ≤
        (W.card : ℝ) ^ (-(1 / 4 : ℝ)) * (p ^ 2 * W.card / 4) := by
  obtain ⟨n₀, h₀⟩ := reg_triangles.{u}
  refine ⟨n₀, fun V _ _ W hW C p hC hp hp1 E 𝒯 hE h𝒯 hdeg hext => ?_⟩
  have hc : Fintype.card W = W.card := Fintype.card_coe W
  have hcR : (Fintype.card W : ℝ) = W.card := by exact_mod_cast hc
  have hTW : ∀ T ∈ 𝒯, T ⊆ W := fun T hT => tri_subset_W W hE h𝒯 hT
  have hE' : ∀ e ∈ liftF W E, e.card = 2 := fun e he => by
    rw [mem_liftF] at he
    rw [← card_map (embW W)]
    exact (hE _ he).1
  have h𝒯' : IsTriOf (liftF W E) (liftF W 𝒯) := by
    intro T hT
    rw [mem_liftF] at hT
    refine ⟨by rw [← card_map (embW W)]; exact (h𝒯 _ hT).1, fun v hv w hw hvw => ?_⟩
    rw [mem_liftF]
    have := (h𝒯 _ hT).2 _ (mem_map_of_mem _ hv) _ (mem_map_of_mem _ hw)
      (fun h => hvw ((embW W).injective h))
    simpa [map_insert, map_singleton] using this
  have htri : ∀ e : Finset W,
      (triOf (liftF W 𝒯) e).card = (triOf 𝒯 (e.map (embW W))).card := by
    intro e
    unfold triOf
    rw [← card_filter_liftF W 𝒯 hTW]
    congr 1
    exact filter_congr fun T _ => map_subset_map.symm
  obtain ⟨𝒯'', hsub, hdeg''⟩ := h₀ W (by rw [hc]; exact hW) C p hC (by rw [hcR]; exact hp) hp1
    (liftF W E) (liftF W 𝒯) hE' h𝒯'
    (fun e he => by
      rw [hcR, htri]
      exact hdeg _ ((mem_liftF W).1 he))
    (fun S hS h2 h4 => by
      rw [hcR]
      have hS' : Reg.IsClique E (S.map (embW W)) := by
        intro v hv w hw hvw
        obtain ⟨v', hv', rfl⟩ := mem_map.1 hv
        obtain ⟨w', hw', rfl⟩ := mem_map.1 hw
        have := hS v' hv' w' hw' (fun h => hvw (h ▸ rfl))
        rw [mem_liftF] at this
        simpa [map_insert, map_singleton] using this
      have hcard : (Reg.ext (liftF W 𝒯) S).card = (Reg.ext 𝒯 (S.map (embW W))).card := by
        rw [← map_ext_liftF W hE h𝒯 h2, card_map]
      rw [hcard]
      have := hext _ hS' (by rw [card_map]; exact h2) (by rw [card_map]; exact h4)
      rwa [card_map] at this)
  refine ⟨𝒯''.image (fun T => T.map (embW W)), fun T hT => ?_, fun e he => ?_⟩
  · obtain ⟨T', hT', rfl⟩ := mem_image.1 hT
    exact (mem_liftF W).1 (hsub hT')
  · obtain ⟨e', rfl⟩ := exists_map_embW W (hE e he).2
    have h1 := hdeg'' e' ((mem_liftF W).2 he)
    rw [hcR] at h1
    have h2 : (triOf (𝒯''.image fun T => T.map (embW W)) (e'.map (embW W))).card =
        (triOf 𝒯'' e').card := by
      unfold triOf
      rw [filter_image, card_image_of_injective _ (map_injective _)]
      congr 1
      exact filter_congr fun T _ => map_subset_map
    rw [h2]
    exact h1

end Transport

/-! ### The reserve graph `R` -/

section Reserve

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `e` is a crossing pair `{x, y}` with `x ∈ U_k ∖ U_{k+1}`, `y ∈ U_{k+1}`. -/
def IsCross (U : ℕ → Finset V) (k : ℕ) (e : Finset V) : Prop :=
  ∃ x ∈ U k \ U (k + 1), ∃ y ∈ U (k + 1), e = {x, y}

open Classical in
/-- The coin probabilities of the reserve: `r` on crossing pairs, `0` elsewhere. -/
noncomputable def resPi (U : ℕ → Finset V) (k : ℕ) (r : ℝ) (e : Finset V) : ℝ :=
  if IsCross U k e then r else 0

open Classical in
/-- The reserve graph: the crossing edges of `G` whose coin succeeds. -/
noncomputable def resR (U : ℕ → Finset V) (k : ℕ) (G : Finset (Finset V)) (ω : Finset V → Bool) :
    Finset (Finset V) :=
  G.filter (fun e => IsCross U k e ∧ ω e = true)

/-- The neighbours of `y` in the graph `R`. -/
def nbrR (R : Finset (Finset V)) (y : V) : Finset V := univ.filter (fun x => ({x, y} : Finset V) ∈ R)

theorem mem_nbrR {R : Finset (Finset V)} {x y : V} : x ∈ nbrR R y ↔ ({x, y} : Finset V) ∈ R := by
  simp [nbrR]

theorem cross_mem {U : ℕ → Finset V} {k : ℕ} {a b : V} (h : IsCross U k {a, b})
    (hb : b ∈ U (k + 1)) : a ∈ U k \ U (k + 1) := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  have : x ∈ ({a, b} : Finset V) := by rw [he]; simp
  rcases (by simpa using this : x = a ∨ x = b) with rfl | rfl
  · exact hx
  · exact absurd hb (mem_sdiff.1 hx).2

theorem cross_mem' {U : ℕ → Finset V} {k : ℕ} {a b : V} (h : IsCross U k {a, b})
    (ha : a ∉ U (k + 1)) : b ∈ U (k + 1) := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  have : y ∈ ({a, b} : Finset V) := by rw [he]; simp
  rcases (by simpa using this : y = a ∨ y = b) with rfl | rfl
  · exact absurd hy ha
  · exact hy

theorem nbrR_card_le_succ {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V))
    (ω : Finset V → Bool) {y : V} (hy : y ∈ U (k + 1)) :
    ((nbrR (resR U k G ω) y).card : ℝ) ≤
      KSSS.succ ((U k \ U (k + 1)).image (fun x => ({x, y} : Finset V))) ω := by
  have hsub : nbrR (resR U k G ω) y ⊆ (U k \ U (k + 1)).filter (fun x => ω {x, y} = true) := by
    intro x hx
    rw [mem_nbrR] at hx
    simp only [resR, mem_filter] at hx
    exact mem_filter.2 ⟨cross_mem hx.2.1 hy, hx.2.2⟩
  calc ((nbrR (resR U k G ω) y).card : ℝ)
      ≤ (((U k \ U (k + 1)).filter (fun x => ω {x, y} = true)).card : ℝ) := by
        exact_mod_cast card_le_card hsub
    _ = ∑ x ∈ U k \ U (k + 1), (if ω {x, y} = true then (1 : ℝ) else 0) := by
        rw [card_filter]; push_cast; rfl
    _ = KSSS.succ ((U k \ U (k + 1)).image (fun x => ({x, y} : Finset V))) ω := by
        unfold KSSS.succ
        rw [sum_image]
        intro x hx x' _ h
        have : x ∈ ({x', y} : Finset V) := by
          have h' : ({x, y} : Finset V) = {x', y} := h
          rw [← h']; simp
        rcases (by simpa using this : x = x' ∨ x = y) with h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hy) (mem_sdiff.1 hx).2

/-- **The reserve degrees** (Chernoff + union bound): with probability at least
`1 − |U_{k+1}| e^{−rn/4}` every `y ∈ U_{k+1}` has fewer than `2rn` neighbours in `R`. -/
theorem reserve_deg_whp {U : ℕ → Finset V} {k : ℕ} (G : Finset (Finset V)) {r : ℝ} (hr0 : 0 < r)
    (hr1 : r ≤ 1) (hn : 0 < (U k).card) :
    pProb (bernLaw (resPi U k r)) (fun ω => ∃ y ∈ U (k + 1),
      2 * r * (U k).card ≤ (nbrR (resR U k G ω) y).card) ≤
      (U (k + 1)).card * Real.exp (-(r * (U k).card / 4)) := by
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP := isPMF_bernLaw hπ
  set n : ℝ := ((U k).card : ℝ) with hn_def
  have hn0 : (0 : ℝ) < n := by rw [hn_def]; exact_mod_cast hn
  set A : V → Finset (Finset V) := fun y => (U k \ U (k + 1)).image (fun x => ({x, y} : Finset V))
  set μ : V → ℝ := fun y => ∑ e ∈ A y, resPi U k r e
  have hμ : ∀ y, 0 ≤ μ y ∧ μ y ≤ r * n := by
    intro y
    refine ⟨sum_nonneg fun e _ => (hπ e).1, ?_⟩
    calc μ y ≤ ∑ _e ∈ A y, r := sum_le_sum fun e _ => by
            unfold resPi; split_ifs <;> linarith
      _ = (A y).card * r := by rw [sum_const, nsmul_eq_mul]
      _ ≤ n * r := by
          refine mul_le_mul_of_nonneg_right ?_ hr0.le
          rw [hn_def]
          exact_mod_cast (card_image_le.trans (card_le_card sdiff_subset))
      _ = r * n := by ring
  refine (pProb_mono hP (T := fun ω => ∃ y ∈ U (k + 1),
      (2 * r * n - μ y) ≤ KSSS.succ (A y) ω - μ y) ?_).trans
    ((pProb_exists_le hP _ _).trans ?_)
  · rintro ω ⟨y, hy, h⟩
    exact ⟨y, hy, by linarith [nbrR_card_le_succ (U := U) (k := k) G ω hy]⟩
  · calc ∑ y ∈ U (k + 1), pProb (bernLaw (resPi U k r))
          (fun ω => 2 * r * n - μ y ≤ KSSS.succ (A y) ω - μ y)
        ≤ ∑ _y ∈ U (k + 1), Real.exp (-(r * n / 4)) := by
          refine sum_le_sum fun y _ => ?_
          obtain ⟨h0, h1⟩ := hμ y
          have ht : 0 < 2 * r * n - μ y := by nlinarith
          refine (bern_upper_tail hπ (A y) rfl ht).trans (Real.exp_le_exp.2 ?_)
          rw [neg_le_neg_iff, show μ y + (2 * r * n - μ y) = 2 * r * n by ring,
            le_div_iff₀ (by positivity)]
          have : r * n ≤ 2 * r * n - μ y := by linarith
          nlinarith
      _ = (U (k + 1)).card * Real.exp (-(r * n / 4)) := by rw [sum_const, nsmul_eq_mul]

end Reserve

/-! ### The graph `G*`, the triangles `𝒜₀*`, and the hypotheses of Lemma 4.1 -/

section Det

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G* = G ∖ (R ∪ G[U_{k+1}])`. -/
def Gstar (U : ℕ → Finset V) (k : ℕ) (G R : Finset (Finset V)) : Finset (Finset V) :=
  (G \ R).filter (fun e => ¬ e ⊆ U (k + 1))

/-- `𝒜₀*`: the triangles of `𝒜` all of whose edges lie in `G*`. -/
def Astar0 (A Gs : Finset (Finset V)) : Finset (Finset V) := A.filter (fun T => tEdges T ⊆ Gs)

theorem pair_mem_tEdges {T : Finset V} {a b : V} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) :
    ({a, b} : Finset V) ∈ tEdges T :=
  mem_tEdges.2 ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, card_pair hab⟩

theorem tEdges_subset_of {X : Finset (Finset V)} {T₀ : Finset V}
    (h : ∀ a ∈ T₀, ∀ b ∈ T₀, a ≠ b → ({a, b} : Finset V) ∈ X) : tEdges T₀ ⊆ X := by
  intro e he
  obtain ⟨he1, he2⟩ := mem_tEdges.1 he
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
  exact h a (he1 (by simp)) b (he1 (by simp)) hab

theorem tri_subset_U {U : Finset V} {G A : Finset (Finset V)} (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U)
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) {T : Finset V} (hT : T ∈ A) : T ⊆ U := by
  intro x hx
  obtain ⟨y, hy, hyx⟩ := exists_mem_ne (by rw [(hA T hT).1]; norm_num) x
  exact (hG _ ((hA T hT).2 (pair_mem_tEdges hx hy (Ne.symm hyx)))).2 (by simp)

theorem ext_mono {𝒯 𝒯' : Finset (Finset V)} (h : 𝒯 ⊆ 𝒯') (S : Finset V) :
    Reg.ext 𝒯 S ⊆ Reg.ext 𝒯' S := by
  intro u hu
  rw [Reg.mem_ext] at hu ⊢
  exact ⟨hu.1, fun v hv w hw hvw => h (hu.2 v hv w hw hvw)⟩

/-- The extensions of `S` inside `W` are `extIn` of the pairs of `S`. -/
theorem ext_filter_eq {A : Finset (Finset V)} (hA3 : ∀ T ∈ A, T.card = 3) {S : Finset V}
    (hS : 2 ≤ S.card) (W : Finset V) :
    (Reg.ext A S).filter (· ∈ W) = extIn A (S.powersetCard 2) W := by
  ext u
  simp only [mem_filter, extIn, Reg.mem_ext]
  constructor
  · rintro ⟨⟨_, h⟩, huW⟩
    refine ⟨huW, fun e he => ?_⟩
    rw [mem_powersetCard] at he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he.2
    exact h a (he.1 (by simp)) b (he.1 (by simp)) hab
  · rintro ⟨huW, h⟩
    refine ⟨⟨fun huS => ?_, fun v hv w hw hvw => h {v, w} (mem_powersetCard.2
      ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, card_pair hvw⟩)⟩, huW⟩
    obtain ⟨w, hw, hwu⟩ := exists_mem_ne (by omega : 1 < S.card) u
    have h1 := h {u, w} (mem_powersetCard.2
      ⟨by intro x hx; simp at hx; rcases hx with rfl | rfl <;> assumption, card_pair hwu.symm⟩)
    rw [insert_eq_of_mem (mem_insert_self u _)] at h1
    have := hA3 _ h1
    rw [card_pair hwu.symm] at this
    norm_num at this

theorem vset_pairs {S : Finset V} (hS : 2 ≤ S.card) : vset (S.powersetCard 2) = S := by
  ext x
  rw [mem_vset]
  constructor
  · rintro ⟨T, hT, hx⟩
    exact (mem_powersetCard.1 hT).1 hx
  · intro hx
    obtain ⟨w, hw, hwx⟩ := exists_mem_ne (by omega : 1 < S.card) x
    refine ⟨{x, w}, mem_powersetCard.2 ⟨?_, card_pair hwx.symm⟩, by simp⟩
    intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption

/-- The triangles of `𝒯` through an edge `e` correspond to the extensions of `e`. -/
theorem card_triOf_eq_ext {𝒯 : Finset (Finset V)} (h3 : ∀ T ∈ 𝒯, T.card = 3) {e : Finset V}
    (he : e.card = 2) : (triOf 𝒯 e).card = (Reg.ext 𝒯 e).card := by
  obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he
  symm
  refine card_bij (fun u _ => insert u {a, b}) ?_ ?_ ?_
  · intro u hu
    rw [Reg.mem_ext] at hu
    exact mem_filter.2 ⟨hu.2 a (by simp) b (by simp) hab, subset_insert _ _⟩
  · intro u hu u' _ h
    have hu1 := (Reg.mem_ext.1 hu).1
    have : u ∈ insert u' ({a, b} : Finset V) := by
      have h' : insert u ({a, b} : Finset V) = insert u' {a, b} := h
      rw [← h']; exact mem_insert_self u _
    rcases mem_insert.1 this with h' | h'
    · exact h'
    · exact absurd h' hu1
  · intro T hT
    obtain ⟨hT, hab'⟩ := mem_filter.1 hT
    have hc : (T \ {a, b}).card = 1 := by
      rw [card_sdiff_of_subset hab', h3 T hT, card_pair hab]
    obtain ⟨u, hu⟩ := card_eq_one.1 hc
    have hu' : u ∈ T \ {a, b} := by rw [hu]; exact mem_singleton_self u
    have hTeq : T = insert u {a, b} := by
      rw [insert_eq, ← hu, sdiff_union_of_subset hab']
    refine ⟨u, ?_, hTeq.symm⟩
    rw [Reg.mem_ext]
    refine ⟨(mem_sdiff.1 hu').2, fun v hv w hw hvw => ?_⟩
    have hvw' : ({v, w} : Finset V) = {a, b} := by
      simp only [mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact absurd rfl hvw
      · rfl
      · exact pair_comm _ _
      · exact absurd rfl hvw
    show insert u ({v, w} : Finset V) ∈ 𝒯
    rw [hvw', ← hTeq]
    exact hT

/-- The extensions lost when passing from `𝒜` to `𝒜₀*`: vertices of `U_{k+1}` and
`R`-neighbours of the vertices of `S ∩ U_{k+1}`. -/
theorem ext_subset_loss {U : ℕ → Finset V} {k : ℕ} {G A R : Finset (Finset V)}
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) (hR : ∀ e ∈ R, IsCross U k e) {S : Finset V}
    (hS : Reg.IsClique (Gstar U k G R) S) :
    Reg.ext A S ⊆ Reg.ext (Astar0 A (Gstar U k G R)) S ∪ (Reg.ext A S).filter (· ∈ U (k + 1)) ∪
      (S.filter (· ∈ U (k + 1))).biUnion (nbrR R) := by
  intro u hu
  by_cases hu1 : u ∈ U (k + 1)
  · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨hu, hu1⟩))
  by_cases hu2 : ∃ y ∈ S, y ∈ U (k + 1) ∧ u ∈ nbrR R y
  · obtain ⟨y, hy, hy1, huy⟩ := hu2
    exact mem_union_right _ (mem_biUnion.2 ⟨y, mem_filter.2 ⟨hy, hy1⟩, huy⟩)
  push_neg at hu2
  refine mem_union_left _ (mem_union_left _ ?_)
  rw [Reg.mem_ext] at hu ⊢
  obtain ⟨huS, hu⟩ := hu
  refine ⟨huS, fun v hv w hw hvw => ?_⟩
  have hT := hu v hv w hw hvw
  refine mem_filter.2 ⟨hT, tEdges_subset_of fun a ha b hb hab => ?_⟩
  have hGab : ({a, b} : Finset V) ∈ G := (hA _ hT).2 (pair_mem_tEdges ha hb hab)
  have hmem : ∀ x ∈ ({u, v, w} : Finset V), x ≠ u → x ∈ S := by
    intro x hx hxu
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact absurd rfl hxu
    · exact hv
    · exact hw
  have hub : ∀ b ∈ S, ({u, b} : Finset V) ∈ G → ({u, b} : Finset V) ∈ Gstar U k G R := by
    intro b hb hG'
    refine mem_filter.2 ⟨mem_sdiff.2 ⟨hG', fun hR' => ?_⟩, fun hsub => hu1 (hsub (by simp))⟩
    exact hu2 b hb (cross_mem' (hR _ hR') hu1) (mem_nbrR.2 hR')
  by_cases hau : a = u
  · rw [hau] at hGab ⊢
    exact hub b (hmem b hb (fun h => hab (hau.trans h.symm))) hGab
  by_cases hbu : b = u
  · rw [hbu, pair_comm] at hGab ⊢
    exact hub a (hmem a ha hau) hGab
  · exact hS a (hmem a ha hau) b (hmem b hb hbu) hab

/-- Facts on the exponents for cliques of size `2 ≤ s ≤ 4`. -/
theorem clique_pow_facts {p q C : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hC : 4 ≤ C * q ^ 6) (hC2 : 2 ≤ C) {s : ℕ} (hs2 : 2 ≤ s) (hs4 : s ≤ 4) :
    p ^ 4 * q ^ 6 ≤ p ^ s * q ^ s.choose 2 ∧
    C⁻¹ * (p * √q) ^ s ≤ p ^ s * q ^ s.choose 2 / 4 ∧
    2 * (p ^ s * q ^ s.choose 2) ≤ C * (p * √q) ^ s := by
  have hc6 : s.choose 2 ≤ 6 := by interval_cases s <;> decide
  have hsc : s ≤ 2 * s.choose 2 := by interval_cases s <;> decide
  have hq6 : q ^ 6 ≤ q ^ s.choose 2 := pow_le_pow_of_le_one hq0.le hq1 hc6
  have hp4 : p ^ 4 ≤ p ^ s := pow_le_pow_of_le_one hp0 hp1 hs4
  have hsq0 : 0 ≤ √q := Real.sqrt_nonneg q
  have hsq1 : √q ≤ 1 := Real.sqrt_le_one.mpr hq1
  have hps : 0 ≤ p ^ s := pow_nonneg hp0 s
  have hqc : 0 ≤ q ^ s.choose 2 := pow_nonneg hq0.le _
  have hsqs : (√q) ^ s ≤ 1 := pow_le_one₀ hsq0 hsq1
  have hqs : q ^ s.choose 2 ≤ (√q) ^ s := by
    calc q ^ s.choose 2 = (√q) ^ (2 * s.choose 2) := by
          rw [pow_mul, Real.sq_sqrt hq0.le]
      _ ≤ (√q) ^ s := pow_le_pow_of_le_one hsq0 hsq1 hsc
  have hC0 : 0 < C := by linarith
  refine ⟨mul_le_mul hp4 hq6 (by positivity) hps, ?_, ?_⟩
  · rw [mul_pow]
    have hCi : C⁻¹ ≤ q ^ 6 / 4 := by
      rw [inv_le_iff_one_le_mul₀ hC0]; linarith
    have hCi0 : 0 ≤ C⁻¹ := inv_nonneg.2 hC0.le
    calc C⁻¹ * (p ^ s * √q ^ s) ≤ C⁻¹ * (p ^ s * 1) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsqs hps) hCi0
      _ ≤ q ^ 6 / 4 * p ^ s := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCi hps
      _ ≤ q ^ s.choose 2 / 4 * p ^ s := by
          exact mul_le_mul_of_nonneg_right (by linarith) hps
      _ = p ^ s * q ^ s.choose 2 / 4 := by ring
  · rw [mul_pow]
    calc 2 * (p ^ s * q ^ s.choose 2) ≤ C * (p ^ s * q ^ s.choose 2) :=
          mul_le_mul_of_nonneg_right hC2 (by positivity)
      _ ≤ C * (p ^ s * √q ^ s) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqs hps) hC0.le

/-- **Stage A, deterministic part**: for iteration-typical `(G, 𝒜)` and a reserve `R` of
crossing edges of `G` with `R`-degrees at most `Δ` on `U_{k+1}`, the graph `G*` and the
triangles `𝒜₀*` satisfy the hypotheses of Lemma 4.1 on `U_k` with `p_L = p√q`. -/
theorem stageA_hyps {U : ℕ → Finset V} {k ℓ : ℕ} {G A R : Finset (Finset V)} {p q ξ Δ C : ℝ}
    (hkℓ : k < ℓ) (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k)
    (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (hR : ∀ e ∈ R, IsCross U k e) (hΔ : ∀ y ∈ U (k + 1), ((nbrR R y).card : ℝ) ≤ Δ)
    (hT : IterTyp U k ℓ G A p q ξ 4)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q ≤ 1) (hξ0 : 0 ≤ ξ) (hξ : ξ ≤ 1 / 4)
    (hC : 4 ≤ C * q ^ 6) (hC2 : 2 ≤ C) (hΔ0 : 0 ≤ Δ)
    (hn' : (1 + ξ) * (U (k + 1)).card ≤ (U k).card / 4)
    (hΔs : 4 * Δ ≤ p ^ 4 * q ^ 6 * (U k).card / 4)
    (hdeg : ξ * (p ^ 2 * q * (U k).card) + (1 + ξ) * (p ^ 2 * q * (U (k + 1)).card) + 2 * Δ ≤
      p ^ 2 * q * (U k).card / (12 * C ^ 5)) :
    (∀ e ∈ Gstar U k G R, |((triOf (Astar0 A (Gstar U k G R)) e).card : ℝ) -
        (p * √q) ^ 2 * (U k).card| ≤ (p * √q) ^ 2 * (U k).card / (12 * C ^ 5)) ∧
    (∀ S, Reg.IsClique (Gstar U k G R) S → 2 ≤ S.card → S.card ≤ 4 →
      C⁻¹ * (p * √q) ^ S.card * (U k).card ≤ (Reg.ext (Astar0 A (Gstar U k G R)) S).card ∧
        ((Reg.ext (Astar0 A (Gstar U k G R)) S).card : ℝ) ≤
          C * (p * √q) ^ S.card * (U k).card) := by
  set Gs := Gstar U k G R
  set As := Astar0 A Gs
  set n : ℝ := ((U k).card : ℝ)
  set n' : ℝ := ((U (k + 1)).card : ℝ)
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have hn'0 : 0 ≤ n' := Nat.cast_nonneg _
  have hA3 : ∀ T ∈ A, T.card = 3 := fun T hT => (hA T hT).1
  have hAs3 : ∀ T ∈ As, T.card = 3 := fun T hT => hA3 T (mem_filter.1 hT).1
  -- the core estimate for a clique `S` of `G*` with `2 ≤ |S| ≤ 4`
  have core : ∀ S, Reg.IsClique Gs S → 2 ≤ S.card → S.card ≤ 4 →
      |((Reg.ext A S).card : ℝ) - p ^ S.card * q ^ S.card.choose 2 * n| ≤
          ξ * (p ^ S.card * q ^ S.card.choose 2 * n) ∧
      ((Reg.ext A S).card : ℝ) - p ^ S.card * q ^ S.card.choose 2 * n' * (1 + ξ) - S.card * Δ ≤
          (Reg.ext As S).card ∧
      ((Reg.ext As S).card : ℝ) ≤ (Reg.ext A S).card := by
    intro S hS h2 h4
    have hQ : S.powersetCard 2 ⊆ G.filter (fun e => e ⊆ U k ∧ ¬ e ⊆ U (k + 1)) := by
      intro e he
      obtain ⟨he1, he2⟩ := mem_powersetCard.1 he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
      have hGs := hS a (he1 (by simp)) b (he1 (by simp)) hab
      have hG' : ({a, b} : Finset V) ∈ G := (mem_sdiff.1 (mem_filter.1 hGs).1).1
      exact mem_filter.2 ⟨hG', (hG _ hG').2, (mem_filter.1 hGs).2⟩
    have hv : (vset (S.powersetCard 2)).card ≤ 4 := by rw [vset_pairs h2]; exact h4
    have hext_eq : Reg.ext A S = extIn A (S.powersetCard 2) (U k) := by
      rw [← ext_filter_eq hA3 h2]
      exact (filter_true_of_mem fun u hu => by
        rw [Reg.mem_ext] at hu
        obtain ⟨a, ha, b, hb, hab⟩ := one_lt_card.1 (by omega : 1 < S.card)
        exact tri_subset_U hG hA (hu.2 a ha b hb hab) (by simp)).symm
    have h1 := hT.2 k le_rfl hkℓ k (by simp) _ hQ hv
    have h2' := hT.2 k le_rfl hkℓ (k + 1) (by simp) _ hQ hv
    rw [vset_pairs h2, card_powersetCard] at h1 h2'
    rw [← hext_eq] at h1
    rw [← ext_filter_eq hA3 h2] at h2'
    refine ⟨h1, ?_, by exact_mod_cast card_le_card (ext_mono (filter_subset _ _) S)⟩
    have hsub := card_le_card (ext_subset_loss hA hR hS)
    have hu1 := card_union_le (Reg.ext As S ∪ (Reg.ext A S).filter (· ∈ U (k + 1)))
      ((S.filter (· ∈ U (k + 1))).biUnion (nbrR R))
    have hu2 := card_union_le (Reg.ext As S) ((Reg.ext A S).filter (· ∈ U (k + 1)))
    have hZ : (((S.filter (· ∈ U (k + 1))).biUnion (nbrR R)).card : ℝ) ≤ S.card * Δ := by
      calc (((S.filter (· ∈ U (k + 1))).biUnion (nbrR R)).card : ℝ)
          ≤ ∑ y ∈ S.filter (· ∈ U (k + 1)), ((nbrR R y).card : ℝ) := by
            exact_mod_cast card_biUnion_le
        _ ≤ ∑ _y ∈ S.filter (· ∈ U (k + 1)), Δ :=
            sum_le_sum fun y hy => hΔ y (mem_filter.1 hy).2
        _ = (S.filter (· ∈ U (k + 1))).card * Δ := by rw [sum_const, nsmul_eq_mul]
        _ ≤ S.card * Δ := mul_le_mul_of_nonneg_right
            (by exact_mod_cast card_filter_le _ _) hΔ0
    have hY := (abs_le.1 h2').2
    have hcast : ((Reg.ext A S).card : ℝ) ≤ (Reg.ext As S).card +
        ((Reg.ext A S).filter (· ∈ U (k + 1))).card +
        ((S.filter (· ∈ U (k + 1))).biUnion (nbrR R)).card := by
      exact_mod_cast hsub.trans (hu1.trans (by omega))
    nlinarith
  refine ⟨fun e he => ?_, fun S hS h2 h4 => ?_⟩
  · have he2 : e.card = 2 := (hG e (mem_sdiff.1 (mem_filter.1 he).1).1).1
    obtain ⟨c1, c2, c3⟩ := core e (isClique_of_edge he he2) (by omega) (by omega)
    rw [card_triOf_eq_ext hAs3 he2]
    rw [he2] at c1 c2
    have hpq : (p * √q) ^ 2 = p ^ 2 * q := by rw [mul_pow, Real.sq_sqrt hq0.le]
    rw [hpq]
    norm_num at c1 c2
    have hm0 : 0 ≤ p ^ 2 * q * n := by positivity
    rw [abs_le] at c1 ⊢
    constructor <;> nlinarith
  · obtain ⟨c1, c2, c3⟩ := core S hS h2 h4
    obtain ⟨f1, f2, f3⟩ := clique_pow_facts hp0 hp1 hq0 hq1 hC hC2 h2 h4
    set m := p ^ S.card * q ^ S.card.choose 2
    have hm0 : 0 ≤ m := by positivity
    have hS4 : (S.card : ℝ) ≤ 4 := by exact_mod_cast h4
    rw [abs_le] at c1
    have hmn' : m * ((1 + ξ) * n') ≤ m * (n / 4) := mul_le_mul_of_nonneg_left hn' hm0
    have hZ : (S.card : ℝ) * Δ ≤ 4 * Δ := mul_le_mul_of_nonneg_right hS4 hΔ0
    have hpm : p ^ 4 * q ^ 6 * n ≤ m * n := mul_le_mul_of_nonneg_right f1 hn0
    have hf2 : C⁻¹ * (p * √q) ^ S.card * n ≤ m / 4 * n := mul_le_mul_of_nonneg_right f2 hn0
    have hf3 : 2 * m * n ≤ C * (p * √q) ^ S.card * n := mul_le_mul_of_nonneg_right f3 hn0
    have hξm : ξ * (m * n) ≤ 1 / 4 * (m * n) := mul_le_mul_of_nonneg_right hξ (by positivity)
    constructor <;> nlinarith

end Det

/-! ### Lemma 4.1 applied: the regularized triangles `𝒜*` -/

section Output

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The conclusion of Lemma 4.1: `𝒜' ⊆ 𝒜₀*` and every edge of `G*` is in
`(1 ± n^{−1/4}) p_L² n/4` triangles of `𝒜'`. -/
def RegOut (Gs As As' : Finset (Finset V)) (n : ℕ) (pL : ℝ) : Prop :=
  As' ⊆ As ∧ ∀ e ∈ Gs, |((triOf As' e).card : ℝ) - pL ^ 2 * n / 4| ≤
    (n : ℝ) ^ (-(1 / 4 : ℝ)) * (pL ^ 2 * n / 4)

open Classical in
/-- `𝒜*`: a chosen output of Lemma 4.1 (empty if there is none). -/
noncomputable def regA (Gs As : Finset (Finset V)) (n : ℕ) (pL : ℝ) : Finset (Finset V) :=
  if h : ∃ As', RegOut Gs As As' n pL then h.choose else ∅

theorem regA_spec {Gs As : Finset (Finset V)} {n : ℕ} {pL : ℝ}
    (h : ∃ As', RegOut Gs As As' n pL) : RegOut Gs As (regA Gs As n pL) n pL := by
  unfold regA
  rw [dif_pos h]
  exact h.choose_spec

theorem regA_subset (Gs As : Finset (Finset V)) (n : ℕ) (pL : ℝ) : regA Gs As n pL ⊆ As := by
  classical
  by_cases h : ∃ As', RegOut Gs As As' n pL
  · exact (regA_spec h).1
  · unfold regA; rw [dif_neg h]; exact empty_subset _

end Output

/-- **Stage A** of the proof of Prop. 9.6 (regularizing the available triangles). There is
`n₀` such that for every outcome `(G, 𝒜)` that is iteration-typical at stage `k < ℓ` (IG3, with
the ambient conditions of IG0), with `n = |U_k| ≥ n₀`, the parameters as in the hypotheses
(`p_L = p√q > n^{−1/6}`, `ξ ≤ 1/4`, `|U_{k+1}|` and the reserve degree `2rn` small), and every
reserve `R` of crossing edges of `G` with `R`-degrees `≤ 2rn`, the chosen `𝒜* = regA` is
`⊆ 𝒜₀*` and regular: every edge of `G*` is in `(1 ± n^{−1/4}) p²qn/4` triangles of `𝒜*`. With
`reserve_deg_whp`, this happens with probability at least `1 − |U_{k+1}| e^{−rn/4}` over `R`
(`stage_A_whp`). -/
theorem stage_A : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (U : ℕ → Finset V)
    (k ℓ : ℕ) (G A R : Finset (Finset V)) (p q ξ Δ C : ℝ),
    n₀ ≤ (U k).card → k < ℓ → (∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) →
    (∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) → (∀ e ∈ R, IsCross U k e) →
    (∀ y ∈ U (k + 1), ((nbrR R y).card : ℝ) ≤ Δ) → IterTyp U k ℓ G A p q ξ 4 →
    ((U k).card : ℝ) ^ (-(1 / 6 : ℝ)) < p * √q → p < 1 → 0 ≤ p → 0 < q → q ≤ 1 → 0 ≤ ξ →
    ξ ≤ 1 / 4 → 4 ≤ C * q ^ 6 → 2 ≤ C → 0 ≤ Δ →
    (1 + ξ) * (U (k + 1)).card ≤ (U k).card / 4 →
    4 * Δ ≤ p ^ 4 * q ^ 6 * (U k).card / 4 →
    ξ * (p ^ 2 * q * (U k).card) + (1 + ξ) * (p ^ 2 * q * (U (k + 1)).card) + 2 * Δ ≤
      p ^ 2 * q * (U k).card / (12 * C ^ 5) →
    RegOut (Gstar U k G R) (Astar0 A (Gstar U k G R))
      (regA (Gstar U k G R) (Astar0 A (Gstar U k G R)) (U k).card (p * √q))
      (U k).card (p * √q) := by
  obtain ⟨n₀, h₀⟩ := reg_triangles_on.{u}
  refine ⟨n₀, fun V _ _ U k ℓ G A R p q ξ Δ C hn hkℓ hG hA hR hΔ hT hpL hp1 hp0 hq0 hq1 hξ0 hξ
    hC hC2 hΔ0 hn' hΔs hdeg => ?_⟩
  obtain ⟨hd, hx⟩ := stageA_hyps hkℓ hG hA hR hΔ hT hp0 hp1.le hq0 hq1 hξ0 hξ hC hC2 hΔ0 hn' hΔs
    hdeg
  have hpL1 : p * √q < 1 := by
    have : √q ≤ 1 := Real.sqrt_le_one.mpr hq1
    calc p * √q ≤ p * 1 := mul_le_mul_of_nonneg_left this hp0
      _ < 1 := by rw [mul_one]; exact hp1
  have hGs : ∀ e ∈ Gstar U k G R, e.card = 2 ∧ e ⊆ U k := fun e he =>
    hG e (mem_sdiff.1 (mem_filter.1 he).1).1
  have hTri : IsTriOf (Gstar U k G R) (Astar0 A (Gstar U k G R)) := by
    intro T hT
    obtain ⟨hTA, hTs⟩ := mem_filter.1 hT
    exact ⟨(hA T hTA).1, fun v hv w hw hvw => hTs (pair_mem_tEdges hv hw hvw)⟩
  obtain ⟨𝒯', hsub, hreg⟩ := h₀ V (U k) hn C (p * √q) hC2 hpL hpL1 _ _ hGs hTri hd hx
  exact regA_spec ⟨𝒯', hsub, hreg⟩

/-- **Stage A, probabilistic form**: for every outcome `(G, 𝒜)` as in `stage_A` (with the
reserve degree bound `Δ = 2rn`), the probability over the reserve coins that `𝒜*` fails to be
regular is at most `|U_{k+1}| e^{−rn/4}`. -/
theorem stage_A_whp : ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V] (U : ℕ → Finset V)
    (k ℓ : ℕ) (G A : Finset (Finset V)) (p q ξ r C : ℝ),
    n₀ ≤ (U k).card → k < ℓ → (∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) →
    (∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G) → IterTyp U k ℓ G A p q ξ 4 →
    ((U k).card : ℝ) ^ (-(1 / 6 : ℝ)) < p * √q → p < 1 → 0 ≤ p → 0 < q → q ≤ 1 → 0 ≤ ξ →
    ξ ≤ 1 / 4 → 4 ≤ C * q ^ 6 → 2 ≤ C → 0 < r → r ≤ 1 →
    (1 + ξ) * (U (k + 1)).card ≤ (U k).card / 4 →
    4 * (2 * r * (U k).card) ≤ p ^ 4 * q ^ 6 * (U k).card / 4 →
    ξ * (p ^ 2 * q * (U k).card) + (1 + ξ) * (p ^ 2 * q * (U (k + 1)).card) +
      2 * (2 * r * (U k).card) ≤ p ^ 2 * q * (U k).card / (12 * C ^ 5) →
    pProb (bernLaw (resPi U k r)) (fun ω => ¬ RegOut (Gstar U k G (resR U k G ω))
      (Astar0 A (Gstar U k G (resR U k G ω)))
      (regA (Gstar U k G (resR U k G ω)) (Astar0 A (Gstar U k G (resR U k G ω))) (U k).card
        (p * √q)) (U k).card (p * √q)) ≤
      (U (k + 1)).card * Real.exp (-(r * (U k).card / 4)) := by
  obtain ⟨n₀, h₀⟩ := stage_A.{u}
  refine ⟨max n₀ 1, fun V _ _ U k ℓ G A p q ξ r C hn hkℓ hG hA hT hpL hp1 hp0 hq0 hq1 hξ0 hξ
    hC hC2 hr0 hr1 hn' hΔs hdeg => ?_⟩
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  refine (pProb_mono (isPMF_bernLaw hπ) ?_).trans
    (reserve_deg_whp G hr0 hr1 (by have := le_of_max_le_right hn; omega))
  intro ω hω
  by_contra hcon
  push_neg at hcon
  refine hω (h₀ V U k ℓ G A (resR U k G ω) p q ξ (2 * r * (U k).card) C
    (le_of_max_le_left hn) hkℓ hG hA ?_ (fun y hy => (hcon y hy).le) hT hpL hp1 hp0 hq0 hq1 hξ0 hξ
    hC hC2 (by positivity) hn' hΔs hdeg)
  intro e he
  simp only [resR, mem_filter] at he
  exact he.2.1

end KSSS.Sec9
