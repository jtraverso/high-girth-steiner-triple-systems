/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9RegB
public import KSSS.RegCoupleThm
public import KSSS.Lemma63Prob
public import KSSS.SeqProb
public import KSSS.Marginal
public import KSSS.Prop810Good

/-!
# §9, stage B (second part): sizes, the coupled regularization rounds, `𝔉^sup`

Proof of Prop. 9.6, §9.1, "Regularizing the forbidden configurations", second and third
paragraphs.

* Sizes: `card_Gstar_ge` (`|E(G*)| ≥ (1 − ξ)pn²/2 − |U_{k+1}|(1 + ξ)pn` from IG3) and
  `avg_regOut`, `deg_regOut` (from the output of Lemma 4.1: `3|𝒜*|/|E(G*)| = (1 ± n^{−1/4})p_L²n/4`,
  and every edge degree is within `2n^{−1/4}p_L²n/4` of the average `3|𝒜*|/|E(G*)|`).
* The rounds `r = 0, 1, …` (`j = r + 4`) of the iterated coupled Lemma 4.2 on the vertex type
  `↥𝒜*`: `Gred` (`𝔊_j = 𝔍_j(𝔍*_4, …, 𝔍*_{j−1})`), `hOne` (`𝔥¹`, sets of triangles that are not
  vertex-disjoint), `hTwo` (`𝔥²`, supersets of earlier `𝔍*`), `Hset = 𝔥¹ ∪ 𝔥² ∪ 𝔊_j`. The ambient
  coins of round `r` are a full family `y : Finset (Finset V) → Bool` with Lemma 6.3's law
  `bernLaw (piR (U k) j p_j)`; the coins of `reg_coupled` are their restriction `gam` to the
  `(j − 2)`-sets of `↥𝒜*` (marginalization `pProb_embed`). The coupling outcome is *chosen*
  (`outC`: a good outcome if one exists), so `𝔍*_j` (`newJ`) is a deterministic function of the
  coins; `𝔍*_j ∖ 𝔊_j` always consists of sets whose coin succeeds.
* `round_fail_le`: if the hypotheses of `reg_coupled` hold in the current state (`rHyp`), the
  coins admit no good outcome with probability at most `3|𝒜*|^{j−2} e^{−(log |𝒜*|)²/342}`;
  `stageB_fail`: the union bound over the rounds along the adaptive process (`Seq.sum_bad`).
* `Jst_final`: the final `𝔍*_{r+4}` is the output of round `r` computed from the state at round `r`.
* `Fsup`: `𝔉_j^sup = 𝔉_j ∪ 𝔊_j^rand` (the random family of Lemma 6.3 made of the coins of round
  `j − 4`); `fsup_fail`: all `𝔉_j^sup` are `7n^β`-well-spread except with probability
  `(g − 3)(N³ + 1)^g(3e^{−n^β/4} + (n^{2β}/n)^{⌈n^β⌉})` (Lemma 6.3 and the marginal of one round).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.RegT KSSS.RegC KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Sizes of `G*` and `𝒜*` -/

theorem card_nbrIn_eq {G : Finset (Finset V)} {W : Finset V}
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ W) (v : V) :
    (nbrIn G v W).card = (G.filter (fun e => v ∈ e)).card := by
  refine card_bij (fun u _ => ({v, u} : Finset V)) ?_ ?_ ?_
  · intro u hu
    simp only [nbrIn, mem_filter] at hu
    exact mem_filter.2 ⟨hu.2, mem_insert_self _ _⟩
  · intro u hu u' hu' h
    simp only [nbrIn, mem_filter] at hu hu'
    have hne : v ≠ u := by
      rintro rfl
      have := (hG _ hu.2).1
      rw [insert_eq_of_mem (mem_singleton_self v), card_singleton] at this
      omega
    have : u ∈ ({v, u'} : Finset V) := by
      have h' : ({v, u} : Finset V) = {v, u'} := h
      rw [← h']; simp
    rcases mem_insert.1 this with h1 | h1
    · exact absurd h1.symm hne
    · exact mem_singleton.1 h1
  · intro e he
    obtain ⟨heG, hve⟩ := mem_filter.1 he
    obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 (hG e heG).1
    rcases mem_insert.1 hve with rfl | hvb
    · refine ⟨b, ?_, rfl⟩
      simp only [nbrIn, mem_filter]
      exact ⟨(hG _ heG).2 (by simp), heG⟩
    · obtain rfl := mem_singleton.1 hvb
      refine ⟨a, ?_, pair_comm _ _⟩
      simp only [nbrIn, mem_filter]
      exact ⟨(hG _ heG).2 (by simp), by rw [pair_comm]; exact heG⟩

/-- Handshake: `Σ_{v ∈ W} deg(v) = 2|G|`. -/
theorem sum_card_inc {G : Finset (Finset V)} {W : Finset V}
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ W) :
    ∑ v ∈ W, (G.filter (fun e => v ∈ e)).card = 2 * G.card := by
  simp_rw [card_filter]
  rw [sum_comm, show 2 * G.card = ∑ _e ∈ G, 2 by rw [sum_const, smul_eq_mul, mul_comm]]
  refine sum_congr rfl fun e he => ?_
  rw [← card_filter, filter_mem_eq_inter, inter_eq_right.2 (hG e he).2, (hG e he).1]

theorem mem_Gstar {U : ℕ → Finset V} {k : ℕ} {G R : Finset (Finset V)} {e : Finset V} :
    e ∈ Gstar U k G R ↔ e ∈ G ∧ e ∉ R ∧ ¬ e ⊆ U (k + 1) := by
  unfold Gstar
  rw [mem_filter, mem_sdiff, and_assoc]

/-- **`|E(G*)|` from IG3**: `|E(G*)| ≥ (1 − ξ)pn·n/2 − |U_{k+1}|(1 + ξ)pn`. -/
theorem card_Gstar_ge {U : ℕ → Finset V} {k ℓ : ℕ} {G A R : Finset (Finset V)} {p q ξ : ℝ}
    (hkℓ : k < ℓ) (hsub : U (k + 1) ⊆ U k) (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k)
    (hR : ∀ e ∈ R, IsCross U k e) (hT : IterTyp U k ℓ G A p q ξ 4) :
    (1 - ξ) * (p * (U k).card) * (U k).card / 2 -
        (U (k + 1)).card * ((1 + ξ) * (p * (U k).card)) ≤ (Gstar U k G R).card := by
  set n : ℝ := ((U k).card : ℝ)
  have hdeg : ∀ v ∈ U k, |((G.filter (fun e => v ∈ e)).card : ℝ) - p * n| ≤ ξ * (p * n) := by
    intro v hv
    have := (hT.1 k le_rfl hkℓ v hv).1
    rwa [card_nbrIn_eq hG v] at this
  -- `2|G| ≥ n (1 − ξ) p n`
  have h2G : (U k).card * ((1 - ξ) * (p * n)) ≤ 2 * (G.card : ℝ) := by
    have hs := sum_card_inc hG
    have : ((2 * G.card : ℕ) : ℝ) = ∑ v ∈ U k, ((G.filter (fun e => v ∈ e)).card : ℝ) := by
      rw [← hs]; push_cast; rfl
    push_cast at this
    rw [this, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => by
      have := (abs_le.1 (hdeg v hv)).1; linarith
  -- the removed edges meet `U_{k+1}`
  have hcov : G ⊆ Gstar U k G R ∪ (U (k + 1)).biUnion (fun v => G.filter (fun e => v ∈ e)) := by
    intro e he
    by_cases hs : e ∈ Gstar U k G R
    · exact mem_union_left _ hs
    refine mem_union_right _ (mem_biUnion.2 ?_)
    rw [mem_Gstar] at hs
    push_neg at hs
    by_cases heR : e ∈ R
    · obtain ⟨x, -, y, hy, rfl⟩ := hR e heR
      exact ⟨y, hy, mem_filter.2 ⟨he, by simp⟩⟩
    · have hsub' := hs he heR
      obtain ⟨v, hv⟩ : e.Nonempty := card_pos.1 (by rw [(hG e he).1]; norm_num)
      exact ⟨v, hsub' hv, mem_filter.2 ⟨he, hv⟩⟩
  have h1 : (G.card : ℝ) ≤ (Gstar U k G R).card +
      ∑ v ∈ U (k + 1), ((G.filter (fun e => v ∈ e)).card : ℝ) := by
    have := (card_le_card hcov).trans ((card_union_le _ _).trans
      (add_le_add le_rfl card_biUnion_le))
    exact_mod_cast this
  have h2 : ∑ v ∈ U (k + 1), ((G.filter (fun e => v ∈ e)).card : ℝ) ≤
      (U (k + 1)).card * ((1 + ξ) * (p * n)) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun v hv => by
      have := (abs_le.1 (hdeg v (hsub hv))).2; linarith
  have : (1 - ξ) * (p * n) * n / 2 = (U k).card * ((1 - ξ) * (p * n)) / 2 := by ring
  rw [this]
  linarith

/-- **The average degree of `𝒜*`** (from the output of Lemma 4.1): `3|𝒜*|/|E(G*)|` is within
`n^{−1/4} p_L² n/4` of `p_L² n/4`. -/
theorem avg_regOut {Gs As' : Finset (Finset V)} {n : ℕ} {pL : ℝ}
    (hGs : ∀ e ∈ Gs, e.card = 2) (hA : ∀ T ∈ As', T.card = 3 ∧ tEdges T ⊆ Gs)
    (hne : Gs.Nonempty)
    (hreg : ∀ e ∈ Gs, |((triOf As' e).card : ℝ) - pL ^ 2 * n / 4| ≤
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * (pL ^ 2 * n / 4)) :
    |3 * (As'.card : ℝ) / Gs.card - pL ^ 2 * n / 4| ≤
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * (pL ^ 2 * n / 4) := by
  have hpos : (0 : ℝ) < Gs.card := by exact_mod_cast hne.card_pos
  have h3 : (3 * As'.card : ℝ) = ∑ e ∈ Gs, ((triOf As' e).card : ℝ) := by
    rw [← Nat.cast_sum]
    have := KSSS.P810.sum_deg_edge Gs As' hGs hA
    unfold triOf
    rw [this]; push_cast; ring
  set c := pL ^ 2 * n / 4
  set r := (n : ℝ) ^ (-(1 / 4 : ℝ)) * c
  have hs1 : ∑ e ∈ Gs, ((triOf As' e).card : ℝ) ≤ Gs.card * (c + r) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => by linarith [(abs_le.1 (hreg e he)).2]
  have hs2 : (Gs.card : ℝ) * (c - r) ≤ ∑ e ∈ Gs, ((triOf As' e).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun e he => by linarith [(abs_le.1 (hreg e he)).1]
  have hu : 3 * (As'.card : ℝ) / Gs.card ≤ c + r := by
    rw [div_le_iff₀ hpos]; linarith
  have hl : c - r ≤ 3 * (As'.card : ℝ) / Gs.card := by
    rw [le_div_iff₀ hpos]; linarith
  rw [abs_le]; constructor <;> linarith

/-- Every edge degree of `𝒜*` is within `2n^{−1/4} p_L² n/4` of the average `3|𝒜*|/|E(G*)|`. -/
theorem deg_regOut {Gs As' : Finset (Finset V)} {n : ℕ} {pL : ℝ}
    (hGs : ∀ e ∈ Gs, e.card = 2) (hA : ∀ T ∈ As', T.card = 3 ∧ tEdges T ⊆ Gs)
    (hreg : ∀ e ∈ Gs, |((triOf As' e).card : ℝ) - pL ^ 2 * n / 4| ≤
      (n : ℝ) ^ (-(1 / 4 : ℝ)) * (pL ^ 2 * n / 4)) {e : Finset V} (he : e ∈ Gs) :
    |((triOf As' e).card : ℝ) - 3 * (As'.card : ℝ) / Gs.card| ≤
      2 * ((n : ℝ) ^ (-(1 / 4 : ℝ)) * (pL ^ 2 * n / 4)) := by
  have h1 := avg_regOut hGs hA ⟨e, he⟩ hreg
  have h2 := hreg e he
  rw [abs_le] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-! ### The rounds of the coupled regularization -/

theorem ite_one_zero_mono {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p → q) :
    (if p then (1 : ℝ) else 0) ≤ if q then 1 else 0 := by
  by_cases hp : p
  · rw [if_pos hp, if_pos (h hp)]
  · rw [if_neg hp]; split_ifs <;> norm_num

theorem ite_one_zero_congr {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    (if p then (1 : ℝ) else 0) = if q then 1 else 0 :=
  le_antisymm (ite_one_zero_mono h.1) (ite_one_zero_mono h.2)

/-- If `P` forces every outcome to be bad, the indicator of `P` is at most the kernel weight of
the bad outcomes. -/
theorem ind_le_kern {Ω : Type*} [Fintype Ω] (κ : Ω → ℝ) (hκ0 : ∀ ω, 0 ≤ κ ω)
    (hκ1 : ∑ ω, κ ω = 1) (P : Prop) {_ : Decidable P} (Q : Ω → Prop) {_ : DecidablePred Q}
    (h : P → ∀ ω, ¬ Q ω) : (if P then (1 : ℝ) else 0) ≤ ∑ ω, κ ω * if Q ω then 0 else 1 := by
  by_cases hP : P
  · rw [if_pos hP]
    have : ∀ ω, κ ω * (if Q ω then (0 : ℝ) else 1) = κ ω := fun ω => by
      rw [if_neg (h hP ω), mul_one]
    simp_rw [this, hκ1]
    exact le_rfl
  · rw [if_neg hP]
    exact sum_nonneg fun ω _ => mul_nonneg (hκ0 ω) (by split_ifs <;> norm_num)

/-- If `P → Q i` for some `i ∈ s`, the indicator of `P` is at most the sum of the indicators. -/
theorem ind_le_sum {ι : Type*} (s : Finset ι) (P : Prop) {_ : Decidable P} (Q : ι → Prop)
    {_ : DecidablePred Q} (h : P → ∃ i ∈ s, Q i) :
    (if P then (1 : ℝ) else 0) ≤ ∑ i ∈ s, if Q i then 1 else 0 := by
  by_cases hP : P
  · rw [if_pos hP]
    obtain ⟨i, hi, hQ⟩ := h hP
    refine le_trans (le_of_eq (if_pos hQ).symm) (single_le_sum (f := fun i =>
      if Q i then (1 : ℝ) else 0) (fun i _ => by split_ifs <;> norm_num) hi)
  · rw [if_neg hP]
    exact sum_nonneg fun i _ => by split_ifs <;> norm_num

open Classical in
/-- `reg_coupled` in the form used by the rounds: the coins `γ` admit no good outcome of the
kernel with probability at most `3|W|^{r+2} e^{−(log |W|)²/342}`. -/
theorem noGood_le {W : Type*} [Fintype W] [DecidableEq W] {r : ℕ}
    (hn : 72 * 2 ^ (r + 1) * (r + 1) ≤ Fintype.card W) (G H : Finset (Finset W)) (hGH : G ⊆ H)
    (hHdeg : ∀ v, (hdeg H v : ℝ) * (36 * 2 ^ (r + 2)) ≤ ((Fintype.card W - 1).choose (r + 1) : ℝ))
    (ph : KSet W (r + 2) → ℝ) (hph : ∀ S, 0 ≤ ph S ∧ ph S ≤ 1)
    (hp : ∀ S : KSet W (r + 2), S.1 ∉ H →
      2 * 2 ^ (r + 2) * (F0 G : ℝ) / ((Fintype.card W).choose (r + 1) : ℝ) ≤ ph S) :
    pProb (bernLaw ph) (fun γ => ¬ ∃ c : Om W r (F0 G),
        (∀ v, hdeg (G ∪ Gp G H r γ c) v ≤ 9 * F0 G) ∧
        ∀ u v, (hdeg (G ∪ Gp G H r γ c) u : ℝ) ≤ hdeg (G ∪ Gp G H r γ c) v +
          Real.log (Fintype.card W) ^ 2) ≤
      3 * (Fintype.card W : ℝ) ^ (r + 2) * Real.exp (-(Real.log (Fintype.card W) ^ 2 / 342)) := by
  obtain ⟨h1, h2, -, h4⟩ := reg_coupled hn G H hGH hHdeg ph hph hp
  have hT := nR_le hn hGH hHdeg
  unfold pProb pE
  refine le_trans (sum_le_sum fun γ _ => mul_le_mul_of_nonneg_left
    (ind_le_kern (kern G H r ph γ) (h1 γ) (h2 γ) _ _ fun hB ω hω => hB ⟨ω, hω⟩)
    (pw_nonneg (isPMF_bernLaw hph) γ)) (h4.trans ?_)
  calc (nR (F0 G) : ℝ) * (3 * Fintype.card W *
          Real.exp (-(Real.log (Fintype.card W) ^ 2 / 342)))
      ≤ (Fintype.card W : ℝ) ^ (r + 1) * (3 * Fintype.card W *
          Real.exp (-(Real.log (Fintype.card W) ^ 2 / 342))) :=
        mul_le_mul_of_nonneg_right hT (by positivity)
    _ = 3 * (Fintype.card W : ℝ) ^ (r + 2) * Real.exp (-(Real.log (Fintype.card W) ^ 2 / 342)) := by
        ring


section Rounds

variable (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
  (As ID : Finset (Finset V)) (pj : ℕ → ℝ)

open Classical in
/-- `𝔊_{r+4}`: the configurations of `𝔍_{r+4}` (lifted to `↥𝒜*`) that contain no configuration
of an earlier `𝔍*_{r'+4}`, `r' < r`. -/
noncomputable def Gred (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) : Finset (Finset ↥As) :=
  (liftF As (Jcfg g F As ID (r + 4))).filter (fun S => ∀ r' ∈ range r, ∀ S' ∈ Js r', ¬ S' ⊆ S)

open Classical in
/-- `𝔥¹`: the `(r + 2)`-sets of triangles of `𝒜*` that are not vertex-disjoint. -/
noncomputable def hOne (r : ℕ) : Finset (Finset ↥As) :=
  (powersetCard (r + 2) (univ : Finset ↥As)).filter
    (fun S => ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ Disjoint a.1 b.1)

open Classical in
/-- `𝔥²`: the `(r + 2)`-sets containing a configuration of an earlier `𝔍*`. -/
noncomputable def hTwo (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) : Finset (Finset ↥As) :=
  (powersetCard (r + 2) (univ : Finset ↥As)).filter
    (fun S => ∃ r' ∈ range r, ∃ S' ∈ Js r', S' ⊆ S)

/-- `𝔥 = 𝔥¹ ∪ 𝔥² ∪ 𝔊`. -/
noncomputable def Hset (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) : Finset (Finset ↥As) :=
  hOne As r ∪ hTwo As Js r ∪ Gred g F As ID Js r

/-- The `m`-sets of `↥𝒜*` as sets of triangles. -/
def embK (m : ℕ) : KSet ↥As m ↪ Finset (Finset V) :=
  ⟨fun S => S.1.map (embW As), fun S S' h => Subtype.ext (map_injective (embW As) h)⟩

/-- The coins of `reg_coupled`: the restriction of the ambient coins to the `m`-sets of `↥𝒜*`. -/
def gam (m : ℕ) (y : Finset (Finset V) → Bool) : KSet ↥As m → Bool :=
  fun S => y (embK As m S)

/-- A good outcome of the coupling kernel: properties (1) and (2) of Lemma 4.2. -/
def GoodC (G H : Finset (Finset ↥As)) (r : ℕ) (γ : KSet ↥As (r + 2) → Bool)
    (c : Om ↥As r (F0 G)) : Prop :=
  (∀ v, hdeg (G ∪ Gp G H r γ c) v ≤ 9 * F0 G) ∧
    ∀ u v, (hdeg (G ∪ Gp G H r γ c) u : ℝ) ≤ hdeg (G ∪ Gp G H r γ c) v +
      Real.log (Fintype.card ↥As) ^ 2

open Classical in
/-- The chosen coupling output: `G'` for a good outcome if there is one, `∅` otherwise. -/
noncomputable def outC (G H : Finset (Finset ↥As)) (r : ℕ) (γ : KSet ↥As (r + 2) → Bool) :
    Finset (Finset ↥As) :=
  if h : ∃ c, GoodC As G H r γ c then Gp G H r γ h.choose else ∅

/-- `𝔍*_{r+4} = 𝔊 ∪ 𝔊'` computed from the state `Js` and the coins `y` of round `r`. -/
noncomputable def newJ (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) (y : Finset (Finset V) → Bool) :
    Finset (Finset ↥As) :=
  Gred g F As ID Js r ∪ outC As (Gred g F As ID Js r) (Hset g F As ID Js r) r (gam As (r + 2) y)

/-- The update of round `r`. -/
noncomputable def updJ (r : ℕ) (Js : ℕ → Finset (Finset ↥As)) (y : Finset (Finset V) → Bool)
    (_ : Unit) : ℕ → Finset (Finset ↥As) :=
  Function.update Js r (newJ g F As ID Js r y)

/-- The hypotheses of `reg_coupled` in round `r` (with the per-set law of Lemma 6.3). -/
def rHyp (Js : ℕ → Finset (Finset ↥As)) (r : ℕ) : Prop :=
  72 * 2 ^ (r + 1) * (r + 1) ≤ Fintype.card ↥As ∧
  (∀ v, (hdeg (Hset g F As ID Js r) v : ℝ) * (36 * 2 ^ (r + 2)) ≤
    ((Fintype.card ↥As - 1).choose (r + 1) : ℝ)) ∧
  ∀ S : KSet ↥As (r + 2), S.1 ∉ Hset g F As ID Js r →
    2 * 2 ^ (r + 2) * (F0 (Gred g F As ID Js r) : ℝ) / ((Fintype.card ↥As).choose (r + 1) : ℝ) ≤
      piR (U k) (r + 4) (pj r) (embK As (r + 2) S)

/-- Round `r` fails: its hypotheses hold but no outcome of the kernel is good. -/
def rBad (r : ℕ) (Js : ℕ → Finset (Finset ↥As)) (y : Finset (Finset V) → Bool) (_ : Unit) :
    Prop :=
  rHyp U k g F As ID pj Js r ∧
    ¬ ∃ c, GoodC As (Gred g F As ID Js r) (Hset g F As ID Js r) r (gam As (r + 2) y) c

/-- The state after `m` rounds driven by the coins `e`. -/
noncomputable def Jst (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (m : ℕ) :
    ℕ → Finset (Finset ↥As) :=
  Seq.st (fun _ => ∅) (updJ g F As ID) e (fun _ => ()) m

set_option maxHeartbeats 1000000 in
open Classical in
/-- **One round**: if the hypotheses of `reg_coupled` hold, the ambient coins of the round admit
no good outcome of the kernel with probability at most `3|𝒜*|^{r+2} e^{−(log |𝒜*|)²/342}`. -/
theorem round_fail_le (hpj : ∀ r, 0 ≤ pj r ∧ pj r ≤ 1) (r : ℕ) (Js : ℕ → Finset (Finset ↥As)) :
    ∑ y, pw (bernLaw (piR (U k) (r + 4) (pj r))) y *
        (if rBad U k g F As ID pj r Js y () then 1 else 0) ≤
      3 * (Fintype.card ↥As : ℝ) ^ (r + 2) *
        Real.exp (-(Real.log (Fintype.card ↥As) ^ 2 / 342)) := by
  have hπ : ∀ x, 0 ≤ piR (U k) (r + 4) (pj r) x ∧ piR (U k) (r + 4) (pj r) x ≤ 1 := fun x =>
    ⟨(piR_bounds (hpj r).1 x).1, (piR_bounds (hpj r).1 x).2.trans (hpj r).2⟩
  by_cases hH : rHyp U k g F As ID pj Js r
  swap
  · have : ∀ y, (if rBad U k g F As ID pj r Js y () then (1 : ℝ) else 0) = 0 := fun y =>
      if_neg fun h => hH h.1
    simp_rw [this, mul_zero, sum_const_zero]
    positivity
  obtain ⟨hn, hHdeg, hp⟩ := hH
  have key := noGood_le hn (Gred g F As ID Js r) (Hset g F As ID Js r) subset_union_right hHdeg
    (fun S => piR (U k) (r + 4) (pj r) (embK As (r + 2) S)) (fun S => hπ _) hp
  have e2 := pProb_embed (embK As (r + 2)) (isPMF_bernLaw hπ)
    (fun γ => ¬ ∃ c, GoodC As (Gred g F As ID Js r) (Hset g F As ID Js r) r γ c)
  refine le_trans ?_ (le_trans (le_of_eq e2) key)
  unfold pProb pE
  refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (ite_one_zero_mono fun h => h.2)
    (pw_nonneg (isPMF_bernLaw hπ) y)

open Classical in
/-- **All rounds** (union bound along the adaptive process): the probability that some round
has its hypotheses but no good outcome is at most `Σ_{r < T} 3|𝒜*|^{r+2} e^{−(log |𝒜*|)²/342}`. -/
theorem stageB_fail (hpj : ∀ r, 0 ≤ pj r ∧ pj r ≤ 1) (T : ℕ) :
    ∑ e : Fin T → Finset (Finset V) → Bool,
        (∏ r : Fin T, pw (bernLaw (piR (U k) ((r : ℕ) + 4) (pj r))) (e r)) *
        (if ∃ r : Fin T, rBad U k g F As ID pj r (Jst g F As ID T e r) (e r) () then 1 else 0) ≤
      ∑ r ∈ range T, 3 * (Fintype.card ↥As : ℝ) ^ (r + 2) *
        Real.exp (-(Real.log (Fintype.card ↥As) ^ 2 / 342)) := by
  have hP0 : ∀ r y, 0 ≤ pw (bernLaw (piR (U k) (r + 4) (pj r))) y := fun r y =>
    pw_nonneg (isPMF_bernLaw fun x => ⟨(piR_bounds (hpj r).1 x).1,
      (piR_bounds (hpj r).1 x).2.trans (hpj r).2⟩) y
  have hP1 : ∀ r, ∑ y, pw (bernLaw (piR (U k) (r + 4) (pj r))) y = 1 := fun r =>
    sum_pw (isPMF_bernLaw fun x => ⟨(piR_bounds (hpj r).1 x).1,
      (piR_bounds (hpj r).1 x).2.trans (hpj r).2⟩)
  have h := Seq.sum_bad T (fun _ _ (_ : Unit) => (1 : ℝ))
    (fun r y => pw (bernLaw (piR (U k) (r + 4) (pj r))) y) (fun _ => ∅) (updJ g F As ID)
    (rBad U k g F As ID pj)
    (fun r => 3 * (Fintype.card ↥As : ℝ) ^ (r + 2) *
      Real.exp (-(Real.log (Fintype.card ↥As) ^ 2 / 342)))
    (fun _ _ _ => zero_le_one) (fun _ _ => by simp) hP0 hP1
    (fun r s => by
      simp only [Fintype.sum_unique, mul_one]
      exact round_fail_le U k g F As ID pj hpj r s)
  refine le_trans (le_of_eq ?_) h
  refine sum_congr rfl fun e _ => ?_
  rw [Fintype.sum_unique]
  have hkw : Seq.kw (fun _ _ (_ : Unit) => (1 : ℝ)) (fun _ => ∅) (updJ g F As ID) e default = 1 := by
    unfold Seq.kw; simp
  rw [hkw, mul_one]
  rfl

/-! #### The state along the rounds -/

theorem Jst_zero (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) :
    Jst g F As ID T e 0 = fun _ => ∅ := rfl

theorem Jst_succ (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (m : ℕ) (hm : m < T) :
    Jst g F As ID T e (m + 1) =
      Function.update (Jst g F As ID T e m) m (newJ g F As ID (Jst g F As ID T e m) m (e ⟨m, hm⟩)) := by
  unfold Jst
  rw [Seq.st, dif_pos hm]
  rfl

theorem Jst_succ_ge (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (m : ℕ) (hm : T ≤ m) :
    Jst g F As ID T e (m + 1) = Jst g F As ID T e m := by
  unfold Jst
  rw [Seq.st, dif_neg (by omega)]

/-- Indices not yet reached are empty. -/
theorem Jst_future (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) :
    ∀ m r, m ≤ r → Jst g F As ID T e m r = ∅
  | 0, r, _ => rfl
  | m + 1, r, h => by
    by_cases hm : m < T
    · rw [Jst_succ g F As ID T e m hm, Function.update_of_ne (by omega)]
      exact Jst_future T e m r (by omega)
    · rw [Jst_succ_ge g F As ID T e m (by omega)]
      exact Jst_future T e m r (by omega)

/-- Once written, an index is frozen. -/
theorem Jst_frozen (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (r : ℕ) :
    ∀ m, r < m → Jst g F As ID T e m r = Jst g F As ID T e (r + 1) r
  | 0, h => absurd h (Nat.not_lt_zero _)
  | m + 1, h => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 h with h' | h'
    · by_cases hm : m < T
      · rw [Jst_succ g F As ID T e m hm, Function.update_of_ne (by omega)]
        exact Jst_frozen T e r m h'
      · rw [Jst_succ_ge g F As ID T e m (by omega)]
        exact Jst_frozen T e r m h'
    · rw [h']

/-- The final `𝔍*_{r+4}` (`r < T`) is the output of round `r`. -/
theorem Jst_final (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) (r : ℕ) (hr : r < T) :
    Jst g F As ID T e T r = newJ g F As ID (Jst g F As ID T e r) r (e ⟨r, hr⟩) := by
  rw [Jst_frozen g F As ID T e r T hr, Jst_succ g F As ID T e r hr, Function.update_self]

/-- At round `r` the state agrees with the final state on the earlier indices. -/
theorem Jst_past (T : ℕ) (e : Fin T → Finset (Finset V) → Bool) {r r' : ℕ} (hr : r ≤ T)
    (hr' : r' < r) : Jst g F As ID T e r r' = Jst g F As ID T e T r' := by
  rw [Jst_frozen g F As ID T e r' r hr', Jst_frozen g F As ID T e r' T (by omega)]

theorem Gred_congr {Js Js' : ℕ → Finset (Finset ↥As)} {r : ℕ}
    (h : ∀ r' < r, Js r' = Js' r') : Gred g F As ID Js r = Gred g F As ID Js' r := by
  unfold Gred
  refine filter_congr fun S _ => ?_
  constructor
  · intro hS r' hr' S' hS'
    exact hS r' hr' S' (by rw [h r' (mem_range.1 hr')]; exact hS')
  · intro hS r' hr' S' hS'
    exact hS r' hr' S' (by rw [← h r' (mem_range.1 hr')]; exact hS')

theorem hTwo_congr {Js Js' : ℕ → Finset (Finset ↥As)} {r : ℕ}
    (h : ∀ r' < r, Js r' = Js' r') : hTwo As Js r = hTwo As Js' r := by
  unfold hTwo
  refine filter_congr fun S _ => ?_
  constructor
  · rintro ⟨r', hr', S', hS', hsub⟩
    exact ⟨r', hr', S', by rw [← h r' (mem_range.1 hr')]; exact hS', hsub⟩
  · rintro ⟨r', hr', S', hS', hsub⟩
    exact ⟨r', hr', S', by rw [h r' (mem_range.1 hr')]; exact hS', hsub⟩

theorem Hset_congr {Js Js' : ℕ → Finset (Finset ↥As)} {r : ℕ}
    (h : ∀ r' < r, Js r' = Js' r') : Hset g F As ID Js r = Hset g F As ID Js' r := by
  unfold Hset
  rw [hTwo_congr As h, Gred_congr g F As ID h]

/-- On a good round, the output `𝔍*` is `𝔊 ∪ G'` for a good outcome. -/
theorem newJ_good {Js : ℕ → Finset (Finset ↥As)} {r : ℕ} {y : Finset (Finset V) → Bool}
    (h : ∃ c, GoodC As (Gred g F As ID Js r) (Hset g F As ID Js r) r (gam As (r + 2) y) c) :
    ∃ c, GoodC As (Gred g F As ID Js r) (Hset g F As ID Js r) r (gam As (r + 2) y) c ∧
      newJ g F As ID Js r y = Gred g F As ID Js r ∪
        Gp (Gred g F As ID Js r) (Hset g F As ID Js r) r (gam As (r + 2) y) c := by
  refine ⟨h.choose, h.choose_spec, ?_⟩
  unfold newJ outC
  rw [dif_pos h]

/-- The output of a round consists of `𝔊` and of sets outside `𝔥` whose coin succeeds. -/
theorem newJ_sub {Js : ℕ → Finset (Finset ↥As)} {r : ℕ} {y : Finset (Finset V) → Bool}
    {S : Finset ↥As} (hS : S ∈ newJ g F As ID Js r y) :
    S ∈ Gred g F As ID Js r ∨
      (S.card = r + 2 ∧ S ∉ Hset g F As ID Js r ∧ y (S.map (embW As)) = true) := by
  classical
  unfold newJ outC at hS
  rcases mem_union.1 hS with h | h
  · exact Or.inl h
  right
  split_ifs at h with hc
  · set c := hc.choose
    have hm : S ∈ (fin (Gred g F As ID Js r) (Hset g F As ID Js r) r c).1 \ Gred g F As ID Js r :=
      (mem_inter.1 h).1
    obtain ⟨hcard, hH⟩ := (fin_struct (Gred g F As ID Js r) (Hset g F As ID Js r) c).2 S hm
    refine ⟨hcard, hH, ?_⟩
    have hs := (mem_inter.1 h).2
    simp only [samp, mem_map, mem_filter, mem_univ, true_and,
      Function.Embedding.coe_subtype] at hs
    obtain ⟨S', hS', rfl⟩ := hs
    exact hS'
  · exact absurd h (notMem_empty _)

/-! #### `𝔉^sup` -/

/-- `𝔉_j^sup = 𝔉_j ∪ 𝔊_j^rand`, the random family being made of the coins of round `j − 4`. -/
noncomputable def Fsup {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) (j : ℕ) :
    Finset (Finset (Finset V)) :=
  if h : 4 ≤ j ∧ j - 4 < T then F j ∪ frand (U k) j (e ⟨j - 4, h.2⟩) else F j

end Rounds

/-- The marginal of one coordinate of a product of independent laws. -/
theorem sum_prod_marg {γ : Type*} [Fintype γ] {T : ℕ} (Pe : ℕ → γ → ℝ)
    (hP1 : ∀ r, ∑ y, Pe r y = 1) (r0 : Fin T) (f : γ → ℝ) (G : (Fin T → γ) → ℝ)
    (hG : ∀ e, G e = f (e r0)) :
    ∑ e : Fin T → γ, (∏ r : Fin T, Pe r (e r)) * G e = ∑ y, Pe r0 y * f y := by
  classical
  simp_rw [hG]
  have h1 : ∀ e : Fin T → γ, (∏ r : Fin T, Pe r (e r)) * f (e r0) =
      ∏ r : Fin T, (Pe r (e r) * if r = r0 then f (e r) else 1) := by
    intro e
    rw [prod_mul_distrib, prod_ite_eq' univ r0 (fun r => f (e r))]
    simp
  simp_rw [h1]
  rw [← Fintype.prod_sum (fun (r : Fin T) (y : γ) => Pe r y * if r = r0 then f y else 1)]
  rw [Fintype.prod_eq_single r0 fun r hr => by simp [hr, hP1]]
  simp

open Classical in
/-- **`𝔉^sup` is well-spread** (Lemma 6.3 for each `j`, with the coins of round `j − 4`, and a union
bound over `4 ≤ j ≤ g`). -/
theorem fsup_fail {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    (hg : 4 ≤ g) (hn : 1 ≤ (U k).card) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF : ∀ j ∈ Icc 4 g, IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) (F j))
    (T : ℕ) (hT : g - 3 ≤ T) :
    ∑ e : Fin T → Finset (Finset V) → Bool,
        (∏ r : Fin T, pw (bernLaw (piR (U k) ((r : ℕ) + 4)
          (((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * ((r : ℕ) + 4) - 6)))) (e r)) *
        (if ∃ j ∈ Icc 4 g, ¬ IsWellSpread U k j (7 * ((U k).card : ℝ) ^ β)
            (7 * ((U k).card : ℝ) ^ β) (Fsup U k F e j) then 1 else 0) ≤
      ((g : ℝ) - 3) * (((Fintype.card V : ℝ) ^ 3 + 1) ^ g *
        (3 * Real.exp (-(((U k).card : ℝ) ^ β / 4)) +
          ((((U k).card : ℝ) ^ β) ^ 2 / ((U k).card : ℝ)) ^ ⌈((U k).card : ℝ) ^ β⌉₊)) := by
  set n : ℝ := ((U k).card : ℝ)
  set B : ℝ := ((Fintype.card V : ℝ) ^ 3 + 1) ^ g *
    (3 * Real.exp (-(n ^ β / 4)) + ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊)
  set Pe : ℕ → (Finset (Finset V) → Bool) → ℝ := fun r =>
    pw (bernLaw (piR (U k) (r + 4) (n ^ β / n ^ (2 * (r + 4) - 6))))
  have hn1 : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn
  have hpj : ∀ r : ℕ, 0 ≤ n ^ β / n ^ (2 * (r + 4) - 6) ∧ n ^ β / n ^ (2 * (r + 4) - 6) ≤ 1 := by
    intro r
    refine ⟨div_nonneg (Real.rpow_nonneg (by linarith) _) (pow_nonneg (by linarith) _), ?_⟩
    rw [div_le_one (pow_pos (by linarith) _)]
    calc n ^ β ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hβ1
      _ = n ^ 1 := by rw [Real.rpow_one, pow_one]
      _ ≤ n ^ (2 * (r + 4) - 6) := pow_le_pow_right₀ hn1 (by omega)
  have hPMF : ∀ r : ℕ, IsPMF (bernLaw (piR (U k) (r + 4) (n ^ β / n ^ (2 * (r + 4) - 6)))) :=
    fun r => isPMF_bernLaw fun x => ⟨(piR_bounds (hpj r).1 x).1,
      (piR_bounds (hpj r).1 x).2.trans (hpj r).2⟩
  have hP0 : ∀ r y, 0 ≤ Pe r y := fun r y => pw_nonneg (hPMF r) y
  have hP1 : ∀ r, ∑ y, Pe r y = 1 := fun r => sum_pw (hPMF r)
  -- each `j`
  have hj : ∀ j ∈ Icc 4 g, ∑ e : Fin T → Finset (Finset V) → Bool,
      (∏ r : Fin T, Pe r (e r)) * (if ¬ IsWellSpread U k j (7 * n ^ β) (7 * n ^ β)
        (Fsup U k F e j) then 1 else 0) ≤ B := by
    intro j hj
    obtain ⟨r, rfl⟩ : ∃ r, j = r + 4 := ⟨j - 4, by have := (mem_Icc.1 hj).1; omega⟩
    have hrT : r < T := by have := (mem_Icc.1 hj).2; omega
    have hFs : ∀ e : Fin T → Finset (Finset V) → Bool,
        Fsup U k F e (r + 4) = F (r + 4) ∪ frand (U k) (r + 4) (e ⟨r, hrT⟩) := by
      intro e
      unfold Fsup
      rw [dif_pos ⟨by omega, by omega⟩]
      congr 3
    have e1 : ∀ e : Fin T → Finset (Finset V) → Bool,
        (if ¬ IsWellSpread U k (r + 4) (7 * n ^ β) (7 * n ^ β) (Fsup U k F e (r + 4))
          then (1 : ℝ) else 0) =
        (fun y => if ¬ IsWellSpread U k (r + 4) (7 * n ^ β) (7 * n ^ β)
          (F (r + 4) ∪ frand (U k) (r + 4) y) then (1 : ℝ) else 0) (e ⟨r, hrT⟩) := by
      intro e
      simp only [hFs]
    rw [sum_prod_marg Pe hP1 ⟨r, hrT⟩ (fun y => if ¬ IsWellSpread U k (r + 4) (7 * n ^ β)
      (7 * n ^ β) (F (r + 4) ∪ frand (U k) (r + 4) y) then (1 : ℝ) else 0) _ e1]
    have h63 := lemma_6_3 hn (by omega : 4 ≤ r + 4) hβ0 hβ1 (F (r + 4)) (hF (r + 4) hj)
    have hN : ((Fintype.card V : ℝ) ^ 3 + 1) ^ (r + 4) ≤ ((Fintype.card V : ℝ) ^ 3 + 1) ^ g :=
      pow_le_pow_right₀ (by have := pow_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card V)) 3; linarith)
        (mem_Icc.1 hj).2
    have hX : 0 ≤ 3 * Real.exp (-(n ^ β / 4)) + ((n ^ β) ^ 2 / n) ^ ⌈n ^ β⌉₊ := by positivity
    refine le_trans (le_of_eq ?_) (h63.trans (mul_le_mul_of_nonneg_right hN hX))
    unfold pProb pE
    refine sum_congr rfl fun y _ => ?_
    congr 1
    exact ite_one_zero_congr Iff.rfl
  -- union bound
  refine le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (@ind_le_sum _ (Icc 4 g) _ _
    (fun j => ¬ IsWellSpread U k j (7 * n ^ β) (7 * n ^ β) (Fsup U k F e j))
    (fun _ => inferInstance) fun h => h)
    (prod_nonneg fun r _ => hP0 r (e r))) ?_
  simp_rw [mul_sum]
  rw [sum_comm]
  refine (sum_le_sum hj).trans (le_of_eq ?_)
  rw [sum_const, nsmul_eq_mul, Nat.card_Icc, show g + 1 - 4 = g - 3 by omega,
    Nat.cast_sub (by omega)]
  push_cast; ring

end KSSS.Sec9
