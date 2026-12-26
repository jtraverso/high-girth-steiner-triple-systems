/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma62
public import KSSS.Equipartition

/-!
# Random configurations (Lemma 6.3): the probabilistic tools

* `IsVD W j`: `j − 2` pairwise vertex-disjoint triangles inside `W = U_k`; `cand W j` the set of
  them; the random family `frand W j ω` keeps each candidate independently (law `bernLaw (piR W j p)`).
* `bern_tail_two`: if `Σ_A π ≤ M`, then `Pr[succ_A ≥ 2M] ≤ e^{−M/4}` (Bernstein).
* `pair_tail`: for an injective partner map `φ` with `A ∩ φ(A) = ∅`, the number of `a ∈ A` with
  both `a` and `φ a` present is `≥ s` with probability at most `(|A| p²)^s` (union bound over
  `s`-subsets and the cylinder probability).
* counting: `card_supersets_in`, `card_cand_sup_le`.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

section Tools

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem succ_eq_card (A : Finset ι) (ω : ι → Bool) :
    succ A ω = ((A.filter (fun a => ω a = true)).card : ℝ) := by
  unfold succ; rw [sum_boole]

/-- **Bernstein, simple form**: `Pr[succ_A ≥ 2M] ≤ e^{−M/4}` when `Σ_A π ≤ M`, `M > 0`. -/
theorem bern_tail_two {π : ι → ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ 1) (A : Finset ι) {M : ℝ}
    (hM : 0 < M) (hμ : ∑ i ∈ A, π i ≤ M) :
    pProb (bernLaw π) (fun ω => 2 * M ≤ succ A ω) ≤ Real.exp (-(M / 4)) := by
  have hμ0 : 0 ≤ ∑ i ∈ A, π i := sum_nonneg fun i _ => (h i).1
  have ht : 0 < 2 * M - ∑ i ∈ A, π i := by linarith
  have h1 := bern_upper_tail h A rfl ht
  refine le_trans (pProb_mono (isPMF_bernLaw h) fun ω hω => by linarith) (h1.trans ?_)
  rw [Real.exp_le_exp, neg_le_neg_iff]
  have e : ∑ i ∈ A, π i + (2 * M - ∑ i ∈ A, π i) = 2 * M := by ring
  rw [e, le_div_iff₀ (by positivity)]
  nlinarith

/-- **Pairs of present coordinates**: union bound over `s`-subsets. -/
theorem pair_tail {π : ι → ℝ} {p : ℝ} (h : ∀ i, 0 ≤ π i ∧ π i ≤ p) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (A : Finset ι)
    (φ : ι → ι) (hφ : Set.InjOn φ A) (hd : Disjoint A (A.image φ)) (s : ℕ) :
    pProb (bernLaw π) (fun ω => s ≤ (A.filter (fun a => ω a = true ∧ ω (φ a) = true)).card) ≤
      ((A.card : ℝ) * p ^ 2) ^ s := by
  have hπ : ∀ i, 0 ≤ π i ∧ π i ≤ 1 := fun i => ⟨(h i).1, (h i).2.trans hp1⟩
  have hP := isPMF_bernLaw hπ
  calc pProb (bernLaw π) (fun ω => s ≤ (A.filter (fun a => ω a = true ∧ ω (φ a) = true)).card)
      ≤ pProb (bernLaw π) (fun ω => ∃ S ∈ A.powersetCard s,
          ∀ i ∈ S ∪ S.image φ, ω i = (fun _ => true) i) := pProb_mono hP fun ω hω => by
        obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hω
        refine ⟨S, mem_powersetCard.2 ⟨hS.trans (filter_subset _ _), hSc⟩, fun i hi => ?_⟩
        rcases mem_union.1 hi with hi | hi
        · exact ((mem_filter.1 (hS hi)).2).1
        · obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
          exact ((mem_filter.1 (hS ha)).2).2
    _ ≤ ∑ S ∈ A.powersetCard s, pProb (bernLaw π)
          (fun ω => ∀ i ∈ S ∪ S.image φ, ω i = (fun _ => true) i) := pProb_exists_le hP _ _
    _ = ∑ S ∈ A.powersetCard s, ∏ i ∈ S ∪ S.image φ, π i := by
        refine sum_congr rfl fun S _ => ?_
        rw [pProb_cylinder hP]
        simp [bernLaw]
    _ ≤ ∑ _S ∈ A.powersetCard s, p ^ (2 * s) := by
        refine sum_le_sum fun S hS => ?_
        have hSA := mem_powersetCard.1 hS
        have hdisj : Disjoint S (S.image φ) :=
          disjoint_of_subset_left hSA.1 (disjoint_of_subset_right (image_subset_image hSA.1) hd)
        have hcard : (S ∪ S.image φ).card = 2 * s := by
          rw [card_union_of_disjoint hdisj, card_image_of_injOn (hφ.mono (by exact_mod_cast hSA.1)),
            hSA.2]
          ring
        calc ∏ i ∈ S ∪ S.image φ, π i ≤ ∏ _i ∈ S ∪ S.image φ, p :=
              prod_le_prod₀ (fun i _ => (h i).1) (fun i _ => (h i).2)
          _ = p ^ (2 * s) := by rw [prod_const, hcard]
    _ = ((A.powersetCard s).card : ℝ) * p ^ (2 * s) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (A.card : ℝ) ^ s * p ^ (2 * s) := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp0 _)
        rw [card_powersetCard]
        exact_mod_cast Nat.choose_le_pow _ _
    _ = ((A.card : ℝ) * p ^ 2) ^ s := by rw [mul_pow, ← pow_mul, mul_comm 2 s]

end Tools

theorem card_supersets_in {α : Type*} [DecidableEq α] (S R : Finset α) (m : ℕ) :
    ((S.powerset).filter (fun W => W.card = m ∧ R ⊆ W)).card ≤ S.card ^ (m - R.card) := by
  have hsub : (S.powerset).filter (fun W => W.card = m ∧ R ⊆ W) ⊆
      ((S \ R).powersetCard (m - R.card)).image (fun D => D ∪ R) := by
    intro W hW
    obtain ⟨hWS, hc, hRW⟩ := by simpa only [mem_filter, mem_powerset] using hW
    refine mem_image.2 ⟨W \ R, mem_powersetCard.2 ⟨sdiff_subset_sdiff hWS le_rfl, ?_⟩,
      sdiff_union_of_subset hRW⟩
    rw [card_sdiff_of_subset hRW, hc]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  rw [card_powersetCard]
  exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_card sdiff_subset) _)

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `j − 2` pairwise vertex-disjoint triangles inside `W`. -/
def IsVD (W : Finset V) (j : ℕ) (𝓢 : Finset (Finset V)) : Prop :=
  𝓢.card + 2 = j ∧ (∀ T ∈ 𝓢, T.card = 3 ∧ T ⊆ W) ∧
    ∀ T ∈ 𝓢, ∀ T' ∈ 𝓢, T ≠ T' → Disjoint T T'

open Classical in
/-- The candidates for random configurations. -/
noncomputable def cand (W : Finset V) (j : ℕ) : Finset (Finset (Finset V)) := univ.filter (IsVD W j)

open Classical in
/-- Inclusion probabilities: `p` on candidates, `0` elsewhere. -/
noncomputable def piR (W : Finset V) (j : ℕ) (p : ℝ) : Finset (Finset V) → ℝ :=
  fun 𝓢 => if IsVD W j 𝓢 then p else 0

/-- The random family. -/
noncomputable def frand (W : Finset V) (j : ℕ) (ω : Finset (Finset V) → Bool) :
    Finset (Finset (Finset V)) :=
  (cand W j).filter (fun 𝓢 => ω 𝓢 = true)

theorem mem_cand {W : Finset V} {j : ℕ} {𝓢 : Finset (Finset V)} : 𝓢 ∈ cand W j ↔ IsVD W j 𝓢 := by
  unfold cand; simp only [mem_filter, mem_univ, true_and]

theorem mem_frand {W : Finset V} {j : ℕ} {ω : Finset (Finset V) → Bool} {𝓢 : Finset (Finset V)} :
    𝓢 ∈ frand W j ω ↔ IsVD W j 𝓢 ∧ ω 𝓢 = true := by
  unfold frand; rw [mem_filter, mem_cand]

theorem piR_bounds {W : Finset V} {j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (𝓢 : Finset (Finset V)) :
    0 ≤ piR W j p 𝓢 ∧ piR W j p 𝓢 ≤ p := by
  unfold piR; split_ifs <;> constructor <;> linarith

theorem sum_piR_le {W : Finset V} {j : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (A : Finset (Finset (Finset V))) :
    ∑ 𝓢 ∈ A, piR W j p 𝓢 ≤ A.card * p := by
  have := sum_le_card_nsmul A (piR W j p) p fun 𝓢 _ => (piR_bounds hp0 𝓢).2
  rwa [nsmul_eq_mul] at this

omit [Fintype V] in
theorem IsVD.ws0 {W : Finset V} {j : ℕ} {𝓢 : Finset (Finset V)} (h : IsVD W j 𝓢) :
    𝓢.card + 2 = j ∧ IsTriSys 𝓢 ∧ IsLinear 𝓢 := by
  refine ⟨h.1, fun T hT => (h.2.1 T hT).1, fun T hT T' hT' hne => ?_⟩
  rw [disjoint_iff_inter_eq_empty.1 (h.2.2 T hT T' hT' hne), card_empty]
  exact zero_le_one

omit [Fintype V] in
theorem IsVD.subset_tri {W : Finset V} {j : ℕ} {𝓢 : Finset (Finset V)} (h : IsVD W j 𝓢) :
    𝓢 ⊆ W.powersetCard 3 :=
  fun T hT => mem_powersetCard.2 ⟨(h.2.1 T hT).2, (h.2.1 T hT).1⟩

theorem lev_eq_of_subset {U : ℕ → Finset V} {k : ℕ} {T : Finset V} (h : T ⊆ U k) :
    lev U k T = k := by
  refine le_antisymm (lev_le T) ?_
  exact le_sup (f := id) (mem_filter.2 ⟨mem_range.2 (Nat.lt_succ_self k), h⟩)

/-- Random configurations have the zero level profile. -/
theorem IsVD.prof_zero {U : ℕ → Finset V} {k j : ℕ} {𝓢 X : Finset (Finset V)}
    (h : IsVD (U k) j 𝓢) (hX : X ⊆ 𝓢) {i : ℕ} (hi : i < k) :
    (X.filter (fun T => lev U k T = i)).card = 0 := by
  refine card_eq_zero.2 (filter_eq_empty_iff.2 fun T hT => ?_)
  rw [lev_eq_of_subset (h.2.1 T (hX hT)).2]
  omega

/-- Candidates through `𝓡`: at most `|W|^{3(j − 2 − |𝓡|)}`. -/
theorem card_cand_sup_le (W : Finset V) (j : ℕ) (𝓡 : Finset (Finset V)) :
    ((cand W j).filter (fun 𝓢 => 𝓡 ⊆ 𝓢)).card ≤ (W.card ^ 3) ^ (j - 2 - 𝓡.card) := by
  have hsub : (cand W j).filter (fun 𝓢 => 𝓡 ⊆ 𝓢) ⊆
      ((W.powersetCard 3).powerset).filter (fun 𝓢 => 𝓢.card = j - 2 ∧ 𝓡 ⊆ 𝓢) := by
    intro 𝓢 h𝓢
    obtain ⟨h1, h2⟩ := mem_filter.1 h𝓢
    have hVD := mem_cand.1 h1
    exact mem_filter.2 ⟨mem_powerset.2 hVD.subset_tri, by have := hVD.1; omega, h2⟩
  refine (card_le_card hsub).trans ((card_supersets_in _ _ _).trans ?_)
  refine Nat.pow_le_pow_left ?_ _
  rw [card_powersetCard]
  exact Nat.choose_le_pow _ _

end KSSS
