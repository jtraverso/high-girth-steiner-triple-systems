/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Lemma63

/-!
# Lemma 6.3: the probability of the good event

With `n = |U_k|`, `N = |V|` and `p = n^β / n^{2j−6}` (`0 ≤ β ≤ 1`, `j ≥ 4`), if `𝔉` is
`n^β`-well-spread then (`pr_not_good`)

  `Pr[¬ GoodR] ≤ (N³ + 1)^j · (3 e^{−n^β/4} + (n^{2β}/n)^{⌈n^β⌉})`,

and hence (`lemma_6_3`) `𝔉 ∪ 𝔉^rand` is `7 n^β`-well-spread with at least this probability.
For `β < 1/2` and `N ≤ n^{O(1)}` the failure probability is `n^{−ω(1)}`.
-/

@[expose] public section

namespace KSSS

open Finset Pseudorandom

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

theorem card_A3_le (W T e : Finset V) (he : e.card = 2) :
    ((cand W 4).filter (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, T' ≠ T ∧ e ⊆ T')).card ≤ W.card := by
  have hsub : (cand W 4).filter (fun 𝓢 => T ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, T' ≠ T ∧ e ⊆ T') ⊆
      W.image (fun x => ({T, insert x e} : Finset (Finset V))) := by
    intro 𝓢 h𝓢
    obtain ⟨h1, hT, T', hT', hne, heT'⟩ := mem_filter.1 h𝓢
    have hV := mem_cand.1 h1
    have hT'3 := (hV.2.1 T' hT').1
    have hc : (T' \ e).card = 1 := by rw [card_sdiff_of_subset heT', hT'3, he]
    obtain ⟨x, hx⟩ := card_pos.1 (by omega : 0 < (T' \ e).card)
    obtain ⟨hxT', hxe⟩ := mem_sdiff.1 hx
    have hins : insert x e = T' := eq_of_subset_of_card_le (insert_subset hxT' heT')
      (by rw [card_insert_of_notMem hxe, he, hT'3])
    have h𝓢e : ({T, T'} : Finset (Finset V)) = 𝓢 :=
      eq_of_subset_of_card_le (insert_subset hT (singleton_subset_iff.2 hT'))
        (by rw [card_pair hne.symm]; have := hV.1; omega)
    exact mem_image.2 ⟨x, (hV.2.1 T' hT').2 hxT', by rw [hins, h𝓢e]⟩
  exact (card_le_card hsub).trans card_image_le

theorem card_A2a_le {j : ℕ} {y z : ℝ} {𝔉 : Finset (Finset (Finset V))}
    (h𝔉 : IsWellSpread U k j y z 𝔉) (T T' : Finset V) :
    (((cand (U k) j).filter (fun 𝓢 => T ∈ 𝓢 ∧ swapT T T' 𝓢 ∈ 𝔉)).card : ℝ) ≤
      y * ((U k).card : ℝ) ^ (j - 3) := by
  have h4 := h𝔉.2.2.2.2 T' (fun _ => 0)
  simp only [sum_const_zero, pow_zero, mul_one, prod_const_one] at h4
  refine le_trans (Nat.cast_le.2 (card_le_card_of_injOn (swapT T T') ?_ ?_)) h4
  · intro 𝓢 h𝓢
    obtain ⟨h1, hT, hF⟩ := mem_filter.1 h𝓢
    have hV := mem_cand.1 h1
    have hn : T' ∉ 𝓢 \ {T} := notMem_of_card hT (by have := (h𝔉.1 _ hF).1; have := hV.1; omega)
    refine mem_filter.2 ⟨hF, mem_insert_self _ _, fun i hi => ?_⟩
    rw [swapT_sdiff hn]
    exact hV.prof_zero sdiff_subset hi
  · intro a ha b hb h
    obtain ⟨h1, hTa, hFa⟩ := mem_filter.1 ha
    obtain ⟨h2, hTb, hFb⟩ := mem_filter.1 hb
    exact swapT_inj hTa hTb
      (notMem_of_card hTa (by have := (h𝔉.1 _ hFa).1; have := (mem_cand.1 h1).1; omega))
      (notMem_of_card hTb (by have := (h𝔉.1 _ hFb).1; have := (mem_cand.1 h2).1; omega)) h

theorem pProb_false {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] (P : ι → α → ℝ) :
    pProb P (fun _ => False) = 0 := by
  unfold pProb pE; simp

theorem exp_ineq_vj {j : ℕ} {𝓡 : Finset (Finset V)} (h1 : 1 ≤ 𝓡.card) (h2 : 𝓡.card + 2 ≤ j) :
    3 * (j - 2 - 𝓡.card) ≤ (j - vj j 𝓡) + (2 * j - 6) := by
  unfold vj; split_ifs <;> omega

set_option maxHeartbeats 1600000 in
/-- **Lemma 6.3, probability of the bad event.** -/
theorem pr_not_good (hn : 1 ≤ (U k).card) {j : ℕ} (hj : 4 ≤ j) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (𝔉 : Finset (Finset (Finset V)))
    (h𝔉 : IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) 𝔉) :
    pProb (bernLaw (piR (U k) j (((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * j - 6))))
        (fun ω => ¬ GoodR U k j β 𝔉 ω) ≤
      ((Fintype.card V : ℝ) ^ 3 + 1) ^ j * (3 * Real.exp (-(((U k).card : ℝ) ^ β / 4)) +
        ((((U k).card : ℝ) ^ β) ^ 2 / ((U k).card : ℝ)) ^ ⌈((U k).card : ℝ) ^ β⌉₊) := by
  classical
  set n : ℝ := ((U k).card : ℝ) with hn_def
  set b : ℝ := n ^ β
  set p : ℝ := b / n ^ (2 * j - 6)
  set N : ℝ := (Fintype.card V : ℝ) with hN_def
  set q : ℝ := b ^ 2 / n
  set s := ⌈b⌉₊
  have hn1 : (1 : ℝ) ≤ n := by rw [hn_def]; exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have hb1 : 1 ≤ b := Real.one_le_rpow hn1 hβ0
  have hbn : b ≤ n := by
    calc b ≤ n ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hn1 hβ1
      _ = n := Real.rpow_one n
  have hpow : ∀ a c : ℕ, a ≤ c → n ^ a ≤ n ^ c := fun a c h => pow_le_pow_right₀ hn1 h
  have hnpos : ∀ a : ℕ, 0 < n ^ a := fun a => pow_pos hn0 a
  have hp0 : 0 ≤ p := div_nonneg (by linarith) (hnpos _).le
  have hp1 : p ≤ 1 := by
    rw [div_le_one (hnpos _)]
    calc b ≤ n := hbn
      _ = n ^ 1 := (pow_one n).symm
      _ ≤ n ^ (2 * j - 6) := hpow _ _ (by omega)
  have hπ : ∀ 𝓢, 0 ≤ piR (U k) j p 𝓢 ∧ piR (U k) j p 𝓢 ≤ 1 :=
    fun 𝓢 => ⟨(piR_bounds hp0 𝓢).1, (piR_bounds hp0 𝓢).2.trans hp1⟩
  have hP := isPMF_bernLaw hπ
  have hq0 : 0 ≤ q := div_nonneg (by positivity) hn0.le
  have hN : n ≤ N := by rw [hn_def, hN_def]; exact_mod_cast card_le_univ (U k)
  -- index sets
  set triU := (U k).powersetCard 3
  set R1 := (triU.powerset).filter (fun 𝓡 : Finset (Finset V) => 𝓡.Nonempty ∧ 𝓡.card + 2 ≤ j)
  set E3s := triU ×ˢ (U k).powersetCard 2
  set E2s := triU ×ˢ (univ : Finset V).powersetCard 3
  set E4s := triU ×ˢ triU
  set A1 : Finset (Finset V) → Finset (Finset (Finset V)) :=
    fun 𝓡 => (cand (U k) j).filter (fun 𝓢 => 𝓡 ⊆ 𝓢)
  set A3 : Finset V × Finset V → Finset (Finset (Finset V)) :=
    fun x => (cand (U k) j).filter (fun 𝓢 => x.1 ∈ 𝓢 ∧ ∃ T' ∈ 𝓢, T' ≠ x.1 ∧ x.2 ⊆ T')
  set A2 : Finset V × Finset V → Finset (Finset (Finset V)) :=
    fun x => (cand (U k) j).filter (fun 𝓢 => x.1 ∈ 𝓢 ∧ swapT x.1 x.2 𝓢 ∈ 𝔉)
  set A4 : Finset V × Finset V → Finset (Finset (Finset V)) :=
    fun x => (cand (U k) j).filter (fun 𝓢 => x.1 ∈ 𝓢 ∧ swapT x.1 x.2 𝓢 ∈ cand (U k) j)
  -- the bad event is covered by four unions
  have hcov : ∀ ω, ¬ GoodR U k j β 𝔉 ω →
      ((∃ 𝓡 ∈ R1, 2 * (b * n ^ (j - vj j 𝓡)) ≤ succ (A1 𝓡) ω) ∨
        (∃ x ∈ E3s, j = 4 ∧ 2 * b ≤ succ (A3 x) ω)) ∨
      ((∃ x ∈ E2s, 2 * b ≤ succ (A2 x) ω) ∨
        (∃ x ∈ E4s, x.1 ≠ x.2 ∧ s ≤ ((A4 x).filter
          (fun a => ω a = true ∧ ω (swapT x.1 x.2 a) = true)).card)) := by
    intro ω hG
    unfold GoodR at hG
    by_contra hc
    push Not at hc
    obtain ⟨⟨h1, h3⟩, h2, h4⟩ := hc
    refine hG ⟨fun 𝓡 h𝓡 => h1 𝓡 h𝓡, fun hj4 T hT e he => h3 (T, e) (mem_product.2 ⟨hT, he⟩) hj4,
      fun T hT T' hT' => h2 (T, T') (mem_product.2 ⟨hT, hT'⟩),
      fun T hT T' hT' hne => h4 (T, T') (mem_product.2 ⟨hT, hT'⟩) hne⟩
  -- the four bounds
  have hexp : ∀ M : ℝ, b ≤ M → Real.exp (-(M / 4)) ≤ Real.exp (-(b / 4)) := fun M hM => by
    rw [Real.exp_le_exp]; linarith
  have b1 : ∀ 𝓡 ∈ R1, pProb (bernLaw (piR (U k) j p))
      (fun ω => 2 * (b * n ^ (j - vj j 𝓡)) ≤ succ (A1 𝓡) ω) ≤ Real.exp (-(b / 4)) := by
    intro 𝓡 h𝓡
    obtain ⟨-, hne, hc⟩ := mem_filter.1 h𝓡
    have hr1 : 1 ≤ 𝓡.card := card_pos.2 hne
    have hM : b ≤ b * n ^ (j - vj j 𝓡) := le_mul_of_one_le_right (by linarith) (one_le_pow₀ hn1)
    refine (bern_tail_two hπ (A1 𝓡) (by linarith) ?_).trans (hexp _ hM)
    refine (sum_piR_le hp0 _).trans ?_
    have hA : ((A1 𝓡).card : ℝ) ≤ n ^ (3 * (j - 2 - 𝓡.card)) := by
      have := card_cand_sup_le (U k) j 𝓡
      rw [← pow_mul] at this
      rw [hn_def]; exact_mod_cast this
    have he := hpow _ _ (exp_ineq_vj hr1 hc)
    rw [pow_add] at he
    calc ((A1 𝓡).card : ℝ) * p ≤ n ^ (3 * (j - 2 - 𝓡.card)) * p :=
          mul_le_mul_of_nonneg_right hA hp0
      _ ≤ n ^ (j - vj j 𝓡) * n ^ (2 * j - 6) * p := mul_le_mul_of_nonneg_right he hp0
      _ = b * n ^ (j - vj j 𝓡) := by
          simp only [p]; field_simp
  have b3 : ∀ x ∈ E3s, pProb (bernLaw (piR (U k) j p))
      (fun ω => j = 4 ∧ 2 * b ≤ succ (A3 x) ω) ≤ Real.exp (-(b / 4)) := by
    intro x hx
    by_cases hj4 : j = 4
    · have he2 := (mem_powersetCard.1 (mem_product.1 hx).2).2
      refine le_trans (pProb_mono hP fun ω h => h.2) ?_
      refine bern_tail_two hπ (A3 x) (by linarith) ((sum_piR_le hp0 _).trans ?_)
      have hA : ((A3 x).card : ℝ) ≤ n := by
        have := card_A3_le (U k) x.1 x.2 he2
        simp only [A3]
        subst hj4
        rw [hn_def]; exact_mod_cast this
      have e2 : 2 * j - 6 = 2 := by omega
      calc ((A3 x).card : ℝ) * p ≤ n * p := mul_le_mul_of_nonneg_right hA hp0
        _ = b / n := by simp only [p]; rw [e2]; field_simp
        _ ≤ b := div_le_self (by linarith) hn1
    · refine le_trans (pProb_mono (T := fun _ => False) hP fun ω h => absurd h.1 hj4) ?_
      rw [pProb_false]; positivity
  have b2 : ∀ x ∈ E2s, pProb (bernLaw (piR (U k) j p))
      (fun ω => 2 * b ≤ succ (A2 x) ω) ≤ Real.exp (-(b / 4)) := by
    intro x _
    refine bern_tail_two hπ (A2 x) (by linarith) ((sum_piR_le hp0 _).trans ?_)
    have hA : ((A2 x).card : ℝ) ≤ b * n ^ (j - 3) := card_A2a_le h𝔉 x.1 x.2
    have he : n * n ^ (j - 3) ≤ n ^ (2 * j - 6) := by
      rw [← pow_succ']; exact hpow _ _ (by omega)
    calc ((A2 x).card : ℝ) * p ≤ b * n ^ (j - 3) * p := mul_le_mul_of_nonneg_right hA hp0
      _ = b * (b * n ^ (j - 3) / n ^ (2 * j - 6)) := by simp only [p]; ring
      _ ≤ b * 1 := by
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          rw [div_le_one (hnpos _)]
          exact le_trans (mul_le_mul_of_nonneg_right hbn (hnpos _).le) he
      _ = b := mul_one b
  have b4 : ∀ x ∈ E4s, pProb (bernLaw (piR (U k) j p))
      (fun ω => x.1 ≠ x.2 ∧ s ≤ ((A4 x).filter
        (fun a => ω a = true ∧ ω (swapT x.1 x.2 a) = true)).card) ≤ q ^ s := by
    intro x _
    by_cases hx : x.1 = x.2
    · refine le_trans (pProb_mono (T := fun _ => False) hP fun ω h => absurd hx h.1) ?_
      rw [pProb_false]; positivity
    have hcandc : ∀ 𝓢 ∈ cand (U k) j, 𝓢.card + 2 = j := fun 𝓢 h => (mem_cand.1 h).1
    have hnm : ∀ a ∈ A4 x, x.2 ∉ a \ {x.1} := fun a ha => by
      obtain ⟨h1, hT, h2⟩ := mem_filter.1 ha
      exact notMem_of_card hT (by have := hcandc _ h1; have := hcandc _ h2; omega)
    have hinj : Set.InjOn (swapT x.1 x.2) (A4 x) := fun a ha c hc h =>
      swapT_inj (mem_filter.1 ha).2.1 (mem_filter.1 hc).2.1 (hnm a ha) (hnm c hc) h
    have hdisj : Disjoint (A4 x) ((A4 x).image (swapT x.1 x.2)) := by
      rw [disjoint_left]
      intro a ha ha'
      obtain ⟨c, -, rfl⟩ := mem_image.1 ha'
      have hT := (mem_filter.1 ha).2.1
      unfold swapT at hT
      rcases mem_insert.1 hT with h | h
      · exact hx h
      · exact (mem_sdiff.1 h).2 (mem_singleton_self _)
    refine le_trans (pProb_mono hP fun ω h => h.2) ?_
    refine (pair_tail (π := piR (U k) j p) (fun 𝓢 => piR_bounds hp0 𝓢) hp0 hp1 (A4 x) _ hinj
      hdisj s).trans ?_
    refine pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)) ?_ s
    have hA : ((A4 x).card : ℝ) ≤ n ^ (3 * (j - 3)) := by
      have h1 : A4 x ⊆ A1 {x.1} := fun a ha => mem_filter.2 ⟨(mem_filter.1 ha).1,
        singleton_subset_iff.2 (mem_filter.1 ha).2.1⟩
      have := (card_le_card h1).trans (card_cand_sup_le (U k) j {x.1})
      rw [← pow_mul, card_singleton] at this
      have e : j - 2 - 1 = j - 3 := by omega
      rw [e] at this
      rw [hn_def]; exact_mod_cast this
    have he : n ^ (3 * (j - 3)) * n ≤ (n ^ (2 * j - 6)) ^ 2 := by
      rw [← pow_succ, ← pow_mul]; exact hpow _ _ (by omega)
    calc ((A4 x).card : ℝ) * p ^ 2 ≤ n ^ (3 * (j - 3)) * p ^ 2 :=
          mul_le_mul_of_nonneg_right hA (sq_nonneg _)
      _ = b ^ 2 * (n ^ (3 * (j - 3)) / (n ^ (2 * j - 6)) ^ 2) := by simp only [p]; ring
      _ ≤ b ^ 2 * (1 / n) := by
          refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
          rw [div_le_div_iff₀ (pow_pos (hnpos _) 2) hn0, one_mul]
          exact he
      _ = q := by simp only [q]; ring
  -- counting the index sets
  have hcU : triU.card ≤ (Fintype.card V) ^ 3 := by
    simp only [triU]; rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left (card_le_univ _) _)
  have hN1 : (1 : ℝ) ≤ N ^ 3 + 1 := by have : (0 : ℝ) ≤ N ^ 3 := by positivity
                                       linarith
  have hsq : ∀ a c : ℕ, a ≤ (Fintype.card V) ^ 3 → c ≤ (Fintype.card V) ^ 3 →
      ((a * c : ℕ) : ℝ) ≤ (N ^ 3 + 1) ^ j := by
    intro a c ha hc
    have h1 : ((a * c : ℕ) : ℝ) ≤ (N ^ 3 + 1) ^ 2 := by
      push_cast
      have ha' : (a : ℝ) ≤ N ^ 3 + 1 := by
        have : (a : ℝ) ≤ N ^ 3 := by rw [hN_def]; exact_mod_cast ha
        linarith
      have hc' : (c : ℝ) ≤ N ^ 3 + 1 := by
        have : (c : ℝ) ≤ N ^ 3 := by rw [hN_def]; exact_mod_cast hc
        linarith
      rw [sq]; exact mul_le_mul ha' hc' (Nat.cast_nonneg _) (by linarith)
    exact h1.trans (pow_le_pow_right₀ hN1 (by omega))
  have hR1 : (R1.card : ℝ) ≤ (N ^ 3 + 1) ^ j := by
    have h1 : R1 ⊆ triU.powerset.filter (fun 𝓚 => 𝓚.card ≤ j - 2) := fun 𝓡 h =>
      mem_filter.2 ⟨(mem_filter.1 h).1, by have := (mem_filter.1 h).2.2; omega⟩
    have h2 := (card_le_card h1).trans (card_small_subsets triU (j - 2))
    have h3 : ((triU.card + 1) ^ (j - 2) : ℝ) ≤ (N ^ 3 + 1) ^ (j - 2) := by
      refine pow_le_pow_left₀ (by positivity) ?_ _
      have : (triU.card : ℝ) ≤ N ^ 3 := by rw [hN_def]; exact_mod_cast hcU
      linarith
    calc (R1.card : ℝ) ≤ ((triU.card + 1) ^ (j - 2) : ℝ) := by exact_mod_cast h2
      _ ≤ (N ^ 3 + 1) ^ (j - 2) := h3
      _ ≤ (N ^ 3 + 1) ^ j := pow_le_pow_right₀ hN1 (by omega)
  have hE3 : (E3s.card : ℝ) ≤ (N ^ 3 + 1) ^ j := by
    simp only [E3s]; rw [card_product]
    refine hsq _ _ hcU ?_
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans ((Nat.pow_le_pow_left (card_le_univ _) _).trans
      (Nat.pow_le_pow_right (le_trans hn (card_le_univ _)) (by norm_num)))
  have hE2 : (E2s.card : ℝ) ≤ (N ^ 3 + 1) ^ j := by
    simp only [E2s]; rw [card_product]
    refine hsq _ _ hcU ?_
    rw [card_powersetCard, card_univ]
    exact Nat.choose_le_pow _ _
  have hE4 : (E4s.card : ℝ) ≤ (N ^ 3 + 1) ^ j := by
    simp only [E4s]; rw [card_product]; exact hsq _ _ hcU hcU
  -- assembly
  have hex0 : 0 ≤ Real.exp (-(b / 4)) := (Real.exp_pos _).le
  have hqs : 0 ≤ q ^ s := pow_nonneg hq0 s
  calc pProb (bernLaw (piR (U k) j p)) (fun ω => ¬ GoodR U k j β 𝔉 ω)
      ≤ pProb (bernLaw (piR (U k) j p)) (fun ω =>
          ((∃ 𝓡 ∈ R1, 2 * (b * n ^ (j - vj j 𝓡)) ≤ succ (A1 𝓡) ω) ∨
            (∃ x ∈ E3s, j = 4 ∧ 2 * b ≤ succ (A3 x) ω)) ∨
          ((∃ x ∈ E2s, 2 * b ≤ succ (A2 x) ω) ∨
            (∃ x ∈ E4s, x.1 ≠ x.2 ∧ s ≤ ((A4 x).filter
              (fun a => ω a = true ∧ ω (swapT x.1 x.2 a) = true)).card))) := pProb_mono hP hcov
    _ ≤ (pProb (bernLaw (piR (U k) j p)) (fun ω => ∃ 𝓡 ∈ R1, 2 * (b * n ^ (j - vj j 𝓡)) ≤
            succ (A1 𝓡) ω) +
          pProb (bernLaw (piR (U k) j p)) (fun ω => ∃ x ∈ E3s, j = 4 ∧ 2 * b ≤ succ (A3 x) ω)) +
        (pProb (bernLaw (piR (U k) j p)) (fun ω => ∃ x ∈ E2s, 2 * b ≤ succ (A2 x) ω) +
          pProb (bernLaw (piR (U k) j p)) (fun ω => ∃ x ∈ E4s, x.1 ≠ x.2 ∧ s ≤ ((A4 x).filter
              (fun a => ω a = true ∧ ω (swapT x.1 x.2 a) = true)).card)) :=
        (pProb_or_le hP _ _).trans (add_le_add (pProb_or_le hP _ _) (pProb_or_le hP _ _))
    _ ≤ ((R1.card : ℝ) * Real.exp (-(b / 4)) + (E3s.card : ℝ) * Real.exp (-(b / 4))) +
        ((E2s.card : ℝ) * Real.exp (-(b / 4)) + (E4s.card : ℝ) * q ^ s) := by
        refine add_le_add (add_le_add ?_ ?_) (add_le_add ?_ ?_)
        · refine (pProb_exists_le hP _ _).trans ?_
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum b1
        · refine (pProb_exists_le hP _ _).trans ?_
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum b3
        · refine (pProb_exists_le hP _ _).trans ?_
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum b2
        · refine (pProb_exists_le hP _ _).trans ?_
          rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum b4
    _ ≤ ((N ^ 3 + 1) ^ j * Real.exp (-(b / 4)) + (N ^ 3 + 1) ^ j * Real.exp (-(b / 4))) +
        ((N ^ 3 + 1) ^ j * Real.exp (-(b / 4)) + (N ^ 3 + 1) ^ j * q ^ s) := by
        gcongr
    _ = (N ^ 3 + 1) ^ j * (3 * Real.exp (-(b / 4)) + q ^ s) := by ring

open Classical in
/-- **Lemma 6.3** (Kwan–Sah–Sawhney–Simkin): if `𝔉` is `n^β`-well-spread and every set of `j − 2`
vertex-disjoint triangles of `U_k` is added independently with probability `p = n^β n^{−(2j−6)}`,
the result is `7 n^β`-well-spread except with probability
`(N³ + 1)^j (3 e^{−n^β/4} + (n^{2β}/n)^{⌈n^β⌉})`. -/
theorem lemma_6_3 (hn : 1 ≤ (U k).card) {j : ℕ} (hj : 4 ≤ j) {β : ℝ} (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (𝔉 : Finset (Finset (Finset V)))
    (h𝔉 : IsWellSpread U k j (((U k).card : ℝ) ^ β) (((U k).card : ℝ) ^ β) 𝔉) :
    pProb (bernLaw (piR (U k) j (((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * j - 6))))
        (fun ω => ¬ IsWellSpread U k j (7 * ((U k).card : ℝ) ^ β) (7 * ((U k).card : ℝ) ^ β)
          (𝔉 ∪ frand (U k) j ω)) ≤
      ((Fintype.card V : ℝ) ^ 3 + 1) ^ j * (3 * Real.exp (-(((U k).card : ℝ) ^ β / 4)) +
        ((((U k).card : ℝ) ^ β) ^ 2 / ((U k).card : ℝ)) ^ ⌈((U k).card : ℝ) ^ β⌉₊) := by
  have hπ : ∀ 𝓢, 0 ≤ piR (U k) j (((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * j - 6)) 𝓢 :=
    fun 𝓢 => (piR_bounds (div_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (pow_nonneg (Nat.cast_nonneg _) _)) 𝓢).1
  refine le_trans (pProb_mono ?_ fun ω h hG => h (good_ws hn hβ0 𝔉 h𝔉 ω hG))
    (pr_not_good hn hj hβ0 hβ1 𝔉 h𝔉)
  -- `IsPMF` of the law
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have hp1 : ((U k).card : ℝ) ^ β / ((U k).card : ℝ) ^ (2 * j - 6) ≤ 1 := by
    rw [div_le_one (pow_pos (by linarith) _)]
    calc ((U k).card : ℝ) ^ β ≤ ((U k).card : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hn1 hβ1
      _ = ((U k).card : ℝ) ^ 1 := by rw [Real.rpow_one, pow_one]
      _ ≤ ((U k).card : ℝ) ^ (2 * j - 6) := pow_le_pow_right₀ hn1 (by omega)
  exact isPMF_bernLaw fun 𝓢 => ⟨hπ 𝓢, (piR_bounds (div_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (Nat.cast_nonneg _) _)) 𝓢).2.trans hp1⟩

open Classical in
theorem frand_eq (W : Finset V) (j : ℕ) (ω : Finset (Finset V) → Bool) :
    frand W j ω = univ.filter (fun 𝓢 => IsVD W j 𝓢 ∧ ω 𝓢 = true) := by
  ext 𝓢
  rw [mem_frand, mem_filter]
  simp

end KSSS
