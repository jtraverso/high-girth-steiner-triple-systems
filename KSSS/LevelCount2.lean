/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.LevelCount

/-!
# Counting Erdős configurations along a vortex: the main bound (`card_level_le`)
-/

@[expose] public section

namespace KSSS

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : ℕ → Finset V} {k : ℕ}

/-- The level profile of the new vertices obeys the prefix bounds of Lemma 2.1(2). -/
theorem prefix_le (hU : IsVortex U k) {J : ℕ} {𝓔 𝓠 : Finset (Finset V)} (hE : IsErdos J 𝓔)
    (hQE : 𝓠 ⊆ 𝓔) (hQ : 𝓠.Nonempty) (i : ℕ) :
    ((vset 𝓔 \ vset 𝓠).filter (fun w => levV U k w ≤ i)).card ≤
      ((𝓔 \ 𝓠).filter (fun T => lev U k T ≤ i)).card := by
  set W := vset 𝓔 \ vset 𝓠
  set Wi := W.filter (fun w => levV U k w ≤ i)
  have hQ3 : 3 ≤ (vset 𝓠).card := by
    obtain ⟨T, hT⟩ := hQ
    have := card_le_card (subset_vset hT)
    rwa [hE.2.1 T (hQE hT)] at this
  have hWi : Wi ⊆ vset 𝓔 := (filter_subset _ _).trans sdiff_subset
  have hcard : Wi.card + 2 ≤ J := by
    have h1 : Wi.card ≤ W.card := card_le_card (filter_subset _ _)
    have h2 : W.card = (vset 𝓔).card - (vset 𝓠).card := card_sdiff_of_subset (vset_mono hQE)
    have h3 := hE.2.2.2.1
    have h4 := card_le_card (vset_mono hQE)
    omega
  refine (hE.card_touch' hWi hcard).trans (card_le_card fun T hT => ?_)
  obtain ⟨hTE, w, hw, hwT⟩ := mem_filter.1 hT
  obtain ⟨hwW, hwi⟩ := mem_filter.1 hw
  have hTQ : T ∉ 𝓠 := fun h => (mem_sdiff.1 hwW).2 (subset_vset h hwT)
  exact mem_filter.2 ⟨mem_sdiff.2 ⟨hTE, hTQ⟩, (lev_le_levV hwT).trans hwi⟩

theorem card_filter_le_eq_sum {α : Type*} (s : Finset α) (f : α → ℕ) (i : ℕ) :
    (s.filter (fun x => f x ≤ i)).card = ∑ l ∈ range (i + 1), (s.filter (fun x => f x = l)).card := by
  rw [card_eq_sum_card_fiberwise (f := f) (t := range (i + 1))
    (fun x hx => mem_range.2 (by have := (mem_filter.1 hx).2; omega))]
  refine sum_congr rfl fun l hl => ?_
  rw [filter_filter]
  congr 1
  ext x
  simp only [mem_filter]
  constructor
  · rintro ⟨h1, -, h3⟩; exact ⟨h1, h3⟩
  · rintro ⟨h1, h3⟩; exact ⟨h1, by have := mem_range.1 hl; omega, h3⟩

/-- **The per-configuration estimate**: `Π_{w ∈ W} |U_{lev w}| · n^{Σ t_i} ≤ n^{|W|} Π |U_i|^{t_i}`. -/
theorem prod_level_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) {J : ℕ} {𝓔 𝓠 : Finset (Finset V)}
    (hE : IsErdos J 𝓔) (hQE : 𝓠 ⊆ 𝓔) (hQ : 𝓠.Nonempty) (t : ℕ → ℕ)
    (ht : ∀ i < k, ((𝓔 \ 𝓠).filter (fun T => lev U k T = i)).card = t i) :
    (∏ w ∈ vset 𝓔 \ vset 𝓠, ((U (levV U k w)).card : ℝ)) * ((U k).card : ℝ) ^ (∑ i ∈ range k, t i)
      ≤ ((U k).card : ℝ) ^ (vset 𝓔 \ vset 𝓠).card * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  set W := vset 𝓔 \ vset 𝓠
  set a : ℕ → ℝ := fun i => ((U (min i k)).card : ℝ)
  have ha : ∀ i, 0 < a i := fun i => by
    have := card_le_card (hU.anti (min_le_right i k) le_rfl)
    simp only [a]; exact_mod_cast (show 0 < (U (min i k)).card by omega)
  have hak : ∀ i ≤ k, a i = ((U i).card : ℝ) := fun i hi => by simp [a, min_eq_left hi]
  set v : ℕ → ℕ := fun i => (W.filter (fun w => levV U k w = i)).card
  have hmono : ∀ i < k, a (i + 1) ≤ a i := by
    intro i hi
    rw [hak _ hi, hak _ hi.le]
    exact_mod_cast card_le_card (hU.2 i hi)
  have hpre : ∀ i < k, ∑ l ∈ range (i + 1), v l ≤ ∑ l ∈ range (i + 1), t l := by
    intro i hi
    have h1 := prefix_le hU hE hQE hQ i
    rw [card_filter_le_eq_sum, card_filter_le_eq_sum] at h1
    refine h1.trans (le_of_eq (sum_congr rfl fun l hl => ht l (by have := mem_range.1 hl; omega)))
  have hab := abel_mul a k ha hmono v t hpre
  have hmaps : ∀ w ∈ W, levV U k w ∈ range (k + 1) := fun w _ =>
    mem_range.2 (by have := levV_le (U := U) (k := k) w; omega)
  have hprod : ∏ i ∈ range (k + 1), a i ^ v i = ∏ w ∈ W, ((U (levV U k w)).card : ℝ) := by
    rw [← prod_fiberwise_of_maps_to hmaps]
    refine prod_congr rfl fun i hi => ?_
    rw [prod_congr rfl fun w hw => by rw [(mem_filter.1 hw).2], prod_const]
    rw [hak i (by have := mem_range.1 hi; omega)]
  have hsum : ∑ i ∈ range (k + 1), v i = W.card := (card_eq_sum_card_fiberwise hmaps).symm
  have hprodt : ∏ i ∈ range k, a i ^ t i = ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
    prod_congr rfl fun i hi => by rw [hak i (mem_range.1 hi).le]
  rw [hprod, hsum, hprodt, hak k le_rfl] at hab
  exact hab

set_option maxHeartbeats 400000 in
open Classical in
/-- **Counting Erdős configurations with a level profile** (bounds (6.1)–(6.3) in the proof of
Lemma 6.2). -/
theorem card_level_le (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (J : ℕ) (𝓠 : Finset (Finset V))
    (hQ : 𝓠.Nonempty) (t : ℕ → ℕ) :
    ((univ.filter (fun 𝓔 : Finset (Finset V) => IsErdos J 𝓔 ∧ 𝓠 ⊆ 𝓔 ∧
        ∀ i < k, ((𝓔 \ 𝓠).filter (fun T => lev U k T = i)).card = t i)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J * ((U k).card : ℝ) ^ (J - (vset 𝓠).card) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  set s := univ.filter (fun 𝓔 : Finset (Finset V) => IsErdos J 𝓔 ∧ 𝓠 ⊆ 𝓔 ∧
        ∀ i < k, ((𝓔 \ 𝓠).filter (fun T => lev U k T = i)).card = t i)
  set n : ℝ := ((U k).card : ℝ)
  set m := J - (vset 𝓠).card
  set B : ℝ := n ^ m * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i
  set x : V → ℝ := fun w => 1 / ((U (levV U k w)).card : ℝ)
  have hUpos : ∀ w, (0 : ℝ) < ((U (levV U k w)).card : ℝ) := fun w => by
    exact_mod_cast card_pos.2 ⟨w, mem_U_levV hU w⟩
  have hx0 : ∀ w, 0 ≤ x w := fun w => (div_pos one_pos (hUpos w)).le
  set Wf : Finset (Finset V) → Finset V := fun 𝓔 => vset 𝓔 \ vset 𝓠
  have hWcard : ∀ 𝓔 ∈ s, (Wf 𝓔).card = m := by
    intro 𝓔 h𝓔
    obtain ⟨-, hE, hQE, -⟩ := mem_filter.1 h𝓔
    simp only [Wf, m]
    rw [card_sdiff_of_subset (vset_mono hQE), hE.2.2.2.1]
  -- step 1: each configuration
  have hstep1 : ∀ 𝓔 ∈ s, n ^ (∑ i ∈ range k, t i) ≤ B * ∏ w ∈ Wf 𝓔, x w := by
    intro 𝓔 h𝓔
    obtain ⟨-, hE, hQE, ht⟩ := mem_filter.1 h𝓔
    have h := prod_level_le hU hn hE hQE hQ t ht
    have hP : 0 < ∏ w ∈ Wf 𝓔, ((U (levV U k w)).card : ℝ) := prod_pos fun w _ => hUpos w
    have hx : ∏ w ∈ Wf 𝓔, x w = 1 / ∏ w ∈ Wf 𝓔, ((U (levV U k w)).card : ℝ) := by
      simp only [x]; rw [prod_div_distrib, prod_const_one]
    rw [hx, mul_one_div, le_div_iff₀ hP, mul_comm]
    have hm := hWcard 𝓔 h𝓔
    simp only [Wf] at hm ⊢
    rw [hm] at h
    exact h
  -- step 2: sum over configurations
  have hstep2 : (s.card : ℝ) * n ^ (∑ i ∈ range k, t i) ≤ B * ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w := by
    rw [mul_sum, ← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum hstep1
  -- step 3: fibres over the new vertex sets
  have hstep3 : ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w ≤
      2 ^ (J.choose 3) * ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w := by
    rw [sum_comp (fun W => ∏ w ∈ W, x w) Wf, mul_sum]
    refine le_trans (sum_le_sum fun W hW => ?_) (sum_le_sum_of_subset_of_nonneg ?_ fun W _ _ =>
      mul_nonneg (by positivity) (prod_nonneg fun w _ => hx0 w))
    · rw [nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right ?_ (prod_nonneg fun w _ => hx0 w)
      obtain ⟨𝓔₀, h𝓔₀, rfl⟩ := mem_image.1 hW
      obtain ⟨-, hE₀, hQE₀, -⟩ := mem_filter.1 h𝓔₀
      have hfib : s.filter (fun 𝓔 => Wf 𝓔 = Wf 𝓔₀) ⊆
          s.filter (fun 𝓔 => vset 𝓔 = vset 𝓔₀) := by
        intro 𝓔 h𝓔
        obtain ⟨h1, h2⟩ := mem_filter.1 h𝓔
        obtain ⟨-, hE, hQE, -⟩ := mem_filter.1 h1
        refine mem_filter.2 ⟨h1, ?_⟩
        rw [← union_sdiff_of_subset (vset_mono hQE), ← union_sdiff_of_subset (vset_mono hQE₀)]
        exact congrArg (vset 𝓠 ∪ ·) h2
      have := (card_le_card hfib).trans (card_fiber_le s
        (fun 𝓔 h => (mem_filter.1 h).2.1) (vset 𝓔₀) hE₀.2.2.2.1)
      exact_mod_cast this
    · intro W hW
      obtain ⟨𝓔, h𝓔, rfl⟩ := mem_image.1 hW
      exact mem_powersetCard.2 ⟨subset_univ _, hWcard 𝓔 h𝓔⟩
  -- step 4: the weighted count of vertex sets
  have hstep4 : ∑ W ∈ powersetCard m (univ : Finset V), ∏ w ∈ W, x w ≤ ((k : ℝ) + 1) ^ J := by
    refine (sum_powersetCard_prod_le x hx0 m).trans ?_
    have h1 := sum_inv_level_le hU
    have h0 : 0 ≤ ∑ w, x w := sum_nonneg fun w _ => hx0 w
    calc (∑ w, x w) ^ m ≤ ((k : ℝ) + 1) ^ m := pow_le_pow_left₀ h0 h1 m
      _ ≤ ((k : ℝ) + 1) ^ J := pow_le_pow_right₀ (by linarith) (Nat.sub_le _ _)
  have hB : 0 ≤ B := mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _)
    (prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _)
  calc (s.card : ℝ) * n ^ (∑ i ∈ range k, t i) ≤ B * ∑ 𝓔 ∈ s, ∏ w ∈ Wf 𝓔, x w := hstep2
    _ ≤ B * (2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J) :=
        mul_le_mul_of_nonneg_left (hstep3.trans (mul_le_mul_of_nonneg_left hstep4
          (by positivity))) hB
    _ = 2 ^ (J.choose 3) * ((k : ℝ) + 1) ^ J * n ^ m * ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
        simp only [B]; ring

open Classical in
/-- **WS1/WS4 for Erdős configurations** (the remark before Lemma 6.2, and the `𝓚 = ∅` part of its
proof): the Erdős `j`-configurations of `K_V` through a nonempty set `𝓡` of triangles with level
profile `t` number at most `2^{C(j,3)} (k+1)^j n^{j − v^j(𝓡) − Σ t_i} Π_{i<k} |U_i|^{t_i}`. -/
theorem erdos_ws1 (hU : IsVortex U k) (hn : 1 ≤ (U k).card) (j : ℕ) (𝓡 : Finset (Finset V))
    (hR : 𝓡.Nonempty) (t : ℕ → ℕ) :
    ((univ.filter (fun 𝓔 : Finset (Finset V) => IsErdos j 𝓔 ∧ 𝓡 ⊆ 𝓔 ∧
        ∀ i < k, ((𝓔 \ 𝓡).filter (fun T => lev U k T = i)).card = t i)).card : ℝ) *
      ((U k).card : ℝ) ^ (∑ i ∈ range k, t i) ≤
      2 ^ (j.choose 3) * ((k : ℝ) + 1) ^ j * ((U k).card : ℝ) ^ (j - vj j 𝓡) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by
  set s := univ.filter (fun 𝓔 : Finset (Finset V) => IsErdos j 𝓔 ∧ 𝓡 ⊆ 𝓔 ∧
        ∀ i < k, ((𝓔 \ 𝓡).filter (fun T => lev U k T = i)).card = t i)
  rcases s.eq_empty_or_nonempty with h0 | ⟨𝓔₀, h𝓔₀⟩
  · rw [h0, card_empty, Nat.cast_zero, zero_mul]; positivity
  obtain ⟨-, hE₀, hR₀, -⟩ := mem_filter.1 h𝓔₀
  have hvj := hE₀.vj_le hR₀ hR
  have h := card_level_le hU hn j 𝓡 hR t
  refine h.trans ?_
  have hn1 : (1 : ℝ) ≤ ((U k).card : ℝ) := by exact_mod_cast hn
  have : ((U k).card : ℝ) ^ (j - (vset 𝓡).card) ≤ ((U k).card : ℝ) ^ (j - vj j 𝓡) :=
    pow_le_pow_right₀ hn1 (by omega)
  have h2 : (0 : ℝ) ≤ 2 ^ (j.choose 3) * ((k : ℝ) + 1) ^ j := by positivity
  have h3 : (0 : ℝ) ≤ ∏ i ∈ range k, ((U i).card : ℝ) ^ t i := by positivity
  calc 2 ^ (j.choose 3) * ((k : ℝ) + 1) ^ j * ((U k).card : ℝ) ^ (j - (vset 𝓡).card) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i
      ≤ 2 ^ (j.choose 3) * ((k : ℝ) + 1) ^ j * ((U k).card : ℝ) ^ (j - vj j 𝓡) *
        ∏ i ∈ range k, ((U i).card : ℝ) ^ t i :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left this h2) h3
    _ = _ := rfl

end KSSS
