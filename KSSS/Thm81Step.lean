/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Concl84
public import KSSS.ProcessWD
public import KSSS.ProcessExit

/-!
# §8, proof of Theorem 8.1: one step of the product formula (8.1)

* `card_biUnion_ge`: Bonferroni, `|⋃ S_i| ≥ Σ|S_i| − |I|² B` if pairwise intersections are `≤ B`;
* `card_Xe_inter_le_one`: two distinct edges lie in at most one common triangle;
* `three_card_A_eq`: `Σ_{e ∈ E(t)} |𝒳_e(t)| = 3|𝒜(t)|`;
* `card_A_near`: on the trajectory, `|𝒜(t)| = (1 ± δ)A(t)` with `A(t) = (|E(0)|/3 − t) f_edge(t)`;
* `card_bad_ge`: the set of triangles forbidden at step `t` (threats of the triangles still to be
  chosen and triangles through the edges that must stay uncovered) has at least
  `(1 − δ)(r₂ + 3c) f_edge − (r₁ + r₂)² h` elements (the display before (8.1));
* `sum_avoid_le`: one uniform pick avoids `Bad ⊆ 𝒜` with probability `1 − |Bad|/|𝒜|`.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom KSSS.Traj

variable {V : Type*} [DecidableEq V]

/-- **Bonferroni.** -/
theorem card_biUnion_ge {ι α : Type*} [DecidableEq ι] [DecidableEq α] (s : Finset ι)
    (S : ι → Finset α) {B : ℝ} (hB0 : 0 ≤ B)
    (hB : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ((S i ∩ S j).card : ℝ) ≤ B) :
    ∑ i ∈ s, ((S i).card : ℝ) - (s.card : ℝ) ^ 2 * B ≤ (s.biUnion S).card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun i hi j hj hij => hB i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
    rw [biUnion_insert, sum_insert ha, card_insert_of_notMem ha]
    have hu : ((S a ∪ s.biUnion S).card : ℝ) + (S a ∩ s.biUnion S).card =
        (S a).card + (s.biUnion S).card := by
      exact_mod_cast card_union_add_card_inter (S a) (s.biUnion S)
    have hi : ((S a ∩ s.biUnion S).card : ℝ) ≤ s.card * B := by
      have hsub : S a ∩ s.biUnion S ⊆ s.biUnion (fun j => S a ∩ S j) := by
        intro x hx
        obtain ⟨hxa, hxs⟩ := mem_inter.1 hx
        obtain ⟨j, hj, hxj⟩ := mem_biUnion.1 hxs
        exact mem_biUnion.2 ⟨j, hj, mem_inter.2 ⟨hxa, hxj⟩⟩
      calc ((S a ∩ s.biUnion S).card : ℝ) ≤ (s.biUnion (fun j => S a ∩ S j)).card := by
            exact_mod_cast card_le_card hsub
        _ ≤ ∑ j ∈ s, ((S a ∩ S j).card : ℝ) := by exact_mod_cast card_biUnion_le
        _ ≤ ∑ _j ∈ s, B := sum_le_sum fun j hj =>
            hB a (mem_insert_self a s) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
        _ = s.card * B := by rw [sum_const, nsmul_eq_mul]
    have hc : (s.card : ℝ) ^ 2 * B + s.card * B ≤ ((s.card : ℝ) + 1) ^ 2 * B := by
      have : (0 : ℝ) ≤ s.card := Nat.cast_nonneg _
      nlinarith [mul_nonneg this hB0]
    push_cast
    linarith

/-- Two distinct edges lie in at most one common available triangle. -/
theorem card_Xe_inter_le_one {S : PState V} (hA : ∀ T ∈ S.A, T.card = 3) {e e' : Finset V}
    (he : e.card = 2) (he' : e'.card = 2) (hne : e ≠ e') : (Xe S e ∩ Xe S e').card ≤ 1 := by
  rw [card_le_one]
  intro T hT T' hT'
  simp only [Xe, mem_inter, mem_filter] at hT hT'
  have h3 : 3 ≤ (e ∪ e').card := by
    by_contra h
    push_neg at h
    have h1 : e = e ∪ e' := eq_of_subset_of_card_le subset_union_left (by omega)
    have h2 : e' = e ∪ e' := eq_of_subset_of_card_le subset_union_right (by omega)
    exact hne (h1.trans h2.symm)
  have hT1 : e ∪ e' = T :=
    eq_of_subset_of_card_le (union_subset hT.1.2 hT.2.2) (by rw [hA T hT.1.1]; omega)
  have hT2 : e ∪ e' = T' :=
    eq_of_subset_of_card_le (union_subset hT'.1.2 hT'.2.2) (by rw [hA T' hT'.1.1]; omega)
  rw [← hT1, ← hT2]

/-- **Double counting:** `Σ_{e ∈ E(t)} |𝒳_e| = 3|𝒜|`. -/
theorem three_card_A_eq {S : PState V} (E0 : Finset (Finset V)) (hE2 : ∀ e ∈ E0, e.card = 2)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hAE : ∀ T ∈ S.A, tEdges T ⊆ E0)
    (hdisj : ∀ T ∈ S.A, ∀ T' ∈ S.C, (T ∩ T').card < 2) :
    ∑ e ∈ uncov E0 S, (Xe S e).card = 3 * S.A.card := by
  unfold Xe
  simp_rw [card_filter]
  rw [sum_comm, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun T hT => ?_
  rw [← card_filter]
  have : (uncov E0 S).filter (fun e => e ⊆ T) = tEdges T := by
    ext e
    simp only [mem_filter, uncov, mem_sdiff, mem_tEdges]
    constructor
    · rintro ⟨⟨he, -⟩, hsub⟩
      exact ⟨hsub, hE2 e he⟩
    · rintro ⟨hsub, hc⟩
      refine ⟨⟨hAE T hT (mem_tEdges.2 ⟨hsub, hc⟩), fun hC => ?_⟩, hsub⟩
      obtain ⟨-, T', hT', heT'⟩ := mem_edgesOf.1 hC
      have h1 := card_le_card (subset_inter hsub heT')
      have h2 := hdisj T hT T' hT'
      omega
  rw [this, card_tEdges_three (hA3 T hT)]

/-- **`|𝒜(t)| = (1 ± δ) A(t)`** on the trajectory, `A(t) = (|E(0)|/3 − t) f`. -/
theorem card_A_near {S : PState V} {E0 : Finset (Finset V)} {f δ : ℝ} {t : ℕ}
    (h3 : ∑ e ∈ uncov E0 S, (Xe S e).card = 3 * S.A.card)
    (hU : (uncov E0 S).card + 3 * t = E0.card)
    (hX : ∀ e ∈ uncov E0 S, |((Xe S e).card : ℝ) - f| ≤ δ * f) :
    (1 - δ) * (((E0.card : ℝ) / 3 - t) * f) ≤ S.A.card ∧
      (S.A.card : ℝ) ≤ (1 + δ) * (((E0.card : ℝ) / 3 - t) * f) := by
  have hUr : ((uncov E0 S).card : ℝ) = E0.card - 3 * t := by
    have : ((uncov E0 S).card : ℝ) + 3 * t = E0.card := by exact_mod_cast hU
    linarith
  have h3r : ∑ e ∈ uncov E0 S, ((Xe S e).card : ℝ) = 3 * S.A.card := by exact_mod_cast h3
  have hup : ∑ e ∈ uncov E0 S, ((Xe S e).card : ℝ) ≤ ∑ _e ∈ uncov E0 S, (f + δ * f) :=
    sum_le_sum fun e he => by linarith [(abs_le.1 (hX e he)).2]
  have hlo : ∑ _e ∈ uncov E0 S, (f - δ * f) ≤ ∑ e ∈ uncov E0 S, ((Xe S e).card : ℝ) :=
    sum_le_sum fun e he => by linarith [(abs_le.1 (hX e he)).1]
  rw [sum_const, nsmul_eq_mul, hUr] at hup hlo
  have e1 : (1 - δ) * (((E0.card : ℝ) / 3 - t) * f) = ((E0.card : ℝ) - 3 * t) * (f - δ * f) / 3 := by
    ring
  have e2 : (1 + δ) * (((E0.card : ℝ) / 3 - t) * f) = ((E0.card : ℝ) - 3 * t) * (f + δ * f) / 3 := by
    ring
  rw [e1, e2]
  constructor <;> linarith

/-- **The forbidden set is large** (the display before (8.1)). -/
theorem card_bad_ge {ι : Type*} [DecidableEq ι] (𝔍 : Finset (Finset (Finset V))) {S : PState V}
    (Dl : Finset ι) (Dv : ι → Finset V) (Es : Finset (Finset V)) {δ h fe ft : ℝ}
    (hh : 1 ≤ h) (hδ1 : δ ≤ 1)
    (hA3 : ∀ T ∈ S.A, T.card = 3) (hE2 : ∀ e ∈ Es, e.card = 2)
    (hthr : ∀ i ∈ Dl, (1 - δ) * ft ≤ (threats 𝔍 S (Dv i)).card)
    (hft : 3 * fe ≤ ft)
    (hxe : ∀ e ∈ Es, (1 - δ) * fe ≤ (Xe S e).card)
    (hpair : ∀ i ∈ Dl, ∀ j ∈ Dl, i ≠ j →
      ((threats 𝔍 S (Dv i) ∩ threats 𝔍 S (Dv j)).card : ℝ) ≤ h)
    (hcross : ∀ i ∈ Dl, ∀ e ∈ Es, ((Xe S e ∩ threats 𝔍 S (Dv i)).card : ℝ) ≤ h) :
    (1 - δ) * ((Es.card : ℝ) + 3 * Dl.card) * fe - ((Dl.card : ℝ) + Es.card) ^ 2 * h ≤
      ((Dl.biUnion (fun i => threats 𝔍 S (Dv i)) ∪ Es.biUnion (Xe S)).card : ℝ) := by
  set X := Dl.biUnion (fun i => threats 𝔍 S (Dv i))
  set Y := Es.biUnion (Xe S)
  have h0 : (0 : ℝ) ≤ h := by linarith
  have hX := card_biUnion_ge Dl (fun i => threats 𝔍 S (Dv i)) h0 hpair
  have hY := card_biUnion_ge Es (Xe S) zero_le_one (fun e he e' he' hne => by
    exact_mod_cast card_Xe_inter_le_one hA3 (hE2 e he) (hE2 e' he') hne)
  have hXs : (Dl.card : ℝ) * ((1 - δ) * ft) ≤ ∑ i ∈ Dl, ((threats 𝔍 S (Dv i)).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hthr
  have hYs : (Es.card : ℝ) * ((1 - δ) * fe) ≤ ∑ e ∈ Es, ((Xe S e).card : ℝ) := by
    rw [← nsmul_eq_mul, ← sum_const]; exact sum_le_sum hxe
  have hXY : ((X ∩ Y).card : ℝ) ≤ Dl.card * (Es.card * h) := by
    have hsub : X ∩ Y ⊆ Dl.biUnion (fun i => Es.biUnion (fun e => Xe S e ∩ threats 𝔍 S (Dv i))) := by
      intro T hT
      obtain ⟨hTX, hTY⟩ := mem_inter.1 hT
      obtain ⟨i, hi, hTi⟩ := mem_biUnion.1 hTX
      obtain ⟨e, he, hTe⟩ := mem_biUnion.1 hTY
      exact mem_biUnion.2 ⟨i, hi, mem_biUnion.2 ⟨e, he, mem_inter.2 ⟨hTe, hTi⟩⟩⟩
    calc ((X ∩ Y).card : ℝ) ≤ (Dl.biUnion (fun i =>
          Es.biUnion (fun e => Xe S e ∩ threats 𝔍 S (Dv i)))).card := by
          exact_mod_cast card_le_card hsub
      _ ≤ ∑ i ∈ Dl, ((Es.biUnion (fun e => Xe S e ∩ threats 𝔍 S (Dv i))).card : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ _i ∈ Dl, (Es.card * h) := sum_le_sum fun i hi => by
          calc ((Es.biUnion (fun e => Xe S e ∩ threats 𝔍 S (Dv i))).card : ℝ)
              ≤ ∑ e ∈ Es, ((Xe S e ∩ threats 𝔍 S (Dv i)).card : ℝ) := by
                exact_mod_cast card_biUnion_le
            _ ≤ ∑ _e ∈ Es, h := sum_le_sum fun e he => hcross i hi e he
            _ = Es.card * h := by rw [sum_const, nsmul_eq_mul]
      _ = Dl.card * (Es.card * h) := by rw [sum_const, nsmul_eq_mul]
  have hu : ((X ∪ Y).card : ℝ) + (X ∩ Y).card = X.card + Y.card := by
    exact_mod_cast card_union_add_card_inter X Y
  have hd : (0 : ℝ) ≤ Dl.card := Nat.cast_nonneg _
  have he : (0 : ℝ) ≤ Es.card := Nat.cast_nonneg _
  have hδ' : 0 ≤ 1 - δ := by linarith
  have hft' : (Dl.card : ℝ) * ((1 - δ) * (3 * fe)) ≤ (Dl.card : ℝ) * ((1 - δ) * ft) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hft hδ') hd
  have hE1 : (Es.card : ℝ) ^ 2 * 1 ≤ (Es.card : ℝ) ^ 2 * h :=
    mul_le_mul_of_nonneg_left hh (sq_nonneg _)
  have hsq : (Dl.card : ℝ) ^ 2 * h + (Es.card : ℝ) ^ 2 * h + Dl.card * (Es.card * h) ≤
      ((Dl.card : ℝ) + Es.card) ^ 2 * h := by
    have : 0 ≤ (Dl.card : ℝ) * Es.card * h := by positivity
    linarith
  linarith

/-- One uniform pick avoids `Bad ⊆ 𝒜` with probability `1 − |Bad|/|𝒜|`. -/
theorem sum_avoid_le {M : ℕ} (hM : 0 < M) {A Bad : Finset (Finset V)} (hA : 0 < A.card)
    (hdvd : A.card ∣ M) (hB : Bad ⊆ A) :
    ∑ a : Fin M, (1 / (M : ℝ)) * (if ∀ T, pick A (a : ℕ) = some T → T ∉ Bad then 1 else 0) =
      1 - (Bad.card : ℝ) / A.card := by
  have key : ∀ a : Fin M, (if ∀ T, pick A (a : ℕ) = some T → T ∉ Bad then (1 : ℝ) else 0) =
      1 - ∑ T ∈ Bad, if pick A (a : ℕ) = some T then 1 else 0 := by
    intro a
    obtain ⟨T0, -, hp⟩ := pick_some hA (a : ℕ)
    by_cases hb : T0 ∈ Bad
    · rw [if_neg (fun h => h T0 hp hb), sum_eq_single_of_mem T0 hb
        (fun T _ hne => if_neg (by rw [hp]; simpa using hne.symm)), if_pos hp]
      ring
    · rw [if_pos (fun T hT => by rw [hp] at hT; rw [← Option.some.inj hT]; exact hb),
        sum_eq_zero (fun T hT => if_neg (by rw [hp]; intro h; exact hb ((Option.some.inj h) ▸ hT)))]
      ring
  simp_rw [key]
  rw [← mul_sum, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, sum_comm]
  have hc : ∀ T ∈ Bad, ∑ a : Fin M, (if pick A (a : ℕ) = some T then (1 : ℝ) else 0) =
      ((M / A.card : ℕ) : ℝ) := by
    intro T hT
    rw [sum_boole, card_pick hdvd (hB hT)]
  rw [sum_congr rfl hc, sum_const, Nat.cast_div hdvd (by positivity)]
  have hM' : (M : ℝ) ≠ 0 := by positivity
  have hA' : (A.card : ℝ) ≠ 0 := by positivity
  simp only [nsmul_eq_mul]
  field_simp

end KSSS.Process
