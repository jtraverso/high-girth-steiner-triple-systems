/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Tail

/-!
# §9.2: the random greedy procedure and property B4

The random greedy procedure of §9.2 covers the leftover internal edges `f_1, …, f_m` one at a
time: at step `i` it looks at the candidates (triangles of `𝒜` made of `f_i` and two unused edges
of `R`, creating no forbidden configuration), and picks one uniformly at random; if there are
fewer than `c` candidates the procedure fails (and stops adding triangles).

Formal model (finite, as in the process of Def. 8.3): the coins are `ω : Fin m → Fin K`, uniform
(`unifP m K`), and the candidate set `cand i M` (step `i`, triangles `M` chosen so far) is
sampled by `pick` (exactly uniform when `|cand i M|` divides `K`). The state is `(M, failed)`.

* `gupd`, `grun`: one step, and `m` steps starting at step `st`;
* `grun_sub`: a triangle chosen from step `st` on is a candidate of a step `≥ st`;
* **`grun_B4`** (property B4): if every candidate of step `i` has "step label" `σ T = i` (in §9.2,
  `σ T` is the index of the unique internal edge of `T`), then for any set `S` of triangles on
  which `σ` is injective, `Pr[S ⊆ 𝓜†] ≤ (1/c)^{|S|}` (in the paper `F_1^†, …, F_s^†` are
  arbitrary distinct triangles; two of them with the same label could only be chosen at the same
  step, so that case has probability `0` and is not needed in the sum over partitions of (9.1)).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process

variable {β : Type*} [DecidableEq β]

/-- One step of the greedy procedure. -/
noncomputable def gupd (cand : ℕ → Finset β → Finset β) (c : ℕ) (i : ℕ) (s : Finset β × Bool)
    (a : ℕ) : Finset β × Bool :=
  if s.2 = true ∨ (cand i s.1).card < c then (s.1, true)
  else ((pick (cand i s.1) a).elim s.1 (fun T => insert T s.1), false)

/-- `m` steps of the greedy procedure, starting at step `st` in state `s`. -/
noncomputable def grun (cand : ℕ → Finset β → Finset β) (c K : ℕ) :
    (st m : ℕ) → (s : Finset β × Bool) → (Fin m → Fin K) → Finset β × Bool
  | _, 0, s, _ => s
  | st, m + 1, s, ω => grun cand c K (st + 1) m (gupd cand c st s (ω 0)) (Fin.tail ω)

variable {cand : ℕ → Finset β → Finset β} {c K : ℕ} {σ : β → ℕ}

theorem gupd_fst (i : ℕ) (s : Finset β × Bool) (a : ℕ) :
    (gupd cand c i s a).1 = s.1 ∨ ∃ T ∈ cand i s.1, (gupd cand c i s a).1 = insert T s.1 ∧
      pick (cand i s.1) a = some T ∧ ¬ (s.2 = true ∨ (cand i s.1).card < c) := by
  unfold gupd
  split_ifs with h
  · exact Or.inl rfl
  · rcases hp : pick (cand i s.1) a with _ | T
    · exact Or.inl rfl
    · refine Or.inr ⟨T, ?_, rfl, rfl, h⟩
      unfold pick at hp
      split_ifs at hp with hc
      · cases hp
        exact coe_mem _

/-- A triangle chosen from step `st` on is a candidate of a step `≥ st`. -/
theorem grun_sub (hσ : ∀ i M T, T ∈ cand i M → σ T = i) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K) (T : β),
      T ∈ (grun cand c K st m s ω).1 → T ∈ s.1 ∨ st ≤ σ T := by
  intro m
  induction m with
  | zero => intro st s ω T hT; exact Or.inl hT
  | succ m ih =>
    intro st s ω T hT
    rcases ih (st + 1) _ (Fin.tail ω) T hT with h | h
    · rcases gupd_fst (cand := cand) (c := c) st s (ω 0) with h' | ⟨T', hT', h', -⟩
      · exact Or.inl (h' ▸ h)
      · rw [h'] at h
        rcases mem_insert.1 h with rfl | h
        · exact Or.inr (hσ _ _ _ hT').ge
        · exact Or.inl h
    · exact Or.inr (by omega)

/-- `Σ_ω` over `Fin (m + 1) → Fin K` with the uniform law, split at the first coordinate. -/
theorem sum_unif_cons {m : ℕ} (f : (Fin (m + 1) → Fin K) → ℝ) :
    ∑ ω, pw (unifP (m + 1) K) ω * f ω =
      ∑ a : Fin K, (1 / (K : ℝ)) * ∑ ω : Fin m → Fin K, pw (unifP m K) ω * f (Fin.cons a ω) := by
  rw [Seq.sum_cons]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun ω _ => ?_
  unfold pw
  rw [Fin.prod_univ_succ]
  simp only [unifP]
  ring

theorem pw_unif_nonneg {m : ℕ} (ω : Fin m → Fin K) : 0 ≤ pw (unifP m K) ω :=
  prod_nonneg fun _ _ => by unfold unifP; positivity

/-- One uniform pick hits a given element with probability at most `1/|A|`. -/
theorem sum_pick_le_gen {M : ℕ} {A : Finset β} (hA : 0 < A.card) (hdvd : A.card ∣ M) (T : β) :
    ∑ a : Fin M, (1 / (M : ℝ)) * (if pick A (a : ℕ) = some T then 1 else 0) ≤ 1 / A.card := by
  by_cases hT : T ∈ A
  · rw [← mul_sum, sum_boole]
    have hc := card_pick hdvd hT
    rw [hc]
    rcases Nat.eq_zero_or_pos M with hM | hM
    · subst hM; simp
    · rw [Nat.cast_div hdvd (by positivity)]
      have : (M : ℝ) ≠ 0 := by positivity
      field_simp
      rfl
  · have : ∀ a : Fin M, pick A (a : ℕ) ≠ some T := fun a h => hT (pick_mem h)
    simp only [this, if_false, mul_zero, sum_const_zero]
    positivity

open Classical in
/-- **Property B4** of §9.2 (in the form of a statement over the greedy coins). -/
theorem grun_B4 (hσ : ∀ i M T, T ∈ cand i M → σ T = i) (hc : 0 < c)
    (hdvd : ∀ i M, c ≤ (cand i M).card → (cand i M).card ∣ K) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (S : Finset β), (∀ T ∈ S, T ∉ s.1 → st ≤ σ T) →
      Set.InjOn σ S →
      ∑ ω : Fin m → Fin K, pw (unifP m K) ω * (if S ⊆ (grun cand c K st m s ω).1 then 1 else 0) ≤
        (1 / (c : ℝ)) ^ (S \ s.1).card := by
  have hc0 : (0 : ℝ) < c := by exact_mod_cast hc
  have hpow0 : ∀ t : ℕ, 0 ≤ (1 / (c : ℝ)) ^ t := fun t => by positivity
  intro m
  induction m with
  | zero =>
    intro st s S _ _
    rw [Fintype.sum_unique]
    have hpw : pw (unifP 0 K) (default : Fin 0 → Fin K) = 1 := by
      unfold pw; exact Fintype.prod_empty _
    rw [hpw, one_mul]
    by_cases h : S ⊆ s.1
    · have h' : S ⊆ (grun cand c K st 0 s default).1 := h
      rw [if_pos h', sdiff_eq_empty_iff_subset.2 h, card_empty, pow_zero]
    · have h' : ¬ S ⊆ (grun cand c K st 0 s default).1 := h
      rw [if_neg h']; exact hpow0 _
  | succ m ih =>
    intro st s S hS hinj
    rw [sum_unif_cons]
    simp only [grun, Fin.cons_zero, Fin.tail_cons]
    set t := (S \ s.1).card
    by_cases hT0 : ∃ T0 ∈ S \ s.1, σ T0 = st
    · obtain ⟨T0, hT0S, hσ0⟩ := hT0
      obtain ⟨hT0S', hT0s⟩ := mem_sdiff.1 hT0S
      have ht : 1 ≤ t := card_pos.2 ⟨T0, hT0S⟩
      -- each coin: either `T0` is chosen (then IH with `t − 1`), or the probability is `0`
      have hper : ∀ a : Fin K, ∑ ω : Fin m → Fin K, pw (unifP m K) ω *
          (if S ⊆ (grun cand c K (st + 1) m (gupd cand c st s (a : ℕ)) ω).1 then 1 else 0) ≤
          (if pick (cand st s.1) (a : ℕ) = some T0 ∧ ¬ (s.2 = true ∨ (cand st s.1).card < c)
            then 1 else 0) * (1 / (c : ℝ)) ^ (t - 1) := by
        intro a
        rcases gupd_fst (cand := cand) (c := c) st s (a : ℕ) with h' | ⟨T', hT', h', hpk, hnf⟩
        · -- nothing was added: `T0` can never be added later
          refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_))
            (mul_nonneg ind_nonneg' (hpow0 _))
          rw [if_neg, mul_zero]
          intro hsub
          rcases grun_sub hσ m (st + 1) _ ω T0 (hsub hT0S') with h | h
          · rw [h'] at h; exact hT0s h
          · omega
        · by_cases hTT : T' = T0
          · subst hTT
            rw [if_pos ⟨hpk, hnf⟩, one_mul]
            have hS' : ∀ T ∈ S, T ∉ (gupd cand c st s (a : ℕ)).1 → st + 1 ≤ σ T := by
              intro T hT hTn
              rw [h'] at hTn
              have hne : T ≠ T' := fun h => hTn (h ▸ mem_insert_self _ _)
              have hTs : T ∉ s.1 := fun h => hTn (mem_insert_of_mem h)
              have h1 := hS T hT hTs
              have h2 : σ T ≠ st := fun h => hne (hinj hT hT0S' (h.trans hσ0.symm))
              omega
            refine (ih (st + 1) _ S hS' hinj).trans (le_of_eq ?_)
            rw [h']
            congr 1
            have : S \ insert T' s.1 = (S \ s.1).erase T' := by
              ext x; simp only [mem_sdiff, mem_insert, mem_erase]; tauto
            rw [this, card_erase_of_mem hT0S]
          · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_))
              (mul_nonneg ind_nonneg' (hpow0 _))
            rw [if_neg, mul_zero]
            intro hsub
            rcases grun_sub hσ m (st + 1) _ ω T0 (hsub hT0S') with h | h
            · rw [h'] at h
              rcases mem_insert.1 h with h | h
              · exact hTT h.symm
              · exact hT0s h
            · omega
      calc ∑ a : Fin K, (1 / (K : ℝ)) * ∑ ω : Fin m → Fin K, pw (unifP m K) ω *
            (if S ⊆ (grun cand c K (st + 1) m (gupd cand c st s (a : ℕ)) ω).1 then 1 else 0)
          ≤ ∑ a : Fin K, (1 / (K : ℝ)) *
            ((if pick (cand st s.1) (a : ℕ) = some T0 ∧ ¬ (s.2 = true ∨ (cand st s.1).card < c)
              then 1 else 0) * (1 / (c : ℝ)) ^ (t - 1)) :=
            sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hper a) (by positivity)
        _ = (∑ a : Fin K, (1 / (K : ℝ)) *
            (if pick (cand st s.1) (a : ℕ) = some T0 ∧ ¬ (s.2 = true ∨ (cand st s.1).card < c)
              then 1 else 0)) * (1 / (c : ℝ)) ^ (t - 1) := by
            rw [sum_mul]; exact sum_congr rfl fun a _ => by ring
        _ ≤ (1 / (c : ℝ)) * (1 / (c : ℝ)) ^ (t - 1) := by
            refine mul_le_mul_of_nonneg_right ?_ (hpow0 _)
            by_cases hnf : s.2 = true ∨ (cand st s.1).card < c
            · simp only [hnf, not_true_eq_false, and_false, if_false, mul_zero, sum_const_zero]
              positivity
            · push_neg at hnf
              have hcard : c ≤ (cand st s.1).card := hnf.2
              have hA : 0 < (cand st s.1).card := lt_of_lt_of_le hc hcard
              have h1 := sum_pick_le_gen hA (hdvd st s.1 hcard) T0
              refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left
                (ite_one_zero_mono (fun h => h.1)) (by positivity)) (h1.trans ?_)
              exact one_div_le_one_div_of_le hc0 (by exact_mod_cast hcard)
        _ = (1 / (c : ℝ)) ^ t := by
            rw [← pow_succ']; congr 1; omega
    · -- no element of `S ∖ s` belongs to step `st`
      push_neg at hT0
      have hS' : ∀ a : Fin K, ∀ T ∈ S, T ∉ (gupd cand c st s (a : ℕ)).1 → st + 1 ≤ σ T := by
        intro a T hT hTn
        have hTs : T ∉ s.1 := by
          rcases gupd_fst (cand := cand) (c := c) st s (a : ℕ) with h' | ⟨T', -, h', -⟩
          · rwa [h'] at hTn
          · rw [h'] at hTn; exact fun h => hTn (mem_insert_of_mem h)
        have h1 := hS T hT hTs
        have h2 := hT0 T (mem_sdiff.2 ⟨hT, hTs⟩)
        omega
      have hsd : ∀ a : Fin K, S \ (gupd cand c st s (a : ℕ)).1 = S \ s.1 := by
        intro a
        rcases gupd_fst (cand := cand) (c := c) st s (a : ℕ) with h' | ⟨T', hT', h', -⟩
        · rw [h']
        · rw [h']
          ext x
          simp only [mem_sdiff, mem_insert]
          constructor
          · rintro ⟨hx, hx'⟩; exact ⟨hx, fun h => hx' (Or.inr h)⟩
          · rintro ⟨hx, hx'⟩
            refine ⟨hx, fun h => ?_⟩
            rcases h with rfl | h
            · exact hT0 x (mem_sdiff.2 ⟨hx, hx'⟩) (hσ _ _ _ hT')
            · exact hx' h
      calc ∑ a : Fin K, (1 / (K : ℝ)) * ∑ ω : Fin m → Fin K, pw (unifP m K) ω *
            (if S ⊆ (grun cand c K (st + 1) m (gupd cand c st s (a : ℕ)) ω).1 then 1 else 0)
          ≤ ∑ a : Fin K, (1 / (K : ℝ)) * (1 / (c : ℝ)) ^ t := by
            refine sum_le_sum fun a _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := ih (st + 1) _ S (hS' a) hinj
            rwa [hsd a] at this
        _ ≤ (1 / (c : ℝ)) ^ t := by
            rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            rcases Nat.eq_zero_or_pos K with hK | hK
            · subst hK; simp only [Nat.cast_zero, zero_mul]; exact hpow0 _
            · rw [mul_one_div_cancel (by exact_mod_cast hK.ne'), one_mul]

end KSSS.Sec9
