/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.ProcessModel

/-!
# §8: the stopped process is well-distributed (first step of the proof of Lemma 8.6)

The proof of Lemma 8.6 starts from the observation that, as long as `|𝒜(t)| ≥ a`, every specific
set of `s` triangles is contained in the chosen set `𝒞(τ)` (`τ` the first bad time) with
probability at most `(L/a)^s` (the paper: `(O(n^{4β}|E|/|𝒜|))^s`).

* `pProb_forall_le`: in a finite product space, if for every `i ∈ s` the event `F i` only depends
  on the coordinates `≤ i` and has conditional probability `≤ q i` given the coordinates `< i`,
  then `P(∀ i ∈ s, F i) ≤ ∏_{i ∈ s} q i`;
* `cStop`: the chosen set stopped at the first time `t` at which `Good t` fails (capped at `L`);
  `mem_cStop`: every triangle of `cStop` was picked at a good time;
* **`cStop_wd`**: if `Good t (state at t)` forces `|𝒜(t)| ≥ a > 0`, then
  `P(𝒰 ⊆ cStop) ≤ ∏_{T ∈ 𝒰} r_T` with `r_T = L/a` for `T ∈ 𝒜(0)` and `r_T = 0` otherwise.
-/

@[expose] public section

namespace KSSS.Process

open Finset Pseudorandom

/-! ### A product bound in finite product spaces -/

section Product

variable {α : Type*} [Fintype α] {n : ℕ}

open Classical in
/-- **Sequential product bound.** -/
theorem pProb_forall_le {P : Fin n → α → ℝ} (hP : IsPMF P) (F : Fin n → (Fin n → α) → Prop)
    (q : Fin n → ℝ) (s : Finset (Fin n)) (hF : ∀ i ∈ s, Adapted ((i : ℕ) + 1) (F i))
    (hq0 : ∀ i ∈ s, 0 ≤ q i)
    (hq : ∀ i ∈ s, ∀ ω : Fin n → α,
      ∑ a, P i a * (if F i (Function.update ω i a) then 1 else 0) ≤ q i) :
    pProb P (fun ω => ∀ i ∈ s, F i ω) ≤ ∏ i ∈ s, q i := by
  induction s using Finset.induction_on_max with
  | empty => simpa using pProb_le_one hP (fun ω => ∀ i ∈ (∅ : Finset (Fin n)), F i ω)
  | insert m s hlt ih =>
    have hms : m ∉ s := fun h => lt_irrefl _ (hlt m h)
    rw [prod_insert hms]
    have ih' := ih (fun i hi => hF i (mem_insert_of_mem hi))
      (fun i hi => hq0 i (mem_insert_of_mem hi)) (fun i hi => hq i (mem_insert_of_mem hi))
    -- the events of `s` do not see the coordinate `m`
    have hupd : ∀ (ω : Fin n → α) (a : α), (∀ i ∈ s, F i (Function.update ω m a)) ↔
        ∀ i ∈ s, F i ω := by
      intro ω a
      have key : ∀ i ∈ s, F i (Function.update ω m a) = F i ω := by
        intro i hi
        refine hF i (mem_insert_of_mem hi) _ _ fun j hj => ?_
        have : j ≠ m := by
          intro h
          rw [h] at hj
          have := hlt i hi
          rw [Fin.lt_def] at this; omega
        exact Function.update_of_ne this a ω
      exact ⟨fun h i hi => (key i hi) ▸ h i hi, fun h i hi => (key i hi).symm ▸ h i hi⟩
    have e1 : pProb P (fun ω => ∀ i ∈ insert m s, F i ω) =
        pE P (fun ω => if (∀ i ∈ insert m s, F i ω) then (1 : ℝ) else 0) :=
      pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)
    have e2 : pProb P (fun ω => ∀ i ∈ s, F i ω) =
        pE P (fun ω => if (∀ i ∈ s, F i ω) then (1 : ℝ) else 0) :=
      pProb_eq_pE _ _ (fun ω h => if_pos h) (fun ω h => if_neg h)
    rw [e1, ← pE_resample hP m]
    rw [e2] at ih'
    have hle : ∀ ω : Fin n → α,
        ∑ a, P m a * (if (∀ i ∈ insert m s, F i (Function.update ω m a)) then (1 : ℝ) else 0) ≤
          q m * (if (∀ i ∈ s, F i ω) then 1 else 0) := by
      intro ω
      by_cases hs : ∀ i ∈ s, F i ω
      · rw [if_pos hs, mul_one]
        refine le_trans (le_of_eq (sum_congr rfl fun a _ => ?_)) (hq m (mem_insert_self m s) ω)
        congr 1
        by_cases hm : F m (Function.update ω m a)
        · rw [if_pos hm, if_pos]
          intro i hi
          rcases mem_insert.1 hi with rfl | hi
          · exact hm
          · exact (hupd ω a).2 hs i hi
        · rw [if_neg hm, if_neg]
          intro h; exact hm (h m (mem_insert_self m s))
      · rw [if_neg hs, mul_zero]
        refine le_of_eq (sum_eq_zero fun a _ => ?_)
        rw [if_neg, mul_zero]
        intro h
        exact hs ((hupd ω a).1 fun i hi => h i (mem_insert_of_mem hi))
    calc pE P (fun ω => ∑ a, P m a *
          (if (∀ i ∈ insert m s, F i (Function.update ω m a)) then (1 : ℝ) else 0))
        ≤ pE P (fun ω => q m * (if (∀ i ∈ s, F i ω) then 1 else 0)) := pE_mono hP hle
      _ = q m * pE P (fun ω => if (∀ i ∈ s, F i ω) then 1 else 0) := pE_const_mul _ _
      _ ≤ q m * ∏ i ∈ s, q i := mul_le_mul_of_nonneg_left ih' (hq0 m (mem_insert_self m s))

end Product

variable {V : Type*} [DecidableEq V]

/-! ### The stopped chosen set -/

open Classical in
/-- `𝒞(τ)` for the first time `τ ≤ L` at which `Good τ` fails (`τ = L` if there is none). -/
noncomputable def cStop (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (Good : ℕ → PState V → Prop) (ω : Fin L → Fin M) : Finset (Finset V) :=
  ((range (L + 1)).filter (fun t => ∀ i < t, Good i (run 𝔍 A0 i ω))).biUnion
    (fun t => (run 𝔍 A0 t ω).C)

/-- Every chosen triangle was picked at an earlier step. -/
theorem mem_C_run (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (ω : Fin L → Fin M) (t : ℕ) (T : Finset V) (hT : T ∈ (run 𝔍 A0 t ω).C) :
    ∃ i : Fin L, (i : ℕ) < t ∧ pick (run 𝔍 A0 i ω).A ((ω i : Fin M) : ℕ) = some T := by
  induction t with
  | zero => simp [run] at hT
  | succ t ih =>
    simp only [run] at hT
    split_ifs at hT with h
    · rcases hp : pick (run 𝔍 A0 t ω).A ((ω ⟨t, h⟩ : Fin M) : ℕ) with _ | T'
      · unfold step at hT
        rw [hp] at hT
        obtain ⟨i, hi, h'⟩ := ih hT
        exact ⟨i, by omega, h'⟩
      · rw [step_of_pick hp] at hT
        rcases mem_insert.1 hT with rfl | hT
        · exact ⟨⟨t, h⟩, by simp, hp⟩
        · obtain ⟨i, hi, h'⟩ := ih hT
          exact ⟨i, by omega, h'⟩
    · obtain ⟨i, hi, h'⟩ := ih hT
      exact ⟨i, by omega, h'⟩

/-- Every triangle of `cStop` was picked at a good time. -/
theorem mem_cStop {𝔍 : Finset (Finset (Finset V))} {A0 : Finset (Finset V)} {L M : ℕ}
    {Good : ℕ → PState V → Prop} {ω : Fin L → Fin M} {T : Finset V}
    (hT : T ∈ cStop 𝔍 A0 Good ω) :
    ∃ i : Fin L, Good i (run 𝔍 A0 i ω) ∧ pick (run 𝔍 A0 i ω).A ((ω i : Fin M) : ℕ) = some T := by
  classical
  unfold cStop at hT
  obtain ⟨t, ht, hTt⟩ := mem_biUnion.1 hT
  obtain ⟨_, hg⟩ := mem_filter.1 ht
  obtain ⟨i, hi, hp⟩ := mem_C_run 𝔍 A0 ω t T hTt
  exact ⟨i, hg i hi, hp⟩

/-- Before the first bad time the chosen set lies in `cStop`. -/
theorem C_subset_cStop (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (Good : ℕ → PState V → Prop) (ω : Fin L → Fin M) {t : ℕ} (ht : t ≤ L)
    (hg : ∀ i < t, Good i (run 𝔍 A0 i ω)) : (run 𝔍 A0 t ω).C ⊆ cStop 𝔍 A0 Good ω := by
  classical
  intro T hT
  unfold cStop
  exact mem_biUnion.2 ⟨t, mem_filter.2 ⟨mem_range.2 (by omega), hg⟩, hT⟩

/-- `cStop ⊆ 𝒜(0)`. -/
theorem cStop_subset (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L M : ℕ}
    (Good : ℕ → PState V → Prop) (ω : Fin L → Fin M) : cStop 𝔍 A0 Good ω ⊆ A0 := by
  intro T hT
  obtain ⟨i, _, hp⟩ := mem_cStop hT
  exact run_A_subset 𝔍 A0 ω i (pick_mem hp)

/-- One uniform pick hits a given triangle with probability at most `1/|𝒜|`. -/
theorem sum_pick_le {M : ℕ} {A : Finset (Finset V)} (hA : 0 < A.card) (hdvd : A.card ∣ M)
    (T : Finset V) :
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
/-- **The stopped process is well-distributed.** If `Good t` at the state at time `t` forces
`|𝒜(t)| ≥ a > 0`, then a specific set `𝒰` of triangles lies in `cStop` with probability at most
`∏_{T ∈ 𝒰} r_T`, `r_T = L/a` for `T ∈ 𝒜(0)`, `r_T = 0` otherwise. -/
theorem cStop_wd (𝔍 : Finset (Finset (Finset V))) (A0 : Finset (Finset V)) {L : ℕ}
    (Good : ℕ → PState V → Prop) {a : ℝ} (ha : 0 < a)
    (hgood : ∀ (t : ℕ) (ω : Fin L → Fin A0.card.factorial),
      Good t (run 𝔍 A0 t ω) → a ≤ (run 𝔍 A0 t ω).A.card)
    (U : Finset (Finset V)) :
    pProb (unifP L A0.card.factorial) (fun ω => U ⊆ cStop 𝔍 A0 Good ω) ≤
      ∏ T ∈ U, (if T ∈ A0 then (L : ℝ) / a else 0) := by
  set M := A0.card.factorial
  have hM : 0 < M := Nat.factorial_pos _
  have hP := isPMF_unifP (L := L) hM
  by_cases hU : U ⊆ A0
  · rw [prod_congr rfl fun T hT => if_pos (hU hT), prod_const]
    -- the event is covered by the assignments of picking times
    set Ev : (U → Fin L) → (Fin L → Fin M) → Prop := fun f ω =>
      ∀ T : U, Good (f T) (run 𝔍 A0 (f T) ω) ∧
        pick (run 𝔍 A0 (f T) ω).A ((ω (f T) : Fin M) : ℕ) = some T.1 with hEv
    have hcov : ∀ ω : Fin L → Fin M, U ⊆ cStop 𝔍 A0 Good ω →
        ∃ f ∈ (univ : Finset (U → Fin L)), Ev f ω := by
      intro ω hω
      have h : ∀ T : U, ∃ i : Fin L, Good i (run 𝔍 A0 i ω) ∧
          pick (run 𝔍 A0 i ω).A ((ω i : Fin M) : ℕ) = some T.1 := fun T => mem_cStop (hω T.2)
      choose f hf using h
      exact ⟨f, mem_univ _, hf⟩
    -- each assignment has probability at most `a^{-|𝒰|}`
    have hone : ∀ f : U → Fin L, pProb (unifP L M) (Ev f) ≤ (1 / a) ^ U.card := by
      intro f
      set s := (univ : Finset U).image f
      set F : Fin L → (Fin L → Fin M) → Prop := fun i ω =>
        Good i (run 𝔍 A0 i ω) ∧ ∀ T : U, f T = i →
          pick (run 𝔍 A0 i ω).A ((ω i : Fin M) : ℕ) = some T.1 with hFdef
      set q : Fin L → ℝ := fun i => (1 / a) ^ ((univ : Finset U).filter (fun T => f T = i)).card
      have hq0 : ∀ i ∈ s, 0 ≤ q i := fun i _ => pow_nonneg (by positivity) _
      have hFad : ∀ i ∈ s, Adapted ((i : ℕ) + 1) (F i) := by
        intro i _ ω ω' h
        have h1 : run 𝔍 A0 i ω = run 𝔍 A0 i ω' :=
          run_adapted 𝔍 A0 i ω ω' fun j hj => h j (by omega)
        have h2 : ω i = ω' i := h i (by omega)
        simp only [hFdef, h1, h2]
      have hq : ∀ i ∈ s, ∀ ω : Fin L → Fin M,
          ∑ b, unifP L M i b * (if F i (Function.update ω i b) then 1 else 0) ≤ q i := by
        intro i hi ω
        have hrun : ∀ b : Fin M, run 𝔍 A0 i (Function.update ω i b) = run 𝔍 A0 i ω := by
          intro b
          refine run_adapted 𝔍 A0 i _ _ fun j hj => ?_
          have : j ≠ i := by intro h; subst h; omega
          exact Function.update_of_ne this b ω
        set S := run 𝔍 A0 i ω
        obtain ⟨T0, -, hT0⟩ := mem_image.1 hi
        by_cases h2 : ∃ T1 : U, f T1 = i ∧ T1 ≠ T0
        · -- two triangles at the same time: impossible
          obtain ⟨T1, hT1, hne⟩ := h2
          refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) (hq0 i hi)
          rw [if_neg, mul_zero]
          rintro ⟨_, hpk⟩
          have e0 := hpk T0 hT0
          have e1 := hpk T1 hT1
          rw [e0] at e1
          exact hne (Subtype.ext (Option.some.inj e1).symm)
        · push_neg at h2
          have hfib : (univ : Finset U).filter (fun T => f T = i) = {T0} := by
            ext T
            simp only [mem_filter, mem_univ, true_and, mem_singleton]
            exact ⟨fun h => by_contra fun h' => h' (h2 T h), fun h => h ▸ hT0⟩
          have hqi : q i = 1 / a := by simp only [q, hfib, card_singleton, pow_one]
          rw [hqi]
          by_cases hG : Good i S
          · have haA := hgood i ω hG
            have hApos : 0 < S.A.card := by
              have : (0 : ℝ) < S.A.card := lt_of_lt_of_le ha haA
              exact_mod_cast this
            have hdvd := card_A_dvd 𝔍 A0 ω i hApos
            calc ∑ b, unifP L M i b * (if F i (Function.update ω i b) then (1 : ℝ) else 0)
                ≤ ∑ b : Fin M, (1 / (M : ℝ)) * (if pick S.A (b : ℕ) = some T0.1 then 1 else 0) := by
                  refine sum_le_sum fun b _ => ?_
                  unfold unifP
                  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
                  by_cases hF : F i (Function.update ω i b)
                  · rw [if_pos hF, if_pos]
                    have := hF.2 T0 hT0
                    rwa [hrun b, Function.update_self] at this
                  · rw [if_neg hF]; split_ifs <;> norm_num
              _ ≤ 1 / (S.A.card : ℝ) := sum_pick_le hApos hdvd T0.1
              _ ≤ 1 / a := one_div_le_one_div_of_le ha haA
          · refine le_trans (le_of_eq (sum_eq_zero fun b _ => ?_)) (by positivity)
            rw [if_neg, mul_zero]
            rintro ⟨hg, _⟩
            rw [hrun b] at hg
            exact hG hg
      have hmain := pProb_forall_le hP F q s hFad hq0 (fun i hi ω => by convert hq i hi ω using 4)
      have hprod : ∏ i ∈ s, q i = (1 / a) ^ U.card := by
        simp only [q]
        rw [prod_pow_eq_pow_sum, ← card_eq_sum_card_image f univ, card_univ, Fintype.card_coe]
      refine le_trans (pProb_mono hP fun ω hω => ?_) (hmain.trans (le_of_eq hprod))
      intro i hi
      obtain ⟨T0, -, rfl⟩ := mem_image.1 hi
      refine ⟨(hω T0).1, fun T hT => ?_⟩
      rw [← hT]; exact (hω T).2
    calc pProb (unifP L M) (fun ω => U ⊆ cStop 𝔍 A0 Good ω)
        ≤ pProb (unifP L M) (fun ω => ∃ f ∈ (univ : Finset (U → Fin L)), Ev f ω) :=
          pProb_mono hP hcov
      _ ≤ ∑ f : U → Fin L, pProb (unifP L M) (Ev f) := pProb_exists_le hP _ _
      _ ≤ ∑ _f : U → Fin L, (1 / a) ^ U.card := sum_le_sum fun f _ => hone f
      _ = ((L : ℝ) / a) ^ U.card := by
          rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin,
            nsmul_eq_mul]
          push_cast
          rw [div_eq_mul_one_div (L : ℝ) a, mul_pow]
  · obtain ⟨T, hTU, hTA⟩ := not_subset.1 hU
    rw [prod_eq_zero hTU (if_neg hTA)]
    refine le_of_eq ?_
    unfold pProb
    refine sum_eq_zero fun ω _ => ?_
    have h' : ¬ U ⊆ cStop 𝔍 A0 Good ω := fun h => hTA (cStop_subset 𝔍 A0 Good ω (h hTU))
    simp [h']

end KSSS.Process
