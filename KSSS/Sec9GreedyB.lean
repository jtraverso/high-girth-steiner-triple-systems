/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Greedy

/-!
# §9.2: the greedy procedure, generic properties (invariants, B4 for all sets, B2 reduction)

* `grun_mono`: the chosen set only grows;
* `grun_inv`: a property of the chosen set preserved by adding any candidate holds at the end;
* `grun_lab`: chosen triangles have pairwise distinct step labels `σ`, all `< st + m`;
* **`grun_B4_all`**: `Pr[S ⊆ 𝓜†] ≤ (1/c)^{|S|}` for *every* set `S` (if `σ` is not injective
  on `S`, the event is empty);
* **`grun_cover`**: if the candidate sets are antitone in the chosen set and, at the final
  chosen set, every step `i < b` of the run has at least `c > 0` candidates, then every such step
  chooses one of its candidates (the deterministic half of B2).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process

variable {β : Type*} [DecidableEq β]
variable {cand : ℕ → Finset β → Finset β} {c K : ℕ} {σ : β → ℕ}

theorem gupd_mono (i : ℕ) (s : Finset β × Bool) (a : ℕ) : s.1 ⊆ (gupd cand c i s a).1 := by
  rcases gupd_fst (cand := cand) (c := c) i s a with h | ⟨T, -, h, -⟩
  · rw [h]
  · rw [h]; exact subset_insert _ _

/-- The chosen set only grows. -/
theorem grun_mono : ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K),
    s.1 ⊆ (grun cand c K st m s ω).1 := by
  intro m
  induction m with
  | zero => intro st s ω; exact subset_refl _
  | succ m ih =>
    intro st s ω
    exact (gupd_mono st s (ω 0)).trans (ih (st + 1) _ (Fin.tail ω))

/-- A property preserved by adding a candidate holds for the final chosen set. -/
theorem grun_inv (J : Finset β → Prop) (hJ : ∀ i M T, J M → T ∈ cand i M → J (insert T M)) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K), J s.1 →
      J (grun cand c K st m s ω).1 := by
  intro m
  induction m with
  | zero => intro st s ω h; exact h
  | succ m ih =>
    intro st s ω h
    refine ih (st + 1) _ (Fin.tail ω) ?_
    rcases gupd_fst (cand := cand) (c := c) st s (ω 0) with h' | ⟨T, hT, h', -⟩
    · rw [h']; exact h
    · rw [h']; exact hJ st s.1 T h hT

/-- Chosen triangles have pairwise distinct labels, all `< st + m`. -/
theorem grun_lab (hσ : ∀ i M T, T ∈ cand i M → σ T = i) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K),
      (∀ T ∈ s.1, σ T < st) → Set.InjOn σ s.1 →
      (∀ T ∈ (grun cand c K st m s ω).1, σ T < st + m) ∧
        Set.InjOn σ (grun cand c K st m s ω).1 := by
  intro m
  induction m with
  | zero => intro st s ω h1 h2; exact ⟨fun T hT => by simpa using h1 T hT, h2⟩
  | succ m ih =>
    intro st s ω h1 h2
    have key : (∀ T ∈ (gupd cand c st s (ω 0)).1, σ T < st + 1) ∧
        Set.InjOn σ (gupd cand c st s (ω 0)).1 := by
      rcases gupd_fst (cand := cand) (c := c) st s (ω 0) with h' | ⟨T, hT, h', -⟩
      · rw [h']; exact ⟨fun T hT => (h1 T hT).trans (lt_add_one st), h2⟩
      · rw [h']
        have hTs : σ T = st := hσ _ _ _ hT
        refine ⟨fun T' hT' => ?_, ?_⟩
        · rcases mem_insert.1 hT' with rfl | hT'
          · omega
          · exact (h1 T' hT').trans (lt_add_one st)
        · intro x hx y hy hxy
          rw [coe_insert] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · have := h1 y hy; omega
          · have := h1 x hx; omega
          · exact h2 hx hy hxy
    have := ih (st + 1) _ (Fin.tail ω) key.1 key.2
    refine ⟨fun T hT => ?_, this.2⟩
    have h := this.1 T hT
    show σ T < st + (m + 1)
    omega

open Classical in
/-- **Property B4 for every set `S`**, starting from the empty choice at step `0`. -/
theorem grun_B4_all (hσ : ∀ i M T, T ∈ cand i M → σ T = i) (hc : 0 < c)
    (hdvd : ∀ i M, c ≤ (cand i M).card → (cand i M).card ∣ K) (m : ℕ) (S : Finset β) :
    ∑ ω : Fin m → Fin K, pw (unifP m K) ω *
        (if S ⊆ (grun cand c K 0 m (∅, false) ω).1 then 1 else 0) ≤
      (1 / (c : ℝ)) ^ S.card := by
  by_cases hinj : Set.InjOn σ S
  · have h := grun_B4 hσ hc hdvd m 0 (∅, false) S (fun T _ _ => Nat.zero_le _) hinj
    simpa using h
  · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity)
    rw [if_neg, mul_zero]
    intro hS
    have hl := (grun_lab (cand := cand) (c := c) (K := K) hσ m 0 (∅, false) ω
      (fun T hT => absurd hT (notMem_empty T)) (by simp)).2
    exact hinj (hl.mono (by exact_mod_cast hS))

/-- **B2, deterministic half.** If the candidate sets are antitone in the chosen set and every
step `i ∈ [st, b)` has at least `c > 0` candidates even at the final chosen set, then every such
step (within the `m` steps of the run) chooses one of its candidates. -/
theorem grun_cover (hanti : ∀ i M M', M ⊆ M' → cand i M' ⊆ cand i M) (hc : 0 < c) :
    ∀ (m st : ℕ) (s : Finset β × Bool) (ω : Fin m → Fin K) (b : ℕ), s.2 = false →
      (∀ i, st ≤ i → i < b → c ≤ (cand i (grun cand c K st m s ω).1).card) →
        ∀ i, st ≤ i → i < b → i < st + m → ∃ T ∈ (grun cand c K st m s ω).1, ∃ M, T ∈ cand i M := by
  intro m
  induction m with
  | zero => intro st s ω b _ _ i h1 _ h2; omega
  | succ m ih =>
    intro st s ω b hs hcand i hi1 hi2 hi3
    set s' := gupd cand c st s (ω 0) with hs'
    have hres : grun cand c K st (m + 1) s ω = grun cand c K (st + 1) m s' (Fin.tail ω) := rfl
    rw [hres] at hcand ⊢
    have hfin := grun_mono (cand := cand) (c := c) (K := K) m (st + 1) s' (Fin.tail ω)
    have hc0 : c ≤ (cand st s.1).card := by
      refine (hcand st le_rfl (by omega)).trans (card_le_card (hanti st _ _ ?_))
      exact (gupd_mono st s (ω 0)).trans hfin
    have hpos : 0 < (cand st s.1).card := lt_of_lt_of_le hc hc0
    have hnf : ¬ (s.2 = true ∨ (cand st s.1).card < c) := by
      rw [hs]; push_neg; exact ⟨by simp, hc0⟩
    obtain ⟨T, hTp⟩ : ∃ T, pick (cand st s.1) ((ω 0 : Fin K) : ℕ) = some T := by
      unfold pick; rw [dif_pos hpos]; exact ⟨_, rfl⟩
    have hTc : T ∈ cand st s.1 := pick_mem hTp
    have hs'eq : s' = (insert T s.1, false) := by
      rw [hs']; unfold gupd; rw [if_neg hnf, hTp]; rfl
    have hs'2 : s'.2 = false := by rw [hs'eq]
    rcases Nat.lt_or_ge i (st + 1) with hi | hi
    · have hi' : i = st := by omega
      subst hi'
      refine ⟨T, hfin ?_, s.1, hTc⟩
      rw [hs'eq]; exact mem_insert_self _ _
    · exact ih (st + 1) s' (Fin.tail ω) b hs'2 (fun i' h1 h2 => hcand i' (by omega) h2) i hi hi2
        (by omega)

end KSSS.Sec9
