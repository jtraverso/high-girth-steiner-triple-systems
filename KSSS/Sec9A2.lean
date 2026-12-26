/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9Good
public import KSSS.Sec9AsmD

/-!
# §9.2: property A2 for the process output

Proof of Prop. 9.6, §9.1–9.2: "avoidance of all configurations in `⋃ 𝔍*_j` implies avoidance of
all configurations in `⋃ 𝔍_j`", and hence (with IG2 and IG4) avoidance of `⋃ 𝔉_j` by
`𝓘 ∪ 𝓓 ∪ 𝓜*` (issue 58(f)).

* **`Jcfg_cover`**: every configuration of `𝔍_j` (`Jcfg`) contains a configuration of some
  `𝔍*_{j'}` (`Jout`), `4 ≤ j' ≤ j`: either it survives the redundancy removal of round `j − 4`
  (then it is in `𝔊 ⊆ 𝔍*_j`), or it contains a configuration of an earlier `𝔍*_{j'}`;
* **`avoidsF_of_Jout`**: if `𝓜* ⊆ 𝒜*` contains no configuration of `⋃_j 𝔍*_j`, `𝓘 ∪ 𝓓` avoids
  `⋃ 𝔉_j` (IG2) and no `T ∈ 𝒜*` completes a configuration with `𝓘 ∪ 𝓓` (IG4), then
  `𝓘 ∪ 𝓓 ∪ 𝓜*` avoids `⋃ 𝔉_j` (split a configuration `𝒮'' ⊆ 𝓘 ∪ 𝓓 ∪ 𝓜*` into its part
  `𝒮` in `𝓜*` and the rest; `|𝒮| ≤ 1` contradicts IG2/IG4, `|𝒮| ≥ 2` gives `𝒮 ∈ 𝔍_{|𝒮|+2}`);
* **`avoidsF_run`**: the same for the output of the process of Theorem 8.1 (`run`) with the
  forbidden family `⋃_j 𝔍*_j` (its invariant), at every time and every outcome of the coins;
  `avoidsF_MsOf` for `𝓜* = MsOf` with `𝒜* = AsOf` (IG4 for `𝒜 ⊇ 𝒜*`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.RegT KSSS.RegC KSSS.Reg KSSS.Process

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Every configuration of `𝔍_j` contains a configuration of some `𝔍*_{j'}`, `j' ≤ j`.** -/
theorem Jcfg_cover (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (As ID : Finset (Finset V))
    {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) {j : ℕ} (hj : 4 ≤ j) (hjT : j - 4 < T)
    {𝒮 : Finset (Finset V)} (h𝒮 : 𝒮 ∈ Jcfg g F As ID j) :
    ∃ j' ∈ Icc 4 j, ∃ 𝒮' ∈ Jout g F As ID T e j', 𝒮' ⊆ 𝒮 := by
  have h𝒮As : 𝒮 ⊆ As := by
    simp only [Jcfg, mem_filter, mem_powersetCard] at h𝒮
    exact h𝒮.1.1
  obtain ⟨S, hS⟩ := exists_map_embW As h𝒮As
  have hrj : j - 4 + 4 = j := by omega
  have hSl : S ∈ liftF As (Jcfg g F As ID (j - 4 + 4)) := by
    rw [mem_liftF, hS, hrj]; exact h𝒮
  by_cases hmin : ∀ r' ∈ range (j - 4), ∀ S' ∈ Jst g F As ID T e (j - 4) r', ¬ S' ⊆ S
  · have hG : S ∈ Gred g F As ID (Jst g F As ID T e (j - 4)) (j - 4) := mem_filter.2 ⟨hSl, hmin⟩
    refine ⟨j, mem_Icc.2 ⟨hj, le_rfl⟩, 𝒮, ?_, subset_rfl⟩
    rw [mem_Jout]
    refine ⟨S, ?_, hS⟩
    rw [Jst_final g F As ID T e (j - 4) hjT]
    unfold newJ
    exact mem_union_left _ hG
  · push_neg at hmin
    obtain ⟨r', hr', S', hS', hsub⟩ := hmin
    have hr'r := mem_range.1 hr'
    refine ⟨r' + 4, mem_Icc.2 ⟨by omega, by omega⟩, S'.map (embW As), ?_, ?_⟩
    · rw [mem_Jout]
      refine ⟨S', ?_, rfl⟩
      rw [show r' + 4 - 4 = r' by omega, ← Jst_past g F As ID T e (by omega) hr'r]
      exact hS'
    · rw [← hS]; exact map_subset_map.2 hsub

/-- **A2**: avoidance of `⋃_j 𝔍*_j` by `𝓜* ⊆ 𝒜*`, with IG2 and IG4, gives avoidance of
`⋃_j 𝔉_j` by `𝓘 ∪ 𝓓 ∪ 𝓜*`. -/
theorem avoidsF_of_Jout (g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (As ID Ms : Finset (Finset V)) {T : ℕ} (e : Fin T → Finset (Finset V) → Bool) (hT : g - 3 ≤ T)
    (hF : ∀ j ∈ Icc 4 g, ∀ S ∈ F j, S.card + 2 = j)
    (hID : AvoidsF g F ID) (hIG4 : ∀ t ∈ As, AvoidsF g F (insert t ID)) (hMs : Ms ⊆ As)
    (hav : ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jout g F As ID T e), ¬ 𝓔 ⊆ Ms) :
    AvoidsF g F (ID ∪ Ms) := by
  intro j hj S hS hSsub
  set 𝒮 := S.filter (fun t => t ∉ ID) with h𝒮def
  have h𝒮Ms : 𝒮 ⊆ Ms := fun t ht => by
    obtain ⟨htS, htID⟩ := mem_filter.1 ht
    rcases mem_union.1 (hSsub htS) with h | h
    · exact absurd h htID
    · exact h
  have hdiff : S \ 𝒮 ⊆ ID := fun t ht => by
    obtain ⟨htS, ht𝒮⟩ := mem_sdiff.1 ht
    by_contra h
    exact ht𝒮 (mem_filter.2 ⟨htS, h⟩)
  have hS𝒮 : 𝒮 ⊆ S := filter_subset _ _
  have hcS := hF j hj S hS
  have hjg := mem_Icc.1 hj
  have hcard : 𝒮.card ≤ S.card := card_le_card hS𝒮
  rcases Nat.lt_or_ge 𝒮.card 2 with hlt | hge
  · rcases Nat.lt_or_ge 𝒮.card 1 with h0 | h1
    · have hE : 𝒮 = ∅ := card_eq_zero.1 (by omega)
      refine hID j hj S hS fun x hx => hdiff (mem_sdiff.2 ⟨hx, ?_⟩)
      rw [hE]; exact notMem_empty x
    · obtain ⟨t, ht⟩ := card_eq_one.1 (by omega : 𝒮.card = 1)
      have htMs : t ∈ Ms := h𝒮Ms (by rw [ht]; exact mem_singleton_self t)
      refine hIG4 t (hMs htMs) j hj S hS fun x hx => ?_
      by_cases hx𝒮 : x ∈ 𝒮
      · rw [ht, mem_singleton] at hx𝒮
        rw [hx𝒮]; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hdiff (mem_sdiff.2 ⟨hx, hx𝒮⟩))
  · have hJ : 𝒮 ∈ Jcfg g F As ID (𝒮.card + 2) := by
      simp only [Jcfg, mem_filter, mem_powersetCard]
      exact ⟨⟨h𝒮Ms.trans hMs, by omega⟩, j, hj, S, hS, hS𝒮, hdiff⟩
    obtain ⟨j', hj', 𝒮', h𝒮', hsub⟩ := Jcfg_cover g F As ID e (by omega) (by omega) hJ
    have hj'' := mem_Icc.1 hj'
    exact hav 𝒮' (mem_biUnion.2 ⟨j', mem_Icc.2 ⟨hj''.1, by omega⟩, h𝒮'⟩)
      (hsub.trans h𝒮Ms)

/-- The configurations of `⋃_j 𝔍*_j` have at least two triangles (`T = g − 3` rounds). -/
theorem Jout_two_le (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (As ID : Finset (Finset V))
    (e : Fin (g - 3) → Finset (Finset V) → Bool) :
    ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jout g F As ID (g - 3) e), 2 ≤ 𝓔.card := by
  intro 𝓔 h𝓔
  obtain ⟨j, hj, h⟩ := mem_biUnion.1 h𝓔
  have hj' := mem_Icc.1 hj
  have := (Jout_sub g F As ID e hj'.1 (by omega) h).2
  omega

/-- **A2 for the process output**: at every time and every outcome of the process coins,
`𝓘 ∪ 𝓓 ∪ 𝓜*` avoids `⋃_j 𝔉_j`. -/
theorem avoidsF_run (g : ℕ) (F : ℕ → Finset (Finset (Finset V))) (As I D : Finset (Finset V))
    (e : Fin (g - 3) → Finset (Finset V) → Bool)
    (hF : ∀ j ∈ Icc 4 g, ∀ S ∈ F j, S.card + 2 = j)
    (hID : AvoidsF g F (I ∪ D)) (hIG4 : ∀ t ∈ As, AvoidsF g F (insert t (I ∪ D)))
    {L M : ℕ} (ω : Fin L → Fin M) (τ : ℕ) :
    AvoidsF g F (I ∪ D ∪
      (run ((Icc 4 g).biUnion (Jout g F As (I ∪ D) (g - 3) e)) As τ ω).C) := by
  have hinv := inv_run _ As (Jout_two_le g F As (I ∪ D) e) ω τ
  exact avoidsF_of_Jout g F As (I ∪ D) _ e le_rfl hF hID hIG4 (run_C_subset _ As ω τ)
    hinv.2.2.2

/-- **A2 for `𝓜* = MsOf`** with `𝒜* = AsOf` (IG4 for the triangles of `𝒜 ⊇ 𝒜*`). -/
theorem avoidsF_MsOf {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D : Finset (Finset V)} {p q β8 : ℝ} (ω : Finset V → Bool)
    (e : Fin (g - 3) → Finset (Finset V) → Bool)
    (hF : ∀ j ∈ Icc 4 g, ∀ S ∈ F j, S.card + 2 = j)
    (hID : AvoidsF g F (I ∪ D)) (hIG4 : ∀ t ∈ A, AvoidsF g F (insert t (I ∪ D)))
    (ωp : Fin (Lp U k β8 (GsOf U k G ω)) → Fin (AsOf U k G A p q ω).card.factorial) :
    AvoidsF g F (I ∪ D ∪ MsOf g U k β8 (Jout g F (AsOf U k G A p q ω) (I ∪ D) (g - 3) e)
      (GsOf U k G ω) (AsOf U k G A p q ω) ωp) := by
  refine avoidsF_run g F _ I D e hF hID (fun t ht => hIG4 t ?_) ωp _
  exact (mem_filter.1 (regA_subset _ _ _ _ ht)).1

end KSSS.Sec9
