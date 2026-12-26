/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9CoreA

/-!
# §9.3, deterministic core: the matchings and `𝓜‡`

For a fixed outcome (link sets `W_v = Wf v`, sparsification coins `ω`):

* `delG`: the deletion graph `D₁ ∪ D₂` on `W_v` (`ab` also in some other `S_{v'}`, or the triangle
  `vab ∈ S_v` lies in a configuration of some `𝔉_j` made of triangles of `Bs`);
* `MCond`: `|W_v| ≥ w₀`, `Δ(delG) ≤ d_v` and `S_v` robustly matchable at level `d_v`;
* `sigV`: the matching of `S_v ∖ (D₁ ∪ D₂)` given by `RobustPM` (a fixed-point-free involution);
* **`Mdd`** (`𝓜‡`): the triangles `v a σ_v(a)`, `v ∈ Vs` with `MCond v`.

Properties: **C4** (`Mdd_sub_SpAll`: `𝓜‡ ⊆ ⋃_v S_v`, whence the coin bound `sp_coin_le`),
**C3** (`Mdd_avoids`: no configuration of `⋃_j 𝔉_j` in `𝓘 ∪ 𝓓 ∪ 𝓜* ∪ 𝓜† ∪ 𝓜‡` when there is none
in `𝓘 ∪ 𝓓 ∪ 𝓜* ∪ 𝓜†`, via `D₂`), **C2 at the crossing edges** (`Mdd_covers`: every `vu`,
`u ∈ W_v`, is covered when `MCond v`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem insert_pair_swap (v a b : V) : insert b ({v, a} : Finset V) = insert a ({v, b} : Finset V) := by
  ext y; simp only [mem_insert, mem_singleton]; tauto

theorem tri_eq_insert (v a b : V) : ({v, a, b} : Finset V) = insert b ({v, a} : Finset V) := by
  ext y; simp only [mem_insert, mem_singleton]; tauto

open Classical in
/-- The deletion graph `D₁ ∪ D₂` at `v`, on `W_v`. -/
noncomputable def delG (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (w0 : ℕ)
    (ω : V × Sym2 V → Bool) (g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : Finset (Finset V)) (v : V) : SimpleGraph ↥(Wf v) where
  Adj a b := a ≠ b ∧ ((ω (v, s(a.1, b.1)) = true ∧ ∃ v' ∈ Vs, v' ≠ v ∧
      IsLinkEdge A v' (Wf v') s(a.1, b.1) ∧ ω (v', s(a.1, b.1)) = true) ∨
    (insert b.1 ({v, a.1} : Finset V) ∈ SpT A Wf w0 ω v ∧ ∃ j ∈ Icc 4 g, ∃ 𝒮 ∈ F j,
      insert b.1 ({v, a.1} : Finset V) ∈ 𝒮 ∧ 𝒮 ⊆ Bs))
  symm := ⟨fun a b h => ⟨Ne.symm h.1, by
    rw [Sym2.eq_swap, insert_pair_swap]
    exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

/-- The matching condition at `v`. -/
def MCond (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (w0 : ℕ)
    (ω : V × Sym2 V → Bool) (g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : Finset (Finset V)) (d : V → ℝ) (v : V) : Prop :=
  w0 ≤ (Wf v).card ∧
    (∀ a, (((delG A Wf Vs w0 ω g F Bs v).neighborSet a).ncard : ℝ) ≤ d v) ∧
    RobustPM (rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k))) (d v)

/-- The matching at `v` given by `RobustPM`. -/
noncomputable def sigV {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} {v : V} (h : MCond A Wf Vs w0 ω g F Bs d v) :
    ↥(Wf v) → ↥(Wf v) :=
  Classical.choose (h.2.2 _ h.2.1)

theorem sigV_spec {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} {v : V} (h : MCond A Wf Vs w0 ω g F Bs d v)
    (a : ↥(Wf v)) : sigV h (sigV h a) = a ∧ sigV h a ≠ a ∧
      rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k)) a (sigV h a) ∧
      ¬ (delG A Wf Vs w0 ω g F Bs v).Adj a (sigV h a) :=
  Classical.choose_spec (h.2.2 _ h.2.1) a

theorem rsub_link {A : Finset (Finset V)} {v : V} {W : Finset V} {ω : V × Sym2 V → Bool}
    {a b : ↥W} (h : rsub (linkG A v W) (fun k => ω (linkEmb A v W k)) a b) :
    a ≠ b ∧ ({v, a.1, b.1} : Finset V) ∈ A ∧ ω (v, s(a.1, b.1)) = true := by
  obtain ⟨hk, hω⟩ := h
  have hadj : (linkG A v W).Adj a b := SimpleGraph.mem_edgeFinset.1 hk
  have e : linkEmb A v W ⟨s(a, b), hk⟩ = (v, s(a.1, b.1)) := rfl
  have hω' : ω (linkEmb A v W ⟨s(a, b), hk⟩) = true := hω
  rw [e] at hω'
  exact ⟨hadj.1, hadj.2, hω'⟩

open Classical in
/-- **`𝓜‡`**: the triangles `v a σ_v(a)` of the matchings. -/
noncomputable def Mdd (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (w0 : ℕ)
    (ω : V × Sym2 V → Bool) (g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (Bs : Finset (Finset V)) (d : V → ℝ) : Finset (Finset V) :=
  Vs.biUnion (fun v => if h : MCond A Wf Vs w0 ω g F Bs d v then
    univ.image (fun a : ↥(Wf v) => ({v, a.1, (sigV h a).1} : Finset V)) else ∅)

theorem mem_Mdd {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} {T : Finset V} :
    T ∈ Mdd A Wf Vs w0 ω g F Bs d ↔ ∃ v ∈ Vs, ∃ h : MCond A Wf Vs w0 ω g F Bs d v,
      ∃ a : ↥(Wf v), T = {v, a.1, (sigV h a).1} := by
  unfold Mdd
  simp only [mem_biUnion]
  constructor
  · rintro ⟨v, hv, hT⟩
    by_cases h : MCond A Wf Vs w0 ω g F Bs d v
    · rw [dif_pos h] at hT
      obtain ⟨a, -, rfl⟩ := mem_image.1 hT
      exact ⟨v, hv, h, a, rfl⟩
    · rw [dif_neg h] at hT; exact absurd hT (notMem_empty T)
  · rintro ⟨v, hv, h, a, rfl⟩
    exact ⟨v, hv, by rw [dif_pos h]; exact mem_image.2 ⟨a, mem_univ _, rfl⟩⟩

/-- The triangles of `𝓜‡` are link triangles of the sparsified graphs. -/
theorem Mdd_spec {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} {T : Finset V}
    (hT : T ∈ Mdd A Wf Vs w0 ω g F Bs d) : ∃ v ∈ Vs, ∃ a b : ↥(Wf v), a ≠ b ∧
      T = {v, a.1, b.1} ∧ w0 ≤ (Wf v).card ∧ T ∈ A ∧ ω (v, s(a.1, b.1)) = true ∧
      ¬ (delG A Wf Vs w0 ω g F Bs v).Adj a b := by
  obtain ⟨v, hv, h, a, rfl⟩ := mem_Mdd.1 hT
  obtain ⟨-, hne, hrs, hnadj⟩ := sigV_spec h a
  obtain ⟨hab, hA, hω⟩ := rsub_link hrs
  exact ⟨v, hv, a, sigV h a, hab, rfl, h.1, hA, hω, hnadj⟩

/-- **C4 (support)**: `𝓜‡ ⊆ ⋃_v S_v`. -/
theorem Mdd_sub_SpAll {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} :
    Mdd A Wf Vs w0 ω g F Bs d ⊆ SpAll A Wf w0 ω Vs := by
  intro T hT
  obtain ⟨v, hv, a, b, hab, rfl, hw0, hA, hω, -⟩ := Mdd_spec hT
  exact mem_SpAll.2 ⟨v, hv, mem_SpT.2 ⟨hw0, hA, a.1, a.2, b.1, b.2,
    fun h' => hab (Subtype.ext h'), rfl, hω⟩⟩

/-- **C3**: `𝓜‡` creates no configuration of `⋃_j 𝔉_j`. -/
theorem Mdd_avoids {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))} {d : V → ℝ}
    {B0 : Finset (Finset V)} (h0 : AvoidsF g F B0) :
    AvoidsF g F (B0 ∪ Mdd A Wf Vs w0 ω g F (B0 ∪ SpAll A Wf w0 ω Vs) d) := by
  intro j hj 𝒮 h𝒮 hsub
  by_cases hM : ∃ T ∈ 𝒮, T ∈ Mdd A Wf Vs w0 ω g F (B0 ∪ SpAll A Wf w0 ω Vs) d
  · obtain ⟨T, hT𝒮, hTM⟩ := hM
    obtain ⟨v, hv, a, b, hab, hTeq, hw0, hA, hω, hnadj⟩ := Mdd_spec hTM
    refine hnadj ⟨hab, Or.inr ⟨?_, j, hj, 𝒮, h𝒮, ?_, ?_⟩⟩
    · rw [← tri_eq_insert, ← hTeq]
      exact mem_SpT.2 ⟨hw0, hA, a.1, a.2, b.1, b.2, fun h' => hab (Subtype.ext h'), hTeq, hω⟩
    · rw [← tri_eq_insert, ← hTeq]; exact hT𝒮
    · intro T' hT'
      rcases mem_union.1 (hsub hT') with h' | h'
      · exact mem_union_left _ h'
      · exact mem_union_right _ (Mdd_sub_SpAll h')
  · push_neg at hM
    refine h0 j hj 𝒮 h𝒮 fun T hT => ?_
    rcases mem_union.1 (hsub hT) with h' | h'
    · exact h'
    · exact absurd h' (hM T hT)

/-- **C2 at the crossing edges**: when `MCond v`, every `vu` with `u ∈ W_v` is covered by `𝓜‡`. -/
theorem Mdd_covers {A : Finset (Finset V)} {Wf : V → Finset V} {Vs : Finset V} {w0 : ℕ}
    {ω : V × Sym2 V → Bool} {g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {Bs : Finset (Finset V)} {d : V → ℝ} {v : V} (hv : v ∈ Vs)
    (h : MCond A Wf Vs w0 ω g F Bs d v) {u : V} (hu : u ∈ Wf v) (hvu : v ≠ u) :
    ({v, u} : Finset V) ∈ edgesOf (Mdd A Wf Vs w0 ω g F Bs d) := by
  refine mem_edgesOf.2 ⟨card_pair hvu, {v, u, (sigV h ⟨u, hu⟩).1},
    mem_Mdd.2 ⟨v, hv, h, ⟨u, hu⟩, rfl⟩, ?_⟩
  intro y hy; simp only [mem_insert, mem_singleton] at hy ⊢; tauto

end KSSS.Sec9
