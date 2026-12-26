/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9D2C

/-!
# §9.3, `D₂`: the deterministic bound by `X(𝔐_{vw,j})`

For a fixed outcome: `W_v` (`Wf v`), the sparsified link graphs as sets of triangles (`SpT`: the
triangles `vab ∈ 𝒜` with `a ≠ b ∈ W_v` whose coin `(v, ab)` succeeded, when `|W_v| ≥ w₀`), their
union over `v ∈ U_k ∖ U_{k+1}` (`SpAll`), and the `D₂`-neighbours of `w` in `S_v` for one family
`𝔉` (`d2nb`: the `u ≠ w` in `W_v` with `uvw ∈ S_v` lying in some configuration of `𝔉` made of
triangles of `𝓘 ∪ 𝓓 ∪ 𝓜* ∪ 𝓜† ∪ ⋃_{v'} S_{v'}`).

* `McfgData`, `Xc_mcfg`: `X(𝔐_{e,j})` counts the data `(𝓢, T, 𝓐, 𝓑)` whose configuration lies in
  the random set;
* `edge_good`, `tri_edge_good`: the edges of a triangle `v'ab` (`a, b ∈ W_{v'}`) are in the mark-`0`
  part of `rSetX` (inside `U_{k+1}`, or crossing and either in `R` or in `G*` uncovered by `𝓜*`);
* **`d2nb_le`**: `|d2nb v w| ≤ X(𝔐_{vw,j})(lift4 rSetX SpAll)` (the paper: "`X(𝔐_{e,j})` is an
  upper bound on the number of edges in `D₂` incident to `w`"). The canonical marking puts the
  triangles of `𝓘` at `1`, of `(𝓓 ∪ 𝓜* ∪ 𝓜†) ∖ 𝓘` at `2`, the rest (in some `S_{v'}`) at `3`; the
  conditions "`𝓐 ∪ 𝓑 ≠ ∅`" and "some other triangle inside `U_k`" of `𝔐_{e,j}` follow from IG4
  (`uvw ∈ 𝒜` completes no configuration with `𝓘 ∪ 𝓓`).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Reg KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-! ### Counting the data of `𝔐_{e,j}` -/

open Classical in
/-- The data `((𝓢, T), (𝓐, 𝓑))` of `𝔐_{e,j}` (without the configuration). -/
noncomputable def McfgData (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V)))
    (e : Finset V) :
    Finset ((Finset (Finset V) × Finset V) × (Finset (Finset V) × Finset (Finset V))) :=
  ((𝔉 ×ˢ fan e (U (k + 1))) ×ˢ
    ((univ : Finset (Finset (Finset V))) ×ˢ (univ : Finset (Finset (Finset V))))).filter (fun d =>
    d.1.2 ∈ d.1.1 ∧ (∃ T' ∈ d.1.1, T' ≠ d.1.2 ∧ T' ⊆ U k) ∧ d.2.1 ⊆ d.1.1 \ {d.1.2} ∧
      d.2.2 ⊆ d.1.1 \ {d.1.2} ∧ Disjoint d.2.1 d.2.2 ∧ (d.2.1 ∪ d.2.2).Nonempty ∧
      ∀ T' ∈ d.2.2, T' ⊆ U k ∧ (T' \ U (k + 1)).card = 1 ∧ (T' ∩ U (k + 1)).card = 2)

theorem Mcfg_eq (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e : Finset V)
    (𝓚 : Finset (Finset V × Fin 4)) :
    Mcfg U k 𝔉 e 𝓚 = ((McfgData U k 𝔉 e).filter
      (fun d => mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 = 𝓚)).card := by
  unfold Mcfg McfgData
  rw [filter_filter]

/-- `X(𝔐_{e,j})` counts the data whose configuration lies in `ℛ`. -/
theorem Xc_mcfg (U : ℕ → Finset V) (k : ℕ) (𝔉 : Finset (Finset (Finset V))) (e : Finset V)
    (R : Finset (Finset V × Fin 4)) :
    Xc (Mcfg U k 𝔉 e) R = (((McfgData U k 𝔉 e).filter
      (fun d => mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 ⊆ R)).card : ℝ) := by
  unfold Xc
  rw [card_eq_sum_card_fiberwise (f := fun d => mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2)
    (s := (McfgData U k 𝔉 e).filter (fun d => mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 ⊆ R))
    (t := univ) (fun _ _ => mem_univ _)]
  push_cast
  refine sum_congr rfl fun S _ => ?_
  rw [Mcfg_eq, filter_filter]
  by_cases hS : S ⊆ R
  · rw [if_pos hS, mul_one]
    congr 2
    ext d
    simp only [mem_filter]
    constructor
    · rintro ⟨hd, hm⟩; exact ⟨hd, hm ▸ hS, hm⟩
    · rintro ⟨hd, -, hm⟩; exact ⟨hd, hm⟩
  · rw [if_neg hS, mul_zero]
    symm
    norm_cast
    rw [card_eq_zero]
    refine filter_eq_empty_iff.2 fun d _ h => hS (h.2 ▸ h.1)

/-! ### The sparsified link graphs as sets of triangles -/

open Classical in
/-- The triangles of `S_v` (empty when `|W_v| < w₀`). -/
noncomputable def SpT (A : Finset (Finset V)) (Wf : V → Finset V) (w0 : ℕ)
    (ωs : V × Sym2 V → Bool) (v : V) : Finset (Finset V) :=
  if w0 ≤ (Wf v).card then A.filter (fun T => ∃ a ∈ Wf v, ∃ b ∈ Wf v, a ≠ b ∧
    T = {v, a, b} ∧ ωs (v, s(a, b)) = true) else ∅

/-- The triangles of all `S_v`, `v ∈ Vs`. -/
noncomputable def SpAll (A : Finset (Finset V)) (Wf : V → Finset V) (w0 : ℕ)
    (ωs : V × Sym2 V → Bool) (Vs : Finset V) : Finset (Finset V) :=
  Vs.biUnion (SpT A Wf w0 ωs)

theorem mem_SpT {A : Finset (Finset V)} {Wf : V → Finset V} {w0 : ℕ} {ωs : V × Sym2 V → Bool}
    {v : V} {T : Finset V} :
    T ∈ SpT A Wf w0 ωs v ↔ w0 ≤ (Wf v).card ∧ T ∈ A ∧ ∃ a ∈ Wf v, ∃ b ∈ Wf v, a ≠ b ∧
      T = {v, a, b} ∧ ωs (v, s(a, b)) = true := by
  unfold SpT
  split_ifs with h
  · rw [mem_filter]; exact ⟨fun h' => ⟨h, h'⟩, fun h' => h'.2⟩
  · simp only [notMem_empty, false_iff, not_and]; exact fun h' => absurd h' h

theorem mem_SpAll {A : Finset (Finset V)} {Wf : V → Finset V} {w0 : ℕ}
    {ωs : V × Sym2 V → Bool} {Vs : Finset V} {T : Finset V} :
    T ∈ SpAll A Wf w0 ωs Vs ↔ ∃ v ∈ Vs, T ∈ SpT A Wf w0 ωs v := by
  unfold SpAll; rw [mem_biUnion]

open Classical in
/-- The `D₂`-neighbours of `w` in `S_v` for the family `𝔉` and the triangles `Bs`. -/
noncomputable def d2nb (A : Finset (Finset V)) (Wf : V → Finset V) (w0 : ℕ)
    (ωs : V × Sym2 V → Bool) (𝔉 : Finset (Finset (Finset V))) (Bs : Finset (Finset V))
    (v w : V) : Finset V :=
  (Wf v).filter (fun u => u ≠ w ∧ insert u ({v, w} : Finset V) ∈ SpT A Wf w0 ωs v ∧
    ∃ 𝒮 ∈ 𝔉, insert u ({v, w} : Finset V) ∈ 𝒮 ∧ 𝒮 ⊆ Bs)

/-! ### Edges of the link triangles -/

theorem edge_cases {v' a b : V} (hva : v' ≠ a) (hvb : v' ≠ b) {x : Finset V}
    (hx : x ⊆ {v', a, b}) (hx2 : x.card = 2) : v' ∉ x ∨ x = {v', a} ∨ x = {v', b} := by
  obtain ⟨y1, y2, hne, rfl⟩ := card_eq_two.1 hx2
  have h1 := hx (by simp : y1 ∈ ({y1, y2} : Finset V))
  have h2 := hx (by simp : y2 ∈ ({y1, y2} : Finset V))
  simp only [mem_insert, mem_singleton] at h1 h2
  rcases h1 with h1 | h1 | h1 <;> rcases h2 with h2 | h2 | h2 <;> subst h1 <;> subst h2
  all_goals first
    | exact absurd rfl hne
    | exact Or.inr (Or.inl rfl)
    | exact Or.inr (Or.inr rfl)
    | exact Or.inr (Or.inl (pair_comm _ _))
    | exact Or.inr (Or.inr (pair_comm _ _))
    | exact Or.inl (by simp only [mem_insert, mem_singleton, not_or]; tauto)

/-- An edge of `G` inside `U_{k+1}` or of the form `v'a` with `a ∈ W_{v'}` is in the mark-`0`
part of `rSetX`. -/
theorem edge_good {U : ℕ → Finset V} {k : ℕ} {G I D R Ms Md : Finset (Finset V)}
    {Wf : V → Finset V} (hGE : G ⊆ EG) (hGI : Disjoint G (edgesOf (I ∪ D)))
    (hW : ∀ v' ∈ U k \ U (k + 1), Wf v' ⊆ U (k + 1) ∧
      ∀ a ∈ Wf v', ({v', a} : Finset V) ∈ G ∧ ({v', a} : Finset V) ∉ edgesOf Ms)
    {x : Finset V} (hx2 : x.card = 2) (hxG : x ∈ G)
    (hx : x ⊆ U (k + 1) ∨ ∃ v' ∈ U k \ U (k + 1), ∃ a ∈ Wf v', x = {v', a}) :
    (x, (0 : Fin 3)) ∈ rSetX EG U k I D R (Gstar U k G R) Ms Md := by
  classical
  unfold rSetX
  refine mem_filter.2 ⟨mem_univ _, Or.inl ⟨rfl, ⟨hx2, hGE hxG⟩,
    fun h => disjoint_left.1 hGI hxG h, ?_⟩⟩
  rcases hx with hx | ⟨v', hv', a, ha, rfl⟩
  · exact Or.inl hx
  · by_cases hR : ({v', a} : Finset V) ∈ R
    · exact Or.inr (Or.inl hR)
    · refine Or.inr (Or.inr ⟨⟨v', hv', a, (hW v' hv').1 ha, rfl⟩, ?_, (hW v' hv').2 a ha |>.2⟩)
      refine mem_Gstar.2 ⟨hxG, hR, fun hsub => (mem_sdiff.1 hv').2 (hsub (by simp))⟩

/-- All edges of a link triangle `v'ab` are in the mark-`0` part of `rSetX`. -/
theorem tri_edge_good {U : ℕ → Finset V} {k : ℕ} {G I D R Ms Md A : Finset (Finset V)}
    {Wf : V → Finset V} (hGE : G ⊆ EG) (hGI : Disjoint G (edgesOf (I ∪ D)))
    (hW : ∀ v' ∈ U k \ U (k + 1), Wf v' ⊆ U (k + 1) ∧
      ∀ a ∈ Wf v', ({v', a} : Finset V) ∈ G ∧ ({v', a} : Finset V) ∉ edgesOf Ms)
    (hA : ∀ T ∈ A, tEdges T ⊆ G) {v' a b : V} (hv' : v' ∈ U k \ U (k + 1)) (ha : a ∈ Wf v')
    (hb : b ∈ Wf v') (hT : ({v', a, b} : Finset V) ∈ A) {x : Finset V}
    (hx : x ∈ tEdges ({v', a, b} : Finset V)) :
    (x, (0 : Fin 3)) ∈ rSetX EG U k I D R (Gstar U k G R) Ms Md := by
  obtain ⟨hxT, hx2⟩ := mem_tEdges.1 hx
  have hva : v' ≠ a := fun h => (mem_sdiff.1 hv').2 (h ▸ (hW v' hv').1 ha)
  have hvb : v' ≠ b := fun h => (mem_sdiff.1 hv').2 (h ▸ (hW v' hv').1 hb)
  refine edge_good hGE hGI hW hx2 (hA _ hT hx) ?_
  rcases edge_cases hva hvb hxT hx2 with h | h | h
  · left
    intro y hy
    have := hxT hy
    simp only [mem_insert, mem_singleton] at this
    rcases this with rfl | rfl | rfl
    · exact absurd hy h
    · exact (hW v' hv').1 ha
    · exact (hW v' hv').1 hb
  · exact Or.inr ⟨v', hv', a, ha, h⟩
  · exact Or.inr ⟨v', hv', b, hb, h⟩

theorem mem_lift4_0 {Rx : Finset (Finset V × Fin 3)} {Sp : Finset (Finset V)} {x : Finset V}
    (h : (x, (0 : Fin 3)) ∈ Rx) : (x, (0 : Fin 4)) ∈ lift4 Rx Sp :=
  mem_union_left _ (mem_image.2 ⟨(x, 0), h, rfl⟩)

theorem mem_lift4_1 {Rx : Finset (Finset V × Fin 3)} {Sp : Finset (Finset V)} {x : Finset V}
    (h : (x, (1 : Fin 3)) ∈ Rx) : (x, (1 : Fin 4)) ∈ lift4 Rx Sp :=
  mem_union_left _ (mem_image.2 ⟨(x, 1), h, rfl⟩)

theorem mem_lift4_2 {Rx : Finset (Finset V × Fin 3)} {Sp : Finset (Finset V)} {x : Finset V}
    (h : (x, (2 : Fin 3)) ∈ Rx) : (x, (2 : Fin 4)) ∈ lift4 Rx Sp :=
  mem_union_left _ (mem_image.2 ⟨(x, 2), h, rfl⟩)

theorem mem_lift4_3 {Rx : Finset (Finset V × Fin 3)} {Sp : Finset (Finset V)} {x : Finset V}
    (h : x ∈ Sp) : (x, (3 : Fin 4)) ∈ lift4 Rx Sp :=
  mem_union_right _ (mem_image.2 ⟨x, h, rfl⟩)

/-- The shape of a link triangle `v'ab`. -/
theorem link_tri_shape {U : ℕ → Finset V} {k : ℕ} (hUk : U (k + 1) ⊆ U k) {v' a b : V}
    (hv' : v' ∈ U k \ U (k + 1)) (ha : a ∈ U (k + 1)) (hb : b ∈ U (k + 1)) (hab : a ≠ b) :
    ({v', a, b} : Finset V) ⊆ U k ∧ (({v', a, b} : Finset V) \ U (k + 1)).card = 1 ∧
      (({v', a, b} : Finset V) ∩ U (k + 1)).card = 2 := by
  have hv'U := (mem_sdiff.1 hv').2
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with rfl | rfl | rfl
    · exact (mem_sdiff.1 hv').1
    · exact hUk ha
    · exact hUk hb
  · rw [show ({v', a, b} : Finset V) \ U (k + 1) = {v'} by
      ext y; simp only [mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hy | hy | hy, hyU⟩
        · exact hy
        · exact absurd (hy ▸ ha) hyU
        · exact absurd (hy ▸ hb) hyU
      · rintro rfl; exact ⟨Or.inl rfl, hv'U⟩]
    exact card_singleton _
  · rw [show ({v', a, b} : Finset V) ∩ U (k + 1) = {a, b} by
      ext y; simp only [mem_inter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨hy | hy | hy, hyU⟩
        · exact absurd (hy ▸ hyU) hv'U
        · exact Or.inl hy
        · exact Or.inr hy
      · rintro (rfl | rfl)
        · exact ⟨Or.inr (Or.inl rfl), ha⟩
        · exact ⟨Or.inr (Or.inr rfl), hb⟩]
    exact card_pair hab

theorem insert_pair_eq (u v w : V) : insert u ({v, w} : Finset V) = {v, w, u} := by
  ext y; simp only [mem_insert, mem_singleton]; tauto

open Classical in
/-- **The `D₂`-degree is at most `X(𝔐_{vw,j})`.** -/
theorem d2nb_le {U : ℕ → Finset V} {k : ℕ} (hUk : U (k + 1) ⊆ U k)
    {G A I D R Ms Md : Finset (Finset V)} {Wf : V → Finset V} {w0 : ℕ}
    {ωs : V × Sym2 V → Bool} {𝔉 : Finset (Finset (Finset V))}
    (hGE : G ⊆ EG) (hGI : Disjoint G (edgesOf (I ∪ D)))
    (hW : ∀ v' ∈ U k \ U (k + 1), Wf v' ⊆ U (k + 1) ∧
      ∀ a ∈ Wf v', ({v', a} : Finset V) ∈ G ∧ ({v', a} : Finset V) ∉ edgesOf Ms)
    (hA : ∀ T ∈ A, tEdges T ⊆ G) (hIG4 : ∀ T ∈ A, ∀ 𝒮 ∈ 𝔉, ¬ 𝒮 ⊆ insert T (I ∪ D))
    (hMU : ∀ T ∈ Ms ∪ Md, T ⊆ U k) {v w : V} (hv : v ∈ U k \ U (k + 1)) :
    ((d2nb A Wf w0 ωs 𝔉 (I ∪ (D ∪ Ms ∪ Md) ∪ SpAll A Wf w0 ωs (U k \ U (k + 1))) v w).card :
        ℝ) ≤
      Xc (Mcfg U k 𝔉 {v, w}) (lift4 (rSetX EG U k I D R (Gstar U k G R) Ms Md)
        (SpAll A Wf w0 ωs (U k \ U (k + 1)))) := by
  set Sp := SpAll A Wf w0 ωs (U k \ U (k + 1)) with hSp
  set Rx := rSetX EG U k I D R (Gstar U k G R) Ms Md with hRx
  set Bs := I ∪ (D ∪ Ms ∪ Md) ∪ Sp with hBs
  set e : Finset V := {v, w} with he
  set N := d2nb A Wf w0 ωs 𝔉 Bs v w with hN
  set DF := (McfgData U k 𝔉 e).filter (fun d => mcfg4 e d.1.2 d.1.1 d.2.1 d.2.2 ⊆ lift4 Rx Sp)
  rw [Xc_mcfg]
  have hvU := (mem_sdiff.1 hv).2
  -- a link triangle is inside `U_k` and has the link shape
  have hSpU : ∀ T' ∈ Sp, T' ∈ A ∧ T' ⊆ U k ∧ (T' \ U (k + 1)).card = 1 ∧
      (T' ∩ U (k + 1)).card = 2 ∧ ∀ x ∈ tEdges T', (x, (0 : Fin 3)) ∈ Rx := by
    intro T' hT'
    obtain ⟨v', hv', hT'v⟩ := mem_SpAll.1 hT'
    obtain ⟨-, hT'A, a, ha, b, hb, hab, rfl, -⟩ := mem_SpT.1 hT'v
    obtain ⟨h1, h2, h3⟩ := link_tri_shape hUk hv' ((hW v' hv').1 ha) ((hW v' hv').1 hb) hab
    exact ⟨hT'A, h1, h2, h3, fun x hx => tri_edge_good hGE hGI hW hA hv' ha hb hT'A hx⟩
  -- the map `u ↦ uvw`
  have hinj : Set.InjOn (fun u => insert u e) (N : Set V) := by
    intro u hu u' hu' h
    have hu1 := (mem_filter.1 (mem_coe.1 hu)).1
    have hu2 := (mem_filter.1 (mem_coe.1 hu)).2.1
    have hue : u ∉ e := by
      simp only [he, mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => hvU (h' ▸ (hW v hv).1 hu1), hu2⟩
    have : u ∈ insert u' e := by have h'' : insert u e = insert u' e := h; rw [← h'']; exact mem_insert_self u e
    rcases mem_insert.1 this with h' | h'
    · exact h'
    · exact absurd h' hue
  have hsub : N.image (fun u => insert u e) ⊆ DF.image (fun d => d.1.2) := by
    intro T hT
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hT
    obtain ⟨huW, huw, huS, 𝒮, h𝒮, hT𝒮, h𝒮B⟩ := mem_filter.1 hu
    have hT := huS
    obtain ⟨-, hTA, a, ha, b, hb, hab, hTeq, -⟩ := mem_SpT.1 hT
    set T := insert u e with hTdef
    have hTSp : T ∈ Sp := mem_SpAll.2 ⟨v, hv, huS⟩
    have hue : u ∉ e := by
      simp only [he, mem_insert, mem_singleton, not_or]
      exact ⟨fun h' => hvU (h' ▸ (hW v hv).1 huW), huw⟩
    -- the canonical marking
    set Ac := (𝒮 \ {T}).filter (fun T' => T' ∉ I ∧ T' ∈ D ∪ Ms ∪ Md) with hAc
    set Bc := (𝒮 \ {T}).filter (fun T' => T' ∉ I ∧ T' ∉ D ∪ Ms ∪ Md) with hBc
    have hBcSp : ∀ T' ∈ Bc, T' ∈ Sp := by
      intro T' hT'
      obtain ⟨hT'1, hT'I, hT'D⟩ := mem_filter.1 hT'
      rcases mem_union.1 (h𝒮B (mem_sdiff.1 hT'1).1) with h' | h'
      · rcases mem_union.1 h' with h'' | h''
        · exact absurd h'' hT'I
        · exact absurd h'' hT'D
      · exact h'
    -- IG4: not every other triangle is in `𝓘 ∪ 𝓓`
    have hnot : ∃ T' ∈ 𝒮 \ {T}, T' ∉ I ∪ D := by
      by_contra hc
      push_neg at hc
      refine hIG4 T hTA 𝒮 h𝒮 fun T' hT' => ?_
      by_cases h' : T' = T
      · rw [h']; exact mem_insert_self _ _
      · exact mem_insert_of_mem (hc T' (mem_sdiff.2 ⟨hT', fun h'' => h' (mem_singleton.1 h'')⟩))
    obtain ⟨T', hT'1, hT'ID⟩ := hnot
    have hT'U : T' ⊆ U k := by
      rcases mem_union.1 (h𝒮B (mem_sdiff.1 hT'1).1) with h' | h'
      · rcases mem_union.1 h' with h'' | h''
        · exact absurd (mem_union_left _ h'') hT'ID
        · rcases mem_union.1 h'' with h3 | h3
          · rcases mem_union.1 h3 with h4 | h4
            · exact absurd (mem_union_right _ h4) hT'ID
            · exact hMU T' (mem_union_left _ h4)
          · exact hMU T' (mem_union_right _ h3)
      · exact (hSpU T' h').2.1
    have hT'AB : T' ∈ Ac ∪ Bc := by
      have hT'I : T' ∉ I := fun h' => hT'ID (mem_union_left _ h')
      by_cases h' : T' ∈ D ∪ Ms ∪ Md
      · exact mem_union_left _ (mem_filter.2 ⟨hT'1, hT'I, h'⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨hT'1, hT'I, h'⟩)
    refine mem_image.2 ⟨((𝒮, T), (Ac, Bc)), mem_filter.2 ⟨?_, ?_⟩, rfl⟩
    · -- the data are in `McfgData`
      unfold McfgData
      refine mem_filter.2 ⟨mem_product.2 ⟨mem_product.2 ⟨h𝒮, mem_fan.2 ⟨u, (hW v hv).1 huW, hue,
        rfl⟩⟩, mem_product.2 ⟨mem_univ _, mem_univ _⟩⟩, hT𝒮,
        ⟨T', (mem_sdiff.1 hT'1).1, fun h' => (mem_sdiff.1 hT'1).2 (mem_singleton.2 h'), hT'U⟩,
        filter_subset _ _, filter_subset _ _, ?_, ⟨T', hT'AB⟩, fun T'' hT'' => ?_⟩
      · exact disjoint_left.2 fun x hx hx' => (mem_filter.1 hx').2.2 (mem_filter.1 hx).2.2
      · obtain ⟨-, h1, h2, h3, -⟩ := hSpU T'' (hBcSp T'' hT'')
        exact ⟨h1, h2, h3⟩
    · -- the configuration lies in the random set
      intro z hz
      unfold mcfg4 tpart rpart at hz
      simp only [mem_union, mem_image, mem_singleton] at hz
      rcases hz with ((⟨x, hx, rfl⟩ | rfl) | (((⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩) | ⟨x, hx, rfl⟩) |
        ⟨x, hx, rfl⟩))
      · exact mem_lift4_0 ((hSpU T hTSp).2.2.2.2 x (mem_of_mem_erase hx))
      · exact mem_lift4_3 hTSp
      · obtain ⟨T'', hT'', hxT''⟩ := mem_biUnion.1 hx
        exact mem_lift4_0 ((hSpU T'' (hBcSp T'' hT'')).2.2.2.2 x hxT'')
      · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
        refine mem_lift4_1 ?_
        unfold Rx rSetX
        refine mem_filter.2 ⟨mem_univ _, Or.inr (Or.inl ⟨rfl, ?_⟩)⟩
        by_contra hxI
        by_cases h' : x ∈ D ∪ Ms ∪ Md
        · exact hx2 (mem_union_left _ (mem_filter.2 ⟨hx1, hxI, h'⟩))
        · exact hx2 (mem_union_right _ (mem_filter.2 ⟨hx1, hxI, h'⟩))
      · refine mem_lift4_2 ?_
        unfold Rx rSetX
        exact mem_filter.2 ⟨mem_univ _, Or.inr (Or.inr ⟨rfl, (mem_filter.1 hx).2.2⟩)⟩
      · exact mem_lift4_3 (hBcSp x hx)
  calc (N.card : ℝ) = ((N.image (fun u => insert u e)).card : ℝ) := by
        rw [card_image_of_injOn hinj]
    _ ≤ ((DF.image (fun d => d.1.2)).card : ℝ) := by exact_mod_cast card_le_card hsub
    _ ≤ (DF.card : ℝ) := by exact_mod_cast card_image_le

end KSSS.Sec9
