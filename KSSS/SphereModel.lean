/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Decomp

/-!
# The model `g`-sphere

Kwan–Sah–Sawhney–Simkin, Definition 3.6. A `g`-sphere on a triple `T = {a, b₁, b₂}` has new
vertices `b₃, …, b_{2g}, c`. We work with abstract *positions* `Pos`: `A` (= `a`), `C` (= `c`) and
`B i` (= `b_{i+1}`, `0 ≤ i < 2g`, indices modulo `2g` via `nxt`). The in-decomposition is
`{x_k, B k, B (k+1)}` for `0 ≤ k < 2g` with `x_k = C` for even `k` and `A` for odd `k`; the
out-decomposition is `{y_k, B k, B (k+1)}` for `1 ≤ k < 2g` with `y_k = A` for even `k` and `C`
for odd `k`. The triple itself is `mT = {A, B 0, B 1}`.

Main results (for `g ≥ 2`):
* `mIn_linear`, `mOut_linear`, `mIn_tri`, `mOut_tri` — both are linear triangle systems;
* `edgesOf_mOut` — the out-decomposition covers exactly the sphere graph `mQ` of the paper;
* `edgesOf_mIn` — the in-decomposition covers exactly `mQ ∪ E(mT)`, and `disjoint_mQ_mT`;
* `mQ_new` — every sphere edge contains a new position (`C` or `B i`, `i ≥ 2`);
* `private_vertex` — **Lemma 3.7(1)**: a nonempty linear subfamily of at most `g` triangles of the
  in- and out-decompositions has a new position lying in exactly one of its triangles.
-/

@[expose] public section

namespace KSSS

open Finset

/-- Positions in the model `g`-sphere. -/
inductive Pos where
  | A
  | C
  | B (i : ℕ)
  deriving DecidableEq

namespace Sphere

/-- Successor modulo `2g`. -/
def nxt (g k : ℕ) : ℕ := if k + 1 = 2 * g then 0 else k + 1

/-- The triangle `{x, b_k, b_{k+1}}`. -/
def tri (g : ℕ) (x : Pos) (k : ℕ) : Finset Pos := {x, .B k, .B (nxt g k)}

/-- Apex of the `k`-th in-triangle. -/
def inApex (k : ℕ) : Pos := if k % 2 = 0 then .C else .A

/-- Apex of the `k`-th out-triangle. -/
def outApex (k : ℕ) : Pos := if k % 2 = 0 then .A else .C

/-- The in-decomposition (covers the sphere and the triple). -/
def mIn (g : ℕ) : Finset (Finset Pos) := (range (2 * g)).image (fun k => tri g (inApex k) k)

/-- The out-decomposition (covers the sphere). -/
def mOut (g : ℕ) : Finset (Finset Pos) := (Ico 1 (2 * g)).image (fun k => tri g (outApex k) k)

/-- The triple `T = {a, b₁, b₂}`. -/
def mT : Finset Pos := {.A, .B 0, .B 1}

/-- The sphere graph, as listed in Definition 3.6 (0-based: `a b_i` for `2 ≤ i < 2g`, `c b_i` for
all `i`, `b_k b_{k+1}` for `1 ≤ k < 2g`). -/
def mQ (g : ℕ) : Finset (Finset Pos) :=
  ((Ico 2 (2 * g)).image fun i => ({.A, .B i} : Finset Pos)) ∪
  ((range (2 * g)).image fun i => ({.C, .B i} : Finset Pos)) ∪
  ((Ico 1 (2 * g)).image fun k => ({.B k, .B (nxt g k)} : Finset Pos))

/-- New positions (vertices outside the triple). -/
def IsNew : Pos → Prop
  | .A => False
  | .C => True
  | .B i => 2 ≤ i

variable {g : ℕ}

/-! ### Index arithmetic -/

theorem nxt_lt (hg : 1 ≤ g) {k : ℕ} (hk : k < 2 * g) : nxt g k < 2 * g := by
  unfold nxt; split_ifs <;> omega

theorem nxt_ne (hg : 1 ≤ g) (k : ℕ) : nxt g k ≠ k := by
  unfold nxt; split_ifs <;> omega

theorem nxt_mod {k : ℕ} (hk : k < 2 * g) : (nxt g k) % 2 ≠ k % 2 := by
  unfold nxt; split_ifs <;> omega

theorem nxt_nxt (hg : 2 ≤ g) {k l : ℕ} (hk : k < 2 * g) (hl : l < 2 * g)
    (h1 : nxt g k = l) (h2 : nxt g l = k) : False := by
  unfold nxt at h1 h2; split_ifs at h1 h2 <;> omega

theorem nxt_inj {k l : ℕ} (hk : k < 2 * g) (hl : l < 2 * g) (h : nxt g k = nxt g l) : k = l := by
  unfold nxt at h; split_ifs at h <;> omega

theorem nxt_eq_iff (hg : 2 ≤ g) {k i : ℕ} (hk : k < 2 * g) (hi1 : 2 ≤ i) (hi2 : i < 2 * g) :
    nxt g k = i ↔ k + 1 = i := by
  unfold nxt; split_ifs <;> omega

theorem nxt_zero (hg : 2 ≤ g) : nxt g 0 = 1 := by
  unfold nxt; split_ifs <;> omega

/-! ### Membership -/

theorem mem_tri {x p : Pos} {k : ℕ} : p ∈ tri g x k ↔ p = x ∨ p = .B k ∨ p = .B (nxt g k) := by
  simp [tri]

theorem B_mem_tri {x : Pos} (hx : x = .A ∨ x = .C) {i k : ℕ} :
    Pos.B i ∈ tri g x k ↔ i = k ∨ i = nxt g k := by
  rcases hx with rfl | rfl <;> simp [mem_tri]

theorem A_mem_tri {x : Pos} {k : ℕ} : Pos.A ∈ tri g x k ↔ x = .A := by
  simp [mem_tri, eq_comm]

theorem C_mem_tri {x : Pos} {k : ℕ} : Pos.C ∈ tri g x k ↔ x = .C := by
  simp [mem_tri, eq_comm]

theorem inApex_cases (k : ℕ) : inApex k = .A ∨ inApex k = .C := by
  unfold inApex; split_ifs <;> simp

theorem outApex_cases (k : ℕ) : outApex k = .A ∨ outApex k = .C := by
  unfold outApex; split_ifs <;> simp

theorem card_tri (hg : 1 ≤ g) {x : Pos} (hx : x = .A ∨ x = .C) (k : ℕ) : (tri g x k).card = 3 := by
  have hne := nxt_ne hg k
  rcases hx with rfl | rfl <;>
  · rw [tri, card_insert_of_notMem (by simp), card_pair (by simp [Ne.symm hne])]

/-- Two triangles of the sphere with different indices share at most one position, provided equal
apices come with equal index parities. -/
theorem tri_inter_card (hg : 2 ≤ g) {x y : Pos} (hx : x = .A ∨ x = .C) (hy : y = .A ∨ y = .C)
    {k l : ℕ} (hk : k < 2 * g) (hl : l < 2 * g) (hkl : k ≠ l) (hxy : x = y → k % 2 = l % 2) :
    (tri g x k ∩ tri g y l).card ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  rw [mem_inter] at hu hv
  have mk := nxt_mod hk
  have ml := nxt_mod hl
  have nn : nxt g k ≠ l ∨ nxt g l ≠ k := by
    by_contra h
    push Not at h
    exact nxt_nxt hg hk hl h.1 h.2
  have ni : nxt g k ≠ nxt g l := fun h => hkl (nxt_inj hk hl h)
  have nk := nxt_ne (show 1 ≤ g by omega) k
  have nl := nxt_ne (show 1 ≤ g by omega) l
  rcases u with _ | _ | i <;> rcases v with _ | _ | j
  · rfl
  · exfalso
    rw [A_mem_tri, A_mem_tri] at hu
    rw [C_mem_tri, C_mem_tri] at hv
    exact absurd (hu.1.symm.trans hv.1) (by simp)
  · exfalso
    rw [A_mem_tri, A_mem_tri] at hu
    rw [B_mem_tri hx, B_mem_tri hy] at hv
    have := hxy (hu.1.trans hu.2.symm)
    omega
  · exfalso
    rw [C_mem_tri, C_mem_tri] at hu
    rw [A_mem_tri, A_mem_tri] at hv
    exact absurd (hu.1.symm.trans hv.1) (by simp)
  · rfl
  · exfalso
    rw [C_mem_tri, C_mem_tri] at hu
    rw [B_mem_tri hx, B_mem_tri hy] at hv
    have := hxy (hu.1.trans hu.2.symm)
    omega
  · exfalso
    rw [A_mem_tri, A_mem_tri] at hv
    rw [B_mem_tri hx, B_mem_tri hy] at hu
    have := hxy (hv.1.trans hv.2.symm)
    omega
  · exfalso
    rw [C_mem_tri, C_mem_tri] at hv
    rw [B_mem_tri hx, B_mem_tri hy] at hu
    have := hxy (hv.1.trans hv.2.symm)
    omega
  · rw [B_mem_tri hx, B_mem_tri hy] at hu hv
    congr 1
    omega

theorem inApex_eq {k l : ℕ} (h : inApex k = inApex l) : k % 2 = l % 2 := by
  unfold inApex at h; split_ifs at h <;> first | omega | exact absurd h (by simp)

theorem outApex_eq {k l : ℕ} (h : outApex k = outApex l) : k % 2 = l % 2 := by
  unfold outApex at h; split_ifs at h <;> first | omega | exact absurd h (by simp)

theorem mIn_tri (hg : 1 ≤ g) : IsTriSys (mIn g) := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := mem_image.1 ht
  exact card_tri hg (inApex_cases k) k

theorem mOut_tri (hg : 1 ≤ g) : IsTriSys (mOut g) := by
  intro t ht
  obtain ⟨k, -, rfl⟩ := mem_image.1 ht
  exact card_tri hg (outApex_cases k) k

theorem mIn_linear (hg : 2 ≤ g) : IsLinear (mIn g) := by
  intro t ht t' ht' hne
  obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
  obtain ⟨l, hl, rfl⟩ := mem_image.1 ht'
  rw [mem_range] at hk hl
  have hkl : k ≠ l := by rintro rfl; exact hne rfl
  exact tri_inter_card hg (inApex_cases k) (inApex_cases l) hk hl hkl inApex_eq

theorem mOut_linear (hg : 2 ≤ g) : IsLinear (mOut g) := by
  intro t ht t' ht' hne
  obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
  obtain ⟨l, hl, rfl⟩ := mem_image.1 ht'
  rw [mem_Ico] at hk hl
  have hkl : k ≠ l := by rintro rfl; exact hne rfl
  exact tri_inter_card hg (outApex_cases k) (outApex_cases l) hk.2 hl.2 hkl outApex_eq

/-! ### Edges -/

/-- The `2`-subsets of a `3`-set are its three pairs. -/
theorem two_subset_three {p q r : Pos} {e : Finset Pos} (he : e ⊆ {p, q, r}) (hc : e.card = 2) :
    e = {p, q} ∨ e = {p, r} ∨ e = {q, r} := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.1 hc
  have hu : u ∈ ({p, q, r} : Finset Pos) := he (by simp)
  have hv : v ∈ ({p, q, r} : Finset Pos) := he (by simp)
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | exact absurd rfl huv | simp [pair_comm]

theorem pair_sub {p q : Pos} {t : Finset Pos} : ({p, q} : Finset Pos) ⊆ t ↔ p ∈ t ∧ q ∈ t := by
  rw [insert_subset_iff, singleton_subset_iff]

theorem card_pair_AB (i : ℕ) : ({Pos.A, Pos.B i} : Finset Pos).card = 2 := card_pair (by simp)
theorem card_pair_CB (i : ℕ) : ({Pos.C, Pos.B i} : Finset Pos).card = 2 := card_pair (by simp)
theorem card_pair_BB (hg : 1 ≤ g) (k : ℕ) : ({Pos.B k, Pos.B (nxt g k)} : Finset Pos).card = 2 :=
  card_pair (by simpa using (nxt_ne hg k).symm)

theorem mem_mQ {e : Finset Pos} : e ∈ mQ g ↔ (∃ i, 2 ≤ i ∧ i < 2 * g ∧ e = {.A, .B i}) ∨
    (∃ i, i < 2 * g ∧ e = {.C, .B i}) ∨ (∃ k, 1 ≤ k ∧ k < 2 * g ∧ e = {.B k, .B (nxt g k)}) := by
  simp only [mQ, mem_union, mem_image, mem_Ico, mem_range]
  constructor
  · rintro ((⟨i, ⟨h1, h2⟩, rfl⟩ | ⟨i, h, rfl⟩) | ⟨k, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl ⟨i, h1, h2, rfl⟩
    · exact Or.inr (Or.inl ⟨i, h, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, h1, h2, rfl⟩)
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h, rfl⟩ | ⟨k, h1, h2, rfl⟩)
    · exact Or.inl (Or.inl ⟨i, ⟨h1, h2⟩, rfl⟩)
    · exact Or.inl (Or.inr ⟨i, h, rfl⟩)
    · exact Or.inr ⟨k, ⟨h1, h2⟩, rfl⟩

theorem tri_mem_mOut {k : ℕ} (h1 : 1 ≤ k) (h2 : k < 2 * g) : tri g (outApex k) k ∈ mOut g :=
  mem_image.2 ⟨k, mem_Ico.2 ⟨h1, h2⟩, rfl⟩

theorem tri_mem_mIn {k : ℕ} (h2 : k < 2 * g) : tri g (inApex k) k ∈ mIn g :=
  mem_image.2 ⟨k, mem_range.2 h2, rfl⟩

theorem nxt_of_lt {k : ℕ} (h : k + 1 < 2 * g) : nxt g k = k + 1 := by
  unfold nxt; split_ifs <;> omega

theorem nxt_last (hg : 1 ≤ g) : nxt g (2 * g - 1) = 0 := by
  unfold nxt; split_ifs <;> omega

theorem outApex_even {k : ℕ} (h : k % 2 = 0) : outApex k = .A := by unfold outApex; rw [if_pos h]
theorem outApex_odd {k : ℕ} (h : k % 2 = 1) : outApex k = .C := by
  unfold outApex; rw [if_neg (by omega)]
theorem inApex_even {k : ℕ} (h : k % 2 = 0) : inApex k = .C := by unfold inApex; rw [if_pos h]
theorem inApex_odd {k : ℕ} (h : k % 2 = 1) : inApex k = .A := by
  unfold inApex; rw [if_neg (by omega)]

/-- The out-decomposition covers exactly the sphere graph. -/
theorem edgesOf_mOut (hg : 2 ≤ g) : edgesOf (mOut g) = mQ g := by
  have hg1 : 1 ≤ g := by omega
  ext e
  rw [mem_edgesOf, mem_mQ]
  constructor
  · rintro ⟨hc, t, ht, het⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    rw [mem_Ico] at hk
    rcases two_subset_three het hc with rfl | rfl | rfl
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · rw [outApex_even hp]; exact Or.inl ⟨k, by omega, hk.2, rfl⟩
      · rw [outApex_odd hp]; exact Or.inr (Or.inl ⟨k, hk.2, rfl⟩)
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · rw [outApex_even hp]
        refine Or.inl ⟨k + 1, by omega, by omega, ?_⟩
        rw [nxt_of_lt (by omega)]
      · rw [outApex_odd hp]; exact Or.inr (Or.inl ⟨nxt g k, nxt_lt hg1 hk.2, rfl⟩)
    · exact Or.inr (Or.inr ⟨k, hk.1, hk.2, rfl⟩)
  · rintro (⟨i, h1, h2, rfl⟩ | ⟨i, h, rfl⟩ | ⟨k, h1, h2, rfl⟩)
    · refine ⟨card_pair_AB i, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · refine ⟨_, tri_mem_mOut (k := i) (by omega) h2, pair_sub.2 ⟨?_, ?_⟩⟩
        · rw [A_mem_tri, outApex_even hp]
        · rw [B_mem_tri (outApex_cases i)]; exact Or.inl rfl
      · refine ⟨_, tri_mem_mOut (k := i - 1) (by omega) (by omega), pair_sub.2 ⟨?_, ?_⟩⟩
        · rw [A_mem_tri, outApex_even (by omega)]
        · rw [B_mem_tri (outApex_cases _)]; right; rw [nxt_of_lt (by omega)]; omega
    · refine ⟨card_pair_CB i, ?_⟩
      rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · rcases Nat.eq_zero_or_pos i with h0 | hpos
        · refine ⟨_, tri_mem_mOut (k := 2 * g - 1) (by omega) (by omega), pair_sub.2 ⟨?_, ?_⟩⟩
          · rw [C_mem_tri, outApex_odd (by omega)]
          · rw [B_mem_tri (outApex_cases _)]; right; rw [nxt_last hg1]; exact h0
        · refine ⟨_, tri_mem_mOut (k := i - 1) (by omega) (by omega), pair_sub.2 ⟨?_, ?_⟩⟩
          · rw [C_mem_tri, outApex_odd (by omega)]
          · rw [B_mem_tri (outApex_cases _)]; right; rw [nxt_of_lt (by omega)]; omega
      · refine ⟨_, tri_mem_mOut (k := i) (by omega) h, pair_sub.2 ⟨?_, ?_⟩⟩
        · rw [C_mem_tri, outApex_odd hp]
        · rw [B_mem_tri (outApex_cases i)]; exact Or.inl rfl
    · refine ⟨card_pair_BB hg1 k, _, tri_mem_mOut h1 h2, pair_sub.2 ⟨?_, ?_⟩⟩
      · rw [B_mem_tri (outApex_cases k)]; exact Or.inl rfl
      · rw [B_mem_tri (outApex_cases k)]; exact Or.inr rfl

theorem mem_tEdges_mT {e : Finset Pos} :
    e ∈ tEdges mT ↔ e = {.A, .B 0} ∨ e = {.A, .B 1} ∨ e = {.B 0, .B 1} := by
  rw [mem_tEdges]
  constructor
  · rintro ⟨he, hc⟩; exact two_subset_three he hc
  · rintro (rfl | rfl | rfl)
    · exact ⟨pair_sub.2 ⟨by simp [mT], by simp [mT]⟩, card_pair (by simp)⟩
    · exact ⟨pair_sub.2 ⟨by simp [mT], by simp [mT]⟩, card_pair (by simp)⟩
    · exact ⟨pair_sub.2 ⟨by simp [mT], by simp [mT]⟩, card_pair (by simp)⟩

/-- The in-decomposition covers exactly the sphere graph together with the triple. -/
theorem edgesOf_mIn (hg : 2 ≤ g) : edgesOf (mIn g) = mQ g ∪ tEdges mT := by
  have hg1 : 1 ≤ g := by omega
  ext e
  rw [mem_union, mem_edgesOf, mem_mQ, mem_tEdges_mT]
  constructor
  · rintro ⟨hc, t, ht, het⟩
    obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    rw [mem_range] at hk
    rcases two_subset_three het hc with rfl | rfl | rfl
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · rw [inApex_even hp]; exact Or.inl (Or.inr (Or.inl ⟨k, hk, rfl⟩))
      · rw [inApex_odd hp]
        rcases Nat.lt_or_ge k 2 with hk2 | hk2
        · have : k = 1 := by omega
          subst this; exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inl (Or.inl ⟨k, hk2, hk, rfl⟩)
    · rcases Nat.mod_two_eq_zero_or_one k with hp | hp
      · rw [inApex_even hp]; exact Or.inl (Or.inr (Or.inl ⟨nxt g k, nxt_lt hg1 hk, rfl⟩))
      · rw [inApex_odd hp]
        by_cases hl : k + 1 = 2 * g
        · have : nxt g k = 0 := by unfold nxt; rw [if_pos hl]
          rw [this]; exact Or.inr (Or.inl rfl)
        · refine Or.inl (Or.inl ⟨k + 1, by omega, by omega, ?_⟩)
          rw [nxt_of_lt (by omega)]
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; rw [nxt_zero hg]; exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl (Or.inr (Or.inr ⟨k, hpos, hk, rfl⟩))
  · have key : ∀ x : Pos, ∀ i k, k < 2 * g → inApex k = x → (i = k ∨ i = nxt g k) →
        ({x, .B i} : Finset Pos).card = 2 →
        e = {x, .B i} → e.card = 2 ∧ ∃ t ∈ mIn g, e ⊆ t := by
      rintro x i k hk rfl hik hc rfl
      refine ⟨hc, _, tri_mem_mIn hk, pair_sub.2 ⟨by simp [mem_tri], ?_⟩⟩
      rw [B_mem_tri (inApex_cases k)]; exact hik
    rintro ((⟨i, h1, h2, rfl⟩ | ⟨i, h, rfl⟩ | ⟨k, h1, h2, rfl⟩) | (rfl | rfl | rfl))
    · rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · exact key _ i (i - 1) (by omega) (inApex_odd (by omega))
          (Or.inr (by rw [nxt_of_lt (by omega)]; omega)) (card_pair_AB i) rfl
      · exact key _ i i h2 (inApex_odd hp) (Or.inl rfl) (card_pair_AB i) rfl
    · rcases Nat.mod_two_eq_zero_or_one i with hp | hp
      · exact key _ i i h (inApex_even hp) (Or.inl rfl) (card_pair_CB i) rfl
      · exact key _ i (i - 1) (by omega) (inApex_even (by omega))
          (Or.inr (by rw [nxt_of_lt (by omega)]; omega)) (card_pair_CB i) rfl
    · refine ⟨card_pair_BB hg1 k, _, tri_mem_mIn h2, pair_sub.2 ⟨?_, ?_⟩⟩
      · rw [B_mem_tri (inApex_cases k)]; exact Or.inl rfl
      · rw [B_mem_tri (inApex_cases k)]; exact Or.inr rfl
    · exact key _ 0 (2 * g - 1) (by omega) (inApex_odd (by omega)) (Or.inr (nxt_last hg1).symm)
        (card_pair_AB 0) rfl
    · exact key _ 1 1 (by omega) (inApex_odd (by omega)) (Or.inl rfl) (card_pair_AB 1) rfl
    · refine ⟨card_pair (by simp), _, tri_mem_mIn (k := 0) (by omega), pair_sub.2 ⟨?_, ?_⟩⟩
      · rw [B_mem_tri (inApex_cases 0)]; exact Or.inl rfl
      · rw [B_mem_tri (inApex_cases 0)]; right; rw [nxt_zero hg]

/-- Every sphere edge contains a new position. -/
theorem mQ_new (hg : 2 ≤ g) {e : Finset Pos} (he : e ∈ mQ g) : ∃ p ∈ e, IsNew p := by
  rcases mem_mQ.1 he with ⟨i, h1, h2, rfl⟩ | ⟨i, h, rfl⟩ | ⟨k, h1, h2, rfl⟩
  · exact ⟨.B i, by simp, h1⟩
  · exact ⟨.C, by simp, trivial⟩
  · rcases Nat.lt_or_ge k 2 with hk | hk
    · refine ⟨.B (nxt g k), by simp, ?_⟩
      show 2 ≤ nxt g k
      rw [nxt_of_lt (by omega)]; omega
    · exact ⟨.B k, by simp, hk⟩

theorem not_new_of_mem_mT {p : Pos} (hp : p ∈ mT) : ¬ IsNew p := by
  simp only [mT, mem_insert, mem_singleton] at hp
  rcases hp with rfl | rfl | rfl <;> simp [IsNew]

theorem disjoint_mQ_mT (hg : 2 ≤ g) : Disjoint (mQ g) (tEdges mT) := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨p, hp, hnew⟩ := mQ_new hg he
  exact not_new_of_mem_mT ((mem_tEdges.1 he').1 hp) hnew

theorem mQ_isGraph (hg : 2 ≤ g) : IsGraph (mQ g) := by
  rw [← edgesOf_mOut hg]; exact isGraph_edgesOf _

/-- The out-decomposition decomposes the sphere graph. -/
theorem mOut_decomp (hg : 2 ≤ g) : IsTriDecomp (mQ g) (mOut g) := by
  rw [← edgesOf_mOut hg]
  exact isTriDecomp_of_linear (mOut_tri (by omega)) (mOut_linear hg)

/-- The in-decomposition decomposes the sphere graph together with the triple. -/
theorem mIn_decomp (hg : 2 ≤ g) : IsTriDecomp (mQ g ∪ tEdges mT) (mIn g) := by
  rw [← edgesOf_mIn hg]
  exact isTriDecomp_of_linear (mIn_tri (by omega)) (mIn_linear hg)

/-! ### Lemma 3.7(1): a private new vertex -/

/-- Members of the in- and out-decompositions. -/
theorem mem_mIn_mOut {t : Finset Pos} (ht : t ∈ mIn g ∪ mOut g) :
    ∃ x k, (x = .A ∨ x = .C) ∧ k < 2 * g ∧ (k = 0 → x = .C) ∧ t = tri g x k := by
  rcases mem_union.1 ht with ht | ht
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    refine ⟨_, k, inApex_cases k, mem_range.1 hk, fun h0 => ?_, rfl⟩
    subst h0; rfl
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 ht
    rw [mem_Ico] at hk
    exact ⟨_, k, outApex_cases k, hk.2, fun h0 => by omega, rfl⟩

/-- **Lemma 3.7(1).** Let `𝓔` be a nonempty linear family of at most `g` triangles from the in- and
out-decompositions of a `g`-sphere. Some new position lies in exactly one triangle of `𝓔`. -/
theorem private_vertex (hg : 2 ≤ g) {𝓔 : Finset (Finset Pos)} (hsub : 𝓔 ⊆ mIn g ∪ mOut g)
    (hne : 𝓔.Nonempty) (hcard : 𝓔.card ≤ g) (hlin : IsLinear 𝓔) :
    ∃ p, IsNew p ∧ ∃ t ∈ 𝓔, p ∈ t ∧ ∀ t' ∈ 𝓔, p ∈ t' → t' = t := by
  have hg1 : 1 ≤ g := by omega
  set S := (range (2 * g)).filter (fun k => ∃ t ∈ 𝓔, Pos.B k ∈ t ∧ Pos.B (nxt g k) ∈ t) with hS
  have hSsub : S ⊆ range (2 * g) := filter_subset _ _
  -- a triangle of `𝓔` containing `B k` and `B (k+1)` is unique
  have huniq : ∀ k, ∀ t ∈ 𝓔, ∀ t' ∈ 𝓔, Pos.B k ∈ t → Pos.B (nxt g k) ∈ t → Pos.B k ∈ t' →
      Pos.B (nxt g k) ∈ t' → t = t' := by
    intro k t ht t' ht' h1 h2 h3 h4
    by_contra hne'
    have := hlin t ht t' ht' hne'
    have hsub2 : ({Pos.B k, Pos.B (nxt g k)} : Finset Pos) ⊆ t ∩ t' :=
      pair_sub.2 ⟨mem_inter.2 ⟨h1, h3⟩, mem_inter.2 ⟨h2, h4⟩⟩
    have := card_le_card hsub2
    rw [card_pair_BB hg1 k] at this
    omega
  -- the index of a member
  have hidx : ∀ t ∈ 𝓔, ∃ x k, (x = .A ∨ x = .C) ∧ k ∈ S ∧ (k = 0 → x = .C) ∧ t = tri g x k := by
    intro t ht
    obtain ⟨x, k, hx, hk, h0, rfl⟩ := mem_mIn_mOut (hsub ht)
    refine ⟨x, k, hx, mem_filter.2 ⟨mem_range.2 hk, _, ht, ?_, ?_⟩, h0, rfl⟩
    · rw [B_mem_tri hx]; exact Or.inl rfl
    · rw [B_mem_tri hx]; exact Or.inr rfl
  -- `|S| ≤ |𝓔|`
  have hScard : S.card ≤ 𝓔.card := by
    classical
    refine card_le_card_of_injOn (fun k => if h : ∃ t ∈ 𝓔, Pos.B k ∈ t ∧ Pos.B (nxt g k) ∈ t
      then h.choose else ∅) ?_ ?_
    · intro k hk
      rw [mem_coe] at hk ⊢
      have hk' := (mem_filter.1 hk).2
      simp only [dif_pos hk']
      exact hk'.choose_spec.1
    · intro k hk l hl hkl
      rw [mem_coe] at hk hl
      have hk' := (mem_filter.1 hk).2
      have hl' := (mem_filter.1 hl).2
      have hkr := mem_range.1 (mem_filter.1 hk).1
      have hlr := mem_range.1 (mem_filter.1 hl).1
      simp only [dif_pos hk', dif_pos hl'] at hkl
      obtain ⟨ht, hk1, hk2⟩ := hk'.choose_spec
      obtain ⟨-, hl1, hl2⟩ := hl'.choose_spec
      rw [← hkl] at hl1 hl2
      obtain ⟨x, m, hx, hmr, -, hm⟩ := mem_mIn_mOut (hsub ht)
      rw [hm, B_mem_tri hx] at hk1 hk2 hl1 hl2
      have := nxt_ne hg1 k
      have := nxt_ne hg1 l
      have n1 : nxt g k ≠ m ∨ nxt g m ≠ k := by
        by_contra h; push Not at h; exact nxt_nxt hg hkr hmr h.1 h.2
      have n2 : nxt g l ≠ m ∨ nxt g m ≠ l := by
        by_contra h; push Not at h; exact nxt_nxt hg hlr hmr h.1 h.2
      omega
  by_cases hxor : ∃ i, 2 ≤ i ∧ i < 2 * g ∧ ¬ ((i - 1 ∈ S) ↔ (i ∈ S))
  · obtain ⟨i, hi2, hi, hx⟩ := hxor
    have key : ∀ t ∈ 𝓔, Pos.B i ∈ t → ∃ k, (k = i - 1 ∨ k = i) ∧ k ∈ S ∧ Pos.B k ∈ t ∧
        Pos.B (nxt g k) ∈ t := by
      intro t ht hit
      obtain ⟨x, k, hx', hkS, -, rfl⟩ := hidx t ht
      have hkr := mem_range.1 (hSsub hkS)
      rw [B_mem_tri hx'] at hit
      refine ⟨k, ?_, hkS, by rw [B_mem_tri hx']; exact Or.inl rfl,
        by rw [B_mem_tri hx']; exact Or.inr rfl⟩
      rcases hit with h | h
      · right; exact h.symm
      · left; have := (nxt_eq_iff hg hkr hi2 hi).1 h.symm; omega
    have hk0e : ∃ k0, (k0 = i - 1 ∨ k0 = i) ∧ k0 ∈ S ∧
        ∀ k, (k = i - 1 ∨ k = i) → k ∈ S → k = k0 := by
      by_cases h1 : i - 1 ∈ S
      · have h2 : i ∉ S := fun h2 => hx ⟨fun _ => h2, fun _ => h1⟩
        refine ⟨i - 1, Or.inl rfl, h1, fun k hk hkS => ?_⟩
        rcases hk with rfl | rfl
        · rfl
        · exact absurd hkS h2
      · have h2 : i ∈ S := by
          by_contra h2; exact hx ⟨fun h => absurd h h1, fun h => absurd h h2⟩
        refine ⟨i, Or.inr rfl, h2, fun k hk hkS => ?_⟩
        rcases hk with rfl | rfl
        · exact absurd hkS h1
        · rfl
    obtain ⟨k0, hk0, hk0S, hk0u⟩ := hk0e
    obtain ⟨t0, ht0, h01, h02⟩ := (mem_filter.1 hk0S).2
    refine ⟨.B i, hi2, t0, ht0, ?_, ?_⟩
    · rcases hk0 with rfl | rfl
      · rw [nxt_of_lt (by omega), Nat.sub_add_cancel (by omega)] at h02; exact h02
      · exact h01
    · intro t' ht' hit'
      obtain ⟨k, hk, hkS, h1, h2⟩ := key t' ht' hit'
      have := hk0u k hk hkS
      subst this
      exact huniq k t' ht' t0 ht0 h1 h2 h01 h02
  · have hxor' : ∀ i, 2 ≤ i → i < 2 * g → (i - 1 ∈ S ↔ i ∈ S) := fun i h1 h2 => by
      by_contra h; exact hxor ⟨i, h1, h2, h⟩
    have hconst : ∀ i, 1 ≤ i → i < 2 * g → (i ∈ S ↔ 1 ∈ S) := by
      intro i hi1 hi
      induction i with
      | zero => omega
      | succ n ih =>
        rcases Nat.eq_zero_or_pos n with h0 | hpos
        · subst h0; exact Iff.rfl
        · rw [← ih hpos (by omega)]
          have := hxor' (n + 1) (by omega) hi
          rw [Nat.add_sub_cancel] at this
          exact this.symm
    by_cases h1 : 1 ∈ S
    · exfalso
      have hsub' : Ico 1 (2 * g) ⊆ S := fun i hi =>
        (hconst i (mem_Ico.1 hi).1 (mem_Ico.1 hi).2).2 h1
      have := card_le_card hsub'
      rw [Nat.card_Ico] at this
      omega
    · have hS0 : ∀ k ∈ S, k = 0 := by
        intro k hk
        by_contra hk0
        have hkr := mem_range.1 (hSsub hk)
        exact h1 ((hconst k (by omega) hkr).1 hk)
      obtain ⟨t, ht⟩ := hne
      obtain ⟨x, k, hx, hkS, h0, rfl⟩ := hidx _ ht
      have hk0 := hS0 k hkS
      have hxC := h0 hk0
      subst hk0
      subst hxC
      refine ⟨.C, trivial, _, ht, by simp [mem_tri], ?_⟩
      intro t' ht' _
      obtain ⟨x', k', hx', hk'S, -, rfl⟩ := hidx _ ht'
      have := hS0 k' hk'S
      subst this
      exact huniq 0 _ ht' _ ht (by rw [B_mem_tri hx']; exact Or.inl rfl)
        (by rw [B_mem_tri hx']; exact Or.inr rfl) (by simp [mem_tri]) (by simp [mem_tri])

end Sphere

end KSSS
