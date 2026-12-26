/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.CrudeDom3
public import KSSS.ProcessCfgMart

/-!
# §8, proof of Lemma 8.6 and Step 3 of Theorem 8.4: the configuration increments

Domination of the one-step changes of `|𝔛_{T,j,c}|` (condition (C) for configurations) by counts
in `ℛ ⊇ 𝒟 ∪ 𝒞(t)`:

* **`Zpair_le`**: the paper's `Z_{T,T',j,c}` (configurations of `𝔛_{T,j,c}` through `T'`,
  `c ≤ j − 5`) is at most `Σ_{j ≤ j'' ≤ g} X(𝔎^{(1)}_{T,T',j'',c+j''−j})(ℛ)` (Lemma 8.6(1)'s
  domination; the lift `𝓢(𝓔) ∈ 𝔉_{j''}` with `𝓞 = 𝓔 ∩ 𝒜 ∖ {T, T'}`);
* `XT_step_sub_le` (gains: `Δ|𝔛_{T,c}| ≤ Z_{T,T*,j,c−1}`), `lossCnt_le` (a lost configuration
  contains an available `T' ≠ T` with `T' = T*` or `T' ∈ 𝒯_{T*}`), `threats_symm`;
* **`cfg_gain_le`**: `|𝔛_{T,c}(t+1)| − |𝔛_{T,c}(t)| ≤ Σ_{j''} X(𝔎^{(1)}_{T,T*,j'',c−1+j''−j})(ℛ)`;
* **`cfg_loss_le`** (`c ≤ j − 5`): `|𝔛_{T,c}(t)| − |𝔛_{T,c}(t+1)| ≤
  Σ_{T' ∈ ({T*} ∪ 𝒯_{T*}) ∖ {T}} Σ_{j''} X(𝔎^{(1)}_{T,T',j'',c+j''−j})(ℛ)`, and the form
  `≤ (1 + |𝒯_{T*}|) M` (`cfg_loss_le_max`);
* **`cfg_loss_top_le`** (`c = j − 4`): `|𝔛_{T,j−4}(t)| − |𝔛_{T,j−4}(t+1)| ≤ |𝒯_T ∩ 𝒯_{T*}| + collide`,
  hence `≤ 9 + Σ X(𝔎^{(2)}) + Σ X(𝔎^{(2)}) + X(𝔎^{(3)}_{T,T*}) + X(𝔎^{(3)}_{T,T})`
  (`cfg_loss_top_K`; the paper writes `X_{T,T*}`, the collisions being its `Z_{T,T}`).
-/

@[expose] public section

namespace KSSS.Crude

open Finset KSSS.Weight KSSS.Process KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
  {D A0 : Finset (Finset V)} {𝔍 : Finset (Finset (Finset V))}
  {jl : Finset (Finset V) → ℕ} {Sl : Finset (Finset V) → Finset (Finset V)}

/-! ### Counting tools -/

omit [Fintype V] in
/-- Threatening is symmetric among available triangles. -/
theorem threats_symm {S : PState V} {T T' : Finset V} (hT : T ∈ S.A)
    (h : T' ∈ threats 𝔍 S T) : T ∈ threats 𝔍 S T' := by
  obtain ⟨_, hne, hor⟩ := mem_filter.1 h
  refine mem_filter.2 ⟨hT, Ne.symm hne, ?_⟩
  rcases hor with h2 | ⟨E, hE, hsub⟩
  · left; rwa [inter_comm]
  · right; exact ⟨E, hE, by rw [insert_comm]; exact hsub⟩

omit [Fintype V] [DecidableEq V] in
/-- `|L| ≤ |f(L)| + Σ_{a ∈ L} #{b ∈ L ∖ {a} : f b = f a}`. -/
theorem card_le_image_add {α β : Type*} [DecidableEq α] [DecidableEq β] (L : Finset α)
    (f : α → β) :
    L.card ≤ (L.image f).card + ∑ a ∈ L, ((L.erase a).filter (fun b => f b = f a)).card := by
  classical
  set P : α → Prop := fun a => (L.erase a).filter (fun b => f b = f a) = ∅
  have hsplit := card_filter_add_card_filter_not (s := L) P
  have h1 : (L.filter P).card ≤ (L.image f).card := by
    refine card_le_card_of_injOn f (fun a ha => ?_) (fun a ha b hb hab => ?_)
    · exact mem_coe.2 (mem_image_of_mem f (mem_filter.1 (mem_coe.1 ha)).1)
    · by_contra hne
      have ha' := mem_filter.1 (mem_coe.1 ha)
      have hb' := mem_filter.1 (mem_coe.1 hb)
      have hmem : b ∈ (L.erase a).filter (fun b => f b = f a) :=
        mem_filter.2 ⟨mem_erase.2 ⟨Ne.symm hne, hb'.1⟩, hab.symm⟩
      have h0 : (L.erase a).filter (fun b => f b = f a) = ∅ := ha'.2
      rw [h0] at hmem
      exact notMem_empty _ hmem
  have h2 : (L.filter (fun a => ¬ P a)).card ≤
      ∑ a ∈ L, ((L.erase a).filter (fun b => f b = f a)).card := by
    calc (L.filter (fun a => ¬ P a)).card = ∑ _a ∈ L.filter (fun a => ¬ P a), 1 :=
          card_eq_sum_ones _
      _ ≤ ∑ a ∈ L.filter (fun a => ¬ P a), ((L.erase a).filter (fun b => f b = f a)).card :=
          sum_le_sum fun a ha => card_pos.2 (nonempty_iff_ne_empty.2 (mem_filter.1 ha).2)
      _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
  omega

/-! ### `Z_{T,T',j,c}` and `𝔎^{(1)}` -/

/-- **`Z_{T,T',j,c} ≤ Σ_{j''} X(𝔎^{(1)}_{T,T',j'',c+j''−j})(ℛ)`** (`c ≤ j − 5`). -/
theorem Zpair_le (h : Induced U k g F D A0 𝔍 jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    {S : PState V} (hCA : CADisj S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)}
    (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T T' : Finset V} (hT : T ∈ S.A) (hT' : T' ∈ S.A)
    (hne : T ≠ T') {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j c : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hcj : c + 5 ≤ j) :
    (((XT Jj S T c).filter (fun E => T' ∈ E)).card : ℝ) ≤
      ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R := by
  classical
  set X := (XT Jj S T c).filter (fun E => T' ∈ E)
  have hXf : ∀ E ∈ X, E ∈ 𝔍 ∧ T ∈ freeA S E ∧ T' ∈ freeA S E ∧
      (freeA S E).card + 2 + c = j ∧ (∀ x ∈ E, x ∈ S.C ∨ x ∈ S.A) ∧ jl E ∈ Icc j g := by
    intro E hE
    obtain ⟨hEX, hT'E⟩ := mem_filter.1 hE
    obtain ⟨hEJ, hTE, _, hall⟩ := mem_XT_iff.1 hEX
    have hcf := card_freeA Jj hCA hEX
    have hs := hsize E hEJ
    have hEJ' := hJj hEJ
    have hjl := h.hj E hEJ'
    have hc := hcard (jl E) hjl (Sl E) (h.hS E hEJ')
    have hle := card_le_card (h.hsub E hEJ')
    refine ⟨hEJ', mem_freeA.2 ⟨hTE, hT⟩, mem_freeA.2 ⟨hT'E, hT'⟩, by omega, hall,
      mem_Icc.2 ⟨by omega, (mem_Icc.1 hjl).2⟩⟩
  have hfib := card_eq_sum_card_fiberwise (s := X) (t := Icc j g) (f := fun E => jl E)
    (fun E hE => (hXf E hE).2.2.2.2.2)
  rw [hfib]
  push_cast
  refine sum_le_sum fun j'' hj'' => ?_
  have hjj : j ≤ j'' := (mem_Icc.1 hj'').1
  have hK : K1 U k (F j'') T T' j'' (c + j'' - j) = fun 𝓚 => ∑ _i ∈ ({0} : Finset ℕ),
      ((F j'' ×ˢ (univ : Finset (Finset (Finset V)))).filter (fun d =>
        (T ∈ d.1 ∧ T' ∈ d.1 ∧ d.2 ⊆ d.1 \ {T, T'} ∧ d.2.card = j'' - (c + j'' - j) - 4 ∧
          ∀ T'' ∈ d.2, T'' ⊆ U k) ∧ d.1 \ (d.2 ∪ {T, T'}) = 𝓚)).card := by
    funext 𝓚; rw [sum_singleton]; rfl
  rw [hK]
  refine Xc_ge_card ({0} : Finset ℕ) (fun _ => F j'' ×ˢ (univ : Finset (Finset (Finset V))))
    (fun _ d => T ∈ d.1 ∧ T' ∈ d.1 ∧ d.2 ⊆ d.1 \ {T, T'} ∧ d.2.card = j'' - (c + j'' - j) - 4 ∧
      ∀ T'' ∈ d.2, T'' ⊆ U k)
    (fun _ d => d.1 \ (d.2 ∪ {T, T'})) R _
    (fun E => (0, (Sl E, freeA S E \ {T, T'}))) (fun E hE => ?_) (fun E hE E' hE' heq => ?_)
  · obtain ⟨hEX, hjl⟩ := mem_filter.1 hE
    obtain ⟨hEJ, hTf, hT'f, hcf, hall, -⟩ := hXf E hEX
    have hjl' : jl E = j'' := hjl
    have hpair : ({T, T'} : Finset (Finset V)) ⊆ freeA S E :=
      insert_subset hTf (singleton_subset_iff.2 hT'f)
    have hunion : freeA S E \ {T, T'} ∪ {T, T'} = freeA S E := sdiff_union_of_subset hpair
    refine ⟨mem_singleton_self 0, mem_product.2 ⟨by rw [← hjl']; exact h.hS E hEJ, mem_univ _⟩,
      ⟨h.hsub E hEJ (mem_freeA.1 hTf).1, h.hsub E hEJ (mem_freeA.1 hT'f).1, fun x hx => ?_, ?_,
        fun x hx => ?_⟩, ?_⟩
    · obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      exact mem_sdiff.2 ⟨h.hsub E hEJ (mem_freeA.1 hx1).1, hx2⟩
    · rw [card_sdiff_of_subset hpair, card_pair hne]; omega
    · exact (h.htri x (hAA (mem_freeA.1 (mem_sdiff.1 hx).1).2)).2
    · show Sl E \ (freeA S E \ {T, T'} ∪ {T, T'}) ⊆ R
      rw [hunion]
      refine h.rest_subset hEJ hDR fun x hx => ?_
      obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
      rcases hall x hx1 with hC | hA
      · exact hCR hC
      · exact absurd (mem_freeA.2 ⟨hx1, hA⟩) hx2
  · have h1 := (hXf E (mem_filter.1 hE).1).1
    have h2 := (hXf E' (mem_filter.1 hE').1).1
    simp only [Prod.mk.injEq] at heq
    exact h.lift_inj h1 h2 heq.2.1

/-! ### Gains and losses of one step -/

omit [Fintype V] in
/-- Gains: `|𝔛_{T,c}(after T*)| − |𝔛_{T,c}| ≤ #{𝓔 ∈ 𝔛_{T,c−1} : T* ∈ 𝓔}` (`0` if `c = 0`). -/
theorem XT_step_sub_le (𝔍 Jj : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    {T Ts : Finset V} (hTs : Ts ∈ S.A) (c : ℕ) :
    ((XT Jj (stepT 𝔍 S Ts) T c).card : ℝ) - (XT Jj S T c).card ≤
      if 1 ≤ c then (((XT Jj S T (c - 1)).filter (fun E => Ts ∈ E)).card : ℝ) else 0 := by
  have h := card_XT_stepT 𝔍 Jj hCA hTs c (T := T)
  have h1 := card_filter_le (XT Jj S T c)
    (fun E => Ts ∉ E ∧ ∀ T' ∈ freeA S E, T' ∈ (stepT 𝔍 S Ts).A)
  have h2 : ((XT Jj S T (c - 1)).filter (fun E => 1 ≤ c ∧ Ts ∈ E ∧
      ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card ≤
      ((XT Jj S T (c - 1)).filter (fun E => Ts ∈ E)).card :=
    card_le_card fun E hE => mem_filter.2 ⟨(mem_filter.1 hE).1, (mem_filter.1 hE).2.2.1⟩
  split_ifs with hc
  · have : (XT Jj (stepT 𝔍 S Ts) T c).card ≤ (XT Jj S T c).card +
        ((XT Jj S T (c - 1)).filter (fun E => Ts ∈ E)).card := by omega
    have : ((XT Jj (stepT 𝔍 S Ts) T c).card : ℝ) ≤ (XT Jj S T c).card +
        ((XT Jj S T (c - 1)).filter (fun E => Ts ∈ E)).card := by exact_mod_cast this
    linarith
  · have h0 : ((XT Jj S T (c - 1)).filter (fun E => 1 ≤ c ∧ Ts ∈ E ∧
        ∀ T' ∈ freeA S E, T' ≠ Ts → T' ∈ (stepT 𝔍 S Ts).A)).card = 0 :=
      card_eq_zero.2 (filter_eq_empty_iff.2 fun E _ hp => hc hp.1)
    have : (XT Jj (stepT 𝔍 S Ts) T c).card ≤ (XT Jj S T c).card := by omega
    have : ((XT Jj (stepT 𝔍 S Ts) T c).card : ℝ) ≤ (XT Jj S T c).card := by exact_mod_cast this
    linarith

omit [Fintype V] in
/-- A configuration lost by the choice `T* ∈ keepT` contains an available `T' ≠ T` with
`T' = T*` or `T' ∈ 𝒯_{T*}`. -/
theorem lossCnt_le (𝔍 Jj : Finset (Finset (Finset V))) {S : PState V}
    (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) {T Ts : Finset V} (hT : T ∈ S.A)
    (hTs : Ts ∈ keepT 𝔍 S T) (c : ℕ) :
    lossCnt 𝔍 Jj S T c Ts ≤ ((XT Jj S T c).filter (fun E => ∃ T' ∈ freeA S E, T' ≠ T ∧
      (T' = Ts ∨ T' ∈ threats 𝔍 S Ts))).card := by
  unfold lossCnt
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have hTsurv : T ∈ (stepT 𝔍 S Ts).A := (mem_keepT_iff 𝔍 S hT hTsA (hA2 T hT)).2 hTs
  have hTsT : Ts ≠ T := by
    intro he
    have := (mem_sdiff.1 hTs).2
    exact this (he ▸ mem_insert_self _ _)
  refine card_le_card fun E hE => ?_
  obtain ⟨hEX, hlost⟩ := mem_filter.1 hE
  refine mem_filter.2 ⟨hEX, ?_⟩
  by_cases hTsE : Ts ∈ E
  · exact ⟨Ts, mem_freeA.2 ⟨hTsE, hTsA⟩, hTsT, Or.inl rfl⟩
  · have : ∃ T' ∈ freeA S E, T' ∉ (stepT 𝔍 S Ts).A := by
      by_contra hc
      push_neg at hc
      exact hlost ⟨hTsE, hc⟩
    obtain ⟨T', hT'f, hT'n⟩ := this
    have hT'A := (mem_freeA.1 hT'f).2
    have hT'T : T' ≠ T := fun he => hT'n (he ▸ hTsurv)
    rw [mem_stepT_iff 𝔍 S hT'A hTsA (hA2 T' hT'A)] at hT'n
    refine ⟨T', hT'f, hT'T, ?_⟩
    by_cases h1 : Ts = T'
    · exact Or.inl h1.symm
    · have h2 : Ts ∈ threats 𝔍 S T' := by
        by_contra h3; exact hT'n ⟨h1, h3⟩
      exact Or.inr (threats_symm hT'A h2)

/-! ### Condition (C) for configurations in terms of `𝔎^{(1)}`, `𝔎^{(2)}`, `𝔎^{(3)}` -/

/-- **Gains** `≤ Σ_{j''} X(𝔎^{(1)}_{T,T*,j'',c−1+j''−j})(ℛ)`. -/
theorem cfg_gain_le (h : Induced U k g F D A0 𝔍 jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    {S : PState V} (hCA : CADisj S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)}
    (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T Ts : Finset V} (hT : T ∈ S.A)
    (hTs : Ts ∈ keepT 𝔍 S T) {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j c : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hcj : c + 4 ≤ j) :
    ((XT Jj (stepT 𝔍 S Ts) T c).card : ℝ) - (XT Jj S T c).card ≤
      if 1 ≤ c then ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T Ts j'' (c - 1 + j'' - j)) R
      else 0 := by
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have hTsT : T ≠ Ts := by
    intro he
    exact (mem_sdiff.1 hTs).2 (he ▸ mem_insert_self _ _)
  refine (XT_step_sub_le 𝔍 Jj hCA hTsA c).trans ?_
  split_ifs with hc
  · exact Zpair_le h hcard hCA hAA hDR hCR hT hTsA hTsT hJj hsize (by omega)
  · exact le_rfl

/-- **Losses for `c ≤ j − 5`**: at most
`Σ_{T' ∈ ({T*} ∪ 𝒯_{T*}) ∖ {T}} Σ_{j''} X(𝔎^{(1)}_{T,T',j'',c+j''−j})(ℛ)`. -/
theorem cfg_loss_le (h : Induced U k g F D A0 𝔍 jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    {S : PState V} (hCA : CADisj S) (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) (hAA : S.A ⊆ A0)
    {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T Ts : Finset V} (hT : T ∈ S.A)
    (hTs : Ts ∈ keepT 𝔍 S T) {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j c : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hcj : c + 5 ≤ j) :
    ((XT Jj S T c).card : ℝ) - (XT Jj (stepT 𝔍 S Ts) T c).card ≤
      ∑ T' ∈ (insert Ts (threats 𝔍 S Ts)).erase T,
        ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R := by
  classical
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have h1 := card_XT_stepT_ge 𝔍 Jj hCA hTsA c (T := T)
  have h2 := lossCnt_le 𝔍 Jj hA2 hT hTs c
  set Lset := (XT Jj S T c).filter (fun E => ∃ T' ∈ freeA S E, T' ≠ T ∧
    (T' = Ts ∨ T' ∈ threats 𝔍 S Ts))
  have hsub : Lset ⊆ ((insert Ts (threats 𝔍 S Ts)).erase T).biUnion
      (fun T' => (XT Jj S T c).filter (fun E => T' ∈ E)) := by
    intro E hE
    obtain ⟨hEX, T', hT'f, hT'T, hor⟩ := mem_filter.1 hE
    refine mem_biUnion.2 ⟨T', mem_erase.2 ⟨hT'T, ?_⟩, mem_filter.2 ⟨hEX, (mem_freeA.1 hT'f).1⟩⟩
    rcases hor with rfl | h'
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem h'
  have h3 := (card_le_card hsub).trans card_biUnion_le
  have h4 : (lossCnt 𝔍 Jj S T c Ts : ℝ) ≤ ∑ T' ∈ (insert Ts (threats 𝔍 S Ts)).erase T,
      (((XT Jj S T c).filter (fun E => T' ∈ E)).card : ℝ) := by
    exact_mod_cast h2.trans h3
  have h5 : ∑ T' ∈ (insert Ts (threats 𝔍 S Ts)).erase T,
      (((XT Jj S T c).filter (fun E => T' ∈ E)).card : ℝ) ≤
      ∑ T' ∈ (insert Ts (threats 𝔍 S Ts)).erase T,
        ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R := by
    refine sum_le_sum fun T' hT' => ?_
    obtain ⟨hT'T, hT'i⟩ := mem_erase.1 hT'
    have hT'A : T' ∈ S.A := by
      rcases mem_insert.1 hT'i with rfl | h'
      · exact hTsA
      · exact (mem_filter.1 h').1
    exact Zpair_le h hcard hCA hAA hDR hCR hT hT'A (Ne.symm hT'T) hJj hsize hcj
  linarith

/-- **Losses for `c ≤ j − 5`, maximum form**: `≤ (1 + |𝒯_{T*}|) M` if every
`Σ_{j''} X(𝔎^{(1)}_{T,T',j'',c+j''−j})(ℛ)` (`T' ∈ 𝒜 ∖ {T}`) is at most `M`. -/
theorem cfg_loss_le_max (h : Induced U k g F D A0 𝔍 jl Sl)
    (hcard : ∀ j ∈ Icc 4 g, ∀ 𝓢 ∈ F j, 𝓢.card + 2 = j)
    {S : PState V} (hCA : CADisj S) (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) (hAA : S.A ⊆ A0)
    {R : Finset (Finset V)} (hDR : D ⊆ R) (hCR : S.C ⊆ R) {T Ts : Finset V} (hT : T ∈ S.A)
    (hTs : Ts ∈ keepT 𝔍 S T) {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j c : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hcj : c + 5 ≤ j) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ T' ∈ S.A, T' ≠ T → ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R ≤ M) :
    ((XT Jj S T c).card : ℝ) - (XT Jj (stepT 𝔍 S Ts) T c).card ≤
      (1 + (threats 𝔍 S Ts).card) * M := by
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  refine (cfg_loss_le h hcard hCA hA2 hAA hDR hCR hT hTs hJj hsize hcj).trans ?_
  have hb : ∀ T' ∈ (insert Ts (threats 𝔍 S Ts)).erase T,
      ∑ j'' ∈ Icc j g, Xc (K1 U k (F j'') T T' j'' (c + j'' - j)) R ≤ M := by
    intro T' hT'
    obtain ⟨hT'T, hT'i⟩ := mem_erase.1 hT'
    refine hM T' ?_ hT'T
    rcases mem_insert.1 hT'i with rfl | h'
    · exact hTsA
    · exact (mem_filter.1 h').1
  refine (sum_le_sum hb).trans ?_
  rw [sum_const, nsmul_eq_mul]
  have hc1 : ((insert Ts (threats 𝔍 S Ts)).erase T).card ≤ 1 + (threats 𝔍 S Ts).card :=
    (card_erase_le).trans ((card_insert_le _ _).trans (by omega))
  have : (((insert Ts (threats 𝔍 S Ts)).erase T).card : ℝ) ≤ 1 + (threats 𝔍 S Ts).card := by
    exact_mod_cast hc1
  exact mul_le_mul_of_nonneg_right this hM0

omit [Fintype V] in
/-- **Losses for `c = j − 4`**: at most `|𝒯_T ∩ 𝒯_{T*}| + collide`. -/
theorem cfg_loss_top_le (𝔍 : Finset (Finset (Finset V))) {S : PState V} (hCA : CADisj S)
    (hA2 : ∀ T ∈ S.A, 2 ≤ T.card) {T Ts : Finset V} (hT : T ∈ S.A)
    (hTs : Ts ∈ keepT 𝔍 S T) {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hj : 4 ≤ j) :
    ((XT Jj S T (j - 4)).card : ℝ) - (XT Jj (stepT 𝔍 S Ts) T (j - 4)).card ≤
      (threats 𝔍 S T ∩ threats 𝔍 S Ts).card + collide 𝔍 S T := by
  classical
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have hTsthr : Ts ∉ threats 𝔍 S T := fun h' => (mem_sdiff.1 hTs).2 (mem_insert_of_mem h')
  have h1 := card_XT_stepT_ge 𝔍 Jj hCA hTsA (j - 4) (T := T)
  have h2 := lossCnt_le 𝔍 Jj hA2 hT hTs (j - 4)
  set Lset := (XT Jj S T (j - 4)).filter (fun E => ∃ T' ∈ freeA S E, T' ≠ T ∧
    (T' = Ts ∨ T' ∈ threats 𝔍 S Ts)) with hL
  -- facts about lost configurations
  have hfact : ∀ E ∈ Lset, E ∈ cthreat 𝔍 S T ∧ ∃ T'', (freeA S E).erase T = {T''} ∧
      T'' ∈ threats 𝔍 S T ∩ threats 𝔍 S Ts := by
    intro E hE
    obtain ⟨hEX, T', hT'f, hT'T, hor⟩ := mem_filter.1 hE
    obtain ⟨hEJ, hTE, _, hall⟩ := mem_XT_iff.1 hEX
    have hcf := card_freeA Jj hCA hEX
    rw [hsize E hEJ] at hcf
    have hc2 : (freeA S E).card = 2 := by omega
    have hTf : T ∈ freeA S E := mem_freeA.2 ⟨hTE, hT⟩
    have hfe : (freeA S E).erase T = {T'} := by
      refine (eq_of_subset_of_card_le (singleton_subset_iff.2 (mem_erase.2 ⟨hT'T, hT'f⟩))
        ?_).symm
      rw [card_erase_of_mem hTf, hc2, card_singleton]
    have hT'A := (mem_freeA.1 hT'f).2
    -- `T'` threatens `T` through `𝓔`
    have hT'thr : T' ∈ threats 𝔍 S T := by
      refine mem_filter.2 ⟨hT'A, hT'T, Or.inr ⟨E, hJj hEJ, fun x hx => ?_⟩⟩
      rcases hall x hx with hC | hA
      · exact mem_insert_of_mem (mem_insert_of_mem hC)
      · have hxf : x ∈ freeA S E := mem_freeA.2 ⟨hx, hA⟩
        by_cases hxT : x = T
        · rw [hxT]; exact mem_insert_self _ _
        · have : x ∈ (freeA S E).erase T := mem_erase.2 ⟨hxT, hxf⟩
          rw [hfe, mem_singleton] at this
          rw [this]; exact mem_insert_of_mem (mem_insert_self _ _)
    have hT'Ts : T' ∈ threats 𝔍 S Ts := by
      rcases hor with rfl | h'
      · exact absurd hT'thr hTsthr
      · exact h'
    refine ⟨mem_filter.2 ⟨hJj hEJ, hTE, hc2, hall⟩, T', hfe, mem_inter.2 ⟨hT'thr, hT'Ts⟩⟩
  -- `|L| ≤ |image| + same-partner pairs`
  have hcnt := card_le_image_add Lset (fun E => (freeA S E).erase T)
  have himg : (Lset.image (fun E => (freeA S E).erase T)).card ≤
      (threats 𝔍 S T ∩ threats 𝔍 S Ts).card := by
    have hsub : Lset.image (fun E => (freeA S E).erase T) ⊆
        (threats 𝔍 S T ∩ threats 𝔍 S Ts).image (fun x => ({x} : Finset (Finset V))) := by
      intro y hy
      obtain ⟨E, hE, rfl⟩ := mem_image.1 hy
      obtain ⟨_, T'', hfe, hT''⟩ := hfact E hE
      exact mem_image.2 ⟨T'', hT'', hfe.symm⟩
    exact (card_le_card hsub).trans card_image_le
  have hpairs : ∑ E ∈ Lset, ((Lset.erase E).filter (fun E' =>
      (freeA S E').erase T = (freeA S E).erase T)).card ≤ collide 𝔍 S T := by
    have hLC : Lset ⊆ cthreat 𝔍 S T := fun E hE => (hfact E hE).1
    unfold collide
    refine (sum_le_sum fun E hE => ?_).trans (sum_le_sum_of_subset hLC)
    obtain ⟨_, T'', hfe, _⟩ := hfact E hE
    calc ((Lset.erase E).filter (fun E' => (freeA S E').erase T = (freeA S E).erase T)).card
        = ∑ _E' ∈ (Lset.erase E).filter (fun E' =>
            (freeA S E').erase T = (freeA S E).erase T), 1 := card_eq_sum_ones _
      _ ≤ ∑ E' ∈ (Lset.erase E).filter (fun E' =>
            (freeA S E').erase T = (freeA S E).erase T),
            ((freeA S E).erase T ∩ (freeA S E').erase T).card := by
          refine sum_le_sum fun E' hE' => ?_
          rw [(mem_filter.1 hE').2, inter_self, hfe, card_singleton]
      _ ≤ ∑ E' ∈ (cthreat 𝔍 S T).erase E,
            ((freeA S E).erase T ∩ (freeA S E').erase T).card :=
          sum_le_sum_of_subset ((filter_subset _ _).trans (erase_subset_erase _ hLC))
  have htot : lossCnt 𝔍 Jj S T (j - 4) Ts ≤
      (threats 𝔍 S T ∩ threats 𝔍 S Ts).card + collide 𝔍 S T := by omega
  have : (lossCnt 𝔍 Jj S T (j - 4) Ts : ℝ) ≤
      (threats 𝔍 S T ∩ threats 𝔍 S Ts).card + collide 𝔍 S T := by exact_mod_cast htot
  linarith

/-- **Losses for `c = j − 4`** in terms of `𝔎^{(2)}`, `𝔎^{(3)}`. -/
theorem cfg_loss_top_K (h : Induced U k g F D A0 𝔍 jl Sl) {S : PState V} (hI : Inv 𝔍 S)
    (hCA : CADisj S) (hAA : S.A ⊆ A0) {R : Finset (Finset V)} (hDR : D ⊆ R)
    (hCR : S.C ⊆ R) {T Ts : Finset V} (hT : T ∈ S.A) (hTs : Ts ∈ keepT 𝔍 S T)
    {Jj : Finset (Finset (Finset V))} (hJj : Jj ⊆ 𝔍) {j : ℕ}
    (hsize : ∀ E ∈ Jj, E.card = j - 2) (hj : 4 ≤ j) :
    ((XT Jj S T (j - 4)).card : ℝ) - (XT Jj (stepT 𝔍 S Ts) T (j - 4)).card ≤
      9 + ∑ e ∈ tEdges T, Xc (K2 U k g F e Ts) R + ∑ e ∈ tEdges Ts, Xc (K2 U k g F e T) R +
        Xc (K3 U k g F T Ts) R + Xc (K3 U k g F T T) R := by
  have hA2 : ∀ T ∈ S.A, 2 ≤ T.card := fun T hT => by
    rw [(h.htri T (hAA hT)).1]; omega
  have hTsA : Ts ∈ S.A := keepT_subset 𝔍 S T hTs
  have hTsT : T ≠ Ts := by
    intro he
    exact (mem_sdiff.1 hTs).2 (he ▸ mem_insert_self _ _)
  have hlin : (T ∩ Ts).card ≤ 1 := by
    by_contra hc
    exact (mem_sdiff.1 hTs).2 (mem_insert_of_mem (mem_filter.2 ⟨hTsA, Ne.symm hTsT,
      Or.inl (by omega)⟩))
  have h1 := cfg_loss_top_le 𝔍 hCA hA2 hT hTs hJj hsize hj
  have h2 := card_threats_inter_le h hI hCA hAA hDR hCR hT hTsA hTsT hlin
  have h3 := collide_le h hAA hDR hCR hT
  linarith

end KSSS.Crude
