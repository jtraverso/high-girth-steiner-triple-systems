/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ForbB

/-!
# §9.2: the bound (9.1) for the concrete random objects

The objects of §9.2 on the space `e` (coupling coins) × `(θ, R)` × process coins × greedy coins:

* `Lp`: the length `⌈(1 − n^{−β₈})|E(G*)|/3⌉` of the process of Theorem 8.1;
* `MsOf`: `𝓜*`, the triangles chosen by the process (`run`) at time `Lp`;
* `MdS`: `𝓜†` (`Mdag`), guarded by the ambient conditions `GrAmb` (which hold on the support);
* `MdOf`: `𝓜†` for `𝓑 = 𝓘 ∪ 𝓓 ∪ 𝓜*` and the leftover internal edges `leftE`.

Results:

* `tri_diff_eq`: a triangle made of an internal edge `f` and two crossing edges meets
  `U_k ∖ U_{k+1}` exactly in `f`;
* `supp_inst`: the support facts `Supp92` for the concrete objects (from the ambient conditions,
  IG2 and IG4);
* `mdS_B4`: B4 for `MdS` at every outcome;
* **`consist_inst`**: the bound (9.1) (`consist_91`) for the concrete objects, with the A3 bound
  of Theorem 8.1 supplied by an abstract good event (`Good`) on which the two ratios of A3 are
  bounded uniformly by `a₁, a₂`;
* **`tail_nest`**: Lemma 7.7 + Corollary 2.7 (`tail_Lcfg`) for any random marked set under
  `nest` satisfying a joint bound, stated as a `nest` probability.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Regime KSSS.Crude KSSS.Reg KSSS.Process KSSS.Weight KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- The length of the process of Theorem 8.1 on `E0 = G*`. -/
noncomputable def Lp (U : ℕ → Finset V) (k : ℕ) (β8 : ℝ) (E0 : Finset (Finset V)) : ℕ :=
  ⌈(1 - ((U k).card : ℝ) ^ (-β8)) * E0.card / 3⌉₊

/-- `𝓜*`: the triangles chosen by the process at time `Lp`. -/
noncomputable def MsOf (g : ℕ) (U : ℕ → Finset V) (k : ℕ) (β8 : ℝ)
    (Jf : ℕ → Finset (Finset (Finset V))) (E0 A0 : Finset (Finset V))
    (ω : Fin (Lp U k β8 E0) → Fin A0.card.factorial) : Finset (Finset V) :=
  (run ((Icc 4 g).biUnion Jf) A0 (Lp U k β8 E0) ω).C

open Classical in
/-- `𝓜†`, guarded by the ambient conditions (which hold on the support). -/
noncomputable def MdS (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (A R B L : Finset (Finset V)) (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial) :
    Finset (Finset V) :=
  if GrAmb U k A R L then Mdag g F A R B L c m ω else ∅

/-- `𝓜†` for `𝓑 = 𝓘 ∪ 𝓓 ∪ 𝓜*` and the leftover internal edges. -/
noncomputable def MdOf (U : ℕ → Finset V) (k g : ℕ) (F : ℕ → Finset (Finset (Finset V)))
    (G A R I D Ms : Finset (Finset V)) (c m : ℕ) (ω : Fin m → Fin (Fintype.card V).factorial) :
    Finset (Finset V) :=
  MdS U k g F A R (I ∪ D ∪ Ms) (leftE U k G Ms) c m ω

theorem tEdges_disj_of_inter {T T' : Finset V} (h : (T ∩ T').card < 2) :
    Disjoint (tEdges T) (tEdges T') := by
  rw [disjoint_left]
  intro e he he'
  obtain ⟨h1, h2⟩ := mem_tEdges.1 he
  obtain ⟨h1', -⟩ := mem_tEdges.1 he'
  have := card_le_card (subset_inter h1 h1')
  omega

/-- A triangle made of an internal edge `f` and two crossing edges meets `U_k ∖ U_{k+1}` in `f`. -/
theorem tri_diff_eq {U : ℕ → Finset V} {k : ℕ} {T f : Finset V} {R : Finset (Finset V)}
    (hf2 : f.card = 2) (hfU : f ⊆ U k \ U (k + 1)) (hfT : f ⊆ T)
    (hR : ∀ x ∈ R, IsCross U k x) (hRT : (tEdges T).erase f ⊆ R) : T \ U (k + 1) = f := by
  ext z
  constructor
  · rintro hz
    obtain ⟨hzT, hzU⟩ := mem_sdiff.1 hz
    by_contra hzf
    obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < f.card)
    have hne : a ≠ z := fun h => hzf (h ▸ ha)
    have hmem : ({a, z} : Finset V) ∈ (tEdges T).erase f :=
      mem_erase.2 ⟨fun h => hzf (h ▸ (by simp)), pair_mem_tEdges (hfT ha) hzT hne⟩
    obtain ⟨x, hx, y, hy, hxy⟩ := hR _ (hRT hmem)
    have hz' : z ∈ ({x, y} : Finset V) := hxy ▸ (by simp)
    have ha' : a ∈ ({x, y} : Finset V) := hxy ▸ (by simp)
    have haU := (mem_sdiff.1 (hfU ha)).2
    simp only [mem_insert, mem_singleton] at hz' ha'
    rcases hz' with rfl | rfl
    · rcases ha' with rfl | rfl
      · exact hne rfl
      · exact haU hy
    · exact hzU hy
  · intro hz
    exact mem_sdiff.2 ⟨hfT hz, (mem_sdiff.1 (hfU hz)).2⟩

/-- The ambient conditions of the greedy procedure on the support. -/
theorem grAmb_inst {U : ℕ → Finset V} {k : ℕ} {G A Ms : Finset (Finset V)}
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (ω : Finset V → Bool) : GrAmb U k A (resR U k G ω) (leftE U k G Ms) := by
  classical
  refine ⟨fun e he => ?_, fun e he => (mem_filter.1 he).2.1, fun T hT => (hA T hT).1⟩
  obtain ⟨he1, -⟩ := mem_sdiff.1 he
  obtain ⟨heG, heU⟩ := mem_filter.1 he1
  exact ⟨(hG e heG).1, heU⟩

/-- **The support facts of (9.1)** for the concrete objects. -/
theorem supp_inst {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {G A I D : Finset (Finset V)} {p q : ℝ} (ω : Finset V → Bool)
    {J : Finset (Finset (Finset V))} (hJ : ∀ 𝓔 ∈ J, 2 ≤ 𝓔.card) {L M : ℕ}
    (ωp : Fin L → Fin M) (τ c m : ℕ) (ωg : Fin m → Fin (Fintype.card V).factorial)
    (hG : ∀ e ∈ G, e.card = 2 ∧ e ⊆ U k) (hA : ∀ T ∈ A, T.card = 3 ∧ tEdges T ⊆ G)
    (h3 : ∀ T ∈ I ∪ D, T.card = 3) (hID : Disjoint I D)
    (hGID : Disjoint G (edgesOf (I ∪ D))) (hGE : G ⊆ EG) :
    Supp92 EG U k I D (resR U k G ω) (GsOf U k G ω) (AsOf U k G A p q ω)
      (run J (AsOf U k G A p q ω) τ ωp).C
      (MdOf U k g F G A (resR U k G ω) I D (run J (AsOf U k G A p q ω) τ ωp).C c m ωg) := by
  classical
  set R := resR U k G ω with hRdef
  set Gs := GsOf U k G ω with hGsdef
  set As := AsOf U k G A p q ω with hAsdef
  set Ms := (run J As τ ωp).C with hMsdef
  have hR : ∀ x ∈ R, x ∈ G ∧ IsCross U k x := fun x hx =>
    ⟨(mem_filter.1 hx).1, (mem_filter.1 hx).2.1⟩
  have hGsG : ∀ x ∈ Gs, x ∈ G ∧ x ∉ R := fun x hx =>
    ⟨(mem_Gstar.1 hx).1, (mem_Gstar.1 hx).2.1⟩
  have hAsT : ∀ T ∈ As, T ∈ A ∧ tEdges T ⊆ Gs := fun T hT =>
    mem_filter.1 (regA_subset _ _ _ _ hT)
  have hMsAs : Ms ⊆ As := run_C_subset J As ωp τ
  have hinv := inv_run J As hJ ωp τ
  refine ⟨hID, h3, fun e he => ⟨⟨(hG e (hR e he).1).1, hGE (hR e he).1⟩, disjoint_left.1 hGID (hR e he).1⟩, hMsAs,
    fun T hT => ?_,
    fun T hT T' hT' hne => tEdges_disj_of_inter (hinv.2.2.1 T hT T' hT' hne), ?_⟩
  · obtain ⟨hTA, hTGs⟩ := hAsT T (hMsAs hT)
    refine ⟨⟨(hA T hTA).1, (hA T hTA).2.trans hGE⟩, tri_subset_U hG hA hTA,
      disjoint_left.2 fun e he heI => ?_,
      disjoint_left.2 fun e he heR => (hGsG e (hTGs he)).2 heR⟩
    exact disjoint_left.1 hGID (hGsG e (hTGs he)).1 heI
  · unfold MdOf MdS
    by_cases hamb : GrAmb U k A R (leftE U k G Ms)
    · rw [if_pos hamb]
      obtain ⟨hB1, hB1'⟩ := mdag_B1 (g := g) (F := F) (B := I ∪ D ∪ Ms) hamb c m ωg
      refine ⟨fun T hT => ?_, hB1'⟩
      obtain ⟨hTA, i, hi, hfT, hRT⟩ := hB1 T hT
      have hfL := fL_mem hi
      obtain ⟨hfL1, hfMs⟩ := mem_sdiff.1 hfL
      obtain ⟨hfG, hfU⟩ := mem_filter.1 hfL1
      have hf2 := (hG _ hfG).1
      have hdiff := tri_diff_eq hf2 hfU hfT hamb.2.1 hRT
      refine ⟨(hA T hTA).1, tri_subset_U hG hA hTA, ?_, ?_, ?_⟩
      · rw [hdiff]
        refine mem_Gstar.2 ⟨hfG, fun hfR => cross_not_internal (hamb.2.1 _ hfR) hfU, ?_⟩
        intro hsub
        obtain ⟨a, ha⟩ := card_pos.1 (by omega : 0 < (fL (leftE U k G Ms) i).card)
        exact (mem_sdiff.1 (hfU ha)).2 (hsub ha)
      · rw [hdiff]; exact mem_tEdges.2 ⟨hfT, hf2⟩
      · rw [hdiff]; exact hfMs
    · rw [if_neg hamb]
      exact ⟨fun T hT => absurd hT (notMem_empty T), fun T hT => absurd hT (notMem_empty T)⟩

open Classical in
/-- **B4 for `MdS`** at every outcome. -/
theorem mdS_B4 {U : ℕ → Finset V} {k g : ℕ} {F : ℕ → Finset (Finset (Finset V))}
    {A R B L : Finset (Finset V)} {c : ℕ} (hc : 0 < c) (m : ℕ) (S : Finset (Finset V)) :
    ∑ ω : Fin m → Fin (Fintype.card V).factorial, pw (unifP m (Fintype.card V).factorial) ω *
        (if S ⊆ MdS U k g F A R B L c m ω then 1 else 0) ≤ (1 / (c : ℝ)) ^ S.card := by
  have hpmf : IsPMF (unifP m (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  by_cases hamb : GrAmb U k A R L
  · refine le_trans (le_of_eq ?_) (mdag_B4 (g := g) (F := F) (B := B) hamb hc m S)
    refine sum_congr rfl fun ω _ => ?_
    unfold MdS; rw [if_pos hamb]
  · have hE : ∀ ω, MdS U k g F A R B L c m ω = ∅ := fun ω => by unfold MdS; rw [if_neg hamb]
    simp_rw [hE]
    by_cases hS : S = ∅
    · subst hS
      simp only [empty_subset, if_true, mul_one, card_empty, pow_zero]
      exact le_of_eq (sum_pw hpmf)
    · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity)
      rw [if_neg (fun h => hS (subset_empty.1 h)), mul_zero]

/-- The uniform A3 bounds: `b₁^a b₂^e ≤ a₁^a a₂^e`. -/
theorem pow_pair_le {b1 b2 a1 a2 : ℝ} (hb1 : 0 ≤ b1) (h1 : b1 ≤ a1) (hb2 : 0 ≤ b2) (h2 : b2 ≤ a2)
    (i j : ℕ) : b1 ^ i * b2 ^ j ≤ a1 ^ i * a2 ^ j :=
  mul_le_mul (pow_le_pow_left₀ hb1 h1 _) (pow_le_pow_left₀ hb2 h2 _) (pow_nonneg hb2 _)
    (pow_nonneg (hb1.trans h1) _)

open Classical in
/-- **The bound (9.1) for the concrete objects** `𝓘, 𝓓, R, 𝓜*, 𝓜†`. -/
theorem consist_inst {Θ : Type*} [Fintype Θ] {U : ℕ → Finset V} {k g T : ℕ}
    {F : ℕ → Finset (Finset (Finset V))} (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ)
    (G A I D : Θ → Finset (Finset V))
    (Jf : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → ℕ →
      Finset (Finset (Finset V)))
    (Good : (Fin T → Finset (Finset V) → Bool) → Θ × (Finset V → Bool) → Prop)
    {p q r β β8 K8 α8 Cw b a1 a2 η Q : ℝ} {c : ℕ} (m : ℕ)
    (hn : 1 ≤ (U k).card) (hβ1 : β ≤ 1) (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hamb : ∀ θ, ν θ ≠ 0 → (∀ e ∈ G θ, e.card = 2 ∧ e ⊆ U k) ∧
      (∀ t ∈ A θ, t.card = 3 ∧ tEdges t ⊆ G θ) ∧ (∀ t ∈ I θ ∪ D θ, t.card = 3) ∧
      Disjoint (I θ) (D θ) ∧ Disjoint (G θ) (edgesOf (I θ ∪ D θ)))
    (hwd : GWD EG U k p Cw b ν G I D)
    (hJ2 : ∀ e x, ∀ 𝓔 ∈ (Icc 4 g).biUnion (Jf e x), 2 ≤ 𝓔.card)
    (hGood : ∀ e x, ν x.1 ≠ 0 → Good e x →
      K8 * (GsOf U k (G x.1) x.2).card / (AsOf U k (G x.1) (A x.1) p q x.2).card ≤ a1 ∧
      0 ≤ K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ∧
      K8 * ((((GsOf U k (G x.1) x.2).card : ℝ) -
        3 * Lp U k β8 (GsOf U k (G x.1) x.2)) / (GsOf U k (G x.1) x.2).card) ≤ a2)
    (hfail : ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (GsOf U k (G x.1) x.2)
        (AsOf U k (G x.1) (A x.1) p q x.2) (Jf e x) then 0 else 1) ≤ η)
    (hK8 : 0 ≤ K8) (hc : 0 < c) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCw : 0 ≤ Cw) (hb : 0 ≤ b)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hQ : 1 ≤ Q) (hq1 : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2 : a2 * (1 / (c : ℝ)) ≤ Q * (p / (U k).card)) (𝒰 : Finset (Finset V × Fin 3)) :
    nest (PeB U k β) (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2)
      (fun x (ω : Fin (Lp U k β8 (GsOf U k (G x.1) x.2)) →
          Fin (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) =>
        pw (unifP (Lp U k β8 (GsOf U k (G x.1) x.2))
          (AsOf U k (G x.1) (A x.1) p q x.2).card.factorial) ω)
      (pw (unifP m (Fintype.card V).factorial))
      (fun e x ω ω' => if 𝒰 ⊆ rSet (I x.1) (D x.1) (resR U k (G x.1) x.2)
        (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
        (MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
          (MsOf g U k β8 (Jf e x) (GsOf U k (G x.1) x.2) (AsOf U k (G x.1) (A x.1) p q x.2) ω)
          c m ω') then 1 else 0) ≤
      (4 * max Cw 1 ^ 3 * Q) ^ 𝒰.card * (∏ z ∈ 𝒰, piL U k r p z +
        (b + 2 * h81 (Fintype.card V) (U k).card b α8 β8 +
          b * (2 * h81 (Fintype.card V) (U k).card b α8 β8) + η)) := by
  set E0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => GsOf U k (G x.1) x.2
  set A0 : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => AsOf U k (G x.1) (A x.1) p q x.2
  set h := 2 * h81 (Fintype.card V) (U k).card b α8 β8 with hhdef
  have hh : 0 ≤ h := by have := h81_nonneg (Fintype.card V) (U k).card b α8 β8; linarith
  have hnN : 1 ≤ (U k).card := hn
  have hth : ∀ x, 0 ≤ resPi U k r x ∧ resPi U k r x ≤ 1 := fun x => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ pw (bernLaw (resPi U k r)) ω := fun ω => pw_nonneg (isPMF_bernLaw hth) ω
  have hpmfp : ∀ x : Θ × (Finset V → Bool),
      IsPMF (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) :=
    fun x => isPMF_unifP (Nat.factorial_pos _)
  have hpmfg : IsPMF (unifP m (Fintype.card V).factorial) := isPMF_unifP (Nat.factorial_pos _)
  have hc0 : (0 : ℝ) ≤ 1 / (c : ℝ) := by positivity
  have hc1 : 1 / (c : ℝ) ≤ 1 := by
    rw [div_le_one (by exact_mod_cast hc)]; exact_mod_cast hc
  -- the A3 event
  have hG : ∑ e, PeB U k β e * ∑ x : Θ × (Finset V → Bool),
      ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ E0 x, ∑ ω, pw (unifP (Lp U k β8 (E0 x))
          (A0 x).card.factorial) ω *
        (if Ds ⊆ MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω ∧
          Disjoint Es (edgesOf (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h) then 0 else 1) ≤ η := by
    refine le_trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun x _ => ?_) (PeB_nonneg hnN hβ1 e)) hfail
    by_cases hx : ν x.1 = 0
    · rw [hx, zero_mul, zero_mul, zero_mul]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hν0 x.1) (hP0 x.2))
    by_cases hg : Good e x ∧ ¬ A3fail g U k β8 K8 b α8 (E0 x) (A0 x) (Jf e x)
    · rw [if_pos hg, if_pos]
      intro Ds hDs Es hEs
      obtain ⟨h1, h2, h3⟩ := hGood e x hx hg.1
      have hA3 := hg.2
      unfold A3fail at hA3
      rw [not_not] at hA3
      have hb := hA3 (Lp U k β8 (E0 x)) le_rfl Ds hDs Es hEs
      have hb1 : 0 ≤ K8 * ((E0 x).card : ℝ) / (A0 x).card := by positivity
      have hpp := pow_pair_le hb1 h1 h2 h3 Ds.card Es.card
      refine le_trans (le_of_eq ?_) (hb.trans (by linarith))
      unfold pProb pE MsOf
      refine sum_congr rfl fun ω _ => ?_
      congr 1
      exact ite_congr' Iff.rfl
    · rw [if_neg hg]; split_ifs <;> norm_num
  refine consist_91 (Ωp := fun x => Fin (Lp U k β8 (E0 x)) → Fin (A0 x).card.factorial)
    (PeB U k β) (PeB_nonneg hnN hβ1) (sum_PeB hnN hβ1 T) ν hν0 hr0 hr1
    (fun x ω => pw (unifP (Lp U k β8 (E0 x)) (A0 x).card.factorial) ω)
    (fun x ω => pw_nonneg (hpmfp x) ω) (fun x => sum_pw (hpmfp x))
    (pw (unifP m (Fintype.card V).factorial)) (pw_nonneg hpmfg) (sum_pw hpmfg) I D G E0 A0
    (fun e x ω => MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω)
    (fun e x ω ω' => MdOf U k g F (G x.1) (A x.1) (resR U k (G x.1) x.2) (I x.1) (D x.1)
      (MsOf g U k β8 (Jf e x) (E0 x) (A0 x) ω) c m ω')
    hwd.2 ?_ hG ?_ hp0 hp1 hCw hb hh ha10 ha11 ha20 ha21 hc0 hc1 hQ hq1 hq2 𝒰
  · intro e x ω ω' hx
    obtain ⟨hG1, hA1, h31, hID, hGID⟩ := hamb x.1 hx
    exact supp_inst x.2 (hJ2 e x) ω _ c m ω' hG1 hA1 h31 hID hGID (hwd.1 x.1 hx)
  · intro e x ω S
    exact mdS_B4 hc m S

open Classical in
/-- **Lemma 7.7 + Corollary 2.7 under `nest`**: for a random marked set satisfying the joint bound,
the probability that `X(𝔏_{f,j})` exceeds its threshold. -/
theorem tail_nest {E X Ωg : Type*} [Fintype E] [Fintype X] [Fintype Ωg] {Ωp : X → Type*}
    [∀ x, Fintype (Ωp x)] {Pe : E → ℝ} (hPe : ∀ e, 0 ≤ Pe e) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {μp : ∀ x, Ωp x → ℝ} (hμp : ∀ x ω, 0 ≤ μp x ω) {μg : Ωg → ℝ} (hμg : ∀ ω, 0 ≤ μg ω)
    (Rs : E → ∀ x, Ωp x → Ωg → Finset (Finset V × Fin 3))
    {U : ℕ → Finset V} {k j : ℕ} {𝔉 : Finset (Finset (Finset V))}
    (hU : IsVortex U (k + 1)) (hn : 1 ≤ (U k).card) {r p y z C' b' ε γ : ℝ}
    {s : ℕ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hy : 0 ≤ y) (hz : 0 ≤ z)
    (hws : IsWellSpread U k j y z 𝔉) (hj : 4 ≤ j) {f : Finset V} (hf : f.card = 2)
    (hfU : f ⊆ U k \ U (k + 1)) (hyz : z ≤ y * r ^ 2 * p ^ 3 * (U (k + 1)).card)
    (hC : 1 ≤ 2 * C') (hb' : 0 ≤ b') (hε0 : 0 ≤ ε)
    (hεW : ε * ((3 * (Fintype.card V ^ 2 + Fintype.card V ^ 3) + 1 : ℕ) : ℝ) ^ j ≤ 1)
    (hbε : ∀ m ≤ j * s, (2 * C') ^ m * b' ≤ ε ^ m) (hγ : 0 < γ)
    (hpr : ∀ 𝒰 : Finset (Finset V × Fin 3), 𝒰.card ≤ j * s →
      nest Pe μ μp μg (fun e x ω ω' => if 𝒰 ⊆ Rs e x ω ω' then 1 else 0) ≤
        C' ^ 𝒰.card * (∏ w ∈ 𝒰, piL U k r p w + b')) :
    nest Pe μ μp μg (fun e x ω ω' => if 2 * γ * ((2 * C') ^ j * (((k : ℝ) + 2) * 4 ^ j *
        ((j : ℝ) + 1) ^ k * y * r ^ 2 * p ^ 3 * (U (k + 1)).card)) <
          Xc (Lcfg U k 𝔉 f) (Rs e x ω ω') then 1 else 0) ≤
      2 * ((j * s : ℕ) : ℝ) ^ (j * s) / γ ^ s := by
  have h := tail_Lcfg hU hn hr0 hr1 hp0 hp1 hy hz hws hj hf hfU hyz hC hb' hε0 hεW hbε hγ
    (nestLaw_nonneg hPe hμ hμp hμg Rs) (fun 𝒰 h𝒰 => by rw [prSub_nest]; exact hpr 𝒰 h𝒰)
  rw [sum_filter_nest] at h
  refine le_trans (le_of_eq ?_) h
  unfold nest
  refine sum_congr rfl fun e _ => congrArg _ (sum_congr rfl fun x _ => congrArg _
    (sum_congr rfl fun ω _ => congrArg _ (sum_congr rfl fun ω' _ => congrArg _ ?_)))
  exact ite_congr' Iff.rfl

end KSSS.Sec9
