/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9ConsB

/-!
# §9.2, the consistency bound (9.1)

**`consist_91`**: for every set `𝒰` of marked triangles/edges,
`Pr[𝒰 ⊆ ℛ] ≤ (4 C₁³ Q)^{|𝒰|} (∏_{z ∈ 𝒰} π_z + b + h + bh + η)`, where `ℛ = rSet(𝓘, 𝓓, R, 𝓜*, 𝓜†)`,
`π = piL U k r p` are the weights of Lemma 7.7 (`π_e = rp`, `π_{T,1} = 1/N`, `π_{T,2} = p/|U_{lev T}|`),
`C₁ = max(C, 1)` (IG1 constant), and `Q` bounds the two ratios
`p³ a₁ ≤ Q p/n` (A3 for triangles of `𝓜*`, `a₁ = K|E|/|𝒜*|`) and `a₂ c' ≤ Q p/n`
(A3 for the internal edge of a triangle of `𝓜†`, `a₂ = ρ`, times B4, `c' = 1/c`).

The probability is the nested one (`nest`) over the coupling coins `e`, the outcomes `x = (θ, R)`
(`ν ⊗ Bernoulli(r)` on crossing pairs), the process coins (any law depending on `x`) and the greedy
coins (any law). The random objects are abstract (`Ms`, `Md`) and enter through:
* the support facts `Supp92` at every outcome of positive weight (IG2/IG4 and B1 consequences);
* A3 (`Good e x`, outside a set of probability `≤ η`);
* B4 (for every set of triangles).
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Process KSSS.Crude KSSS.Sec7

variable {V : Type*} [Fintype V] [DecidableEq V]

variable {EG : Finset (Finset V)}

/-- The support facts used in (9.1) (`EG`: the fixed graph of Definition 9.2). -/
def Supp92 (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (I D R E0 A0 Ms Md : Finset (Finset V)) : Prop :=
  Disjoint I D ∧ (∀ T ∈ I ∪ D, T.card = 3) ∧ 
  (∀ e ∈ R, (e.card = 2 ∧ e ∈ EG) ∧ e ∉ edgesOf (I ∪ D)) ∧
  Ms ⊆ A0 ∧ (∀ T ∈ Ms, (T.card = 3 ∧ tEdges T ⊆ EG) ∧ T ⊆ U k ∧ Disjoint (tEdges T) (edgesOf (I ∪ D)) ∧
    Disjoint (tEdges T) R) ∧
  (∀ T ∈ Ms, ∀ T' ∈ Ms, T ≠ T' → Disjoint (tEdges T) (tEdges T')) ∧
  (∀ T ∈ Md, T.card = 3 ∧ T ⊆ U k ∧ T \ U (k + 1) ∈ E0 ∧ T \ U (k + 1) ∈ tEdges T ∧
    T \ U (k + 1) ∉ edgesOf Ms) ∧
  (∀ T ∈ Md, ∀ T' ∈ Md, T ≠ T' → Disjoint (tEdges T) (tEdges T'))

/-- The deterministic shape of a partition `𝒯 = 𝒯⁰ ∪ 𝒯* ∪ 𝒯†` that can occur. -/
def Shape92 (EG : Finset (Finset V)) (U : ℕ → Finset V) (k : ℕ) (Is Ds Es0 T0 T1 : Finset (Finset V)) : Prop :=
  (∀ T ∈ Is ∪ Ds, T.card = 3) ∧ (∀ e ∈ Es0 ∪ edgesOf T1, e.card = 2 ∧ e ∈ EG) ∧ Disjoint Is T0 ∧
  Disjoint Es0 (edgesOf T1) ∧ (edgesOf T1).card = 3 * T1.card ∧
  (((Ds \ T0) \ T1).image (fun T => T \ U (k + 1))).card = ((Ds \ T0) \ T1).card ∧
  (∀ T ∈ T1 ∪ (Ds \ T0) \ T1, T ⊆ U k) ∧ Disjoint (Es0 ∪ edgesOf T1) (edgesOf T0)

/-- The canonical partition has the shape `Shape92` on the support. -/
theorem shape_canon {U : ℕ → Finset V} {k : ℕ} {I D R E0 A0 Ms Md Is Ds Es0 : Finset (Finset V)}
    (hs : Supp92 EG U k I D R E0 A0 Ms Md) (hIs : Is ⊆ I) (hEs : Es0 ⊆ R)
    (hDs : Ds ⊆ D ∪ Ms ∪ Md) :
    Shape92 EG U k Is Ds Es0 (Ds ∩ D) ((Ds \ (Ds ∩ D)) ∩ Ms) := by
  obtain ⟨hID, h3, hR2, -, hMs, hMsd, hMd, hMdd⟩ := hs
  set T0 := Ds ∩ D
  set T1 := (Ds \ T0) ∩ Ms
  have hT1 : T1 ⊆ Ms := inter_subset_right
  have hT2 : (Ds \ T0) \ T1 ⊆ Md := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := mem_sdiff.1 hx
    obtain ⟨hx3, hx4⟩ := mem_sdiff.1 hx1
    rcases mem_union.1 (hDs hx3) with hx5 | hx5
    · rcases mem_union.1 hx5 with hx6 | hx6
      · exact absurd (mem_inter.2 ⟨hx3, hx6⟩) hx4
      · exact absurd (mem_inter.2 ⟨hx1, hx6⟩) hx2
    · exact hx5
  have hT0D : edgesOf T0 ⊆ edgesOf (I ∪ D) :=
    biUnion_subset_biUnion_of_subset_left _ (inter_subset_right.trans subset_union_right)
  refine ⟨fun T hT => ?_, fun e he => ?_, ?_, ?_, ?_, ?_, fun T hT => ?_, ?_⟩
  · rcases mem_union.1 hT with hT | hT
    · exact h3 T (mem_union_left _ (hIs hT))
    · rcases mem_union.1 (hDs hT) with hT' | hT'
      · rcases mem_union.1 hT' with hT'' | hT''
        · exact h3 T (mem_union_right _ hT'')
        · exact (hMs T hT'').1.1
      · exact (hMd T hT').1
  · rcases mem_union.1 he with he | he
    · exact (hR2 e (hEs he)).1
    · obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he
      exact ⟨(mem_tEdges.1 heT).2, (hMs T (hT1 hT)).1.2 heT⟩
  · exact disjoint_left.2 fun T hT hT0 => disjoint_left.1 hID (hIs hT) (mem_inter.1 hT0).2
  · refine disjoint_left.2 fun e he he' => ?_
    obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he'
    exact disjoint_left.1 (hMs T (hT1 hT)).2.2.2 heT (hEs he)
  · exact card_edgesOf_disj (fun T hT => (hMs T (hT1 hT)).1.1)
      (fun T hT T' hT' hne => hMsd T (hT1 hT) T' (hT1 hT') hne)
  · refine card_image_of_injOn fun T hT T' hT' heq => ?_
    by_contra hne
    have h1 := (hMd T (hT2 hT)).2.2.2.1
    have h2 := (hMd T' (hT2 hT')).2.2.2.1
    rw [show T \ U (k + 1) = T' \ U (k + 1) from heq] at h1
    exact disjoint_left.1 (hMdd T (hT2 hT) T' (hT2 hT') hne) h1 h2
  · rcases mem_union.1 hT with hT | hT
    · exact (hMs T (hT1 hT)).2.1
    · exact (hMd T (hT2 hT)).2.1
  · refine disjoint_of_subset_right hT0D (disjoint_left.2 fun e he he' => ?_)
    rcases mem_union.1 he with he | he
    · exact (hR2 e (hEs he)).2 he'
    · obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he
      exact disjoint_left.1 (hMs T (hT1 hT)).2.2.1 heT he'

/-- The arithmetic of one partition: the cross terms. -/
theorem arith_part {Cw X1 rU A cc h b Q Pz : ℝ} {n1 m : ℕ} (hCw : 0 ≤ Cw) (hX0 : 0 ≤ X1)
    (hX1 : X1 ≤ 1) (hr0 : 0 ≤ rU) (hr1 : rU ≤ 1) (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hc0 : 0 ≤ cc)
    (hc1 : cc ≤ 1) (hh : 0 ≤ h) (hb : 0 ≤ b) (hmain : X1 * rU * A * cc ≤ Q ^ m * Pz)
    (hn : n1 ≤ 3 * m) :
    Cw ^ n1 * (X1 + b) * rU * ((A + h) * cc) ≤
      max Cw 1 ^ (3 * m) * (Q ^ m * Pz + (b + h + b * h)) := by
  have hC1 : 1 ≤ max Cw 1 := le_max_right _ _
  have hCn : Cw ^ n1 ≤ max Cw 1 ^ (3 * m) :=
    (pow_le_pow_left₀ hCw (le_max_left _ _) n1).trans (pow_le_pow_right₀ hC1 hn)
  have hCn0 : 0 ≤ Cw ^ n1 := pow_nonneg hCw _
  have hexp : (X1 + b) * rU * ((A + h) * cc) =
      X1 * rU * A * cc + (X1 * rU * h * cc + b * rU * (A + h) * cc) := by ring
  have hcross : X1 * rU * h * cc + b * rU * (A + h) * cc ≤ b + h + b * h := by
    have e1 : X1 * rU * h * cc ≤ h := by
      have : X1 * rU * cc ≤ 1 := by
        calc X1 * rU * cc ≤ 1 * 1 * 1 := by gcongr
          _ = 1 := by ring
      nlinarith
    have e2 : b * rU * (A + h) * cc ≤ b * (1 + h) := by
      have h1 : rU * cc ≤ 1 := by nlinarith
      have h2 : A + h ≤ 1 + h := by linarith
      calc b * rU * (A + h) * cc = b * ((rU * cc) * (A + h)) := by ring
        _ ≤ b * (1 * (1 + h)) := by
            gcongr
        _ = b * (1 + h) := by ring
    nlinarith
  have hrhs0 : 0 ≤ Q ^ m * Pz + (b + h + b * h) := by
    have : 0 ≤ X1 * rU * A * cc := by positivity
    nlinarith [mul_nonneg hb hh]
  calc Cw ^ n1 * (X1 + b) * rU * ((A + h) * cc)
      = Cw ^ n1 * ((X1 + b) * rU * ((A + h) * cc)) := by ring
    _ ≤ Cw ^ n1 * (Q ^ m * Pz + (b + h + b * h)) := by
        rw [hexp]; exact mul_le_mul_of_nonneg_left (by linarith) hCn0
    _ ≤ max Cw 1 ^ (3 * m) * (Q ^ m * Pz + (b + h + b * h)) :=
        mul_le_mul_of_nonneg_right hCn hrhs0

/-- The main term of one partition: `p^{u+3t₁} N^{−s} ∏_{𝒯⁰} p λ · r^u · a₁^{t₁} a₂^{t₂} c'^{t₂}
≤ Q^{t₁+t₂} ∏_{𝒰} π`. -/
theorem main_le {U : ℕ → Finset V} {k : ℕ} {r p a1 a2 c' Q : ℝ} (hr0 : 0 ≤ r) (hp0 : 0 ≤ p)
    (ha1 : 0 ≤ a1) (ha2 : 0 ≤ a2) (hc0 : 0 ≤ c') (hQ0 : 0 ≤ Q)
    {Is Ds Es0 T0 T1 : Finset (Finset V)} (hT0 : T0 ⊆ Ds) (hT1 : T1 ⊆ Ds \ T0)
    (hUk : ∀ T ∈ T1 ∪ (Ds \ T0) \ T1, T ⊆ U k)
    (h1 : p ^ 3 * a1 ≤ Q * (p / (U k).card)) (h2 : a2 * c' ≤ Q * (p / (U k).card)) :
    p ^ (Es0.card + 3 * T1.card) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        (∏ T ∈ T0, p * lamU U k T) * r ^ Es0.card *
        (a1 ^ T1.card * a2 ^ ((Ds \ T0) \ T1).card) * c' ^ ((Ds \ T0) \ T1).card ≤
      Q ^ (T1.card + ((Ds \ T0) \ T1).card) * ((r * p) ^ Es0.card *
        (1 / (Fintype.card V : ℝ)) ^ Is.card * ∏ T ∈ Ds, p * lam U k T) := by
  set T2 := (Ds \ T0) \ T1
  set n : ℝ := ((U k).card : ℝ)
  have hlam : ∀ T ∈ T1 ∪ T2, p * lam U k T = p / n := by
    intro T hT
    unfold lam; rw [lev_eq_k (hUk T hT)]; ring
  have hsplit : ∏ T ∈ Ds, p * lam U k T =
      (∏ T ∈ T0, p * lamU U k T) * (p / n) ^ T1.card * (p / n) ^ T2.card := by
    rw [← prod_sdiff hT0, ← prod_sdiff hT1]
    have e1 : ∏ T ∈ T1, p * lam U k T = (p / n) ^ T1.card := by
      rw [prod_congr rfl fun T hT => hlam T (mem_union_left _ hT), prod_const]
    have e2 : ∏ T ∈ T2, p * lam U k T = (p / n) ^ T2.card := by
      rw [prod_congr rfl fun T hT => hlam T (mem_union_right _ hT), prod_const]
    have e0 : ∏ T ∈ T0, p * lam U k T = ∏ T ∈ T0, p * lamU U k T := prod_congr rfl fun T _ => rfl
    rw [e1, e2, e0]; ring
  have hP0 : 0 ≤ ∏ T ∈ T0, p * lamU U k T :=
    prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
  have hN : 0 ≤ (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ := by positivity
  rw [hsplit]
  calc p ^ (Es0.card + 3 * T1.card) * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        (∏ T ∈ T0, p * lamU U k T) * r ^ Es0.card * (a1 ^ T1.card * a2 ^ T2.card) *
          c' ^ T2.card
      = (r * p) ^ Es0.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
          (∏ T ∈ T0, p * lamU U k T) * ((p ^ 3 * a1) ^ T1.card * (a2 * c') ^ T2.card) := by
        rw [pow_add, pow_mul, mul_pow, mul_pow, mul_pow]; ring
    _ ≤ (r * p) ^ Es0.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
          (∏ T ∈ T0, p * lamU U k T) *
            ((Q * (p / n)) ^ T1.card * (Q * (p / n)) ^ T2.card) := by
        have hn0 : 0 ≤ n := Nat.cast_nonneg _
        have hq : 0 ≤ Q * (p / n) := mul_nonneg hQ0 (div_nonneg hp0 hn0)
        refine mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_left₀ (by positivity) h1 _)
          (pow_le_pow_left₀ (by positivity) h2 _) (by positivity) (by positivity)) ?_
        positivity
    _ = Q ^ (T1.card + T2.card) * ((r * p) ^ Es0.card * (1 / (Fintype.card V : ℝ)) ^ Is.card *
          ((∏ T ∈ T0, p * lamU U k T) * (p / n) ^ T1.card * (p / n) ^ T2.card)) := by
        rw [one_div_pow, mul_pow, mul_pow, pow_add, one_div]; ring

/-- The final arithmetic of (9.1). -/
theorem final_arith {C Q Pz Bb η : ℝ} {d m : ℕ} (hC : 1 ≤ C) (hQ : 1 ≤ Q) (hPz : 0 ≤ Pz)
    (hBb : 0 ≤ Bb) (hη : 0 ≤ η) (hd : d ≤ m) :
    4 ^ d * (C ^ (3 * m) * (Q ^ m * Pz + Bb) + η) ≤ (4 * C ^ 3 * Q) ^ m * (Pz + (Bb + η)) := by
  have hQm : 1 ≤ Q ^ m := one_le_pow₀ hQ
  have hCm : 1 ≤ C ^ (3 * m) := one_le_pow₀ hC
  have h4 : (4 : ℝ) ^ d ≤ 4 ^ m := pow_le_pow_right₀ (by norm_num) hd
  have hX : 1 ≤ C ^ (3 * m) * Q ^ m := one_le_mul_of_one_le_of_one_le hCm hQm
  have e1 : (4 * C ^ 3 * Q) ^ m = 4 ^ m * (C ^ (3 * m) * Q ^ m) := by
    rw [mul_pow, mul_pow, ← pow_mul]; ring
  have i1 : C ^ (3 * m) * Bb ≤ C ^ (3 * m) * Q ^ m * Bb :=
    mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by linarith) hQm) hBb
  have i2 : η ≤ C ^ (3 * m) * Q ^ m * η := le_mul_of_one_le_left hη hX
  have inner : C ^ (3 * m) * (Q ^ m * Pz + Bb) + η ≤ C ^ (3 * m) * Q ^ m * (Pz + (Bb + η)) := by
    have : C ^ (3 * m) * (Q ^ m * Pz + Bb) + η =
        C ^ (3 * m) * Q ^ m * Pz + C ^ (3 * m) * Bb + η := by ring
    rw [this]
    have : C ^ (3 * m) * Q ^ m * (Pz + (Bb + η)) =
        C ^ (3 * m) * Q ^ m * Pz + C ^ (3 * m) * Q ^ m * Bb + C ^ (3 * m) * Q ^ m * η := by ring
    rw [this]
    linarith
  have h0 : 0 ≤ C ^ (3 * m) * (Q ^ m * Pz + Bb) + η := by
    have : 0 ≤ C ^ (3 * m) := by linarith
    have : 0 ≤ Q ^ m := by linarith
    positivity
  rw [e1]
  calc 4 ^ d * (C ^ (3 * m) * (Q ^ m * Pz + Bb) + η)
      ≤ 4 ^ m * (C ^ (3 * m) * Q ^ m * (Pz + (Bb + η))) :=
        mul_le_mul h4 inner h0 (by positivity)
    _ = 4 ^ m * (C ^ (3 * m) * Q ^ m) * (Pz + (Bb + η)) := by ring

open Classical in
/-- **The consistency bound (9.1)** (in the form needed by Lemma 7.7). -/
theorem consist_91 {E Θ Ωg : Type*} [Fintype E] [Fintype Θ] [Fintype Ωg]
    {Ωp : Θ × (Finset V → Bool) → Type*} [∀ x, Fintype (Ωp x)]
    {U : ℕ → Finset V} {k : ℕ}
    (Pe : E → ℝ) (hPe0 : ∀ e, 0 ≤ Pe e) (hPe1 : ∑ e, Pe e = 1)
    (ν : Θ → ℝ) (hν0 : ∀ θ, 0 ≤ ν θ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (μp : ∀ x, Ωp x → ℝ) (hμp0 : ∀ x ω, 0 ≤ μp x ω) (hμp1 : ∀ x, ∑ ω, μp x ω = 1)
    (μg : Ωg → ℝ) (hμg0 : ∀ ω, 0 ≤ μg ω) (hμg1 : ∑ ω, μg ω = 1)
    (I D G : Θ → Finset (Finset V)) (E0 A0 : Θ × (Finset V → Bool) → Finset (Finset V))
    (Ms : E → ∀ x, Ωp x → Finset (Finset V)) (Md : E → ∀ x, Ωp x → Ωg → Finset (Finset V))
    {p Cw b a1 a2 c' h η Q : ℝ} (hwd : StrongWD EG U k p Cw b ν I D)
    (hsupp : ∀ e x ω ω', ν x.1 ≠ 0 →
      Supp92 EG U k (I x.1) (D x.1) (resR U k (G x.1) x.2) (E0 x) (A0 x) (Ms e x ω) (Md e x ω ω'))
    (hG : ∑ e, Pe e * ∑ x : Θ × (Finset V → Bool), ν x.1 * pw (bernLaw (resPi U k r)) x.2 *
      (if (∀ Ds ⊆ A0 x, ∀ Es ⊆ E0 x, ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h) then 0 else 1) ≤ η)
    (hB4 : ∀ e x ω (S : Finset (Finset V)),
      ∑ ω', μg ω' * (if S ⊆ Md e x ω ω' then 1 else 0) ≤ c' ^ S.card)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hCw : 0 ≤ Cw) (hb : 0 ≤ b) (hh : 0 ≤ h)
    (ha10 : 0 ≤ a1) (ha11 : a1 ≤ 1) (ha20 : 0 ≤ a2) (ha21 : a2 ≤ 1) (hc0 : 0 ≤ c') (hc1 : c' ≤ 1)
    (hQ : 1 ≤ Q) (hq1 : p ^ 3 * a1 ≤ Q * (p / (U k).card))
    (hq2 : a2 * c' ≤ Q * (p / (U k).card)) (𝒰 : Finset (Finset V × Fin 3)) :
    nest Pe (fun x : Θ × (Finset V → Bool) => ν x.1 * pw (bernLaw (resPi U k r)) x.2) μp μg
      (fun e x ω ω' => if 𝒰 ⊆ rSet (I x.1) (D x.1) (resR U k (G x.1) x.2) (Ms e x ω)
        (Md e x ω ω') then 1 else 0) ≤
      (4 * max Cw 1 ^ 3 * Q) ^ 𝒰.card * (∏ z ∈ 𝒰, piL U k r p z + (b + h + b * h + η)) := by
  set P : (Finset V → Bool) → ℝ := pw (bernLaw (resPi U k r)) with hPdef
  have hπ : ∀ e, 0 ≤ resPi U k r e ∧ resPi U k r e ≤ 1 := fun e => by
    unfold resPi; split_ifs <;> constructor <;> linarith
  have hP0 : ∀ ω, 0 ≤ P ω := fun ω => pw_nonneg (isPMF_bernLaw hπ) ω
  set μ : Θ × (Finset V → Bool) → ℝ := fun x => ν x.1 * P x.2 with hμdef
  have hμ0 : ∀ x, 0 ≤ μ x := fun x => mul_nonneg (hν0 x.1) (hP0 x.2)
  set R : Θ × (Finset V → Bool) → Finset (Finset V) := fun x => resR U k (G x.1) x.2 with hRdef
  set Es0 := mk 0 𝒰
  set Is := mk 1 𝒰
  set Ds := mk 2 𝒰
  set m := 𝒰.card
  have hm : m = Es0.card + Is.card + Ds.card := card_mk 𝒰
  set Pz := ∏ z ∈ 𝒰, piL U k r p z with hPzdef
  have hPz : Pz = (r * p) ^ Es0.card * (1 / (Fintype.card V : ℝ)) ^ Is.card *
      ∏ T ∈ Ds, p * lam U k T := by
    rw [hPzdef, prod_mk 𝒰 (piL U k r p)]
    rw [prod_congr rfl fun x _ => piL_zero r p x, prod_congr rfl fun x _ => piL_one r p x,
      prod_congr rfl fun x _ => piL_two r p x, prod_const, prod_const]
  have hPz0 : 0 ≤ Pz := by
    rw [hPz]
    exact mul_nonneg (mul_nonneg (pow_nonneg (mul_nonneg hr0 hp0) _) (by positivity))
      (prod_nonneg fun T _ => mul_nonneg hp0 (by unfold lam; positivity))
  -- `η ≥ 0`
  have hη : 0 ≤ η := le_trans (sum_nonneg fun e _ => mul_nonneg (hPe0 e)
    (sum_nonneg fun x _ => mul_nonneg (hμ0 x) (by split_ifs <;> norm_num))) hG
  set Bb := b + h + b * h with hBb
  have hBb0 : 0 ≤ Bb := by positivity
  set Mb := max Cw 1 ^ (3 * m) * (Q ^ m * Pz + Bb) + η with hMb
  have hC1 : 1 ≤ max Cw 1 := le_max_right _ _
  have hMb0 : 0 ≤ Mb := by
    have : 0 ≤ Q ^ m := pow_nonneg (by linarith) _
    have : 0 ≤ max Cw 1 ^ (3 * m) := pow_nonneg (by linarith) _
    positivity
  -- the per-partition events
  set ev : Finset (Finset V) → Finset (Finset V) → E → ∀ x, Ωp x → Ωg → ℝ :=
    fun T0 T1 e x ω ω' => if ((T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧ Shape92 EG U k Is Ds Es0 T0 T1) ∧
      Is ⊆ I x.1 ∧ Es0 ⊆ R x ∧ Disjoint Es0 (edgesOf (I x.1))) ∧ T0 ⊆ D x.1 ∧
      T1 ⊆ Ms e x ω ∧ (Ds \ T0) \ T1 ⊆ Md e x ω ω' then 1 else 0 with hev
  -- step 1: pointwise decomposition
  have step1 : nest Pe μ μp μg (fun e x ω ω' => if 𝒰 ⊆ rSet (I x.1) (D x.1) (R x) (Ms e x ω)
      (Md e x ω ω') then 1 else 0) ≤
      nest Pe μ μp μg (fun e x ω ω' => ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset,
        ev T0 T1 e x ω ω') := by
    refine nest_mono hPe0 hμ0 hμp0 hμg0 fun e x ω ω' hx => ?_
    have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμdef, h0])
    by_cases hU : 𝒰 ⊆ rSet (I x.1) (D x.1) (R x) (Ms e x ω) (Md e x ω ω')
    · rw [if_pos hU]
      obtain ⟨h0, h0', h1, h2⟩ := sub_rSet hU
      have := ind_three_le Ds (D x.1) (Ms e x ω) (Md e x ω ω')
        (fun T0 T1 => (T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧ Shape92 EG U k Is Ds Es0 T0 T1) ∧
          Is ⊆ I x.1 ∧ Es0 ⊆ R x ∧ Disjoint Es0 (edgesOf (I x.1)))
        (fun hDs => ⟨⟨inter_subset_left, inter_subset_left,
          shape_canon (hsupp e x ω ω' hν) h1 h0 hDs⟩, h1, h0, h0'⟩)
      rw [if_pos h2] at this
      refine this.trans (le_of_eq (sum_congr rfl fun T0 _ => sum_congr rfl fun T1 _ => ?_))
      rw [hev]
    · rw [if_neg hU]
      exact sum_nonneg fun T0 _ => sum_nonneg fun T1 _ => ind_nonneg'
  -- step 2: exchange the sums
  have step2 : nest Pe μ μp μg (fun e x ω ω' => ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset,
        ev T0 T1 e x ω ω') =
      ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset, nest Pe μ μp μg (ev T0 T1) := by
    rw [nest_sum]
    exact sum_congr rfl fun T0 _ => nest_sum Pe μ μp μg _ (fun T1 => ev T0 T1)
  -- step 3: one partition
  have step3 : ∀ T0 T1, nest Pe μ μp μg (ev T0 T1) ≤ Mb := by
    intro T0 T1
    by_cases hsh : T0 ⊆ Ds ∧ T1 ⊆ Ds \ T0 ∧ Shape92 EG U k Is Ds Es0 T0 T1
    swap
    · have h0 : nest Pe μ μp μg (ev T0 T1) = 0 := by
        unfold nest
        refine sum_eq_zero fun e _ => ?_
        rw [sum_eq_zero fun x _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω _ => ?_, mul_zero]
        rw [sum_eq_zero fun ω' _ => ?_, mul_zero]
        rw [hev]; simp only; rw [if_neg (fun h => hsh h.1.1), mul_zero]
      rw [h0]; exact hMb0
    obtain ⟨hT0, hT1, hs1, hs2, hs3, hs4, hs5, hs6, hs7, hs8⟩ := hsh
    set T2 := (Ds \ T0) \ T1
    set Es := Es0 ∪ edgesOf T1
    set T2i := T2.image (fun T => T \ U (k + 1))
    have hEs : Es.card = Es0.card + 3 * T1.card := by
      rw [card_union_of_disjoint hs4, hs5]
    -- the layered bound
    set α := Cw ^ (Is.card + T0.card + Es.card) * (p ^ Es.card *
      (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T) + b) with hα
    have hEs2 : ∀ e' ∈ Es, e'.card = 2 ∧ e' ∈ EG := hs2
    have ha := prod_ind_le ν hν0 P hP0
      (fun θ => Is ⊆ I θ ∧ T0 ⊆ D θ ∧ Disjoint Es (edgesOf (I θ)))
      (fun θ ω => Es0 ⊆ resR U k (G θ) ω) (α := α) (β' := r ^ Es0.card)
      (hwd Is T0 Es (fun T hT => hs1 T (mem_union_left _ hT))
          (fun T hT => hs1 T (mem_union_right _ (hT0 hT))) hs3 hEs2 hs8)
      (pow_nonneg hr0 _) (fun θ => resR_sub_le (G θ) hr0 hr1 Es0)
    have hlay := layer_bound Pe hPe0 hPe1 μ hμ0 μp hμp0 hμp1 μg hμg0 hμg1
      (fun x => (Is ⊆ I x.1 ∧ T0 ⊆ D x.1 ∧ Disjoint Es (edgesOf (I x.1))) ∧
        Es0 ⊆ resR U k (G x.1) x.2)
      (fun e x ω => (T1 ⊆ A0 x ∧ T2i ⊆ E0 x) ∧
        (T1 ⊆ Ms e x ω ∧ Disjoint T2i (edgesOf (Ms e x ω))))
      (fun e x ω ω' => T2 ⊆ Md e x ω ω')
      (fun e x => ∀ Ds ⊆ A0 x, ∀ Es ⊆ E0 x, ∑ ω, μp x ω *
        (if Ds ⊆ Ms e x ω ∧ Disjoint Es (edgesOf (Ms e x ω)) then 1 else 0) ≤
          a1 ^ Ds.card * a2 ^ Es.card + h)
      (a := α * r ^ Es0.card) (δ := a1 ^ T1.card * a2 ^ T2.card + h) (ε := c' ^ T2.card)
      (η := η)
      ha (by positivity) (pow_nonneg hc0 _)
      (fun e x hg => by
        by_cases hc : T1 ⊆ A0 x ∧ T2i ⊆ E0 x
        · have h1 := hg T1 hc.1 T2i hc.2
          rw [hs6] at h1
          refine le_trans (le_of_eq (sum_congr rfl fun ω _ => congrArg _
            (ite_one_zero_congr ?_))) h1
          exact ⟨fun h' => h'.2, fun h' => ⟨hc, h'⟩⟩
        · refine le_trans (le_of_eq (sum_eq_zero fun ω _ => ?_)) (by positivity)
          rw [if_neg (fun h' => hc h'.1), mul_zero])
      (fun e x ω => hB4 e x ω T2) hG
    refine le_trans ?_ (hlay.trans ?_)
    · -- pointwise inclusion into the layered event
      unfold nest
      refine sum_le_sum fun e _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => ?_) (hPe0 e)
      by_cases hx : μ x = 0
      · rw [hx, zero_mul, zero_mul]
      have hν : ν x.1 ≠ 0 := fun h0 => hx (by simp [hμdef, h0])
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
        (sum_le_sum fun ω' _ => mul_le_mul_of_nonneg_left ?_ (hμg0 ω')) (hμp0 x ω)) (hμ0 x)
      obtain ⟨-, -, -, hMsA, hMs, -, hMd, -⟩ := hsupp e x ω ω' hν
      rw [hev]
      refine ite_one_zero_mono fun hE => ?_
      obtain ⟨⟨-, hIs, hEs0R, hEs0I⟩, hT0D, hT1M, hT2M⟩ := hE
      refine ⟨⟨⟨hIs, hT0D, disjoint_union_left.2 ⟨hEs0I, ?_⟩⟩, hEs0R⟩,
        ⟨⟨hT1M.trans hMsA, ?_⟩, hT1M, ?_⟩, hT2M⟩
      · refine disjoint_left.2 fun e' he' he'' => ?_
        obtain ⟨T, hT, heT⟩ := mem_biUnion.1 he'
        exact disjoint_left.1 (hMs T (hT1M hT)).2.2.1 heT
          (biUnion_subset_biUnion_of_subset_left _ subset_union_left he'')
      · intro y hy
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
        exact (hMd T (hT2M hT)).2.2.1
      · refine disjoint_left.2 fun y hy hy' => ?_
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hy
        exact (hMd T (hT2M hT)).2.2.2.2 hy'
    -- arithmetic
    have hX0 : 0 ≤ p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        ∏ T ∈ T0, (p * lamU U k T) := by
      have : 0 ≤ ∏ T ∈ T0, (p * lamU U k T) := prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
      positivity
    have hX1 : p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        ∏ T ∈ T0, (p * lamU U k T) ≤ 1 := by
      have e1 : p ^ Es.card ≤ 1 := pow_le_one₀ hp0 hp1
      have e2 : (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ ≤ 1 := by
        rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h0
        · rw [h0]; rcases Nat.eq_zero_or_pos Is.card with h1 | h1
          · rw [h1]; simp
          · rw [Nat.cast_zero, zero_pow h1.ne', inv_zero]; norm_num
        · exact inv_le_one_of_one_le₀ (one_le_pow₀ (by exact_mod_cast h0))
      have e3 : ∏ T ∈ T0, (p * lamU U k T) ≤ 1 := prod_le_one₀
        (fun T _ => mul_nonneg hp0 (lamU_nonneg T))
        (fun T _ => by nlinarith [lamU_le_one (U := U) (k := k) T, lamU_nonneg (U := U) (k := k) T])
      have e4 : 0 ≤ (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ := by positivity
      calc p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T)
          ≤ 1 * 1 * 1 := by
            gcongr
            · exact prod_nonneg fun T _ => mul_nonneg hp0 (lamU_nonneg T)
        _ = 1 := by ring
    have hmain := main_le (Is := Is) (Es0 := Es0) hr0 hp0 ha10 ha20 hc0 (by linarith) hT0 hT1 hs7 hq1 hq2
    rw [← hPz] at hmain
    have ht12 : T1.card + T2.card ≤ m := by
      have h1 : T1.card + T2.card = (Ds \ T0).card := by
        rw [card_sdiff_of_subset hT1]; have := card_le_card hT1; omega
      have h2 : (Ds \ T0).card ≤ Ds.card := card_le_card sdiff_subset
      omega
    have hmain' : p ^ Es.card * (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ *
        (∏ T ∈ T0, (p * lamU U k T)) * r ^ Es0.card * (a1 ^ T1.card * a2 ^ T2.card) *
          c' ^ T2.card ≤ Q ^ m * Pz := by
      rw [hEs]
      refine hmain.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hQ ht12) hPz0)
    have hn1 : Is.card + T0.card + Es.card ≤ 3 * m := by
      have h1 : T0.card + T1.card ≤ Ds.card := by
        have := card_le_card hT1
        rw [card_sdiff_of_subset hT0] at this
        have := card_le_card hT0
        omega
      rw [hEs]; omega
    have harith := arith_part (Cw := Cw) (rU := r ^ Es0.card) (A := a1 ^ T1.card * a2 ^ T2.card)
      (cc := c' ^ T2.card) (h := h) (b := b) (Q := Q) (Pz := Pz) hCw hX0 hX1
      (pow_nonneg hr0 _) (pow_le_one₀ hr0 hr1) (by positivity)
      (mul_le_one₀ (pow_le_one₀ ha10 ha11) (pow_nonneg ha20 _) (pow_le_one₀ ha20 ha21))
      (pow_nonneg hc0 _) (pow_le_one₀ hc0 hc1) hh hb
      hmain' hn1
    rw [hMb]
    have : α * r ^ Es0.card * ((a1 ^ T1.card * a2 ^ T2.card + h) * c' ^ T2.card) =
        Cw ^ (Is.card + T0.card + Es.card) * (p ^ Es.card *
          (((Fintype.card V : ℝ)) ^ Is.card)⁻¹ * ∏ T ∈ T0, (p * lamU U k T) + b) *
          r ^ Es0.card * ((a1 ^ T1.card * a2 ^ T2.card + h) * c' ^ T2.card) := by
      rw [hα]
    calc α * r ^ Es0.card * ((a1 ^ T1.card * a2 ^ T2.card + h) * c' ^ T2.card) + η
        ≤ max Cw 1 ^ (3 * m) * (Q ^ m * Pz + (b + h + b * h)) + η := by
          rw [this]; linarith
      _ = max Cw 1 ^ (3 * m) * (Q ^ m * Pz + Bb) + η := by rw [hBb]
  -- assembly
  have hfin : ∑ T0 ∈ Ds.powerset, ∑ T1 ∈ (Ds \ T0).powerset, nest Pe μ μp μg (ev T0 T1) ≤
      4 ^ Ds.card * Mb := sum_pairs_le Ds _ step3 hMb0
  have hlast : 4 ^ Ds.card * Mb ≤ (4 * max Cw 1 ^ 3 * Q) ^ m * (Pz + (Bb + η)) := by
    rw [hMb]
    exact final_arith hC1 hQ hPz0 hBb0 hη (by omega)
  have hgoal := (step1.trans (le_of_eq step2)).trans (hfin.trans hlast)
  refine hgoal.trans (le_of_eq ?_)
  rw [hBb]

end KSSS.Sec9
