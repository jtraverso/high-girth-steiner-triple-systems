/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Juan Pablo Traverso Gianini
-/
module

public import KSSS.Sec9LinkB
public import KSSS.Lemma54Main

/-!
# §9.3: sparsification of the link graphs and Lemma 5.4

The sparsification coins of §9.3 live on `V × Sym2 V`: the coin `(v, s)` with `s = s(a, b)` an edge of
`L_v[W_v]` (`IsLinkEdge`) succeeds with probability `spP c γ |W_v| = |W_v|^γ/(c|W_v|)` (`spPi`), the
others never. For `v` fixed, the coins of the edges of `L_v[W_v]` are exactly the coins of
Lemma 5.4 on `↥W_v` (`linkEmb`, `law_linkEmb`), so a bound for Lemma 5.4's event on `↥W_v` transfers
(**`match_transport`**), and a union bound over `v` gives **`match_all`**.

Deviation from the paper (recorded in `PAPER_NOTES.md`, issue 59): the retention probability is
`|W_v|^γ/(pq|W_v|)` (Lemma 5.4's normalization with the actual number of vertices of the link graph)
instead of `n^γ/(n^{−θ}p²qn^{1−ρ})`; both are `n^{γ+o(1)}/(n^{−θ}p²qn^{1−ρ})` on the typical event,
which is all that C4 and the bounds on `D₁`, `D₂` use.
-/

@[expose] public section

namespace KSSS.Sec9

open Finset Pseudorandom KSSS.Reg

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `s` is an edge `s(a, b)` of the link graph `L_v[W]`. -/
def IsLinkEdge (A : Finset (Finset V)) (v : V) (W : Finset V) (s : Sym2 V) : Prop :=
  ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ ({v, a, b} : Finset V) ∈ A ∧ s = s(a, b)

/-- The retention probability `m^γ/(c m)` of Lemma 5.4 on `m` vertices. -/
noncomputable def spP (c γ : ℝ) (m : ℕ) : ℝ := (m : ℝ) ^ γ / (c * m)

open Classical in
/-- The coin probabilities of the sparsification. -/
noncomputable def spPi (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (c γ : ℝ)
    (x : V × Sym2 V) : ℝ :=
  if x.1 ∈ Vs ∧ IsLinkEdge A x.1 (Wf x.1) x.2 then spP c γ (Wf x.1).card else 0

/-- The edges of `L_v[W]` as coins of the sparsification. -/
def linkEmb (A : Finset (Finset V)) (v : V) (W : Finset V) :
    ↥(linkG A v W).edgeFinset ↪ V × Sym2 V :=
  ⟨fun k => (v, Sym2.map Subtype.val k.1), fun k k' h =>
    Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Prod.snd h))⟩

theorem isLinkEdge_emb (A : Finset (Finset V)) (v : V) (W : Finset V)
    (k : ↥(linkG A v W).edgeFinset) : IsLinkEdge A v W (linkEmb A v W k).2 := by
  obtain ⟨k, hk⟩ := k
  induction k using Sym2.ind with
  | h a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hk
    refine ⟨a.1, a.2, b.1, b.2, fun h => hk.1 (Subtype.ext h), hk.2, ?_⟩
    rfl

/-- The coins of the edges of `L_v[W_v]` have the law of Lemma 5.4. -/
theorem law_linkEmb (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) (c γ : ℝ)
    {v : V} (hv : v ∈ Vs) :
    (fun k => bernLaw (spPi A Wf Vs c γ) (linkEmb A v (Wf v) k)) =
      bernLaw (fun _ : ↥(linkG A v (Wf v)).edgeFinset => spP c γ (Wf v).card) := by
  classical
  funext k b
  have hk : spPi A Wf Vs c γ (linkEmb A v (Wf v) k) = spP c γ (Wf v).card := by
    unfold spPi
    rw [if_pos ⟨hv, isLinkEdge_emb A v (Wf v) k⟩]
    rfl
  simp only [bernLaw, hk]

/-- **Transport of Lemma 5.4** to the sparsification space. -/
theorem match_transport (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) {c γ : ℝ}
    (hπ : ∀ x, 0 ≤ spPi A Wf Vs c γ x ∧ spPi A Wf Vs c γ x ≤ 1) {v : V} (hv : v ∈ Vs) {d ε : ℝ}
    (h54 : pProb (bernLaw (fun _ : ↥(linkG A v (Wf v)).edgeFinset => spP c γ (Wf v).card))
      (fun ω => ¬ RobustPM (rsub (linkG A v (Wf v)) ω) d) ≤ ε) :
    pProb (bernLaw (spPi A Wf Vs c γ))
      (fun ω => ¬ RobustPM (rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k))) d) ≤
      ε := by
  classical
  rw [pProb_embed (linkEmb A v (Wf v)) (isPMF_bernLaw hπ)
    (fun ω' => ¬ RobustPM (rsub (linkG A v (Wf v)) ω') d), law_linkEmb A Wf Vs c γ hv]
  exact h54

/-- **Lemma 5.4 at every vertex** (union bound over `v ∈ Vs`). -/
theorem match_all (A : Finset (Finset V)) (Wf : V → Finset V) (Vs : Finset V) {c γ : ℝ}
    (hπ : ∀ x, 0 ≤ spPi A Wf Vs c γ x ∧ spPi A Wf Vs c γ x ≤ 1) (d ε : V → ℝ)
    (h54 : ∀ v ∈ Vs,
      pProb (bernLaw (fun _ : ↥(linkG A v (Wf v)).edgeFinset => spP c γ (Wf v).card))
        (fun ω => ¬ RobustPM (rsub (linkG A v (Wf v)) ω) (d v)) ≤ ε v) :
    pProb (bernLaw (spPi A Wf Vs c γ)) (fun ω => ∃ v ∈ Vs,
      ¬ RobustPM (rsub (linkG A v (Wf v)) (fun k => ω (linkEmb A v (Wf v) k))) (d v)) ≤
      ∑ v ∈ Vs, ε v :=
  (pProb_exists_le (isPMF_bernLaw hπ) Vs _).trans
    (sum_le_sum fun v hv => match_transport A Wf Vs hπ hv (h54 v hv))

end KSSS.Sec9
