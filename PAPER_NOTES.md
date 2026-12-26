# Notes for readers of the paper

M. Kwan, A. Sah, M. Sawhney, M. Simkin, *High-girth Steiner triple systems*, Annals of Mathematics 200 (2024),
no. 3, 1059–1156 (arXiv:2201.04554).

This document describes the structure of the formal proof of Theorem 1.1 and the points where it departs from the
text of the paper. It refers to the numbering of **arXiv:2201.04554v4** (6 May 2024), whose arXiv comment reads "Final
version, to appear in Annals of Mathematics". The numbering of the printed version was not compared.

**The statement of Theorem 1.1 is unchanged**, and the formal proof follows the strategy of the paper throughout. All
the points below were settled inside the proof, and the repairs are local.

Contents: [1. Numbering](#1-numbering-in-the-lean-files) · [2. Structure of the proof](#2-structure-of-the-proof) ·
[3. Departures from the paper](#3-departures-from-the-paper)

## 1. Numbering in the Lean files

The docstrings and the names of the Lean declarations do not use the numbers of arXiv v4. From Section 3 of the paper
on, their section numbers are **lower by one**, because they do not count Section 2 ("Proof overview"). Section 1 is
not affected. For example `prop_9_6` ("Prop. 9.6") is Proposition 10.6 of the paper. The table translates the
numbers.

| Lean files | arXiv v4 | Subject |
| --- | --- | --- |
| §1, Theorem 1.1, Definition 1.2 | the same | main theorem, girth |
| §2: Lemma 2.1 | §3: Lemma 3.2 | minimality of Erdős configurations |
| Definition 2.4, Lemma 2.5, Corollaries 2.6, 2.7 | Definition 3.6, Lemma 3.7, Corollaries 3.8, 3.9 | weight systems, moments |
| §3: Theorem 3.1 to Lemma 3.8 | §4: Theorem 4.1 to Lemma 4.8 | absorbers |
| §4: Lemmas 4.1, 4.2 | §5: Lemmas 5.1, 5.2 | regularization |
| §5: Definition 5.1 to Lemma 5.4 | §6: Definition 6.1 to Lemma 6.4 | typical graphs, robust matchings |
| §6: Definition 6.1, Lemmas 6.2, 6.3 | §7: Definition 7.1, Lemmas 7.2, 7.3 | well-spread families |
| (6.1); (6.2), (6.3); (6.4) | (7.1); (7.2) to (7.4); (7.5) | |
| §7: Lemmas 7.1 to 7.9, Definition 7.5 | §8: Lemmas 8.1 to 8.9, Definition 8.5 | bounds for weight systems |
| §8: Definition 8.1 (well-distributedness) | §9: Definition 9.1 | the triple process |
| Definition 8.2 (goodness; once cited as Definition 8.1, in `TrajectoryTaylor`) | Definition 9.2 | |
| Definition 8.2 or 8.3, where it means the trajectories | Definition 9.5 | |
| Definition 8.3 (the process) | Definition 9.4 | |
| Theorem 8.1; Theorem 8.4 | Theorem 9.3; Theorem 9.6 | |
| Definition 8.5; Lemma 8.6 | Definition 9.7; Lemma 9.10 | crude bounds |
| §8.4, Proposition 8.10 | §9.1, Proposition 9.11 | extension statistics |
| (8.1); (8.3); (8.4); (8.6) | (9.2); (9.3); (9.5); (9.7) | |
| §9: Definitions 9.1 to 9.5, Proposition 9.6 | §10: Definitions 10.1 to 10.5, Proposition 10.6 | master iteration lemma |
| §9.1 to §9.4; (9.1) | §10.1 to §10.4; (10.1) | |
| §10 | §11 | proof of the main theorem |

Two docstrings of `KSSS/CycleCover.lean` quote other papers with their own numbers.

**In the rest of this document all numbers are those of arXiv v4**; Lean names are in `code`.

## 2. Structure of the proof

A triple system on `V` is a `Finset (Finset V)`, and a graph on `V` is given by its edges, a set of 2-element sets. All
probability spaces are finite: a random object is a function on a finite type with a weight function `ν`, or an
adaptive sequence of uniform choices. Asymptotic statements are written with explicit thresholds, or with functions
`ξ(N) → 0` and `b(N) = N^{−ω(1)}` (`SuperPoly`). Module names are relative to `KSSS/`.

| Paper | Modules | Main declarations |
| --- | --- | --- |
| §1, Definition 3.1, Lemma 3.2: configurations, girth, Erdős configurations | `Basic`, `Decomp`, `Transport`, `Counting` | `HasConfig`, `girthGT_iff_no_erdos` |
| §3: weight systems, Lemma 3.7, Corollaries 3.8 and 3.9 | `Moments`, `MomentsCor`, `MomentsCor2`, `MomentsSupp` | `tail_le`, `tail_shift_le` |
| Lemma 4.3 (path-cover) | `PathCover`, `Lemma33`, `EvenCycles`, `CycDecomp` | `lemma_3_3` |
| Lemma 4.5 (cycle-cover) | `Grouping`, `CycleCover`, `Absorber` | `lemma_3_5` |
| Lemmas 4.7, 4.8 (sphere-cover) | `SphereModel`, `Sphere` | `sphere_cover_decomp` |
| Theorem 4.1 (absorbers) | `Absorber`, `Ab2`, `SphereAb2`, `SizeBound`, `Theorem31` | `ab2_abstract` |
| Lemma 5.1 (triangle regularization) | `RegDelta`, `RegCount`, `RegFrac`, `RegSample` | `reg_triangles` |
| Lemma 5.2 (hypergraph regularization, with the coupling) | `RegWeights`, `RegStep`, `RegRound`, `RegIter`, `SeqProb`, `RegCouple*` | `reg_hypergraph`, `lemma_4_2_coupled` |
| Lemma 6.2 (discrepancy) | `Discrepancy` | `discrepancy` |
| Lemmas 6.3, 6.4 (robust matchings) | `HallCriterion`, `MatchCore`, `MatchSparse`, `Equipartition`, `Lemma54`, `Lemma54Main` | `hall_criterion`, `lemma_5_4_prob` |
| Lemma 7.2 (absorber configurations are well-spread) | `LevelCount`, `LevelCount2`, `WellSpread`, `Lemma62a`, `Lemma62` | |
| Lemma 7.3 (random configurations) | `RandSpread`, `Lemma63`, `Lemma63Prob` | `pair_tail` |
| §8 (Lemmas 8.1 to 8.9) | `Sec7Core`, `Sec7Data`, `Lemma72a`–`Lemma72e`, `Lemma73`, `Lemma74`, `Fan`, `Fan2`, `Lemma77`, `Lemma78a`, `Lemma78`, `Lemma79` | `lemma_7_3`, `lemma_7_4`, `lemma_7_8`, `lemma_7_9` |
| Definition 9.4, one step of the process, Freedman's inequality | `Process`, `ProcessModel`, `ProcessStep`, `ProcessConfig`, `ProcessThreat`, `ProcessFreedman`, `ProcessDrift*`, `ProcessCfgMart`, `ProcessEdgeMart`, `ProcessExit`, `ProcessGood*`, `ProcessCore` | `freedman_super` |
| Definition 9.5 (trajectories) | `Trajectory*`, `RegimeTraj` | |
| Lemma 9.10 (crude bounds) | `CrudeDom*`, `CrudeOfX`, `CrudeJoint`, `ProcessWD`, `Lemma86a`, `Lemma86`, `Crude34` | `lemma_8_6`, `crude34_whp` |
| Theorem 9.6 (the process follows the trajectories) | `Theorem84Core`, `Regime84*`, `Concl84`, `Inst84*`, `Theorem84Regime`, `Theorem84` | `theorem_8_4` |
| Theorem 9.3 (its output) | `Thm81Step`, `Thm81Prod`, `Thm81Arith`, `Thm81Core`, `Theorem81` | `theorem_8_1` |
| Proposition 9.11 (initial sparsification) | `Prop810*`, `Ext810*` | `prop_8_10_main`, `prop_8_10_1_gen`, `prop_8_10_2_gen` |
| Definitions 10.1 to 10.5 | `Sec9Defs` | `IterTyp`, `StrongWD`, `Structured`, `IterGood` |
| §10.1 (regularization, approximate covering, A1–A4) | `Sec9RegA`–`Sec9RegE`, `Sec9Cond`, `Sec9StageB*`, `Sec9Arith`, `Sec9Slack`, `Sec9Proc*`, `Sec9Asm*`, `Sec9Tail`, `Sec9Good`, `Sec9A2`, `Sec9A4` | `stage_ABC`, `avoidsF_MsOf`, `a4_whp` |
| §10.2 (leftover internal edges, B1–B4, (10.1)) | `Sec9Greedy*`, `Sec9Cons*`, `Sec9Forb*`, `Sec9InstA`, `Sec9Basic`, `Sec9Block`, `Sec9B2*` | `consist_91`, `b2_whp` |
| §10.3 (leftover crossing edges, C1–C4) | `Sec9Link*`, `Sec9D2*`, `Sec9CoreA`–`Sec9CoreD`, `Sec9UncX`, `Sec9Typ*`, `Sec9Match*` | `link_typical`, `Wv_even`, `d2_whp`, `mcond_conc` |
| §10.4 (iteration-goodness of the output) | `Sec9CondW`, `Sec9Out*`, `Sec9IG`, `Marginal` | `wd_out`, `ig2_upd`, `ig3_upd`, `iterGood_cond` |
| Proposition 10.6 (master iteration lemma) | `Sec9Num*`, `Sec9Core`, `Sec9CoreE`, `Sec9CoreF`, `Prop96` | `prop_9_6` |
| §11 (vortex, initial data, iteration, absorption) | `Sec10Plant`, `Sec10Vortex`, `Sec10InitA`–`Sec10InitD`, `Sec10Iter`, `Sec10Final` | `exists_planted`, `sec10_setup`, `init_stage`, `prop_9_6_iter`, `final_absorb` |
| Theorem 1.1 | `Theorem11` | `theorem_1_1` |

The two dependencies provide Freedman's and Bernstein's inequalities and finite product spaces
(`PseudorandomLib`), and the existence of absorbers, used for triangles in Lemma 4.5 (`RefinedAbsorption`).

## 3. Departures from the paper

The issues have the numbers that the Lean docstrings cite. They are divided into three groups: (A) statements,
definitions or steps that need a correction or an additional argument; (B) misprints, ambiguities and small constants;
(C) choices of the formalization, which are not remarks about the paper.

### A. Corrections and additional arguments

**Issue 64. Definition 10.2: edges of the triangles `D_j`.**
*Paper:* the bound for `Pr[I₁, …, I_s ∈ 𝓘, D₁, …, D_t ∈ 𝓓, e₁, …, e_r uncovered by 𝓘]` is required for all distinct
triangles and all distinct edges.
*Problem:* take `s = 0`, `t = r = 1` and `e₁` an edge of `D₁`. If `D₁ ∈ 𝓓` then `e₁` is automatically uncovered by `𝓘`, so
the event is just `D₁ ∈ 𝓓`. On average its probability is of order `p/n` after one step of the iteration, whereas the
definition asks for order `p · p/n`. In §10.4 the same point appears in the factor `p^{r+3|𝒯*|}`, which counts the `e_i` and
the edges of `𝒯*` as distinct.
*Repair:* no `e_i` is an edge of a `D_j` (`StrongWD`). Where the property is used, the edges in question are
uncovered by `𝓘 ∪ 𝓓`, not only by `𝓘`, so the excluded case has probability 0.

**Issue 69. Definition 10.2: edges of the absorber.**
*Paper:* the `e_i` range over all edges of `K_N`.
*Problem:* for the initial data of §11, an edge of the absorber `H` is never covered by `𝓘`, so for such an edge the
probability is 1.
*Repair:* the `e_i` range over a fixed graph `EG` that contains `G` for every outcome (`K_N` without the edges of `H` in
§11). The proof of Proposition 10.6 only uses edges of `G`, and `prop_9_6` holds for every such `EG`, including `K_N`.

**Issue 68. Definition 10.1: edges inside `U_{i+1}`.**
*Paper:* the second condition of iteration-typicality is required for all `Q ⊆ G[U_i]` with few vertices.
*Problem:* for `i = ℓ − 1` this includes edges inside `X = U_ℓ`. A triangle inside `X` need not be available, and
Proposition 9.11(2)(ii) excludes edges that meet `V(H)`, so the condition is not obtained for the initial data.
*Repair:* the condition is required only for those `Q` with no edge inside `U_{i+1}` (`IterTyp`). This is what the proof of
Proposition 10.6 uses, and the iteration closes with it.

**Issue 67. Proposition 9.11(1)(ii), (2)(ii): vertices of `X`.**
*Paper:* these parts exclude vertices of `V(H)`.
*Problem:* §11 also needs the conclusion at the vertices of `X ⊆ V(H)`.
*Repair:* the proof works under weaker hypotheses: in (1), no edge of `H` joins `v` to `U`; in (2), `U` and the edges of `Q`
avoid `V(H) ∖ X`, and the triangles formed by an edge of `Q` and a vertex of `U` are initially available
(`prop_8_10_1_gen`, `prop_8_10_2_gen`).

**Issue 65. Proposition 10.6: the lower bound for `p`.**
*Paper:* the hypothesis is `|U_k|^{−ν} ≤ p`.
*Problem:* the conclusion includes typicality with respect to all later sets, down to `U_ℓ`, with errors that are small
compared with `p⁴|U_ℓ|`. This needs `p` to be bounded below in terms of `|U_ℓ|`.
*Repair:* the hypothesis is `|U_ℓ|^{−ν} ≤ p`. The choice of `p` in §11 satisfies it, and the introduction of §11 describes
this requirement.

**Issue 63. Proposition 10.6: even degrees of the output.**
*Paper:* iteration-goodness includes IG0 (all degrees of `G` are even) for every outcome, and the updated data are
said to be iteration-good.
*Problem:* the triangles `𝓜` cover all the required edges only with high probability. On the failure event the updated
graph may have odd degrees.
*Repair:* the output is conditioned on success, as the paper does for the input. Probabilities increase by a factor of
at most 2, which is absorbed in the constants (`strongWD_cond`, `iterGood_cond`).

**Issue 46. Proof of Proposition 9.11(1)–(2): the error function.**
*Paper:* the error is `ẽ(t) = p(t)^{−B̃/8}|U|n^{−1/6}`, with corresponding bounds (B) and (C) for Freedman's inequality.
*Problem:* `|U|` may be a small power of `n`. The random fluctuations are at least of order `|U|^{1/2}`, so for such `U` these
parameters do not give a useful exponent.
*Repair:* an error relative to `|U|`: `ẽ(t) = |U|^{1−1/(4P)}p(t)^{−2}` for a large constant `P`, with (B)
`O(|U|p_min^{−3}/|E|)` and (C) at most 4. The conclusion of the proposition is the one in the paper.

**Issue 47. Proposition 9.11(2): times after an edge of `Q` is covered.**
*Paper:* the count of extensions of `Q` is followed up to the cut-off time.
*Problem:* once an edge of `Q` is covered, the count is 0.
*Repair:* the claim is made for the times at which no edge of `Q` is covered. This is what §11 uses.

**Issue 48. Proof of Proposition 9.11(2): pairs of triangles that share an edge.**
*Paper:* the error term contains the numbers `X_{T,T'}` of common threats, bounded by (9.3).
*Problem:* (9.3) is for edge-disjoint triangles. Here `T` and `T'` may share an edge, and then the number of common threats
has the order of the main term.
*Repair:* only threats coming from forbidden configurations matter at this point, since threats through edges are counted
separately. For them the crude bound holds for all pairs of distinct triangles (`card_cfgThr_inter_le`).

**Issue 44. Proof of Proposition 9.11: triangles of the absorber inside `G`, and redundancy.**
*Paper:* the third step of the proof of goodness counts the Erdős configurations through `T` that contain a smaller
forbidden set `𝓢'`, for `T ∈ 𝓢'`.
*Problem:* the case `T ∉ 𝓢'` needs an argument. There is one real exception: a triangle `T` of the absorber family `𝓑` whose
edges all lie in `X` belongs to `G`, and if it were available then every forbidden configuration through it would be
redundant.
*Repair:* the triangles of `𝓑` are not available (they are reserved for the absorber). For the others, a set `𝓚 ⊆ 𝓑` that
completes `𝓢'` shares at least three vertices with it, and at least four if `|𝓚| ≥ 2` (`absorb_touch`), so the
configurations to be counted have a vertex of `V(H)` outside `T`.

**Issue 45. Proposition 9.11: the size of `V(H)`.**
*Paper:* the hypotheses bound `|𝓑|`; the proof uses that `V(H)` is small.
*Problem:* vertices of `H` outside the triangles of `𝓑` are not controlled by `|𝓑|`.
*Repair:* the additional hypothesis `|V(H)| ≤ N^β`, which holds in §11.

**Issue 38. Theorem 9.6: the failure probability `b^α`.**
*Paper:* the failure probability is stated without a relation between `N` and `n`.
*Problem:* the number of moments that can be used is of order `log(1/b)/log N`, so the proof gives a power of `b` only if
`log N = O(log n)`.
*Repair:* the hypothesis `N ≤ n^M`, with `α` depending on `M`. It holds along the vortex.

**Issue 42. Proof of Theorem 9.3: the exponent in (9.2).**
*Paper:* the product over the steps is evaluated with `1 − x ≤ e^{−x}`.
*Problem:* the errors of the trajectories change the exponents of `p` slightly, and the steps at which the prescribed
triangles are chosen must be removed from the sum.
*Repair:* both corrections are bounded factors because the numbers of prescribed triangles and edges are at most
`n^{β/3}`, a truncation that the paper makes.

**Issue 14. Proof of Lemma 7.2: configurations that contain absorber triangles.**
*Paper:* `𝓔` is an Erdős configuration, and the counting uses `𝓚 = 𝓔 ∩ 𝓑` for the triangles that are removed from it.
*Problem:* a configuration of `𝔉_j^𝓑` may itself contain triangles of `𝓑`, and then the number of triangles is not
`j + |𝓔 ∩ 𝓑| − 2`.
*Repair:* the sum runs over the sets `𝓚` of added triangles. The case analysis is unchanged.

**Issue 17. Proof of Lemma 7.3, property WS2 for two random configurations.**
*Paper:* a Chernoff bound.
*Problem:* the number of pairs of random configurations that differ in one triangle is not a sum of independent
indicators.
*Repair:* the map `𝓔 ↦ (𝓔 ∖ {T}) ∪ {T'}` is injective and its image is disjoint from its domain, which gives a union bound
over sets of disjoint pairs (`pair_tail`).

**Issue 19. Proof of Lemma 8.9: the apex in `V(Q)`.**
*Paper:* the triangle `T` with apex `u` contributes `|V(Q)|` edges `uv`.
*Problem:* if `u ∈ V(Q)` there are only `|V(Q)| − 1`.
*Repair:* there are few such triangles; the weaker bound with `z` and the hypothesis of the lemma absorb them.

**Issue 60(a). §10.3: weights of crossing edges in the analysis of `D₂`.**
*Paper:* the weight of a crossing edge describes the probability that it is uncovered by `𝓘` and lies in `R`.
*Problem:* the edges `v'u` with `u ∈ W_{v'}` may also be edges outside `R` that the process left uncovered.
*Repair:* the weight uses `max(r, a₂)`, where `r` is the density of `R` and `a₂` bounds the probability of being left
uncovered. Since `a₂ ≤ r` for the parameters of the proof, this changes only constants (`consist_ext`).

**Issues 59(e), 60(f), 62(a). §10.3: parity of `W_v`.** The perfect matchings need `|W_v|` to be even, which the paper does
not discuss. It follows from IG0 and from the fact that all internal edges are covered (B2), so the event B2 is included
in the matching step (`Wv_even`).

### B. Misprints, ambiguities and small constants

- **Issue 1.** Lemma 3.7 needs the multiset `𝔛` to be nonempty. Its corollaries are not affected. The same applies in the
  proof of Lemma 9.10 (**issue 37**).
- **Issue 2.** Proof of Lemma 4.3: the augmenting paths join `v₁` to `v_i` for `2 ≤ i ≤ ℓ`, not `ℓ − 1`. All cycles still have
  length at most 5.
- **Issue 3.** Lemma 4.3 states more 4-cycles than 5-cycles; if `|X| = 1` there are none of either. "At least as many" is
  enough.
- **Issue 6.** Lemma 4.7 assumes `g > 2` and Theorem 4.1 is stated for all `g`. For small `g` the construction is used with
  `max(g, 2)`.
- **Issue 12.** Proof of Lemma 5.2, last display: a two-sided deviation of `F(t)/2` gives `F(t+1) ≤ F(t)`, not `F(t)/2`. The
  paper shows just before that the expected degree is between `13w_v/16` and `w_v`; with this one-sided estimate and a
  smaller deviation in the Chernoff bound the spread is halved. The constants of the lemma are unchanged (`reg_step`).
- **Issue 15.** The number of sets of at most `g` triangles of `𝓑` is at most `(|𝓑| + 1)^g`.
- **Issue 18.** Proof of Lemma 8.4, Case 1: the triangles of `ℋ³` need not lie in `U_k`. The case works with
  `𝓠 = {T} ∪ ℋ³`.
- **Issue 26.** Proof of Theorem 9.6, Step 1: the number of choices that make `T ∈ 𝒳_e` unavailable, without covering `e`, is
  `|𝒯_T| − |𝒳_e| + 1`. The additional 1 is inside the error term.
- **Issues 27, 33.** The threat count (9.5) is formalized with an additional error term, which vanishes when
  configurations consist of edge-disjoint triangles.
- **Issue 28.** The same step: `T*(t+1)` should be `T*(t)`, and a new configuration is lost if the chosen triangle threatens
  another of its triangles.
- **Issues 32, 34, 36, 39.** Additive constants in (9.3) and in Step 3 of the proof of Theorem 9.6: for example, two
  triangles through `e` can share an edge with a triangle `T*` that does not contain `e`. In Step 3, configurations with the same
  remaining available triangle are counted with an additional collision term.
- **Issue 40.** The lower bound for `n` in Theorem 9.6 depends on `k`, and `α < β`.
- **Issue 41.** Theorem 9.3 says "any triangles" and "any edges"; the proof takes them distinct.
- **Issue 43.** Proof of Theorem 9.3: the constant `α` must be compatible with the truncation at `n^{β/3}`.
- **Issue 53(a).** §10.1 describes the random family `𝔊_j^rand` as binomial on all sets of `j − 2` available triangles, while
  Lemma 7.3 is about sets of vertex-disjoint triangles. Only such sets are added, and the coupling is made with the law of
  Lemma 7.3.

### C. Choices of the formalization

These are listed because the docstrings cite some of them. They are not remarks about the paper.

- **Issues 4, 10, 11, 13 (Sections 5 and 6).** Lemma 6.3 is proved from Hall's theorem. Lemma 5.1 has an explicit
  threshold for `n`. In Lemma 6.4 only the existence of a degree-balanced equipartition is used.
- **Issues 5, 7, 8 (Section 4).** Pairs of triangles with a common edge count for the girth, as in Definition 1.2. The
  path-cover has `12|X|²` paths for each pair, in place of `6|X|²`, so that their number is even for each orientation. `V(H)`
  is the whole vertex set of `H`, including isolated vertices.
- **Issues 9, 35.** Corollaries 3.8 and 3.9 are stated without asymptotic notation, for any finite set that contains the
  support of the weights.
- **Issues 16, 20–25 (Sections 7 and 8).** Explicit constants. The order used in the proof of Lemma 8.2(3)–(4) is replaced by a
  symmetric argument. The condition `e ⊄ T*` in WS3 is checked explicitly.
- **Issues 29–31 (Section 9).** Explicit second-derivative bounds for the trajectories (29), an explicit lower bound for the
  constant `B` (30), and the list of inequalities behind "`B` large, `β` small" (31), collected in `Regime84b`.
- **Issue 49.** Proposition 9.11(2): Lemma 8.3 is used only for `|U| < N^{1/2}`; for larger `U` the argument of case (i)
  applies.
- **Issue 50.** Lemma 5.2(3): the coupling uses independent coins that do not depend on the past, thinned adaptively, and
  the `p`-random hypergraph is sampled first (`lemma_4_2_coupled`).
- **Issues 51, 52, 54–57 (§10.1, §10.2).** Lemma 5.1 is applied with density `p√q`. Random data are restricted to good
  outcomes and renormalized. The coins of the regularization are an additional independent layer, and those with a bad
  outcome are discarded. The greedy procedure has a fixed number of steps.
- **Issue 53(b–d).** The rounds `j = 4, …, g` of the regularization are adaptive, with explicit degree bounds.
- **Issue 58.** (b)–(d) The failure of IG2–IG4 and the typicality error are separate parameters, and Bernstein's inequality
  replaces Chernoff's in one count. (e) The degree in the leftover graph is bounded by all uncovered edges at a vertex.
  (f) Avoiding the regularized families implies avoiding the original ones, because the removal of redundant configurations
  always keeps a subconfiguration (`avoidsF_MsOf`).
- **Issue 59.** (a) See 58(f). (b), (d) Property A4 and the bound for `D₁` are derived from Corollary 3.9. (c) The link graphs are
  sparsified with probability `|W_v|^γ/(pq|W_v|)`, normalized by the actual size of `W_v`; the paper uses its typical size.
- **Issue 60(b)–(e).** Bound (10.1) is extended to edges inside `U_{k+1}`, and the sparsification is treated as one more
  layer of randomness.
- **Issue 61.** (a) One robustness degree is used for all `v`. (b) The probability in 59(c) is at most 1 only on the typical
  event, so the sparsification is defined arbitrarily outside it. (c) The typicality of the link graphs is derived from IG3
  with an explicit error budget.
- **Issue 62(b)–(d).** Bookkeeping in the assembly of the matching step.
- **Issue 66.** Explicit exponents for Proposition 10.6, and the additive errors `N^{−ω(1)}` are carried as `N^{−s(N)}` with
  `s(N) → ∞`.
