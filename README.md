# High-girth Steiner triple systems

Author and maintainer: **Juan Pablo Traverso Gianini**. Licence: Apache-2.0 (see `LICENSE`).

A Lean 4 / Mathlib proof of Theorem 1.1 of

- M. Kwan, A. Sah, M. Sawhney, M. Simkin,
  [*High-girth Steiner triple systems*](https://doi.org/10.4007/annals.2024.200.3.4),
  Annals of Mathematics 200 (2024), no. 3, 1059–1156 ([arXiv:2201.04554](https://arxiv.org/abs/2201.04554)).

The formalization is by a different author; the authors of the paper were not involved.

## The theorem

| Paper | Lean | Statement |
| --- | --- | --- |
| Theorem 1.1 | `KSSS.theorem_1_1` | For every natural number `g` there is `N₀` such that for every `N ≥ N₀` with `N ≡ 1` or `3 (mod 6)` there is a Steiner triple system of order `N` that contains no `(j, j − 2)`-configuration for any `4 ≤ j ≤ g`. |

A Steiner triple system of order `N` is a set of triples of an `N`-element set such that every pair of elements is
contained in exactly one triple. A `(j, j − 2)`-configuration is a set of `j − 2` distinct triples that span at most `j`
vertices. So the theorem gives Steiner triple systems of girth greater than `g`; Erdős conjectured their
existence in 1973.

```lean
theorem theorem_1_1 (g : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → (N % 6 = 1 ∨ N % 6 = 3) →
      ∃ 𝓣 : Finset (Finset (Fin N)), IsSTS 𝓣 ∧ ∀ j, 4 ≤ j → j ≤ g → ¬ HasConfig 𝓣 j
```

[`HighGirthSTSChallenge.lean`](HighGirthSTSChallenge.lean) contains the definitions and the statement, and imports
only Mathlib. `N₀` is not computed.

## Not claimed

- Theorem 1.3 of the paper (the lower bound for the number of such systems) is not formalized.
- Intermediate results of the paper are proved in the library as far as Theorem 1.1 needs them, sometimes in a
  modified form. They are not compared statements of this package.

## The proof

The proof follows the paper: efficient high-girth absorbers, a generalized high-girth triple process, and iterative
absorption along a vortex. It has 218 modules in `KSSS/` (about 59,400 lines).
[`PAPER_NOTES.md`](PAPER_NOTES.md) explains

- which module proves which part of the paper,
- where the formal proof departs from the text, and why. The statement of Theorem 1.1 is unchanged.

**Numbering.** The docstrings and declaration names of `KSSS/` do not use the numbers of arXiv v4: from Section 3 of
the paper on, their section numbers are lower by one. For example `prop_9_6` is Proposition 10.6. `PAPER_NOTES.md` has the
complete table.

## Dependencies

Pinned Lake dependencies, both registered in Palomar:

- [refined-absorption-lean](https://github.com/jtraverso/refined-absorption-lean) @ `5bfe5c7` (PALOMAR-2026-10-29-000005):
  existence of absorbers, used for triangles in the cycle-cover (Lemma 4.5 of the paper).
- [pseudorandom-hypergraph-matchings](https://github.com/jtraverso/pseudorandom-hypergraph-matchings) @ `3957f3c`
  (PALOMAR-2026-10-17-000004): Freedman's and Bernstein's inequalities and finite probability spaces.

## Building

Lean `v4.35.0-rc3`, Mathlib `v4.35.0-rc3`:

```
lake exe cache get
lake build
```

The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The files `checks/*.lean.txt` print the axioms,
compare the elaborated statement and definitions of the Challenge and the Solution, and test the definitions on small
cases (for example the Fano plane). To run one, copy it to a `.lean` file and use `lake env lean`.
