# Activated random walk: monotonicity and the infinite-volume limit, in Lean 4

[![CI](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml/badge.svg)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

Activated random walk on finite networks with killing: jump probabilities `P` with row sums at most
one, zero diagonal and `P^n → 0`, and a positive sleep rate at each vertex. `law N h` is the law of
the stable pattern reached from `h` active particles and no sleepers.

## What is proved

The statements are `def`s in `ArwMonotonicity/Statements.lean`, and the theorems are proved
without hypotheses. They use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

| Statement | Theorem | Content |
|---|---|---|
| `LawIsProbability` | `lawIsProbability` | the chain is absorbed, `law` is a probability law |
| `RestrictAdmissible` | `restrictAdmissible` | an induced network is again admissible |
| `InputMonotonicity` | `inputMonotonicity` | more particles give a stochastically larger law |
| `DomainMonotonicity` | `domainMonotonicity` | a larger domain gives a stochastically larger law on the smaller one |
| `WiredSampling` | `wiredSampling` | the law from one particle per site is invariant under additions |
| `GridAdmissible` | `gridAdmissible` | finite pieces of `ℤ^d`, `d ≥ 1`, are admissible |
| `WiredDomination` | `wiredDomination` | the wired laws on `ℤ^d` increase with the set |
| `WiredLimit` | `wiredLimit` | they converge along every exhaustion to a translation invariant law |

**Not formalized:** the theorem on the variance of the particle number in dimension one, and the
density conjecture.

**Not claimed:** uniqueness of the stationary law of the chain which adds at one fixed site; it
fails on disconnected sets. `wiredSampling` says that the wired law is invariant under every single
addition, and that adding once at every site sends every law to it.

## The model in Lean

Each active particle at `i` rings at rate `1 + lam i`; a ring is a sleep attempt with probability
`lam i / (1 + lam i)` and otherwise a jump. `law` is the absorption law of this jump chain. The
absorption law of the jump chain is taken as the terminal law of the continuous-time process by
definition; that identification is not proved in Lean. The definition uses no stacks of
instructions.

The manuscript being formalized is not posted yet.

## About the proof

* Instructions used at two different active sites commute as operators on functions of the state,
  and so the law does not depend on the order of the instructions.
* That the projection which avoids a site commutes with every legal instruction (`ProjHarmonic`)
  is checked instruction by instruction.
* Exits to a held site are counted by the number of particles there.
* The limit law is a limit point by compactness.
* Transience of the walk on finite pieces of `ℤ^d` is proved with the function `R^2 - x_0^2`.
* The sampling assertion is proved with a harmonic function.

## How this was made

The Lean code was written with AI assistance, using models from Anthropic (Claude) and OpenAI (GPT).
No person has yet compared the Lean statements with the manuscript.

## Credit

* N. Forien, for the idea of changing the instructions at a vertex from infinity backwards:
  *A new proof of superadditivity and of the density conjecture for Activated Random Walks on the
  line*, [arXiv:2502.02579v2](https://arxiv.org/abs/2502.02579v2).
* For an earlier form of the positivity argument: Proposition 7.5 (last-arrival deletion and its
  invariant cone) of *Activated random walk: AI-generated results and proofs*, a collection from the
  research programme directed by Jacob Richey, dated 8 November 2026,
  [jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf](https://jfrichey.github.io/pagedocs/ai/arw-monotonicity.pdf).
* L. Levine and V. Silvestri, *Universality conjectures for activated random walk*,
  [arXiv:2306.01698](https://arxiv.org/abs/2306.01698): the limit theorem (`wiredLimit`) proves the
  statement of their Conjecture 13 for the model as defined here, and the wired law is that of their
  Proposition 10 (numbering of the arXiv versions 1 and 2).
* M. Junge and T. Johnson, for the monotonicity in the input: a proof originally produced by an AI
  model prompted by M. Junge, with expository notes by T. Johnson (public repository
  [ARW-Critical](https://github.com/nitromannitol/ARW-Critical), `supplementary/monotonicity`). It
  is not the proof formalized here.
* Y. Shmalo, concurrent work (Zenodo, December 2026): *The density and hockey-stick limits for
  activated random walk on lattice cubes*,
  [10.5281/zenodo.25160335](https://doi.org/10.5281/zenodo.25160335), and *Density, aggregate shape
  and relaxation for activated random walk*,
  [10.5281/zenodo.25160414](https://doi.org/10.5281/zenodo.25160414).

## Build

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

```bash
lake exe cache get
lake build
lake env lean ArwMonotonicityAudit/Axioms.lean
```

[`ArwMonotonicityAudit/`](ArwMonotonicityAudit/README.md) restates the theorems using only Mathlib;
`./scripts/run_comparators.sh` checks with
[leanprover/comparator](https://github.com/leanprover/comparator) that the library proves them.

## Licence

Apache 2.0, see `LICENSE`.
