# Activated random walk: monotonicity and the infinite-volume limit, in Lean 4

[![CI](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml/badge.svg)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/build.yml)
[![Comparator audit](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml/badge.svg)](https://github.com/nitromannitol/Activated-Random-Walk-Monotonicity/actions/workflows/comparator.yml)

A formalization in Lean 4 with Mathlib. Author: Ahmed Bou-Rabee.

**The model.** Activated random walk is a system of particles on the sites of a finite set
`V ⊂ ℤ^d`. An active particle jumps to a uniformly chosen nearest neighbour at rate 1. When it is
alone on its site, it also falls asleep at rate `λ > 0`. A sleeping particle does not move, and it
wakes when another particle arrives. A particle that jumps out of `V` is removed. Almost surely,
after finitely many steps every remaining particle is asleep. The final configuration records which
sites hold a sleeper.

**The question.** Put one active particle on every site of `V`, let the system settle, and call
`π_V` the law of the final configuration. Levine and Silvestri conjectured that, as `V` grows to
`ℤ^d`, the law of what `π_V` shows in any fixed finite window has a limit, and that the limit does
not depend on how `V` grows. This is Conjecture 13 of
[*Universality conjectures for activated random walk*](https://arxiv.org/abs/2306.01698).

**What is proved.** For every `d ≥ 1` and `λ > 0` there is a translation invariant probability law `π` on
configurations of `ℤ^d` with the following property. Let `V_1, V_2, …` be any finite subsets of `ℤ^d` such that each finite
set is contained in `V_n` for all large `n`. Then for every finite window `W ⊂ ℤ^d`, the restriction of `π_{V_n}` to `W`
converges to the restriction of `π` to `W`. So the statement of this conjecture is proved, with `π_V` as just described.
It follows from monotonicity in the domain: for all finite `U ⊂ V`, the set of sleepers under `π_U` is stochastically
smaller than the set of sleepers in `U` under `π_V`, meaning that every increasing function of the set has a mean at most
as large. Monotonicity in the number of starting particles is proved too. Lean checks every proof, and nothing is assumed
from the literature.

## The results

### Definitions

A **finite network** is a finite set `V` of sites, jump probabilities `P_ij ≥ 0` and sleep rates `λ_i`, such that
`Σ_j P_ij ≤ 1` and `P_ii = 0` for every `i`, `P^n → 0` as `n → ∞`, and `λ_i > 0` for every `i`. An active particle at `i`
jumps at rate 1: to `j` with probability `P_ij`, and out of the system with probability `1 − Σ_j P_ij`. When it is alone
on its site, it falls asleep at rate `λ_i`. A sleeper wakes when another particle arrives.

For `h : V → {0, 1, 2, …}`, let `L_V(h)` be the law on `{0,1}^V` of the final configuration (1 for a sleeper) when
`h(v)` active particles start at each site `v` and no particle is asleep. For `U ⊂ V`, the **network on `U`** keeps the
numbers `P_ij` and `λ_i` with `i, j ∈ U`, and a particle that jumps out of `U` is removed. Its law is written `L_U`.

For two laws `μ, ν` on `{0,1}^V`, write `μ ≤ ν` (**stochastic order**) if `∫ f dμ ≤ ∫ f dν` for every increasing function
`f : {0,1}^V → ℝ`.

### On every finite network

**The system settles.** For every finite network and every `h`, `L_V(h)` is a probability law.

**1. More particles.** For every finite network and all `h, h'` with `h(v) ≤ h'(v)` for every `v ∈ V`:
`L_V(h) ≤ L_V(h')`.

**2. Larger domain.** For every finite network, every `U ⊂ V` and every `h`: `L_U(h|_U)` is at most the restriction of
`L_V(h)` to `U` in stochastic order.

**3. Stationarity.** Let `π_V = L_V(1)`, one active particle on every site. For a law `μ` on `{0,1}^V` and `i ∈ V`, let
`A_i μ` be the law of the final configuration after one draws a configuration from `μ`, adds one active particle at `i`
and lets the system settle. For every finite network:
* `A_i π_V = π_V` for every `i ∈ V`;
* for every probability law `μ`, applying `A_i` once for each `i ∈ V`, in a fixed order, turns `μ` into `π_V`.

So `π_V` is the only probability law with `A_i μ = μ` for all `i ∈ V`.

### On `ℤ^d`

Let `d ≥ 1` and `λ > 0`. A finite set `V ⊂ ℤ^d` is a finite network with `P_ij = 1/(2d)` for nearest neighbours
`i, j ∈ V`, `P_ij = 0` otherwise, and `λ_i = λ`; this is the model of the first paragraph.

**4. The laws increase with the set.** For every `d ≥ 1`, `λ > 0` and all finite `U ⊂ V ⊂ ℤ^d`: `π_U` is at most the
restriction of `π_V` to `U` in stochastic order.

**5. Infinite-volume limit.** For every `d ≥ 1` and `λ > 0` there is a probability law `π` on `{0,1}^{ℤ^d}`, invariant
under all translations, such that for every finite `W ⊂ ℤ^d` and every `σ ∈ {0,1}^W`,
`π_V(the configuration equals σ on W) → π(the configuration equals σ on W)` as `V` increases to `ℤ^d`. The limit is taken
over all finite subsets ordered by inclusion, so it holds along every sequence of finite sets which eventually contains
each finite set.

Levine and Silvestri define `π_V` as the stationary law of a Markov chain that adds one particle at a fixed site and lets
the system settle. Their Proposition 10 identifies it with the law `L_V(1)`. Item 3 shows that `L_V(1)` is stationary for
that chain, whichever site is chosen. It does not show that it is the only stationary law for one fixed site.

## The theorems in Lean

The definitions and statements are in
[`ArwMonotonicity/Statements.lean`](ArwMonotonicity/Statements.lean).

| Result | Lean theorem | File |
|---|---|---|
| The system settles, so the final law is a probability law | `lawIsProbability` | [`Absorption.lean`](ArwMonotonicity/Absorption.lean) |
| 1. More particles | `inputMonotonicity` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 2. Larger domain | `domainMonotonicity` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 3. Stationarity | `wiredSampling` | [`Sampling.lean`](ArwMonotonicity/Sampling.lean) |
| 4. The laws on `ℤ^d` increase with the set | `wiredDomination` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| 5. Infinite-volume limit | `wiredLimit` | [`Main.lean`](ArwMonotonicity/Main.lean) |
| A network restricted to a subset is a network | `restrictAdmissible` | [`Absorption.lean`](ArwMonotonicity/Absorption.lean) |
| Finite subsets of `ℤ^d` give networks | `gridAdmissible` | [`Grid.lean`](ArwMonotonicity/Grid.lean) |

To read the statements:

- A final configuration is a function to `Bool`: `true` is a sleeper and `false` an empty site.
- `law N h` is the law of the final configuration on the network `N`, started with `h v` active
  particles at each site `v` and no sleepers. It is computed from the chain of successive events: at each
  step an active particle is picked, and it either tries to fall asleep or jumps. The absorption law
  of this chain is taken as the terminal law of the continuous-time process by definition; that
  identification is not proved in Lean.
- "Wired" means that particles leaving `V` are removed.
- "As `V` grows to `ℤ^d`" is the limit along the finite sets ordered by inclusion. It covers every
  sequence of sets that eventually contains each finite set.

## Not covered

- The variance of the number of particles in dimension one. The manuscript behind this library
  (see below) also treats it.
- The density conjecture.

## Checking the proofs

- The library has no `sorry`. The eight theorems use only the axioms `propext`, `Classical.choice`
  and `Quot.sound`.
- [`ArwMonotonicityAudit/`](ArwMonotonicityAudit/README.md) restates the eight theorems using only
  Mathlib. [leanprover/comparator](https://github.com/leanprover/comparator) checks that the library
  proves these restatements.

## Building

Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1d`.

```bash
lake exe cache get
lake build
lake env lean ArwMonotonicityAudit/Axioms.lean
./scripts/run_comparators.sh
```

## How this was made

The manuscript being formalized was generated by AI models and is not posted yet. The Lean code of
this library was written with AI assistance, using models from Anthropic (Claude). No person has yet
compared the Lean statements with the manuscript.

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

## Licence

Apache 2.0, see `LICENSE`.
