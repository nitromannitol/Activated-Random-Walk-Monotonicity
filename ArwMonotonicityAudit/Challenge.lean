import ArwMonotonicityAudit.Vocabulary.Statements

/-!
# Activated random walk: monotonicity and the infinite-volume limit (Mathlib-only statements)

The eight results, stated with every definition that they use. This file imports only Mathlib
through `Vocabulary/Statements.lean`. Each proof is the one intentional `sorry` of the challenge;
`Solution.lean` proves the same theorems from the library, and the comparator checks that the
statements and the definitions they depend on are identical. Permitted axioms: `propext`,
`Classical.choice`, `Quot.sound`.

A network is a finite set with a matrix of jump probabilities which is killed eventually, and a
positive sleep rate at each vertex; `law N h` is the law of the stable pattern reached from `h`
active particles and no sleepers.

* `lawIsProbability`: `law N h` is a probability law.
* `restrictAdmissible`: the network induced on a subset is again a network.
* `inputMonotonicity`: more particles give a stochastically larger law.
* `domainMonotonicity`: a larger network gives a stochastically larger law on the smaller one.
* `wiredSampling`: the law from one particle per site is invariant under every addition, and
  adding once at every site sends every law to it.
* `gridAdmissible`: finite pieces of `ℤ^d`, `d ≥ 1`, are networks.
* `wiredDomination`: on `ℤ^d`, the wired laws increase with the set.
* `wiredLimit`: the wired laws converge, along the finite sets ordered by inclusion, to a
  translation invariant law on `{0,1}^{ℤ^d}`.
-/

namespace ArwMonotonicityAudit

open ArwMonotonicity

universe u

theorem lawIsProbability : LawIsProbability.{u} := by
  sorry

theorem restrictAdmissible : RestrictAdmissible.{u} := by
  sorry

theorem inputMonotonicity : InputMonotonicity.{u} := by
  sorry

theorem domainMonotonicity : DomainMonotonicity.{u} := by
  sorry

theorem wiredSampling : WiredSampling.{u} := by
  sorry

theorem gridAdmissible : GridAdmissible := by
  sorry

theorem wiredDomination : WiredDomination := by
  sorry

theorem wiredLimit : WiredLimit := by
  sorry

end ArwMonotonicityAudit
