/-
Activated random walk: the statements of `Statements.lean`, all proved without hypotheses.
-/
import ArwMonotonicity.Absorption
import ArwMonotonicity.Sampling
import ArwMonotonicity.Grid
import ArwMonotonicity.GainProj
import ArwMonotonicity.ProjTwice
import ArwMonotonicity.TailStart
import ArwMonotonicity.TailCut
import ArwMonotonicity.OneSite
import ArwMonotonicity.BeforeCone
import ArwMonotonicity.ConeIncrease
import ArwMonotonicity.Root

namespace ArwMonotonicity

universe u

/-- One more particle raises the mean of an increasing test. -/
theorem coneIncrease : ConeIncrease.{u} := coneIncrease_of forcedJump gainProj keepInCone

/-- The law just before an instruction lies in the cone of the other sites. -/
theorem beforeInCone : BeforeInCone.{u} := beforeInCone_of tailStart tailAdd tailCut tailShift

/-- One more site raises the mean of an increasing test. -/
theorem oneSite : OneSite.{u} := oneSite_of coneIncrease beforeInCone

/-! ### The theorems -/

/-- Monotonicity in the input. -/
theorem inputMonotonicity : InputMonotonicity.{u} :=
  inputMonotonicity_of coneIncrease startInCone

/-- Monotonicity in the domain. -/
theorem domainMonotonicity : DomainMonotonicity.{u} := domainMonotonicity_of_oneSite oneSite

/-- The wired laws on `ℤ^d` increase with the set. -/
theorem wiredDomination : WiredDomination :=
  wiredDomination_of lawIsProbability domainMonotonicity

/-- The wired laws on `ℤ^d` have a translation invariant infinite-volume limit. -/
theorem wiredLimit : WiredLimit := wiredLimit_of lawIsProbability domainMonotonicity

end ArwMonotonicity
