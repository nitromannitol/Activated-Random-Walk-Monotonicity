import ArwMonotonicity

/-!
# The solution

The statements of `Challenge.lean`, elaborated in the environment of the library, where the
definitions are the library's own; each proof applies the library theorem of the same name.
-/

namespace ArwMonotonicityAudit

open ArwMonotonicity

universe u

theorem lawIsProbability : LawIsProbability.{u} := by
  exact ArwMonotonicity.lawIsProbability

theorem restrictAdmissible : RestrictAdmissible.{u} := by
  exact ArwMonotonicity.restrictAdmissible

theorem inputMonotonicity : InputMonotonicity.{u} := by
  exact ArwMonotonicity.inputMonotonicity

theorem domainMonotonicity : DomainMonotonicity.{u} := by
  exact ArwMonotonicity.domainMonotonicity

theorem wiredSampling : WiredSampling.{u} := by
  exact ArwMonotonicity.wiredSampling

theorem gridAdmissible : GridAdmissible := by
  exact ArwMonotonicity.gridAdmissible

theorem wiredDomination : WiredDomination := by
  exact ArwMonotonicity.wiredDomination

theorem wiredLimit : WiredLimit := by
  exact ArwMonotonicity.wiredLimit

end ArwMonotonicityAudit
