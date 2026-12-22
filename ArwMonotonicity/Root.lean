/-
Root of the two monotonicity theorems: they follow from `ConeIncrease`, `StartInCone` and `OneSite`
of Avoid.lean, which are hypotheses here. No statement is assumed besides these three.
-/
import ArwMonotonicity.Avoid
import ArwMonotonicity.WiredLimit

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V}

/-- The state with `h` active particles and no sleepers. -/
def activeOnly (h : V → ℕ) : Conf V := fun i => some (h i)

lemma addParticle_activeOnly (h : V → ℕ) (i : V) :
    addParticle (activeOnly h) i = activeOnly (Function.update h i (h i + 1)) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [addParticle, activeOnly, arrive]
  · simp [addParticle, activeOnly, Function.update_of_ne hj]

lemma isNone_update_le (η : Conf V) (i : V) (hi : η i = some 0) (j : V) :
    (η j).isNone ≤ (Function.update η i none j).isNone := by
  by_cases hj : j = i
  · subst hj; simp [hi]
  · simp [Function.update_of_ne hj]

lemma sum_mul_law (hN : Admissible N) (f : (V → Bool) → ℝ) (h : V → ℕ) :
    ∑ x, f x * law N h x = stab N Finset.univ (fun ζ => f (pattern ζ)) (activeOnly h) := by
  rw [stab_pattern hN f]; rfl

theorem inputMonotonicity_of (hC : ConeIncrease.{u}) (hS : StartInCone.{u}) :
    InputMonotonicity.{u} := by
  intro V _ _ N hN h h' hh f hf
  rw [sum_mul_law hN, sum_mul_law hN]
  set F : Conf V → ℝ := fun ζ => f (pattern ζ) with hF
  have hread : ReadsOn Finset.univ F := fun η ζ e => by
    have : η = ζ := funext fun i => e i (Finset.mem_univ i)
    rw [this]
  have hinc : IncreasingOn Finset.univ F := fun η _ i _ hi =>
    hf fun j => isNone_update_le η i hi j
  have one : ∀ (k : V → ℕ) (i : V), stab N Finset.univ F (activeOnly k) ≤
      stab N Finset.univ F (activeOnly (Function.update k i (k i + 1))) := fun k i => by
    have := hC V N hN Finset.univ _ (hS V N hN Finset.univ (activeOnly k)
      (fun j _ => by simp [activeOnly])) F hread hinc i (Finset.mem_univ i)
    rwa [← addParticle_activeOnly, heldInput V N hN Finset.univ i F (activeOnly k)]
  have main : ∀ (n : ℕ) (k : V → ℕ), k ≤ h' → ∑ i, (h' i - k i) = n →
      stab N Finset.univ F (activeOnly k) ≤ stab N Finset.univ F (activeOnly h') := by
    intro n
    induction n with
    | zero =>
      intro k hk hs
      have : k = h' := funext fun i =>
        le_antisymm (hk i) (Nat.sub_eq_zero_iff_le.1 (Finset.sum_eq_zero_iff.1 hs i (Finset.mem_univ i)))
      rw [this]
    | succ n ih =>
      intro k hk hs
      obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hs.trans_ne n.succ_ne_zero)
      have hki : k i < h' i := by omega
      refine (one k i).trans (ih _ (fun j => ?_) ?_)
      · by_cases hj : j = i
        · subst hj; simpa using hki
        · simpa [Function.update_of_ne hj] using hk j
      · have e1 := Finset.add_sum_erase Finset.univ (fun j => h' j - k j) (Finset.mem_univ i)
        have e2 := Finset.add_sum_erase Finset.univ
          (fun j => h' j - Function.update k i (k i + 1) j) (Finset.mem_univ i)
        have e3 : ∑ j ∈ Finset.univ.erase i, (h' j - Function.update k i (k i + 1) j) =
            ∑ j ∈ Finset.univ.erase i, (h' j - k j) :=
          Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
        simp only [Function.update_self] at e2
        omega
  exact main _ h hh rfl

lemma stab_le_of_union (hO : OneSite.{u}) (hN : Admissible N) (U : Finset V) (h : V → ℕ)
    (f : Conf V → ℝ) (hr : ReadsOn U f)
    (hi : ∀ η : Conf V, ∀ i, η i = some 0 → f η ≤ f (Function.update η i none)) (S : Finset V) :
    stab N U f (activeOnly h) ≤ stab N (U ∪ S) f (activeOnly h) := by
  induction S using Finset.induction_on with
  | empty => rw [Finset.union_empty]
  | insert x R _ ih =>
    rw [Finset.union_insert]
    by_cases hx : x ∈ U ∪ R
    · rwa [Finset.insert_eq_of_mem hx]
    · exact ih.trans (hO V N hN (U ∪ R) x hx _ (fun i _ => by simp [activeOnly]) f
        (fun η ζ e => hr η ζ fun i hiU => e i (Finset.mem_union_left R hiU))
        (fun η _ i _ h0 => hi η i h0))

theorem domainMonotonicity_of_oneSite (hO : OneSite.{u}) : DomainMonotonicity.{u} := by
  intro V _ _ N hN h U f hf
  have hNU : Admissible (N.restrict U) := restrictAdmissible V N hN U
  set F : Conf V → ℝ := fun ζ => f (pattern fun u : U => ζ u) with hF
  have e1 : ∑ x, f x * law (N.restrict U) (fun u => h u) x = stab N U F (activeOnly h) := by
    rw [sum_mul_law hNU]
    exact (restrictStab V N hN U (fun ζ => f (pattern ζ)) (activeOnly h)).symm
  have e2 : ∑ y, f y * marginal Subtype.val (law N h) y = stab N Finset.univ F (activeOnly h) := by
    refine Eq.trans ?_ (sum_mul_law hN (fun x : V → Bool => f fun u : U => x u) h)
    simp only [marginal, Finset.mul_sum, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (fun u : U => x u)]
    · simp [Function.comp_def]
    · intro y _ hy
      rw [if_neg, mul_zero]
      exact fun e => hy (by rw [← e]; rfl)
    · exact fun hn => absurd (Finset.mem_univ _) hn
  rw [e1, e2]
  have := stab_le_of_union hO hN U h F
    (fun η ζ e => by
      have : (fun u : U => η u) = fun u : U => ζ u := funext fun u => e u u.2
      simp only [hF, this])
    (fun η i h0 => hf fun u => isNone_update_le η i h0 u) Finset.univ
  rwa [Finset.union_eq_right.2 (Finset.subset_univ U)] at this

/-- The four monotonicity statements from three pieces. -/
theorem all_of (hC : ConeIncrease.{u}) (hS : StartInCone.{u}) (hO : OneSite.{u})
    (hO0 : OneSite.{0}) :
    InputMonotonicity.{u} ∧ DomainMonotonicity.{u} ∧ WiredDomination ∧ WiredLimit :=
  ⟨inputMonotonicity_of hC hS, domainMonotonicity_of_oneSite hO,
    wiredDomination_of lawIsProbability (domainMonotonicity_of_oneSite hO0),
    wiredLimit_of lawIsProbability (domainMonotonicity_of_oneSite hO0)⟩

end ArwMonotonicity
