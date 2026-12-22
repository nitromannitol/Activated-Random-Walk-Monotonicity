/-
`before` is linear and monotone in the test.
-/
import ArwMonotonicity.Avoid

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {U : Finset V} {x : V}

lemma topple_sum (i : V) {ι : Type*} (s : Finset ι) (f : ι → Conf V → ℝ) (η : Conf V) :
    topple N i (fun ζ => ∑ a ∈ s, f a ζ) η = ∑ a ∈ s, topple N i (f a) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [topple_const]
  | insert a s ha ih => simp only [Finset.sum_insert ha, topple_add, ih]

/-! ### `before` is linear and monotone -/

lemma before_smul (hN : Admissible N) (a : ℝ) (k : ℕ) (g : Conf V → ℝ) :
    before N x U k (fun ζ => a * g ζ) = fun η => a * before N x U k g η := by
  induction k with
  | zero =>
    funext η
    change stab N U _ η = a * stab N U _ η
    rw [← stab_smul hN]
    exact stab_congr (fun ζ _ => by split <;> simp) η
  | succ k ih =>
    funext η
    change stab N U _ η = a * stab N U _ η
    rw [← stab_smul hN]
    refine stab_congr (fun ζ _ => ?_) η
    rw [ih]
    split
    · rw [topple_smul]
    · simp

lemma before_sum (hN : Admissible N) {ι : Type*} (s : Finset ι) (g : ι → Conf V → ℝ) (k : ℕ) :
    before N x U k (fun ζ => ∑ a ∈ s, g a ζ) = fun η => ∑ a ∈ s, before N x U k (g a) η := by
  induction k with
  | zero =>
    funext η
    change stab N U _ η = ∑ a ∈ s, stab N U _ η
    rw [← stab_sum hN]
    exact stab_congr (fun ζ _ => by split <;> simp) η
  | succ k ih =>
    funext η
    change stab N U _ η = ∑ a ∈ s, stab N U _ η
    rw [← stab_sum hN]
    refine stab_congr (fun ζ _ => ?_) η
    rw [ih]
    split
    · rw [topple_sum]
    · simp

lemma before_mono (hN : Admissible N) {g g' : Conf V → ℝ}
    (h : ∀ ζ, StableOn U ζ → 0 < actives (ζ x) → g ζ ≤ g' ζ) (k : ℕ) (η : Conf V) :
    before N x U k g η ≤ before N x U k g' η := by
  induction k generalizing η with
  | zero =>
    refine stab_mono hN (fun ζ hs => ?_) η
    split
    next ha => exact h ζ hs ha
    next => exact le_rfl
  | succ k ih =>
    refine stab_mono hN (fun ζ _ => ?_) η
    split
    next => exact topple_mono hN x ih ζ
    next => exact le_rfl

lemma before_add (hN : Admissible N) (k : ℕ) (g g' : Conf V → ℝ) (η : Conf V) :
    before N x U k (fun ζ => g ζ + g' ζ) η = before N x U k g η + before N x U k g' η := by
  have h := before_sum (N := N) (U := U) (x := x) hN (Finset.univ : Finset Bool)
    (fun b => if b then g else g') k
  have e : (fun ζ => ∑ b : Bool, (if b then g else g') ζ) = fun ζ => g ζ + g' ζ := by
    funext ζ; simp
  rw [e] at h
  rw [h]; simp

end ArwMonotonicity
