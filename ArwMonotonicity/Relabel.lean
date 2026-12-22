/-
Activated random walk: the laws do not change when the sites of a finite network are renamed by
a bijection. Used in piece H (the restriction of a grid is the smaller grid, translations) and when
vertices are removed one at a time.
-/
import ArwMonotonicity.Statements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u v
variable {V : Type u} [Fintype V] [DecidableEq V] {V' : Type v} [Fintype V'] [DecidableEq V']

/-- The network `N` with its sites renamed: the new site `i` is the old site `e i`. -/
def Data.relabel (N : Data V) (e : V' ≃ V) : Data V' :=
  ⟨N.P.submatrix e e, fun i => N.lam (e i)⟩

lemma stable_comp_equiv (e : V' ≃ V) (η : Conf V) : Stable (V := V') (η ∘ e) ↔ Stable η :=
  (e.surjective.forall (p := fun i => actives (η i) = 0)).symm

lemma update_comp_equiv_apply (e : V' ≃ V) (η : Conf V) (i : V') (o : Option ℕ) :
    Function.update (η ∘ e) i o = Function.update η (e i) o ∘ e := by
  rw [Function.update_comp_equiv, Equiv.symm_apply_apply]

lemma attempt_comp_equiv (e : V' ≃ V) (η : Conf V) (i : V') :
    attempt (η ∘ e) i = attempt η (e i) ∘ e :=
  update_comp_equiv_apply e η i _

lemma leave_comp_equiv (e : V' ≃ V) (η : Conf V) (i : V') :
    leave (η ∘ e) i = leave η (e i) ∘ e :=
  update_comp_equiv_apply e η i _

lemma jump_comp_equiv (e : V' ≃ V) (η : Conf V) (i j : V') :
    jump (η ∘ e) i j = jump η (e i) (e j) ∘ e := by
  unfold jump
  rw [leave_comp_equiv]
  exact update_comp_equiv_apply e _ j _

/-- One step of the jump chain commutes with renaming. -/
lemma step_relabel (N : Data V) (e : V' ≃ V) (g : Conf V' → ℝ) (η : Conf V) :
    step (N.relabel e) g (η ∘ e) = step N (fun ζ => g (ζ ∘ e)) η := by
  have hrate : ∀ i, rate (N.relabel e) (η ∘ e) i = rate N η (e i) := fun _ => rfl
  have hsum : ∑ k, rate (N.relabel e) (η ∘ e) k = ∑ k, rate N η k := by
    simp only [hrate]
    exact Equiv.sum_comp e (rate N η)
  unfold step
  by_cases hs : Stable η
  · rw [ite_eq_left ((stable_comp_equiv e η).mpr hs), ite_eq_left hs]
  rw [ite_eq_right (mt (stable_comp_equiv e η).mp hs), ite_eq_right hs, hsum]
  simp only [hrate]
  rw [← Equiv.sum_comp e (fun i => rate N η i / (∑ k, rate N η k) *
      (N.lam i / (1 + N.lam i) * g (attempt η i ∘ e)
        + (1 - N.lam i / (1 + N.lam i)) *
          (∑ j, N.P i j * g (jump η i j ∘ e) + (1 - ∑ j, N.P i j) * g (leave η i ∘ e))))]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∑ j, (N.relabel e).P i j = ∑ j, N.P (e i) j := Equiv.sum_comp e (N.P (e i))
  have h2 : ∑ j, (N.relabel e).P i j * g (jump (η ∘ e) i j)
      = ∑ j, N.P (e i) j * g (jump η (e i) j ∘ e) := by
    rw [← Equiv.sum_comp e (fun j => N.P (e i) j * g (jump η (e i) j ∘ e))]
    exact Finset.sum_congr rfl fun j _ => by rw [jump_comp_equiv]; rfl
  rw [h1, h2, attempt_comp_equiv, leave_comp_equiv]
  rfl

lemma iterate_relabel (N : Data V) (e : V' ≃ V) (n : ℕ) (g : Conf V' → ℝ) (η : Conf V) :
    (step (N.relabel e))^[n] g (η ∘ e) = (step N)^[n] (fun ζ => g (ζ ∘ e)) η := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih]
    exact congrArg (fun φ => (step N)^[n] φ η) (funext fun ζ => step_relabel N e g ζ)

/-- The terminal law from any state does not depend on the names of the sites. -/
theorem lawFrom_relabel (N : Data V) (e : V' ≃ V) (η : Conf V) (x : V → Bool) :
    lawFrom (N.relabel e) (η ∘ e) (x ∘ e) = lawFrom N η x := by
  unfold lawFrom
  congr 1
  funext n
  rw [iterate_relabel]
  refine congrArg (fun φ => (step N)^[n] φ η) (funext fun ζ => ?_)
  have hp : pattern (ζ ∘ e) = x ∘ e ↔ pattern ζ = x :=
    e.surjective.injective_comp_right.eq_iff (a := pattern ζ) (b := x)
  simp only [stable_comp_equiv, hp]

/-- `law` does not change when the sites are renamed by a bijection. -/
theorem law_relabel (N : Data V) (e : V' ≃ V) (h : V → ℕ) (x : V → Bool) :
    law (N.relabel e) (h ∘ e) (x ∘ e) = law N h x :=
  lawFrom_relabel N e (fun i => some (h i)) x

/-- A renamed admissible network is admissible. -/
theorem Admissible.relabel {N : Data V} (hN : Admissible N) (e : V' ≃ V) :
    Admissible (N.relabel e) := by
  have hpow : ∀ n : ℕ, (N.relabel e).P ^ n = (N.P ^ n).submatrix e e := by
    intro n
    induction n with
    | zero => rw [pow_zero, pow_zero, Matrix.submatrix_one_equiv]
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      exact Matrix.submatrix_mul_equiv _ _ _ e _
  refine ⟨fun i j => hN.nonneg _ _, fun i => ?_, fun i => hN.zero_diag _, ?_,
    fun i => hN.lam_pos _⟩
  · exact le_of_eq_of_le (Equiv.sum_comp e (N.P (e i))) (hN.row_le_one _)
  · refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    simp only [hpow]
    exact tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN.transient (e a)) (e b)

end ArwMonotonicity
