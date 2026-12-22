/-
Stabilizing the sites of `R` looks only at the sites of any set which contains `R` and on whose
values the test depends.
-/
import ArwMonotonicity.Avoid

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R S : Finset V}

lemma update_agree {η ζ : Conf V} (h : ∀ k ∈ S, η k = ζ k) (i : V) {a b : Option ℕ}
    (hab : i ∈ S → a = b) : ∀ k ∈ S, Function.update η i a k = Function.update ζ i b k := by
  intro k hk
  by_cases e : k = i
  · subst e
    simp [hab hk]
  · rw [Function.update_of_ne e, Function.update_of_ne e, h k hk]

lemma topple_agree {g : Conf V → ℝ} (hg : ReadsOn S g) {i : V} (hi : i ∈ S) :
    ReadsOn S (topple N i g) := by
  intro η ζ h
  have hl : ∀ k ∈ S, leave η i k = leave ζ i k := by
    unfold leave
    exact update_agree h i fun _ => by rw [h i hi]
  have ha : g (attempt η i) = g (attempt ζ i) := by
    refine hg _ _ ?_
    unfold attempt
    exact update_agree h i fun _ => by rw [h i hi]
  have hj : ∀ j, g (jump η i j) = g (jump ζ i j) := by
    intro j
    refine hg _ _ ?_
    unfold jump
    exact update_agree hl j fun hjS => by rw [hl j hjS]
  unfold topple
  rw [ha, hg _ _ hl, Finset.sum_congr rfl fun j _ => by rw [hj j]]

lemma ostep_readsOn (hRS : R ⊆ S) {g : Conf V → ℝ} (hg : ReadsOn S g) :
    ReadsOn S (ostep N R g) := by
  intro η ζ h
  have key : (fun i => i ∈ R ∧ 0 < actives (η i)) = fun i => i ∈ R ∧ 0 < actives (ζ i) := by
    funext i
    refine propext (and_congr_right fun hi => ?_)
    rw [h i (hRS hi)]
  have pick : ∀ (p q : V → Prop), p = q → ∀ (hp : ∃ i, p i) (hq : ∃ i, q i),
      hp.choose = hq.choose := by
    rintro p q rfl hp hq; rfl
  unfold ostep
  by_cases hc : ∃ i, i ∈ R ∧ 0 < actives (η i)
  · have hc' : ∃ i, i ∈ R ∧ 0 < actives (ζ i) :=
      hc.imp fun i hi => ⟨hi.1, by rw [← h i (hRS hi.1)]; exact hi.2⟩
    rw [dite_eq_left hc, dite_eq_left hc', pick _ _ key hc hc']
    exact topple_agree hg (hRS hc'.choose_spec.1) η ζ h
  · have hc' : ¬ ∃ i, i ∈ R ∧ 0 < actives (ζ i) := fun hz =>
      hc (hz.imp fun i hi => ⟨hi.1, by rw [h i (hRS hi.1)]; exact hi.2⟩)
    rw [dite_eq_right hc, dite_eq_right hc']
    exact hg η ζ h

/-- `stab N R f` reads only `S` if `R ⊆ S` and `f` reads only `S`. -/
lemma stab_readsOn (hRS : R ⊆ S) {f : Conf V → ℝ} (hf : ReadsOn S f) :
    ReadsOn S (stab N R f) := by
  intro η ζ h
  have h0 : ReadsOn S (onStable R f) := by
    intro η ζ h
    have e : StableOn R η ↔ StableOn R ζ :=
      forall₂_congr fun i hi => by rw [h i (hRS hi)]
    unfold onStable
    by_cases c : StableOn R η
    · rw [ite_eq_left c, ite_eq_left (e.1 c), hf η ζ h]
    · rw [ite_eq_right c, ite_eq_right (mt e.2 c)]
  have hn : ∀ n, ReadsOn S ((ostep N R)^[n] (onStable R f)) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact ostep_readsOn hRS ih
  unfold stab
  exact congrArg _ (funext fun n => hn n η ζ h)

end ArwMonotonicity
