/-
Activated random walk: the projections which avoid two different sites commute (`ProjComm`).
-/
import ArwMonotonicity.Projection

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V}

lemma sendOut_sendOut (i j : V) (F : Conf V → ℝ) (ξ : Conf V) :
    sendOut N i (sendOut N j F) ξ =
      (∑ a, ∑ b, N.P i a * (N.P j b * F (addParticle (addParticle ξ a) b))) +
        (1 - ∑ b, N.P j b) * (∑ a, N.P i a * F (addParticle ξ a)) +
        (1 - ∑ a, N.P i a) * (∑ b, N.P j b * F (addParticle ξ b)) +
        (1 - ∑ a, N.P i a) * (1 - ∑ b, N.P j b) * F ξ := by
  have e : ∑ a, N.P i a * (∑ b, N.P j b * F (addParticle (addParticle ξ a) b) +
        (1 - ∑ b, N.P j b) * F (addParticle ξ a)) =
      (∑ a, ∑ b, N.P i a * (N.P j b * F (addParticle (addParticle ξ a) b))) +
        (1 - ∑ b, N.P j b) * (∑ a, N.P i a * F (addParticle ξ a)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_add, Finset.mul_sum, mul_left_comm]
  unfold sendOut
  rw [e]
  ring

lemma sendOut_comm (i j : V) (F : Conf V → ℝ) (ξ : Conf V) :
    sendOut N i (sendOut N j F) ξ = sendOut N j (sendOut N i F) ξ := by
  have e : ∑ a, ∑ b, N.P i a * (N.P j b * F (addParticle (addParticle ξ a) b)) =
      ∑ b, ∑ a, N.P j b * (N.P i a * F (addParticle (addParticle ξ b) a)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by
      rw [addParticle_comm]; ring
  rw [sendOut_sendOut, sendOut_sendOut, e]
  ring

/-- The inner projection of `ProjComm`, evaluated by the outer one. -/
lemma proj_comm_form (hN : Admissible N) (R : Finset V) {i j : V} (hi : i ∈ R) (hij : i ≠ j)
    (g : Conf V → ℝ) (η : Conf V) (hη : η j = some 0 ∨ η j = none) :
    proj N R ∅ j (proj N (R.erase j) {j} i g) η =
      if η j = some 0 then proj N (R.erase j) {j} i g η
      else -((1 - sleepProb N j) / sleepProb N j) *
        sendOut N j (proj N (R.erase j) {j} i g) (emptyAt j η) := by
  set h := proj N (R.erase j) {j} i g with hh
  set G := avoid N ((R.erase j).erase i) (insert i {j}) g with hG
  have hGz : ∀ ζ : Conf V, ζ j ≠ some 0 → G ζ = 0 := fun ζ e =>
    avoid_eq_zero hN g (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      (fun c => Finset.notMem_erase j R (Finset.mem_of_mem_erase c)) e
  have hz : ∀ ζ : Conf V, ζ j ≠ some 0 → h ζ = 0 := fun ζ e => by
    have hS : sendOut N i G (emptyAt i ζ) = 0 :=
      sendOut_eq_zero hGz i (by rwa [emptyAt_apply_ne _ (Ne.symm hij)])
    simp only [hh, proj, ← hG, hGz ζ e, hS, mul_zero, ite_self]
  have harm : HarmonicOn N (R.erase j) h :=
    projHarmonic V N hN (R.erase j) {j} i (Finset.mem_erase.mpr ⟨hij, hi⟩)
      (Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j R)) g
  have fix : avoid N (R.erase j) (insert j ∅) h = h := by
    refine (eq_stab_of_harmonic hN harm fun ζ _ => ?_).symm
    by_cases e : ζ j = some 0
    · rw [ite_eq_left]; simpa using e
    · rw [ite_eq_right, hz ζ e]; simpa using e
  rcases hη with e | e
  · simp only [proj, e, ite_true, fix]
  · simp only [proj, e, reduceCtorEq, ite_false, ite_true, fix]

theorem projComm : ProjComm.{u} := by
  intro V _ _ N hN R i j hi hj hij g η hη
  have stable : ∀ k ∈ R, η k = some 0 ∨ η k = none := fun k hk => by
    have := hη k hk
    cases h : η k with
    | none => exact Or.inr rfl
    | some n => rw [h] at this; exact Or.inl (by simpa [actives] using this)
  rw [proj_comm_form hN R hi hij g η (stable j hj),
    proj_comm_form hN R hj (Ne.symm hij) g η (stable i hi)]
  set G := avoid N ((R.erase j).erase i) (insert i {j}) g with hG
  have hG' : avoid N ((R.erase i).erase j) (insert j {i}) g = G := by
    rw [hG, Finset.erase_right_comm, Finset.pair_comm]
  set ci : ℝ := -((1 - sleepProb N i) / sleepProb N i) with hci
  set cj : ℝ := -((1 - sleepProb N j) / sleepProb N j) with hcj
  -- both inner projections in terms of `G`
  have hi0 : ∀ ζ : Conf V, ζ i = some 0 → proj N (R.erase j) {j} i g ζ = G ζ := fun ζ e => by
    simp only [proj, e, ite_true, ← hG]
  have his : ∀ ζ : Conf V, ζ i = none →
      proj N (R.erase j) {j} i g ζ = ci * sendOut N i G (emptyAt i ζ) := fun ζ e => by
    simp only [proj, e, reduceCtorEq, ite_false, ite_true, ← hG, ← hci]
  have hj0 : ∀ ζ : Conf V, ζ j = some 0 → proj N (R.erase i) {i} j g ζ = G ζ := fun ζ e => by
    simp only [proj, e, ite_true, hG']
  have hjs : ∀ ζ : Conf V, ζ j = none →
      proj N (R.erase i) {i} j g ζ = cj * sendOut N j G (emptyAt j ζ) := fun ζ e => by
    simp only [proj, e, reduceCtorEq, ite_false, ite_true, hG', ← hcj]
  have zi : ∀ ζ : Conf V, ζ i ≠ some 0 → G ζ = 0 := fun ζ e =>
    avoid_eq_zero hN g (Finset.mem_insert_self i {j}) (Finset.notMem_erase i _) e
  have zj : ∀ ζ : Conf V, ζ j ≠ some 0 → G ζ = 0 := fun ζ e =>
    avoid_eq_zero hN g (Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
      (fun c => Finset.notMem_erase j R (Finset.mem_of_mem_erase c)) e
  -- one site empty, the other asleep
  have one : ∀ (a b : V), a ≠ b → (∀ ζ : Conf V, ζ a ≠ some 0 → G ζ = 0) →
      ∀ (h : Conf V → ℝ), (∀ ζ : Conf V, ζ a = some 0 → h ζ = G ζ) →
      (∀ ζ : Conf V, 0 < actives (ζ a) → h ζ = 0) →
      ∀ ξ : Conf V, ξ a = some 0 → sendOut N b h ξ = sendOut N b G ξ := by
    intro a b _ z h h0 ha ξ e
    unfold sendOut
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => congrArg (N.P b k * ·) ?_)
      (congrArg _ (h0 ξ e))
    by_cases hk : a = k
    · subst hk
      rw [ha _ (by rw [addParticle_apply_self]; exact actives_arrive_pos _),
        z _ (by rw [addParticle_apply_self]; exact arrive_ne_empty _)]
    · exact h0 _ (by rw [addParticle_apply_ne _ hk, e])
  have act : ∀ (x y : V) (X : Finset V) (ζ : Conf V), 0 < actives (ζ x) →
      proj N X {y} x g ζ = 0 := fun x y X ζ h => by
    have h0 : ζ x ≠ some 0 := fun e => by simp [e, actives] at h
    have h1 : ζ x ≠ none := fun e => by simp [e, actives] at h
    simp only [proj, ite_eq_right h0, ite_eq_right h1]
  rcases stable i hi with ei | ei <;> rcases stable j hj with ej | ej
  · simp only [ei, ej, ite_true]
    rw [hi0 η ei, hj0 η ej]
  · simp only [ei, ej, reduceCtorEq, ite_false, ite_true]
    have e : emptyAt j η i = some 0 := by rw [emptyAt_apply_ne _ hij, ei]
    rw [hjs η ej, one i j hij zi _ hi0 (act i j _) _ e]
  · simp only [ei, ej, reduceCtorEq, ite_false, ite_true]
    have e : emptyAt i η j = some 0 := by rw [emptyAt_apply_ne _ (Ne.symm hij), ej]
    rw [his η ei, one j i (Ne.symm hij) zj _ hj0 (act j i _) _ e]
  · simp only [ei, ej, reduceCtorEq, ite_false]
    -- both asleep
    have two : ∀ (a b : V), a ≠ b → ∀ (c : ℝ) (h : Conf V → ℝ),
        (∀ ζ : Conf V, ζ a = none → h ζ = c * sendOut N a G (emptyAt a ζ)) →
        (∀ ζ : Conf V, 0 < actives (ζ a) → h ζ = 0) →
        (∀ ζ : Conf V, ζ a ≠ some 0 → G ζ = 0) →
        ∀ ξ : Conf V, ξ a = none →
          sendOut N b h ξ = c * sendOut N b (sendOut N a G) (emptyAt a ξ) := by
      intro a b _ c h hs ha z ξ e
      have self : sendOut N a G (addParticle (emptyAt a ξ) a) = 0 :=
        sendOut_eq_zero z a (by rw [addParticle_apply_self]; exact arrive_ne_empty _)
      have term : ∀ k, h (addParticle ξ k) = c * sendOut N a G (addParticle (emptyAt a ξ) k) := by
        intro k
        by_cases hk : a = k
        · subst hk
          rw [ha _ (by rw [addParticle_apply_self]; exact actives_arrive_pos _), self, mul_zero]
        · rw [hs _ (by rw [addParticle_apply_ne _ hk, e]), emptyAt_addParticle_ne _ (Ne.symm hk)]
      conv_lhs => unfold sendOut
      simp only [term, hs ξ e]
      conv_rhs => unfold sendOut
      rw [mul_add, Finset.mul_sum]
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ => ?_) ?_
      · unfold sendOut; ring
      · unfold sendOut; ring
    rw [two i j hij ci _ his (act i j _) zi _ (by rw [emptyAt_apply_ne _ hij, ei]),
      two j i (Ne.symm hij) cj _ hjs (act j i _) zj _
        (by rw [emptyAt_apply_ne _ (Ne.symm hij), ej]),
      sendOut_comm, emptyAt_comm]
    ring

end ArwMonotonicity
