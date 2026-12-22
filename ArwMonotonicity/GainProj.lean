/-
Activated random walk: two particles at a site force a jump (`ForcedJump`),
and `(A_i - B_i)(id - Q_i) = 0` (`GainProj`).
-/
import ArwMonotonicity.Projection

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R : Finset V}

lemma harmonic_gain (hN : Admissible N) (i : V) (f : Conf V → ℝ) :
    HarmonicOn N R (gain N R i f) := by
  have hF : HarmonicOn N R (stab N R f) := harmonic_stab hN f
  have e : gain N R i f = fun η => stab N R f (addParticle η i) +
      (-1) * sendOut N i (stab N R f) η := funext fun η => by unfold gain; ring
  rw [e]
  exact harmonic_add (harmonic_addParticle hF i) (harmonic_smul _ (harmonic_sendOut hF i))

theorem forcedJump : ForcedJump.{u} := by
  intro V _ _ N hN R i hi f η ha
  obtain ⟨n, hn⟩ : ∃ n, η i = some (n + 1) := by
    cases h : η i with
    | none => simp [h, actives] at ha
    | some m =>
      cases m with
      | zero => simp [h, actives] at ha
      | succ n => exact ⟨n, rfl⟩
  set F := stab N R f with hF
  have h2 : addParticle η i i = some (n + 2) := by rw [addParticle_apply_self, hn]; rfl
  have hatt : attempt (addParticle η i) i = addParticle η i := by
    unfold attempt
    rw [h2]
    exact (congrArg (Function.update _ i) (show sleepTry (some (n + 2)) = addParticle η i i by
      rw [h2]; rfl)).trans (Function.update_eq_self i _)
  have hleave : leave (addParticle η i) i = η := by
    unfold leave
    rw [h2]
    unfold addParticle
    rw [Function.update_idem]
    exact (congrArg (Function.update η i) (show some (actives (some (n + 2)) - 1) = η i by
      rw [hn]; rfl)).trans (Function.update_eq_self i η)
  have hjump : ∀ j, jump (addParticle η i) i j = addParticle η j := fun j => by
    unfold jump
    rw [hleave]
    rfl
  have h := harmonic_stab (W := R) hN f (addParticle η i) i hi (by rw [h2]; simp [actives])
  rw [← hF] at h
  unfold topple at h
  rw [hatt, hleave] at h
  simp only [hjump] at h
  have e : (1 - sleepProb N i) * (sendOut N i F η - F (addParticle η i)) = 0 := by
    unfold sendOut
    linear_combination h
  have hs : 1 - sleepProb N i ≠ 0 := (sub_pos.mpr (sleepProb_lt_one hN i)).ne'
  have := (mul_eq_zero.mp e).resolve_left hs
  unfold gain
  rw [← hF]
  linarith

theorem gainProj : GainProj.{u} := by
  intro V _ _ N hN R i hi f η hη
  set Γ := gain N R i f with hΓ
  have harm : HarmonicOn N (R.erase i) Γ := fun ζ k hk ha =>
    harmonic_gain hN i f ζ k (Finset.mem_of_mem_erase hk) ha
  have hact : ∀ ζ : Conf V, 0 < actives (ζ i) → Γ ζ = 0 := fun ζ h =>
    forcedJump V N hN R i hi f ζ h
  -- without a sleeper at `i` the projection leaves `Γ` as it is
  have fix : ∀ ζ : Conf V, ζ i ≠ none → avoid N (R.erase i) (insert i ∅) Γ ζ = Γ ζ := by
    intro ζ hζ
    unfold avoid
    rw [stab_congr_on (fun ξ => ξ i ≠ none)
      (fun ξ hξ k hk _ m => move_ne_sleeper m
        (fun c : i = k => Finset.notMem_erase i R (by rw [← c] at hk; exact hk)) hξ)
      (g := Γ) ?_ hζ]
    · exact congrFun (eq_stab_of_harmonic hN harm fun _ _ => rfl).symm ζ
    intro ξ hξ _
    by_cases e : ξ i = some 0
    · rw [ite_eq_left]; simpa using e
    · rw [ite_eq_right (by simpa using e), hact ξ]
      cases h : ξ i with
      | none => exact absurd h hξ
      | some n =>
        cases n with
        | zero => exact absurd h e
        | succ n => simp [actives]
  have hst := hη i hi
  cases h : η i with
  | some n =>
    have h0 : η i = some 0 := by rw [h] at hst ⊢; simpa [actives] using hst
    simp only [proj, h0, ite_true]
    exact (fix η (by rw [h0]; simp)).symm
  | none =>
    simp only [proj, h, reduceCtorEq, ite_false, ite_true]
    set ξ := emptyAt i η with hξ
    have h0 : ξ i = some 0 := by rw [hξ, emptyAt_apply_self]
    have hs : sendOut N i (avoid N (R.erase i) (insert i ∅) Γ) ξ = sendOut N i Γ ξ := by
      unfold sendOut
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => congrArg (N.P i j * ·)
        (fix _ ?_)) (congrArg _ (fix _ (by rw [h0]; simp)))
      by_cases hj : i = j
      · subst hj; rw [addParticle_apply_self]; exact arrive_ne_sleeper _
      · rw [addParticle_apply_ne _ hj, h0]; simp
    rw [hs]
    -- one instruction at `i` with a single active particle there
    set ζ := addParticle ξ i with hζ
    have h1 : ζ i = some 1 := by rw [hζ, addParticle_apply_self, h0]; rfl
    have ha : 0 < actives (ζ i) := by rw [h1]; simp [actives]
    have htop := harmonic_gain (R := R) hN i f ζ i hi ha
    rw [← hΓ, hact ζ ha] at htop
    have hatt : attempt ζ i = η := by
      unfold attempt
      rw [h1, hζ, hξ]
      unfold addParticle emptyAt
      rw [Function.update_idem, Function.update_idem]
      exact (congrArg (Function.update η i) (show sleepTry (some 1) = η i by
        rw [h]; rfl)).trans (Function.update_eq_self i η)
    have hleave : leave ζ i = ξ := by
      unfold leave
      rw [h1, hζ]
      unfold addParticle
      rw [Function.update_idem]
      exact (congrArg (Function.update ξ i) (show some (actives (some 1) - 1) = ξ i by
        rw [h0]; rfl)).trans (Function.update_eq_self i ξ)
    have hjump : ∀ j, jump ζ i j = addParticle ξ j := fun j => by
      unfold jump
      rw [hleave]
      rfl
    unfold topple at htop
    rw [hatt, hleave] at htop
    simp only [hjump] at htop
    have e : sleepProb N i * Γ η + (1 - sleepProb N i) * sendOut N i Γ ξ = 0 := htop
    have hs0 : sleepProb N i ≠ 0 := (sleepProb_pos hN i).ne'
    field_simp
    linear_combination e

end ArwMonotonicity
