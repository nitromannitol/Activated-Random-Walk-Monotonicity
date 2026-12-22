/-
Pieces G1, G2 and G3: one more site raises the mean of an increasing test,
from `ConeIncrease` and `BeforeInCone`.

Credit: N. Forien (changing the instructions at a vertex from infinity backwards) and, for an
earlier form of the positivity argument, Proposition 7.5 of a collection of AI-generated results
from the research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.Reads
import ArwMonotonicity.Before
import ArwMonotonicity.Coupling

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u

theorem telescope : Telescope.{u} := fun _ _ _ _ hN _ _ _ k f η =>
  modified_succ_sub_before hN k f η

theorem modifiedLimit : ModifiedLimit.{u} := fun _ _ _ _ hN _ _ hx f η =>
  tendsto_modified_stab hN hx f η

theorem oneSite_of (hC : ConeIncrease.{u}) (hB : BeforeInCone.{u}) : OneSite.{u} := by
  intro V _ _ N hN R x hx η hη f hf hi
  have ne : ∀ i ∈ R, i ≠ x := fun i hiR e => hx (e ▸ hiR)
  have hempty : ∀ ζ : Conf V, f (emptyAt x ζ) = f ζ := fun ζ =>
    hf _ _ fun i hiR => by simp [emptyAt, Function.update_of_ne (ne i hiR)]
  -- `ξ_1` is the stabilization of `R` alone
  have F0 : modified N x R 0 f = stab N R f := by
    funext θ
    change stab N R _ θ = stab N R f θ
    refine stab_congr (fun ζ _ => ?_) θ
    split
    · exact hempty ζ
    · rfl
  have incr : ∀ k, modified N x R k f η ≤ modified N x R (k + 1) f η := by
    intro k
    rw [← sub_nonneg, telescope V N hN R x hx k f η, F0]
    have cone := hB V N hN R x hx η hη k
    set μ : (Conf V → ℝ) → ℝ := fun g => before N x R k g η with hμ
    set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ cone.lin with hL
    set d : V → Conf V → ℝ := fun j ζ => stab N R f (addParticle ζ j) - f ζ with hd
    have pos : ∀ j, 0 ≤ μ (d j) := by
      intro j
      by_cases hj : j ∈ R
      · have h1 := hC V N hN R μ cone f hf hi j hj
        have e : μ (d j) = μ (fun ζ => stab N R f (addParticle ζ j)) - μ f :=
          L.map_sub (fun ζ => stab N R f (addParticle ζ j)) f
        linarith
      · refine cone.nonneg _ fun ζ hs => ?_
        have hr : ∀ i ∈ R, addParticle ζ j i = ζ i := fun i hiR => by
          have : i ≠ j := fun e => hj (e ▸ hiR)
          simp [addParticle, Function.update_of_ne this]
        have hs' : StableOn R (addParticle ζ j) := fun i hiR => by rw [hr i hiR]; exact hs i hiR
        simp only [hd, stab_of_stable hs', hf _ _ hr, sub_self, le_refl]
    -- what the next instruction at `x` does
    have step : ∀ ζ, StableOn R ζ → (1 - sleepProb N x) * ∑ j, N.P x j * d j ζ =
        topple N x (stab N R f) ζ - f (emptyAt x ζ) := by
      intro ζ hs
      have same : ∀ θ : Conf V, (∀ i ∈ R, θ i = ζ i) → stab N R f θ = f ζ := by
        intro θ h
        have : StableOn R θ := fun i hiR => by rw [h i hiR]; exact hs i hiR
        rw [stab_of_stable this]
        exact hf _ _ h
      have att : stab N R f (attempt ζ x) = f ζ := same _ fun i hiR => by
        simp [attempt, Function.update_of_ne (ne i hiR)]
      have lv : stab N R f (leave ζ x) = f ζ := same _ fun i hiR => by
        simp [leave, Function.update_of_ne (ne i hiR)]
      have jmp : ∀ j, stab N R f (jump ζ x j) = stab N R f (addParticle ζ j) := by
        intro j
        refine stab_readsOn (S := Finset.univ.erase x)
          (fun i hiR => Finset.mem_erase.2 ⟨ne i hiR, Finset.mem_univ _⟩)
          (fun a b h => hf a b fun i hiR =>
            h i (Finset.mem_erase.2 ⟨ne i hiR, Finset.mem_univ _⟩)) _ _ fun i hi' => ?_
        have hix : i ≠ x := Finset.ne_of_mem_erase hi'
        by_cases hij : i = j
        · subst hij
          simp [jump, leave, addParticle, Function.update_of_ne hix]
        · simp [jump, leave, addParticle, Function.update_of_ne hij, Function.update_of_ne hix]
      have sum : ∑ j, N.P x j * d j ζ =
          (∑ j, N.P x j * stab N R f (addParticle ζ j)) - (∑ j, N.P x j) * f ζ := by
        simp only [hd, mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
      unfold topple
      rw [att, lv, hempty, sum]
      simp only [jmp]
      ring
    refine le_trans ?_ (before_mono hN
      (g := fun ζ => (1 - sleepProb N x) * ∑ j, N.P x j * d j ζ)
      (g' := fun ζ => topple N x (stab N R f) ζ - f (emptyAt x ζ))
      (fun ζ hs _ => (step ζ hs).le) k η)
    change 0 ≤ μ (fun ζ => (1 - sleepProb N x) * ∑ j, N.P x j * d j ζ)
    have e : (fun ζ => (1 - sleepProb N x) * ∑ j, N.P x j * d j ζ) =
        ∑ j, ((1 - sleepProb N x) * N.P x j) • d j := by
      funext ζ
      simp [Finset.mul_sum, mul_assoc]
    rw [e]
    change 0 ≤ L (∑ j, ((1 - sleepProb N x) * N.P x j) • d j)
    rw [map_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    rw [map_smul]
    exact mul_nonneg (mul_nonneg (sub_nonneg.2 (sleepProb_lt_one hN x).le) (hN.nonneg _ _)) (pos j)
  have lim := modifiedLimit V N hN R x hx f η
  have := (monotone_nat_of_le_succ incr).ge_of_tendsto lim 0
  rwa [F0] at this

end ArwMonotonicity
