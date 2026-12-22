/-
Activated random walk: the start has the tail property (`TailStart`) and adding a particle keeps it
(`TailAdd`).
-/
import ArwMonotonicity.StartCone

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R W : Finset V} {x : V}

lemma InTailCone.eq_of_stable {μ : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) {f g : Conf V → ℝ}
    (hfg : ∀ η, StableOn R η → f η = g η) : μ f = μ g := by
  have a : 0 ≤ μ (g - f) := h.nonneg _ fun η hs _ => (sub_eq_zero.mpr (hfg η hs).symm).ge
  have b : 0 ≤ μ (f - g) := h.nonneg _ fun η hs _ => (sub_eq_zero.mpr (hfg η hs)).ge
  rw [h.lin.map_sub] at a b
  linarith

/-- A particle held at a site outside `W` may be added after stabilizing `W`. -/
lemma stab_addParticle_held (hN : Admissible N) (hx : x ∉ W) (f : Conf V → ℝ) (ζ : Conf V) :
    stab N W f (addParticle ζ x) = stab N W (fun η => f (addParticle η x)) ζ := by
  refine congrFun (eq_stab_of_harmonic hN (harmonic_addParticle (harmonic_stab hN f) x)
    fun η hs => ?_) ζ
  refine stab_of_stable (fun k hk => ?_) f
  rw [addParticle_apply_ne _ (fun c : k = x => hx (c ▸ hk))]
  exact hs k hk

/-! ### F0 -/

theorem tailStart : TailStart.{u} := by
  intro V _ _ N hN R x hx η hη
  refine ⟨⟨fun f g => stab_add hN f g η, fun a f => stab_smul hN a f η⟩, fun g hg => ?_,
    fun i hi g hg => ?_⟩
  · exact stab_nonneg_unslept hN hx hg (hη x (Finset.mem_insert_self x R))
  rw [stab_proj hN hi (Finset.disjoint_empty_right R)]
  cases h : η i with
  | none => exact absurd h (hη i (Finset.mem_insert_of_mem hi))
  | some n =>
    cases n with
    | zero =>
      simp only [proj, h, ite_true]
      refine stab_nonneg_unslept hN (fun c => hx (Finset.mem_of_mem_erase c))
        (fun ζ hs hζ => ?_) (hη x (Finset.mem_insert_self x R))
      split_ifs with c
      · refine hg.nonneg ζ (fun k hk => ?_) hζ
        by_cases e : k = i
        · subst e; rw [c k (Finset.mem_insert_self _ _)]; rfl
        · exact hs k (Finset.mem_erase.mpr ⟨e, hk⟩)
      · exact le_rfl
    | succ n => rw [proj_of_active g (by rw [h]; simp [actives])]

/-! ### F1 -/

theorem tailAdd : TailAdd.{u} := by
  intro V _ _ N hN R x hx μ hμ j hjx
  refine ⟨⟨fun f g => ?_, fun a f => ?_⟩, fun g hg => ?_, fun i hi g hg => ?_⟩
  · have e : (fun ζ => stab N R (f + g) (addParticle ζ j)) =
        (fun ζ => stab N R f (addParticle ζ j)) + fun ζ => stab N R g (addParticle ζ j) :=
      funext fun ζ => stab_add hN f g _
    rw [e, hμ.lin.map_add]
  · have e : (fun ζ => stab N R (a • f) (addParticle ζ j)) =
        a • fun ζ => stab N R f (addParticle ζ j) :=
      funext fun ζ => stab_smul hN a f _
    rw [e, hμ.lin.map_smul]
  · refine hμ.nonneg _ fun ζ _ hζ => stab_nonneg_unslept hN hx hg ?_
    rwa [addParticle_apply_ne _ (Ne.symm hjx)]
  set G := avoid N (R.erase i) (insert i ∅) g with hG
  set g' : Conf V → ℝ := fun η => G (addParticle η j) with hg'
  have hix : i ≠ x := fun c => hx (c ▸ hi)
  have hxe : x ∉ R.erase i := fun c => hx (Finset.mem_of_mem_erase c)
  have hGz : ∀ ζ : Conf V, ζ i ≠ some 0 → G ζ = 0 := fun ζ e =>
    avoid_eq_zero hN g (Finset.mem_insert_self i ∅) (Finset.notMem_erase i R) e
  have harm : HarmonicOn N (R.erase i) g' := harmonic_addParticle (harmonic_avoid hN g) j
  -- the new test is again a tail test
  have test : TailTest R x g' := by
    refine ⟨fun η ζ a => ?_, fun η hs hηx => ?_, fun η _ hηx => ?_⟩
    · have r : ReadsOn (insert x R) G :=
        avoid_readsOn ((Finset.erase_subset i R).trans (Finset.subset_insert x R))
          (by simpa using Or.inr hi) hg.reads
      exact r _ _ (addParticle_agree a j)
    · have hx' : addParticle η j x ≠ none := by rwa [addParticle_apply_ne _ (Ne.symm hjx)]
      refine stab_nonneg_unslept hN hxe (fun ζ hs' hζ => ?_) hx'
      split_ifs with c
      · refine hg.nonneg ζ (fun k hk => ?_) hζ
        by_cases e : k = i
        · subst e; rw [c k (Finset.mem_insert_self _ _)]; rfl
        · exact hs' k (Finset.mem_erase.mpr ⟨e, hk⟩)
      · exact le_rfl
    · have hx' : addParticle η j x ≠ none := by rwa [addParticle_apply_ne _ (Ne.symm hjx)]
      change G (addParticle η j) ≤ G (addParticle (addParticle η x) j)
      rw [addParticle_comm η x j, hG]
      unfold avoid
      rw [stab_addParticle_held hN hxe]
      refine stab_mono_unslept hN hxe (fun ζ hs' hζ => ?_) hx'
      have same : (∀ d ∈ insert i (∅ : Finset V), addParticle ζ x d = some 0) ↔
          (∀ d ∈ insert i (∅ : Finset V), ζ d = some 0) := by
        simp [addParticle_apply_ne _ hix]
      by_cases c : ∀ d ∈ insert i (∅ : Finset V), ζ d = some 0
      · rw [ite_eq_left c, ite_eq_left (same.2 c)]
        refine hg.mono ζ (fun k hk => ?_) hζ
        by_cases e : k = i
        · subst e; rw [c k (Finset.mem_insert_self _ _)]; rfl
        · exact hs' k (Finset.mem_erase.mpr ⟨e, hk⟩)
      · rw [ite_eq_right c, ite_eq_right (mt same.1 c)]
  have key : ∀ ζ, StableOn R ζ →
      stab N R (proj N R ∅ i g) (addParticle ζ j) = proj N R ∅ i g' ζ := by
    intro ζ hs
    rw [stab_proj hN hi (Finset.disjoint_empty_right R)]
    have hst := hs i hi
    by_cases hji : i = j
    · subst hji
      have z : g' = fun _ => 0 := funext fun η => hGz _ (by
        rw [addParticle_apply_self]; exact arrive_ne_empty _)
      have zr : proj N R ∅ i g' ζ = 0 := by
        have a : avoid N (R.erase i) (insert i ∅) g' = fun _ => 0 := funext fun η => by
          unfold avoid
          rw [z]
          simp only [ite_self]
          exact stab_const hN 0 η
        unfold proj
        rw [a]
        simp [sendOut]
      rw [zr, proj_of_active]
      rw [addParticle_apply_self]
      exact actives_arrive_pos _
    have hij : j ≠ i := Ne.symm hji
    have fix : avoid N (R.erase i) (insert i ∅) g' = g' := by
      refine (eq_stab_of_harmonic hN harm fun η _ => ?_).symm
      by_cases c : η i = some 0
      · rw [ite_eq_left]; simpa using c
      · rw [ite_eq_right (by simpa using c)]
        exact hGz _ (by rwa [addParticle_apply_ne _ hji])
    have at' : addParticle ζ j i = ζ i := addParticle_apply_ne _ hji
    cases e : ζ i with
    | some n =>
      have h0 : ζ i = some 0 := by rw [e] at hst ⊢; simpa [actives] using hst
      simp only [proj, at', h0, ite_true, ← hG]
      exact (congrFun fix ζ).symm
    | none =>
      simp only [proj, at', e, reduceCtorEq, ite_false, ite_true, fix, ← hG]
      rw [emptyAt_addParticle_ne _ hij]
      refine congrArg _ ?_
      unfold sendOut
      simp only [hg', addParticle_comm (emptyAt i ζ) j]
  have pos := hμ.proj i hi g' test
  rwa [← hμ.eq_of_stable key] at pos

end ArwMonotonicity
