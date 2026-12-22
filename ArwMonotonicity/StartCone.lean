/-
Activated random walk: the law from a configuration without sleepers lies in the cone
(`StartInCone`), with the general facts on `proj` used in the later pieces.
-/
import ArwMonotonicity.Projection
import ArwMonotonicity.Reads

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R S W D : Finset V}

/-! ### `proj` is linear -/

lemma avoid_sub (hN : Admissible N) (W D : Finset V) (f g : Conf V → ℝ) (η : Conf V) :
    avoid N W D (fun ζ => f ζ - g ζ) η = avoid N W D f η - avoid N W D g η := by
  unfold avoid
  rw [← stab_sub hN]
  exact stab_congr (fun ζ _ => by split <;> simp) η

lemma avoid_add (hN : Admissible N) (W D : Finset V) (f g : Conf V → ℝ) (η : Conf V) :
    avoid N W D (fun ζ => f ζ + g ζ) η = avoid N W D f η + avoid N W D g η := by
  unfold avoid
  rw [← stab_add hN]
  exact stab_congr (fun ζ _ => by split <;> simp) η

lemma avoid_smul (hN : Admissible N) (W D : Finset V) (a : ℝ) (f : Conf V → ℝ) (η : Conf V) :
    avoid N W D (fun ζ => a * f ζ) η = a * avoid N W D f η := by
  unfold avoid
  rw [← stab_smul hN]
  exact stab_congr (fun ζ _ => by split <;> simp) η

lemma sendOut_sub (i : V) (F G : Conf V → ℝ) (ξ : Conf V) :
    sendOut N i (fun ζ => F ζ - G ζ) ξ = sendOut N i F ξ - sendOut N i G ξ := by
  unfold sendOut
  simp only [mul_sub, Finset.sum_sub_distrib]
  ring

lemma sendOut_add (i : V) (F G : Conf V → ℝ) (ξ : Conf V) :
    sendOut N i (fun ζ => F ζ + G ζ) ξ = sendOut N i F ξ + sendOut N i G ξ := by
  unfold sendOut
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma sendOut_smul (i : V) (a : ℝ) (F : Conf V → ℝ) (ξ : Conf V) :
    sendOut N i (fun ζ => a * F ζ) ξ = a * sendOut N i F ξ := by
  unfold sendOut
  simp only [mul_left_comm _ a, ← Finset.mul_sum]
  ring

lemma proj_sub (hN : Admissible N) (i : V) (f g : Conf V → ℝ) :
    proj N R D i (fun ζ => f ζ - g ζ) = fun η => proj N R D i f η - proj N R D i g η := by
  funext η
  have e : avoid N (R.erase i) (insert i D) (fun ζ => f ζ - g ζ) = fun ζ =>
      avoid N (R.erase i) (insert i D) f ζ - avoid N (R.erase i) (insert i D) g ζ :=
    funext (avoid_sub hN _ _ f g)
  unfold proj
  split_ifs
  · rw [e]
  · rw [e, sendOut_sub]; ring
  · ring

lemma proj_add (hN : Admissible N) (i : V) (f g : Conf V → ℝ) :
    proj N R D i (fun ζ => f ζ + g ζ) = fun η => proj N R D i f η + proj N R D i g η := by
  funext η
  have e : avoid N (R.erase i) (insert i D) (fun ζ => f ζ + g ζ) = fun ζ =>
      avoid N (R.erase i) (insert i D) f ζ + avoid N (R.erase i) (insert i D) g ζ :=
    funext (avoid_add hN _ _ f g)
  unfold proj
  split_ifs
  · rw [e]
  · rw [e, sendOut_add]; ring
  · ring

lemma proj_smul (hN : Admissible N) (i : V) (a : ℝ) (f : Conf V → ℝ) :
    proj N R D i (fun ζ => a * f ζ) = fun η => a * proj N R D i f η := by
  funext η
  have e : avoid N (R.erase i) (insert i D) (fun ζ => a * f ζ) = fun ζ =>
      a * avoid N (R.erase i) (insert i D) f ζ := funext (avoid_smul hN _ _ a f)
  unfold proj
  split_ifs
  · rw [e]
  · rw [e, sendOut_smul]; ring
  · ring

/-! ### Which sites `proj` reads -/

lemma addParticle_agree {η ζ : Conf V} (h : ∀ k ∈ S, η k = ζ k) (j : V) :
    ∀ k ∈ S, addParticle η j k = addParticle ζ j k :=
  update_agree h j fun hj => by rw [h j hj]

lemma avoid_readsOn (hRS : R ⊆ S) (hD : D ⊆ S) {g : Conf V → ℝ} (hg : ReadsOn S g) :
    ReadsOn S (avoid N R D g) := by
  refine stab_readsOn hRS fun η ζ h => ?_
  have e : (∀ d ∈ D, η d = some 0) ↔ (∀ d ∈ D, ζ d = some 0) :=
    forall₂_congr fun d hd => by rw [h d (hD hd)]
  by_cases c : ∀ d ∈ D, η d = some 0
  · rw [ite_eq_left c, ite_eq_left (e.1 c), hg η ζ h]
  · rw [ite_eq_right c, ite_eq_right (mt e.2 c)]

lemma sendOut_readsOn {F : Conf V → ℝ} (hF : ReadsOn S F) (i : V) : ReadsOn S (sendOut N i F) := by
  intro η ζ h
  unfold sendOut
  rw [hF η ζ h, Finset.sum_congr rfl fun j _ => by
    rw [hF (addParticle η j) (addParticle ζ j) (addParticle_agree h j)]]

lemma proj_readsOn (hRS : R ⊆ S) (hD : D ⊆ S) {i : V} (hi : i ∈ S) {g : Conf V → ℝ}
    (hg : ReadsOn S g) : ReadsOn S (proj N R D i g) := by
  intro η ζ h
  have hA : ReadsOn S (avoid N (R.erase i) (insert i D) g) :=
    avoid_readsOn ((Finset.erase_subset i R).trans hRS) (Finset.insert_subset hi hD) hg
  have he : ∀ k ∈ S, emptyAt i η k = emptyAt i ζ k := update_agree h i fun _ => rfl
  unfold proj
  rw [h i hi, hA η ζ h, sendOut_readsOn hA i _ _ he]

/-! ### `proj` and stabilization -/

lemma stab_proj (hN : Admissible N) {i : V} (hi : i ∈ R) (hD : Disjoint R D) (g : Conf V → ℝ) :
    stab N R (proj N R D i g) = proj N R D i g :=
  (eq_stab_of_harmonic hN (projHarmonic V N hN R D i hi hD g) fun _ _ => rfl).symm

lemma proj_of_active {i : V} (g : Conf V → ℝ) {ζ : Conf V} (h : 0 < actives (ζ i)) :
    proj N R D i g ζ = 0 := by
  have h0 : ζ i ≠ some 0 := fun e => by simp [e, actives] at h
  have h1 : ζ i ≠ none := fun e => by simp [e, actives] at h
  simp only [proj, ite_eq_right h0, ite_eq_right h1]

/-! ### Stabilizing while a held site has no sleeper -/

lemma stab_mono_unslept (hN : Admissible N) {x : V} (hx : x ∉ W) {f g : Conf V → ℝ}
    (h : ∀ ζ, StableOn W ζ → ζ x ≠ none → f ζ ≤ g ζ) {η : Conf V} (hη : η x ≠ none) :
    stab N W f η ≤ stab N W g η := by
  have e : ∀ F : Conf V → ℝ, stab N W F η = stab N W (fun ζ => if ζ x ≠ none then F ζ else 0) η :=
    fun F => stab_congr_on (fun ζ => ζ x ≠ none)
      (fun ζ hζ k hk _ m => move_ne_sleeper m (fun c : x = k => hx (c ▸ hk)) hζ)
      (fun ζ hζ _ => by rw [ite_eq_left hζ]) hη
  rw [e f, e g]
  refine stab_mono hN (fun ζ hs => ?_) η
  by_cases c : ζ x ≠ none
  · rw [ite_eq_left c, ite_eq_left c]; exact h ζ hs c
  · rw [ite_eq_right c, ite_eq_right c]

lemma stab_nonneg_unslept (hN : Admissible N) {x : V} (hx : x ∉ W) {f : Conf V → ℝ}
    (h : ∀ ζ, StableOn W ζ → ζ x ≠ none → 0 ≤ f ζ) {η : Conf V} (hη : η x ≠ none) :
    0 ≤ stab N W f η := by
  have := stab_mono_unslept hN hx (f := fun _ => 0) (g := f) h hη
  rwa [stab_const hN] at this

/-! ### E0 -/

theorem startInCone : StartInCone.{u} := by
  intro V _ _ N hN R η hη
  refine ⟨⟨fun f g => stab_add hN f g η, fun a f => stab_smul hN a f η⟩, fun g hg => ?_,
    fun i hi g _ hg => ?_⟩
  · exact stab_nonneg hN hg η
  rw [stab_proj hN hi (Finset.disjoint_empty_right R)]
  cases h : η i with
  | none => exact absurd h (hη i hi)
  | some n =>
    cases n with
    | zero =>
      simp only [proj, h, ite_true]
      refine stab_nonneg hN (fun ζ hs => ?_) η
      split_ifs with c
      · refine hg ζ fun k hk => ?_
        by_cases e : k = i
        · subst e; rw [c k (Finset.mem_insert_self _ _)]; rfl
        · exact hs k (Finset.mem_erase.mpr ⟨e, hk⟩)
      · exact le_rfl
    | succ n => rw [proj_of_active g (by rw [h]; simp [actives])]

end ArwMonotonicity
