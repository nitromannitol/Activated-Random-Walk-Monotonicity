/-
Linearity of `stab`, and the sampling assertion `WiredSampling`.

The sampling assertion is proved with a harmonic function which takes the same value at every
state with an active particle on every site (`eq_of_allOccupied`).

Credit: N. Forien (changing the instructions at a vertex from infinity backwards) and, for an
earlier form of the positivity argument, Proposition 7.5 of a collection of AI-generated results
from the research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.Abelian

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {W : Finset V}

/-! ### `stab` is linear and monotone -/

lemma onStable_add (f g : Conf V → ℝ) :
    onStable W (fun ζ => f ζ + g ζ) = fun ζ => onStable W f ζ + onStable W g ζ := by
  funext ζ; unfold onStable; split <;> simp

lemma onStable_smul (a : ℝ) (f : Conf V → ℝ) :
    onStable W (fun ζ => a * f ζ) = fun ζ => a * onStable W f ζ := by
  funext ζ; unfold onStable; split <;> simp

lemma stab_add (hN : Admissible N) (f g : Conf V → ℝ) (η : Conf V) :
    stab N W (fun ζ => f ζ + g ζ) η = stab N W f η + stab N W g η := by
  refine tendsto_nhds_unique (tendsto_stab hN _ η) ?_
  simp only [onStable_add, iterate_ostep_add]
  exact (tendsto_stab hN f η).add (tendsto_stab hN g η)

lemma stab_smul (hN : Admissible N) (a : ℝ) (f : Conf V → ℝ) (η : Conf V) :
    stab N W (fun ζ => a * f ζ) η = a * stab N W f η := by
  refine tendsto_nhds_unique (tendsto_stab hN _ η) ?_
  simp only [onStable_smul, iterate_ostep_smul]
  exact (tendsto_stab hN f η).const_mul a

lemma stab_sub (hN : Admissible N) (f g : Conf V → ℝ) (η : Conf V) :
    stab N W (fun ζ => f ζ - g ζ) η = stab N W f η - stab N W g η := by
  have e : (fun ζ => f ζ - g ζ) = fun ζ => f ζ + (-1) * g ζ := funext fun ζ => by ring
  rw [e, stab_add hN, stab_smul hN]; ring

lemma stab_const (hN : Admissible N) (c : ℝ) (η : Conf V) : stab N W (fun _ => c) η = c := by
  have h := stab_smul (W := W) hN c (fun _ => 1) η
  simp only [mul_one] at h
  rw [h, stab_one hN, mul_one]

lemma stab_sum (hN : Admissible N) {ι : Type*} (s : Finset ι) (f : ι → Conf V → ℝ) (η : Conf V) :
    stab N W (fun ζ => ∑ a ∈ s, f a ζ) η = ∑ a ∈ s, stab N W (f a) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [stab_const hN]
  | insert a s ha ih => simp only [Finset.sum_insert ha, stab_add hN, ih]

/-- Only the values on stable states count. -/
lemma stab_congr_on (I : Conf V → Prop)
    (hI : ∀ ζ, I ζ → ∀ i ∈ W, 0 < actives (ζ i) → ∀ m : Move V, I (move i m ζ))
    {f g : Conf V → ℝ} (h : ∀ ζ, I ζ → StableOn W ζ → f ζ = g ζ) {η : Conf V} (hη : I η) :
    stab N W f η = stab N W g η := by
  have key : ∀ n, ∀ ζ, I ζ →
      (ostep N W)^[n] (onStable W f) ζ = (ostep N W)^[n] (onStable W g) ζ := by
    intro n
    induction n with
    | zero =>
      intro ζ hζ
      change onStable W f ζ = onStable W g ζ
      unfold onStable
      split
      next hs => exact h ζ hζ hs
      next => rfl
    | succ n ih =>
      intro ζ hζ
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      by_cases hs : StableOn W ζ
      · rw [ostep_of_stable hs, ostep_of_stable hs, ih ζ hζ]
      obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) hs
      rw [e, e]
      exact topple_congr_move fun m => ih _ (hI ζ hζ c hc hca m)
  unfold stab
  simp only [key _ η hη]

lemma stab_congr {f g : Conf V → ℝ} (h : ∀ ζ, StableOn W ζ → f ζ = g ζ) (η : Conf V) :
    stab N W f η = stab N W g η :=
  stab_congr_on (fun _ => True) (fun _ _ _ _ _ _ => trivial) (fun ζ _ => h ζ) trivial

lemma stab_nonneg (hN : Admissible N) {f : Conf V → ℝ} (h : ∀ ζ, StableOn W ζ → 0 ≤ f ζ)
    (η : Conf V) : 0 ≤ stab N W f η := by
  refine ge_of_tendsto' (tendsto_stab hN f η) fun n => ?_
  have := iterate_ostep_mono_on (W := W) hN (m := mass η) (f := fun _ => 0) (g := onStable W f)
    (fun ζ _ => by
      unfold onStable
      split
      next hs => exact h ζ hs
      next => exact le_rfl) n η le_rfl
  rwa [iterate_ostep_const] at this

lemma stab_mono (hN : Admissible N) {f g : Conf V → ℝ} (h : ∀ ζ, StableOn W ζ → f ζ ≤ g ζ)
    (η : Conf V) : stab N W f η ≤ stab N W g η := by
  have := stab_nonneg (W := W) hN (f := fun ζ => g ζ - f ζ)
    (fun ζ hs => sub_nonneg.mpr (h ζ hs)) η
  rw [stab_sub hN] at this
  linarith

/-! ### Stable states and their patterns -/

lemma ofPattern_pattern {η : Conf V} (h : Stable η) : ofPattern (pattern η) = η := by
  funext i
  have := h i
  cases hi : η i with
  | none => simp [ofPattern, pattern, hi]
  | some k =>
    rw [hi] at this
    simp only [actives, Option.getD_some] at this
    simp [ofPattern, pattern, hi, this]

/-- The indicator of the pattern `x`. -/
noncomputable def atPat (x : V → Bool) (ζ : Conf V) : ℝ := if pattern ζ = x then 1 else 0

lemma sum_atPat (ζ : Conf V) (c : (V → Bool) → ℝ) : ∑ x, c x * atPat x ζ = c (pattern ζ) := by
  simp [atPat]

lemma lawFrom_eq_stab' (hN : Admissible N) (η : Conf V) (x : V → Bool) :
    lawFrom N η x = stab N Finset.univ (atPat x) η := lawFrom_eq_stab hN η x

/-- A function of the pattern, stabilized: the mean against `lawFrom`. -/
lemma stab_pattern (hN : Admissible N) (c : (V → Bool) → ℝ) (η : Conf V) :
    stab N Finset.univ (fun ζ => c (pattern ζ)) η = ∑ x, c x * lawFrom N η x := by
  have e : (fun ζ : Conf V => c (pattern ζ)) = fun ζ => ∑ x, c x * atPat x ζ :=
    funext fun ζ => (sum_atPat ζ c).symm
  rw [e, stab_sum hN]
  exact Finset.sum_congr rfl fun x _ => by rw [stab_smul hN, lawFrom_eq_stab' hN]

/-- Chapman-Kolmogorov: stabilize, then continue from the stable state reached. -/
lemma sum_lawFrom_mul (hN : Admissible N) (G : Conf V → ℝ) (η : Conf V) :
    ∑ z, lawFrom N η z * G (ofPattern z) = stab N Finset.univ G η := by
  have h : stab N Finset.univ G η = stab N Finset.univ (fun ζ => G (ofPattern (pattern ζ))) η :=
    stab_congr (fun ζ hs => by
      rw [ofPattern_pattern ((stable_iff_stableOn ζ).mpr hs)]) η
  rw [h, stab_pattern hN (fun z => G (ofPattern z))]
  exact Finset.sum_congr rfl fun z _ => mul_comm _ _

/-! ### The addition operators -/

lemma addAt_eq (i : V) (μ : (V → Bool) → ℝ) (y : V → Bool) :
    addAt N i μ y = ∑ x, μ x * lawFrom N (addParticle (ofPattern x) i) y := rfl

/-- Adding one particle to the law of `η` (held input). -/
lemma sum_lawFrom_add (hN : Admissible N) (η : Conf V) (i : V) (y : V → Bool) :
    ∑ z, lawFrom N η z * lawFrom N (addParticle (ofPattern z) i) y =
      lawFrom N (addParticle η i) y := by
  rw [sum_lawFrom_mul hN (fun ζ => lawFrom N (addParticle ζ i) y)]
  have e : (fun ζ => lawFrom N (addParticle ζ i) y) =
      fun ζ => stab N Finset.univ (atPat y) (addParticle ζ i) :=
    funext fun ζ => lawFrom_eq_stab' hN _ _
  rw [e, lawFrom_eq_stab' hN]
  exact (heldInput V N hN Finset.univ i (atPat y) η).symm

/-- Add one particle at each site of the list, without stabilizing. -/
def addList (L : List V) (η : Conf V) : Conf V := L.foldr (fun i ζ => addParticle ζ i) η

lemma foldr_addAt (hN : Admissible N) (L : List V) (μ : (V → Bool) → ℝ) (hμ : ∑ x, μ x = 1)
    (hL : L ≠ []) (y : V → Bool) :
    L.foldr (addAt N) μ y = ∑ x, μ x * lawFrom N (addList L (ofPattern x)) y := by
  induction L generalizing y with
  | nil => exact absurd rfl hL
  | cons a L ih =>
    change addAt N a (L.foldr (addAt N) μ) y = _
    rw [addAt_eq]
    by_cases h : L = []
    · subst h; rfl
    simp only [ih h, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum, sum_lawFrom_add hN]
    rfl

lemma active_addParticle_self (η : Conf V) (i : V) : 0 < actives (addParticle η i i) := by
  unfold addParticle
  rw [Function.update_self]
  exact actives_arrive_pos _

lemma active_addParticle {η : Conf V} {j : V} (h : 0 < actives (η j)) (i : V) :
    0 < actives (addParticle η i j) := by
  by_cases hj : j = i
  · subst hj; exact active_addParticle_self _ _
  · unfold addParticle; rwa [Function.update_of_ne hj]

lemma active_addList (L : List V) (η : Conf V) {j : V} (hj : j ∈ L) :
    0 < actives (addList L η j) := by
  induction L with
  | nil => exact absurd hj List.not_mem_nil
  | cons a L ih =>
    change 0 < actives (addParticle (addList L η) a j)
    rcases List.mem_cons.mp hj with rfl | h
    · exact active_addParticle_self _ _
    · exact active_addParticle (ih h) _

lemma lawFrom_allOccupied (hN : Admissible N) {η : Conf V} (h : ∀ i, 0 < actives (η i))
    (y : V → Bool) : lawFrom N η y = law N (fun _ => 1) y := by
  unfold law
  rw [lawFrom_eq_stab' hN, lawFrom_eq_stab' hN]
  exact eq_of_allOccupied hN (harmonic_stab hN _) η h

/-- The sampling assertion. -/
theorem wiredSampling : WiredSampling.{u} := by
  intro V _ _ N hN
  constructor
  · intro i
    funext y
    rw [addAt_eq]
    unfold law
    rw [sum_lawFrom_add hN]
    exact lawFrom_allOccupied hN
      (fun j => active_addParticle (by simp [actives]) i) y
  · intro μ _hμ0 hμ
    funext y
    by_cases hL : (Finset.univ : Finset V).toList = []
    · have : IsEmpty V := by
        rw [Finset.toList_eq_nil, Finset.univ_eq_empty_iff] at hL
        exact hL
      rw [hL, List.foldr_nil]
      have h1 := (lawIsProbability V N hN (fun _ => 1)).2
      rw [Fintype.sum_subsingleton _ y] at h1 hμ
      rw [hμ, h1]
    rw [foldr_addAt hN _ μ hμ hL]
    have : ∀ x : V → Bool, lawFrom N (addList (Finset.univ : Finset V).toList (ofPattern x)) y =
        law N (fun _ => 1) y := fun x =>
      lawFrom_allOccupied hN
        (fun j => active_addList _ _ (Finset.mem_toList.mpr (Finset.mem_univ j))) y
    simp only [this]
    rw [← Finset.sum_mul, hμ, one_mul]

end ArwMonotonicity
