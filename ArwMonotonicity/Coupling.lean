/-
Two pieces of G, for any `U` and a site `x` outside it.
  (G1) `modified_succ_sub_before`: what the `(k+1)`st instruction at `x` changes.
  (G2) `tendsto_modified_stab`: the modified experiments converge to the unmodified one.

`modified N x U k` uses the first `k` instructions at `x` and then only jumps to the sink.

Credit: N. Forien (changing the instructions at a vertex from infinity backwards) and, for an
earlier form of the positivity argument, Proposition 7.5 of a collection of AI-generated results
from the research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.Sampling

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {W U : Finset V} {x : V}

/-- Some sites may be stabilized first. -/
lemma stab_stab_of_subset (hN : Admissible N) (h : U ⊆ W) (f : Conf V → ℝ) :
    stab N W f = stab N U (stab N W f) :=
  eq_stab_of_harmonic hN (fun ζ i hi ha => harmonic_stab hN f ζ i (h hi) ha) (fun _ _ => rfl)

lemma topple_sub (i : V) (f g : Conf V → ℝ) (η : Conf V) :
    topple N i (fun ζ => f ζ - g ζ) η = topple N i f η - topple N i g η := by
  have e : (fun ζ => f ζ - g ζ) = fun ζ => f ζ + (-1) * g ζ := funext fun ζ => by ring
  rw [e, topple_add, topple_smul]; ring

/-! ### Comparisons that use only states with at most `m` particles -/

lemma stab_mono_mass (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → StableOn U ζ → f ζ ≤ g ζ) {η : Conf V} (hη : mass η ≤ m) :
    stab N U f η ≤ stab N U g η := by
  refine le_of_tendsto_of_tendsto' (tendsto_stab hN f η) (tendsto_stab hN g η) fun n => ?_
  refine iterate_ostep_mono_on hN (m := m) (fun ζ hζ => ?_) n η hη
  unfold onStable
  split
  next hs => exact h ζ hζ hs
  next => exact le_rfl

lemma abs_stab_le_mass (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → StableOn U ζ → |f ζ| ≤ g ζ) {η : Conf V} (hη : mass η ≤ m) :
    |stab N U f η| ≤ stab N U g η := by
  rw [abs_le]
  constructor
  · have := stab_mono_mass (U := U) hN (f := fun ζ => (-1) * g ζ) (g := f)
      (fun ζ hζ hs => by have := (abs_le.mp (h ζ hζ hs)).1; linarith) hη
    rw [stab_smul hN] at this
    linarith
  · exact stab_mono_mass hN (fun ζ hζ hs => (abs_le.mp (h ζ hζ hs)).2) hη

lemma mass_emptyAt_le (x : V) (η : Conf V) : mass (emptyAt x η) ≤ mass η := by
  refine Finset.sum_le_sum fun i _ => ?_
  unfold emptyAt
  by_cases h : i = x
  · subst h
    rw [Function.update_self]
    exact Nat.zero_le _
  · rw [Function.update_of_ne h]

/-! ### G1 -/

lemma modified_succ_sub_before (hN : Admissible N) (k : ℕ) (f : Conf V → ℝ) (η : Conf V) :
    modified N x U (k + 1) f η - modified N x U k f η =
      before N x U k (fun ζ => topple N x (modified N x U 0 f) ζ - f (emptyAt x ζ)) η := by
  induction k generalizing η with
  | zero =>
    change stab N U _ η - stab N U _ η = stab N U _ η
    rw [← stab_sub hN]
    refine stab_congr (fun ζ _ => ?_) η
    by_cases ha : 0 < actives (ζ x)
    · simp only [ite_eq_left ha]
    · simp only [ite_eq_right ha, sub_self]
  | succ k ih =>
    change stab N U _ η - stab N U _ η = stab N U _ η
    rw [← stab_sub hN]
    refine stab_congr (fun ζ _ => ?_) η
    by_cases ha : 0 < actives (ζ x)
    · simp only [ite_eq_left ha]
      rw [← topple_sub]
      exact congrArg (fun g => topple N x g ζ) (funext ih)
    · simp only [ite_eq_right ha, sub_self]

/-! ### G2 -/

lemma reachX_one (ζ : Conf V) :
    reachX N x U 1 ζ = stab N U (fun θ => if 0 < actives (θ x) then 1 else 0) ζ := by
  change stab N U (fun θ => if 0 < actives (θ x) then topple N x (fun _ => 1) θ else 0) ζ = _
  exact stab_congr (fun θ _ => by rw [topple_const]) ζ

lemma tendsto_modified_stab (hN : Admissible N) (hx : x ∉ U) (f : Conf V → ℝ) (η : Conf V) :
    Tendsto (fun k => modified N x U k f η) atTop (𝓝 (stab N (insert x U) f η)) := by
  set W := insert x U with hW
  have hxW : x ∈ W := Finset.mem_insert_self _ _
  have hUW : U ⊆ W := Finset.subset_insert _ _
  have hWU : W.erase x = U := Finset.erase_insert hx
  set m := mass η with hm
  obtain ⟨M, M0, hM⟩ := exists_bound f m
  have stable_W : ∀ ζ : Conf V, StableOn U ζ → ¬0 < actives (ζ x) → StableOn W ζ := by
    intro ζ hs ha i hi
    rcases Finset.mem_insert.mp hi with rfl | h
    · omega
    · exact hs i h
  have Hb : ∀ ζ : Conf V, mass ζ ≤ m → |stab N W f ζ| ≤ M := by
    intro ζ hζ
    have := abs_stab_le_mass (U := W) hN (f := f) (g := fun _ => M) (fun θ hθ _ => hM θ hθ) hζ
    rwa [stab_const hN] at this
  have key : ∀ k (ζ : Conf V), mass ζ ≤ m →
      |stab N W f ζ - modified N x U k f ζ| ≤ 2 * M * reachX N x U (k + 1) ζ := by
    intro k
    induction k with
    | zero =>
      intro ζ hζ
      rw [congrFun (stab_stab_of_subset hN hUW f) ζ, reachX_one, ← stab_smul hN]
      change |_ - stab N U _ ζ| ≤ _
      rw [← stab_sub hN]
      refine abs_stab_le_mass hN (fun θ hθ hs => ?_) hζ
      by_cases ha : 0 < actives (θ x)
      · simp only [ite_eq_left ha]
        have h1 := abs_sub (stab N W f θ) (f (emptyAt x θ))
        have h2 := Hb θ hθ
        have h3 := hM _ ((mass_emptyAt_le x θ).trans hθ)
        linarith
      · simp only [ite_eq_right ha]
        rw [mul_zero, stab_of_stable (stable_W θ hs ha), sub_self, abs_zero]
    | succ k ih =>
      intro ζ hζ
      rw [congrFun (stab_stab_of_subset hN hUW f) ζ]
      change |_ - stab N U _ ζ| ≤ 2 * M * stab N U _ ζ
      rw [← stab_sub hN, ← stab_smul hN]
      refine abs_stab_le_mass hN (fun θ hθ hs => ?_) hζ
      by_cases ha : 0 < actives (θ x)
      · simp only [ite_eq_left ha]
        rw [← harmonic_stab hN f θ x hxW ha, ← topple_sub, ← topple_smul, abs_le]
        have low : ∀ mv : Move V, mass (move x mv θ) ≤ m :=
          fun mv => (mass_move_le ha mv).trans hθ
        have up : ∀ mv : Move V, |stab N W f (move x mv θ) - modified N x U k f (move x mv θ)| ≤
            2 * M * reachX N x U (k + 1) (move x mv θ) := fun mv => ih _ (low mv)
        constructor
        · have := topple_mono_of hN x (η := θ)
            (f := fun ξ => (-1) * (2 * M * reachX N x U (k + 1) ξ))
            (g := fun ξ => stab N W f ξ - modified N x U k f ξ)
            (by have h := (abs_le.mp (up none)).1
                change _ ≤ _ at h ⊢
                simp only [move] at h
                linarith)
            (fun j => by
              have h := (abs_le.mp (up (some (some j)))).1
              simp only [move] at h
              linarith)
            (by have h := (abs_le.mp (up (some none))).1
                simp only [move] at h
                linarith)
          rw [topple_smul] at this
          linarith
        · exact topple_mono_of hN x (η := θ) (by have h := (abs_le.mp (up none)).2
                                                 simpa only [move] using h)
            (fun j => by
              have h := (abs_le.mp (up (some (some j)))).2
              simpa only [move] using h)
            (by have h := (abs_le.mp (up (some none))).2
                simpa only [move] using h)
      · simp only [ite_eq_right ha]
        rw [mul_zero, stab_of_stable (stable_W θ hs ha), sub_self, abs_zero]
  have lim := ((tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_reachX hN W x hxW η)).const_mul (2 * M)
  rw [mul_zero, hWU] at lim
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (fun _ => norm_nonneg _) (fun k => ?_) lim)
  rw [Real.norm_eq_abs, abs_sub_comm]
  exact key k η le_rfl

end ArwMonotonicity
