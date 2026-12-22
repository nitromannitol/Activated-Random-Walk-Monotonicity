/-
Activated random walk: monotonicity in input and domain, and the infinite-volume limit.

Piece A: the finite chain is absorbed with probability one, and `law` is a probability law.

Credit: N. Forien (changing the instructions at a vertex from infinity backwards) and, for an
earlier form of the positivity argument, Proposition 7.5 of a collection of AI-generated results
from the research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.Statements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### One instruction -/

/-- The probability that the next instruction at `i` is a sleep attempt. -/
noncomputable def sleepProb (N : Data V) (i : V) : ℝ := N.lam i / (1 + N.lam i)

/-- Use one instruction at `i`, acting on functions of the state. -/
noncomputable def topple (N : Data V) (i : V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  sleepProb N i * f (attempt η i) + (1 - sleepProb N i) *
    (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i))

variable {N : Data V}

lemma sleepProb_pos (hN : Admissible N) (i : V) : 0 < sleepProb N i := by
  have := hN.lam_pos i
  unfold sleepProb
  positivity

lemma sleepProb_lt_one (hN : Admissible N) (i : V) : sleepProb N i < 1 := by
  have := hN.lam_pos i
  unfold sleepProb
  rw [div_lt_one (by positivity)]
  linarith

lemma sink_nonneg (hN : Admissible N) (i : V) : 0 ≤ 1 - ∑ j, N.P i j :=
  sub_nonneg.mpr (hN.row_le_one i)

/-- `topple` only looks at `f` on the three kinds of successor states. -/
lemma topple_mono_of (hN : Admissible N) (i : V) {f g : Conf V → ℝ} {η : Conf V}
    (ha : f (attempt η i) ≤ g (attempt η i))
    (hj : ∀ j, f (jump η i j) ≤ g (jump η i j))
    (hl : f (leave η i) ≤ g (leave η i)) : topple N i f η ≤ topple N i g η := by
  have h1 := (sleepProb_pos hN i).le
  have h2 : 0 ≤ 1 - sleepProb N i := sub_nonneg.mpr (sleepProb_lt_one hN i).le
  have h3 := sink_nonneg hN i
  unfold topple
  refine add_le_add (mul_le_mul_of_nonneg_left ha h1) (mul_le_mul_of_nonneg_left ?_ h2)
  refine add_le_add (Finset.sum_le_sum fun j _ => ?_) (mul_le_mul_of_nonneg_left hl h3)
  exact mul_le_mul_of_nonneg_left (hj j) (hN.nonneg i j)

lemma topple_mono (hN : Admissible N) (i : V) {f g : Conf V → ℝ} (h : ∀ ζ, f ζ ≤ g ζ)
    (η : Conf V) : topple N i f η ≤ topple N i g η :=
  topple_mono_of hN i (h _) (fun _ => h _) (h _)

lemma topple_const (i : V) (c : ℝ) (η : Conf V) : topple N i (fun _ => c) η = c := by
  unfold topple
  rw [← Finset.sum_mul]
  ring

lemma topple_add (i : V) (f g : Conf V → ℝ) (η : Conf V) :
    topple N i (fun ζ => f ζ + g ζ) η = topple N i f η + topple N i g η := by
  unfold topple
  simp only [mul_add, Finset.sum_add_distrib]
  ring

lemma topple_smul (i : V) (c : ℝ) (f : Conf V → ℝ) (η : Conf V) :
    topple N i (fun ζ => c * f ζ) η = c * topple N i f η := by
  unfold topple
  have : ∑ j, N.P i j * (c * f (jump η i j)) = c * ∑ j, N.P i j * f (jump η i j) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [this]
  ring

/-! ### One step of the jump chain -/

/-- The probability that the particle which rings next is at `i`. -/
noncomputable def ringProb (N : Data V) (η : Conf V) (i : V) : ℝ :=
  rate N η i / ∑ k, rate N η k

lemma step_of_stable {η : Conf V} (h : Stable η) (f : Conf V → ℝ) : step N f η = f η := by
  simp [step, h]

lemma step_of_unstable {η : Conf V} (h : ¬ Stable η) (f : Conf V → ℝ) :
    step N f η = ∑ i, ringProb N η i * topple N i f η := by
  simp only [step, ite_eq_right h, ringProb, topple, sleepProb]

lemma rate_nonneg (hN : Admissible N) (η : Conf V) (i : V) : 0 ≤ rate N η i := by
  have := (hN.lam_pos i).le
  unfold rate
  positivity

lemma rate_pos (hN : Admissible N) {η : Conf V} {i : V} (hi : 0 < actives (η i)) :
    0 < rate N η i := by
  have := hN.lam_pos i
  have : (0 : ℝ) < actives (η i) := by exact_mod_cast hi
  unfold rate
  positivity

lemma exists_active {η : Conf V} (h : ¬ Stable η) : ∃ i, 0 < actives (η i) := by
  unfold Stable at h
  push Not at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, Nat.pos_of_ne_zero hi⟩

lemma sum_rate_pos (hN : Admissible N) {η : Conf V} (h : ¬ Stable η) :
    0 < ∑ k, rate N η k := by
  obtain ⟨i, hi⟩ := exists_active h
  exact Finset.sum_pos' (fun k _ => rate_nonneg hN η k) ⟨i, Finset.mem_univ _, rate_pos hN hi⟩

lemma ringProb_nonneg (hN : Admissible N) (η : Conf V) (i : V) : 0 ≤ ringProb N η i :=
  div_nonneg (rate_nonneg hN η i) (Finset.sum_nonneg fun k _ => rate_nonneg hN η k)

lemma ringProb_pos (hN : Admissible N) {η : Conf V} (h : ¬ Stable η) {i : V}
    (hi : 0 < actives (η i)) : 0 < ringProb N η i :=
  div_pos (rate_pos hN hi) (sum_rate_pos hN h)

lemma sum_ringProb (hN : Admissible N) {η : Conf V} (h : ¬ Stable η) :
    ∑ i, ringProb N η i = 1 := by
  unfold ringProb
  rw [← Finset.sum_div, div_self (sum_rate_pos hN h).ne']

lemma ringProb_eq_zero {η : Conf V} {i : V} (hi : actives (η i) = 0) : ringProb N η i = 0 := by
  simp [ringProb, rate, hi]

/-! ### States of bounded mass -/

/-- Number of particles at a vertex. -/
def count : Option ℕ → ℕ
  | none => 1
  | some k => k

/-- Number of particles in the network. -/
def mass (η : Conf V) : ℕ := ∑ i, count (η i)

lemma count_arrive (o : Option ℕ) : count (arrive o) = count o + 1 ∨ o = none ∧
    count (arrive o) = count o + 1 := by
  cases o <;> simp [arrive, count]

lemma count_arrive' (o : Option ℕ) : count (arrive o) = count o + 1 := by
  cases o <;> simp [arrive, count]

lemma count_sleepTry (o : Option ℕ) : count (sleepTry o) = count o := by
  unfold sleepTry
  split <;> simp [count]

lemma mass_update (η : Conf V) (i : V) (o : Option ℕ) :
    mass (Function.update η i o) + count (η i) = mass η + count o := by
  unfold mass
  have h : ∀ k, count (Function.update η i o k) = Function.update (fun k => count (η k)) i (count o) k :=
    fun k => by rw [Function.update_apply, Function.update_apply]; split <;> rfl
  simp only [h]
  rw [Finset.sum_update_of_mem (Finset.mem_univ i),
    ← Finset.sum_erase_add _ _ (Finset.mem_univ i), Finset.sdiff_singleton_eq_erase]
  ring

lemma mass_attempt (η : Conf V) (i : V) : mass (attempt η i) = mass η := by
  have h := mass_update η i (sleepTry (η i))
  rw [count_sleepTry] at h
  exact Nat.add_right_cancel h

lemma mass_leave {η : Conf V} {i : V} (hi : 0 < actives (η i)) :
    mass (leave η i) + 1 = mass η := by
  have h := mass_update η i (some (actives (η i) - 1))
  unfold leave
  cases hη : η i with
  | none => simp [actives, hη] at hi
  | some k =>
    rw [hη] at h hi
    simp only [actives, Option.getD_some, count] at h hi ⊢
    omega

lemma mass_jump {η : Conf V} {i : V} (hi : 0 < actives (η i)) (j : V) :
    mass (jump η i j) = mass η := by
  have h := mass_update (leave η i) j (arrive (leave η i j))
  rw [count_arrive'] at h
  have h' := mass_leave hi
  unfold jump
  omega

/-- There are finitely many states with at most `m` particles. -/
lemma finite_mass_le (m : ℕ) : Set.Finite {η : Conf V | mass η ≤ m} := by
  have hfin : Set.Finite (insert none (some '' Set.Iic m) : Set (Option ℕ)) :=
    ((Set.finite_Iic m).image _).insert _
  refine (Set.Finite.pi fun _ : V => hfin).subset fun η hη i _ => ?_
  have hle : count (η i) ≤ m :=
    le_trans (Finset.single_le_sum (f := fun k => count (η k)) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ i)) hη
  cases h : η i with
  | none => exact Set.mem_insert _ _
  | some k =>
    rw [h] at hle
    exact Set.mem_insert_of_mem _ ⟨k, hle, rfl⟩

/-! ### Iterates of one step -/

lemma step_mono_on (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) {η : Conf V} (hη : mass η ≤ m) :
    step N f η ≤ step N g η := by
  by_cases hs : Stable η
  · rw [step_of_stable hs, step_of_stable hs]; exact h η hη
  rw [step_of_unstable hs, step_of_unstable hs]
  refine Finset.sum_le_sum fun i _ => ?_
  rcases Nat.eq_zero_or_pos (actives (η i)) with hi | hi
  · simp [ringProb_eq_zero hi]
  refine mul_le_mul_of_nonneg_left (topple_mono_of hN i ?_ (fun j => ?_) ?_) (ringProb_nonneg hN η i)
  · exact h _ (by rw [mass_attempt]; exact hη)
  · exact h _ (by rw [mass_jump hi]; exact hη)
  · exact h _ (by have := mass_leave hi; omega)

lemma iterate_mono_on (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) (n : ℕ) :
    ∀ η, mass η ≤ m → (step N)^[n] f η ≤ (step N)^[n] g η := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro η hη
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact step_mono_on hN ih hη

lemma iterate_mono (hN : Admissible N) {f g : Conf V → ℝ} (h : ∀ ζ, f ζ ≤ g ζ) (n : ℕ)
    (η : Conf V) : (step N)^[n] f η ≤ (step N)^[n] g η :=
  iterate_mono_on hN (m := mass η) (fun ζ _ => h ζ) n η le_rfl

lemma step_const (hN : Admissible N) (c : ℝ) : step N (fun _ => c) = fun _ => c := by
  funext η
  by_cases hs : Stable η
  · rw [step_of_stable hs]
  rw [step_of_unstable hs]
  simp only [topple_const]
  rw [← Finset.sum_mul, sum_ringProb hN hs, one_mul]

lemma iterate_const (hN : Admissible N) (c : ℝ) (n : ℕ) :
    (step N)^[n] (fun _ => c) = fun _ => c :=
  Function.iterate_fixed (step_const hN c) n

lemma step_add (f g : Conf V → ℝ) :
    step N (fun ζ => f ζ + g ζ) = fun η => step N f η + step N g η := by
  funext η
  by_cases hs : Stable η
  · simp only [step_of_stable hs]
  simp only [step_of_unstable hs, topple_add, mul_add, Finset.sum_add_distrib]

lemma step_smul (c : ℝ) (f : Conf V → ℝ) :
    step N (fun ζ => c * f ζ) = fun η => c * step N f η := by
  funext η
  by_cases hs : Stable η
  · simp only [step_of_stable hs]
  simp only [step_of_unstable hs, topple_smul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

lemma iterate_add (f g : Conf V → ℝ) (n : ℕ) :
    (step N)^[n] (fun ζ => f ζ + g ζ) = fun η => (step N)^[n] f η + (step N)^[n] g η := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, step_add, ih]

lemma iterate_smul (c : ℝ) (f : Conf V → ℝ) (n : ℕ) :
    (step N)^[n] (fun ζ => c * f ζ) = fun η => c * (step N)^[n] f η := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, step_smul, ih]

lemma iterate_of_stable {η : Conf V} (h : Stable η) (f : Conf V → ℝ) (n : ℕ) :
    (step N)^[n] f η = f η := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, ih, step_of_stable h]

/-- A function which vanishes off the stable states only grows under `step`. -/
lemma iterate_monotone_of (hN : Admissible N) {f : Conf V → ℝ} (h0 : ∀ ζ, 0 ≤ f ζ)
    (hu : ∀ ζ, ¬ Stable ζ → f ζ = 0) (η : Conf V) : Monotone fun n => (step N)^[n] f η := by
  have h1 : ∀ ζ, f ζ ≤ step N f ζ := by
    intro ζ
    by_cases hs : Stable ζ
    · rw [step_of_stable hs]
    rw [hu ζ hs]
    have := iterate_mono hN (f := fun _ => 0) (g := f) h0 1 ζ
    simpa [step_const hN] using this
  refine monotone_nat_of_le_succ fun n => ?_
  rw [Function.iterate_succ_apply]
  exact iterate_mono hN h1 n η

/-! ### Every state can reach a stable state -/

/-- The indicator of the stable states. -/
noncomputable def stableInd (η : Conf V) : ℝ := if Stable η then 1 else 0

lemma stableInd_nonneg (η : Conf V) : 0 ≤ stableInd η := by
  unfold stableInd; split <;> norm_num

lemma stableInd_le_one (η : Conf V) : stableInd η ≤ 1 := by
  unfold stableInd; split <;> norm_num

lemma stableInd_of_unstable (η : Conf V) (h : ¬ Stable η) : stableInd η = 0 := by
  simp [stableInd, h]

/-- The walk can reach the sink from `i`. -/
inductive Exits (N : Data V) : V → Prop
  | sink (i : V) (h : ∑ j, N.P i j < 1) : Exits N i
  | jump (i j : V) (h : 0 < N.P i j) (hj : Exits N j) : Exits N i

/-- Transience of the walk gives a path to the sink from every vertex. -/
lemma exits_all (hN : Admissible N) (i : V) : Exits N i := by
  classical
  by_contra hi
  set B : Finset V := Finset.univ.filter fun k => ¬ Exits N k with hB
  have memB : ∀ k, k ∈ B ↔ ¬ Exits N k := fun k => by simp [hB]
  have hrow : ∀ k ∈ B, ∑ j, N.P k j = 1 := fun k hk =>
    le_antisymm (hN.row_le_one k)
      (not_lt.mp fun h => (memB k).mp hk (Exits.sink k h))
  have hzero : ∀ k ∈ B, ∀ j ∉ B, N.P k j = 0 := by
    intro k hk j hj
    refine le_antisymm (not_lt.mp fun h => ?_) (hN.nonneg k j)
    exact (memB k).mp hk (Exits.jump k j h (by simpa [memB] using hj))
  have hpow : ∀ n : ℕ, ∀ k ∈ B, ∑ j ∈ B, (N.P ^ n) k j = 1 := by
    intro n
    induction n with
    | zero =>
      intro k hk
      simp [Matrix.one_apply, hk]
    | succ n ih =>
      intro k hk
      simp only [pow_succ', Matrix.mul_apply]
      rw [Finset.sum_comm]
      have : ∀ l, ∑ j ∈ B, N.P k l * (N.P ^ n) l j = N.P k l := by
        intro l
        rw [← Finset.mul_sum]
        by_cases hl : l ∈ B
        · rw [ih l hl, mul_one]
        · rw [hzero k hk l hl, zero_mul]
      simp only [this]
      exact hrow k hk
  have hlim : Tendsto (fun n : ℕ => ∑ j ∈ B, (N.P ^ n) i j) atTop (𝓝 (∑ j ∈ B, (0 : ℝ))) :=
    tendsto_finsetSum _ fun j _ =>
      tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN.transient i) j
  have hiB : i ∈ B := (memB i).mpr hi
  have hone : (fun n : ℕ => ∑ j ∈ B, (N.P ^ n) i j) = fun _ => 1 := funext fun n => hpow n i hiB
  rw [hone, Finset.sum_const_zero] at hlim
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hlim)

/-- Some finite number of steps reaches a stable state with positive probability. -/
def Reach (N : Data V) (η : Conf V) : Prop := ∃ n, 0 < (step N)^[n] stableInd η

lemma reach_of_stable {η : Conf V} (h : Stable η) : Reach N η :=
  ⟨0, by simp [stableInd, h]⟩

/-- If one instruction at an active vertex leads with positive weight to a state which can
reach stability, then so can the present state. -/
lemma reach_of_successor (hN : Admissible N) {η ζ : Conf V} (hs : ¬ Stable η) {i : V}
    (hi : 0 < actives (η i))
    (hsucc : (∃ j, 0 < N.P i j ∧ ζ = jump η i j) ∨ (0 < 1 - ∑ j, N.P i j ∧ ζ = leave η i))
    (h : Reach N ζ) : Reach N η := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n + 1, ?_⟩
  rw [Function.iterate_succ_apply', step_of_unstable hs]
  set g := (step N)^[n] stableInd with hg
  have g0 : ∀ ξ, 0 ≤ g ξ := fun ξ => by
    have := iterate_mono hN (f := fun _ => 0) (g := stableInd) stableInd_nonneg n ξ
    rwa [iterate_const hN] at this
  have hterm : ∀ k, 0 ≤ ringProb N η k * topple N k g η := fun k => by
    refine mul_nonneg (ringProb_nonneg hN η k) ?_
    have := topple_mono hN k (f := fun _ => 0) g0 η
    rwa [topple_const] at this
  refine Finset.sum_pos' (fun k _ => hterm k) ⟨i, Finset.mem_univ _, ?_⟩
  refine mul_pos (ringProb_pos hN hs hi) ?_
  have h1 := sleepProb_pos hN i
  have h2 : 0 < 1 - sleepProb N i := sub_pos.mpr (sleepProb_lt_one hN i)
  have h3 := sink_nonneg hN i
  have hsum : 0 ≤ ∑ j, N.P i j * g (jump η i j) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hN.nonneg i j) (g0 _)
  unfold topple
  refine add_pos_of_nonneg_of_pos (mul_nonneg h1.le (g0 _)) (mul_pos h2 ?_)
  rcases hsucc with ⟨j, hj, rfl⟩ | ⟨hsink, rfl⟩
  · refine add_pos_of_pos_of_nonneg ?_ (mul_nonneg h3 (g0 _))
    exact Finset.sum_pos' (fun k _ => mul_nonneg (hN.nonneg i k) (g0 _))
      ⟨j, Finset.mem_univ _, mul_pos hj hn⟩
  · exact add_pos_of_nonneg_of_pos hsum (mul_pos hsink hn)

lemma actives_jump_target (η : Conf V) (i j : V) : 0 < actives (jump η i j j) := by
  unfold jump
  rw [Function.update_self]
  cases leave η i j <;> simp [arrive, actives]

lemma unstable_of_active {η : Conf V} {i : V} (hi : 0 < actives (η i)) : ¬ Stable η :=
  fun h => hi.ne' (h i)

lemma reach_all (hN : Admissible N) (η : Conf V) : Reach N η := by
  suffices ∀ m, ∀ η : Conf V, mass η ≤ m → Reach N η from this _ η le_rfl
  intro m
  induction m with
  | zero =>
    intro η hη
    refine reach_of_stable fun i => ?_
    have h : count (η i) ≤ 0 :=
      le_trans (Finset.single_le_sum (f := fun k => count (η k)) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)) hη
    cases hi : η i with
    | none => rfl
    | some k => rw [hi] at h; simpa [actives, count] using h
  | succ m ih =>
    intro η hη
    by_cases hs : Stable η
    · exact reach_of_stable hs
    obtain ⟨i, hi⟩ := exists_active hs
    have key : ∀ i, Exits N i → ∀ η : Conf V, mass η ≤ m + 1 → 0 < actives (η i) → Reach N η := by
      intro i hex
      induction hex with
      | sink i h =>
        intro η hη hi
        refine reach_of_successor hN (unstable_of_active hi) hi
          (Or.inr ⟨sub_pos.mpr h, rfl⟩) (ih _ ?_)
        have := mass_leave hi
        omega
      | jump i j h _ ihj =>
        intro η hη hi
        exact reach_of_successor hN (unstable_of_active hi) hi (Or.inl ⟨j, h, rfl⟩)
          (ihj _ (by rw [mass_jump hi]; exact hη) (actives_jump_target η i j))
    exact key i (exits_all hN i) η hη hi

/-! ### Absorption with probability one -/

lemma zero_le_iterate (hN : Admissible N) {f : Conf V → ℝ} (h : ∀ ζ, 0 ≤ f ζ) (n : ℕ)
    (η : Conf V) : 0 ≤ (step N)^[n] f η := by
  have := iterate_mono hN (f := fun _ => 0) (g := f) h n η
  rwa [iterate_const hN] at this

lemma iterate_le_one (hN : Admissible N) {f : Conf V → ℝ} (h : ∀ ζ, f ζ ≤ 1) (n : ℕ)
    (η : Conf V) : (step N)^[n] f η ≤ 1 := by
  have := iterate_mono hN (f := f) (g := fun _ => 1) h n η
  rwa [iterate_const hN] at this

/-- The probability of being stable after `n` steps tends to one. -/
theorem tendsto_stable (hN : Admissible N) (η : Conf V) :
    Tendsto (fun n => (step N)^[n] stableInd η) atTop (𝓝 1) := by
  set m := mass η with hm
  set S : Finset (Conf V) := (finite_mass_le (V := V) m).toFinset with hS
  have memS : ∀ ζ, ζ ∈ S ↔ mass ζ ≤ m := fun ζ => by simp [hS]
  have hne : S.Nonempty := ⟨η, (memS η).mpr le_rfl⟩
  have mono := fun ζ => iterate_monotone_of hN (f := stableInd) stableInd_nonneg
    stableInd_of_unstable ζ
  choose t ht using fun ζ => reach_all hN ζ
  set n0 := S.sup t + 1 with hn0
  have hpos : ∀ ζ ∈ S, 0 < (step N)^[n0] stableInd ζ := fun ζ hζ =>
    lt_of_lt_of_le (ht ζ) (mono ζ (le_trans (Finset.le_sup hζ) (Nat.le_succ _)))
  obtain ⟨ζ0, hζ0, hmin⟩ := S.exists_min_image (fun ζ => (step N)^[n0] stableInd ζ) hne
  set δ := (step N)^[n0] stableInd ζ0 with hδ
  have δpos : 0 < δ := hpos ζ0 hζ0
  have δle : δ ≤ 1 := iterate_le_one hN stableInd_le_one _ _
  -- the unstable indicator
  set q : Conf V → ℝ := fun ζ => 1 + (-1) * stableInd ζ with hq
  have iter_q : ∀ n ζ, (step N)^[n] q ζ = 1 - (step N)^[n] stableInd ζ := by
    intro n ζ
    rw [hq, iterate_add, iterate_smul, iterate_const hN]
    ring
  have q0 : ∀ ζ, 0 ≤ q ζ := fun ζ => by
    have := stableInd_le_one ζ
    simp only [hq]; linarith
  have one_step : ∀ ζ, mass ζ ≤ m → (step N)^[n0] q ζ ≤ (1 - δ) * q ζ := by
    intro ζ hζ
    by_cases hs : Stable ζ
    · rw [iterate_of_stable hs]
      simp [hq, stableInd, hs]
    have hq1 : q ζ = 1 := by simp [hq, stableInd_of_unstable ζ hs]
    rw [iter_q, hq1, mul_one]
    have := hmin ζ ((memS ζ).mpr hζ)
    linarith
  have geo : ∀ k, ∀ ζ, mass ζ ≤ m → (step N)^[k * n0] q ζ ≤ (1 - δ) ^ k * q ζ := by
    intro k
    induction k with
    | zero => intro ζ _; simp
    | succ k ih =>
      intro ζ hζ
      rw [Nat.succ_mul, Function.iterate_add_apply]
      have h1 := iterate_mono_on hN (f := (step N)^[n0] q) (g := fun ξ => (1 - δ) * q ξ)
        one_step (k * n0) ζ hζ
      rw [iterate_smul] at h1
      refine h1.trans ?_
      rw [pow_succ', mul_assoc]
      exact mul_le_mul_of_nonneg_left (ih ζ hζ) (by linarith)
  -- conclude by monotonicity and the geometric bound along multiples of `n0`
  have hbdd : BddAbove (Set.range fun n => (step N)^[n] stableInd η) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact iterate_le_one hN stableInd_le_one n η⟩
  have hlim := tendsto_atTop_ciSup (mono η) hbdd
  have hsub : Tendsto (fun k : ℕ => (step N)^[k * n0] stableInd η) atTop (𝓝 1) := by
    have hlow : Tendsto (fun k : ℕ => 1 - (1 - δ) ^ k * q η) atTop (𝓝 (1 - 0 * q η)) :=
      tendsto_const_nhds.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)).mul_const _)
    rw [zero_mul, sub_zero] at hlow
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds (fun k => ?_)
      (fun k => iterate_le_one hN stableInd_le_one _ _)
    have h := geo k η le_rfl
    rw [iter_q] at h
    show 1 - (1 - δ) ^ k * q η ≤ (step N)^[k * n0] stableInd η
    linarith
  have htop : Tendsto (fun k : ℕ => k * n0) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k (Nat.succ_pos _)) tendsto_id
  have := tendsto_nhds_unique (hlim.comp htop) hsub
  rwa [this] at hlim

/-! ### `law` is a probability law -/

/-- The indicator of the stable states with pattern `x`. -/
noncomputable def patInd (x : V → Bool) (ζ : Conf V) : ℝ :=
  if Stable ζ ∧ pattern ζ = x then 1 else 0

lemma patInd_nonneg (x : V → Bool) (ζ : Conf V) : 0 ≤ patInd x ζ := by
  unfold patInd; split <;> norm_num

lemma patInd_le_one (x : V → Bool) (ζ : Conf V) : patInd x ζ ≤ 1 := by
  unfold patInd; split <;> norm_num

lemma sum_patInd (ζ : Conf V) : ∑ x, patInd x ζ = stableInd ζ := by
  unfold patInd stableInd
  by_cases h : Stable ζ <;> simp [h]

lemma tendsto_lawFrom (hN : Admissible N) (η : Conf V) (x : V → Bool) :
    Tendsto (fun n => (step N)^[n] (patInd x) η) atTop (𝓝 (lawFrom N η x)) := by
  have hmono : Monotone fun n => (step N)^[n] (patInd x) η :=
    iterate_monotone_of hN (patInd_nonneg x) (fun ζ h => by simp [patInd, h]) η
  have hbdd : BddAbove (Set.range fun n => (step N)^[n] (patInd x) η) :=
    ⟨1, by rintro _ ⟨n, rfl⟩; exact iterate_le_one hN (patInd_le_one x) n η⟩
  exact tendsto_atTop_ciSup hmono hbdd

lemma lawFrom_nonneg (hN : Admissible N) (η : Conf V) (x : V → Bool) : 0 ≤ lawFrom N η x :=
  ge_of_tendsto' (tendsto_lawFrom hN η x) fun n => zero_le_iterate hN (patInd_nonneg x) n η

lemma iterate_sum {ι : Type*} (s : Finset ι) (f : ι → Conf V → ℝ) (n : ℕ) (η : Conf V)
    (hN : Admissible N) :
    (step N)^[n] (fun ζ => ∑ x ∈ s, f x ζ) η = ∑ x ∈ s, (step N)^[n] (f x) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [iterate_const hN]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, iterate_add, ih]

lemma sum_lawFrom (hN : Admissible N) (η : Conf V) : ∑ x, lawFrom N η x = 1 := by
  have h1 : Tendsto (fun n => ∑ x, (step N)^[n] (patInd x) η) atTop (𝓝 (∑ x, lawFrom N η x)) :=
    tendsto_finsetSum _ fun x _ => tendsto_lawFrom hN η x
  have h2 : (fun n => ∑ x, (step N)^[n] (patInd x) η) = fun n => (step N)^[n] stableInd η := by
    funext n
    rw [← iterate_sum _ _ _ _ hN]
    simp only [sum_patInd]
  rw [h2] at h1
  exact tendsto_nhds_unique h1 (tendsto_stable hN η)

/-- The chain is absorbed: `L_V(h)` is a probability law. -/
theorem lawIsProbability : LawIsProbability.{u} := fun _ _ _ _ hN _ =>
  ⟨fun x => lawFrom_nonneg hN _ x, sum_lawFrom hN _⟩

/-! ### Restriction to a subset of the vertices -/

lemma restrict_pow_le (hN : Admissible N) (U : Finset V) (n : ℕ) (a b : U) :
    0 ≤ ((N.restrict U).P ^ n) a b ∧ ((N.restrict U).P ^ n) a b ≤ (N.P ^ n) a b := by
  have nonneg_pow : ∀ n i j, 0 ≤ (N.P ^ n) i j := by
    intro n
    induction n with
    | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
    | succ n ih =>
      intro i j
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (hN.nonneg k j)
  induction n generalizing b with
  | zero =>
    simp only [pow_zero, Matrix.one_apply, Subtype.ext_iff]
    split <;> norm_num
  | succ n ih =>
    rw [pow_succ, pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    have hP : ∀ c : U, (N.restrict U).P c b = N.P c b := fun c => rfl
    refine ⟨Finset.sum_nonneg fun c _ => mul_nonneg (ih c).1 (by rw [hP]; exact hN.nonneg _ _), ?_⟩
    calc ∑ c : U, ((N.restrict U).P ^ n) a c * (N.restrict U).P c b
        ≤ ∑ c : U, (N.P ^ n) a c * N.P c b :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_right (ih c).2 (hN.nonneg _ _)
      _ = ∑ c ∈ U, (N.P ^ n) a c * N.P c b :=
          Finset.sum_coe_sort U fun c => (N.P ^ n) a c * N.P c b
      _ ≤ ∑ c, (N.P ^ n) a c * N.P c b :=
          Finset.sum_le_univ_sum_of_nonneg fun c => mul_nonneg (nonneg_pow n _ _) (hN.nonneg _ _)

theorem restrictAdmissible : RestrictAdmissible.{u} := fun V _ _ N hN U =>
  { nonneg := fun i j => hN.nonneg _ _
    row_le_one := fun i => by
      refine le_trans ?_ (hN.row_le_one (i : V))
      calc ∑ j : U, N.P i j = ∑ j ∈ U, N.P i j := Finset.sum_coe_sort U fun j => N.P i j
        _ ≤ ∑ j, N.P i j := Finset.sum_le_univ_sum_of_nonneg fun j => hN.nonneg _ _
    zero_diag := fun i => hN.zero_diag _
    transient := by
      refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
      have h : Tendsto (fun n : ℕ => (N.P ^ n) a b) atTop (𝓝 0) :=
        tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN.transient a) b
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => (restrict_pow_le hN U n a b).1) (fun n => (restrict_pow_le hN U n a b).2)
    lam_pos := fun i => hN.lam_pos _ }

end ArwMonotonicity
