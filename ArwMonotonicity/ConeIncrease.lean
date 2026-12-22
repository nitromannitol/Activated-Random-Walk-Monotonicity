/-
Piece E3: one more particle raises the mean of an increasing test.

One step of a recursion for the differences, then a walk killed at the sink.
-/
import ArwMonotonicity.Avoid

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R : Finset V}

/-! ### One instruction at an empty site: the sleep attempt -/

lemma stab_addParticle_empty (hN : Admissible N) {i : V} (hi : i ∈ R) (f : Conf V → ℝ)
    {η : Conf V} (hs : StableOn R η) (h0 : η i = some 0) :
    stab N R f (addParticle η i) = sleepProb N i * f (Function.update η i none) +
      (1 - sleepProb N i) * sendOut N i (stab N R f) η := by
  have h1 : addParticle η i i = some 1 := by simp [addParticle, h0, arrive]
  have ha : 0 < actives (addParticle η i i) := by rw [h1]; decide
  have att : attempt (addParticle η i) i = Function.update η i none := by
    unfold attempt
    rw [h1]
    simp [addParticle, sleepTry]
  have lv : leave (addParticle η i) i = η := by
    unfold leave
    rw [h1]
    simp only [addParticle, Function.update_idem]
    exact Function.update_eq_self_iff.2 (by rw [h0]; rfl)
  have jp : ∀ j, jump (addParticle η i) i j = addParticle η j := by
    intro j
    unfold jump
    rw [lv]
    rfl
  have hs' : StableOn R (Function.update η i none) := fun k hk => by
    by_cases e : k = i
    · subst e
      simp [actives]
    · rw [Function.update_of_ne e]; exact hs k hk
  rw [← harmonic_stab hN f (addParticle η i) i hi ha]
  unfold topple sendOut
  simp only [att, lv, jp, stab_of_stable hs', stab_of_stable hs]

/-! ### The projection is linear and reads few states -/

lemma proj_congr {i : V} (hi : i ∈ R) {g g' : Conf V → ℝ}
    (h : ∀ ζ, StableOn R ζ → ζ i = some 0 → g ζ = g' ζ) : proj N R ∅ i g = proj N R ∅ i g' := by
  have e : avoid N (R.erase i) (insert i ∅) g = avoid N (R.erase i) (insert i ∅) g' := by
    funext η
    refine stab_congr (fun ζ hs => ?_) η
    split
    next hd =>
      have h0 : ζ i = some 0 := hd i (Finset.mem_insert_self _ _)
      refine h ζ (fun k hk => ?_) h0
      by_cases e : k = i
      · subst e; simp [h0, actives]
      · exact hs k (Finset.mem_erase.2 ⟨e, hk⟩)
    next => rfl
  funext η
  unfold proj
  rw [e]

lemma avoid_sum (hN : Admissible N) (W D : Finset V) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → Conf V → ℝ) (η : Conf V) :
    avoid N W D (fun ζ => ∑ a ∈ s, c a * g a ζ) η = ∑ a ∈ s, c a * avoid N W D (g a) η := by
  unfold avoid
  have e : (fun ζ : Conf V => if ∀ d ∈ D, ζ d = some 0 then ∑ a ∈ s, c a * g a ζ else 0) =
      fun ζ => ∑ a ∈ s, c a * (if ∀ d ∈ D, ζ d = some 0 then g a ζ else 0) := by
    funext ζ
    split <;> simp
  rw [e, stab_sum hN]
  exact Finset.sum_congr rfl fun a _ => stab_smul hN _ _ _

lemma sendOut_sum (i : V) {ι : Type*} (s : Finset ι) (c : ι → ℝ) (F : ι → Conf V → ℝ)
    (η : Conf V) :
    sendOut N i (fun ζ => ∑ a ∈ s, c a * F a ζ) η = ∑ a ∈ s, c a * sendOut N i (F a) η := by
  unfold sendOut
  have e1 : ∑ j, N.P i j * ∑ a ∈ s, c a * F a (addParticle η j) =
      ∑ a ∈ s, c a * ∑ j, N.P i j * F a (addParticle η j) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring
  rw [e1, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun a _ => by ring

lemma proj_sum (hN : Admissible N) (i : V) {ι : Type*} (s : Finset ι) (c : ι → ℝ)
    (g : ι → Conf V → ℝ) (η : Conf V) :
    proj N R ∅ i (fun ζ => ∑ a ∈ s, c a * g a ζ) η = ∑ a ∈ s, c a * proj N R ∅ i (g a) η := by
  unfold proj
  split
  · exact avoid_sum hN _ _ s c g η
  split
  · have e : avoid N (R.erase i) (insert i ∅) (fun ζ => ∑ a ∈ s, c a * g a ζ) =
        fun ζ => ∑ a ∈ s, c a * avoid N (R.erase i) (insert i ∅) (g a) ζ :=
      funext fun ζ => avoid_sum hN _ _ s c g ζ
    rw [e, sendOut_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  · simp

/-! ### A test which reads `R` is bounded on the stable states -/

lemma bounded_on_stable {f : Conf V → ℝ} (hf : ReadsOn R f) :
    ∃ C, 0 ≤ C ∧ ∀ η, StableOn R η → |f η| ≤ C := by
  set conf : Finset V → Conf V := fun t i => if i ∈ t then none else some 0 with hconf
  refine ⟨∑ t : Finset V, |f (conf t)|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
    fun η hs => ?_⟩
  have e : f η = f (conf (Finset.univ.filter fun i => η i = none)) := by
    refine hf _ _ fun i hi => ?_
    have := hs i hi
    cases h : η i with
    | none => simp [hconf, h]
    | some k =>
      rw [h] at this
      have hk : k = 0 := this
      simp [hconf, h, hk]
  rw [e]
  exact Finset.single_le_sum (f := fun t => |f (conf t)|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ _)

/-! ### The lemma -/

theorem coneIncrease_of (_h1 : ForcedJump.{u}) (h2 : GainProj.{u}) (h3 : KeepInCone.{u}) :
    ConeIncrease.{u} := by
  intro V _ _ N hN R μ hμ f hf hinc i hi
  obtain ⟨C, hC0, hC⟩ := bounded_on_stable hf
  -- `G j` is `(A_j - id)` on the test `f`
  set G : V → Conf V → ℝ := fun j η => stab N R f (addParticle η j) - f η with hG
  -- `g j` is `f` with the site `j` filled, minus `f`
  set g : V → Conf V → ℝ := fun j η => f (Function.update η j none) - f η with hg
  have gread : ∀ j ∈ R, ReadsOn R (g j) := by
    intro j hj η ζ e
    simp only [hg]
    rw [hf η ζ e]
    congr 1
    refine hf _ _ fun k hk => ?_
    by_cases c : k = j
    · subst c; simp
    · rw [Function.update_of_ne c, Function.update_of_ne c, e k hk]
  have gpos : ∀ j ∈ R, NonnegOn R (g j) := by
    intro j hj η hs
    simp only [hg, sub_nonneg]
    have := hs j hj
    cases h : η j with
    | none =>
      rw [← h, Function.update_eq_self]
    | some k =>
      rw [h] at this
      have hk : k = 0 := this
      exact hinc η hs j hj (by rw [h, hk])
  -- outside `R` nothing happens
  have out : ∀ j ∉ R, ∀ η, StableOn R η → G j η = 0 := by
    intro j hj η hs
    have hr : ∀ k ∈ R, addParticle η j k = η k := fun k hk => by
      have : k ≠ j := fun e => hj (e ▸ hk)
      simp [addParticle, Function.update_of_ne this]
    have hs' : StableOn R (addParticle η j) := fun k hk => by rw [hr k hk]; exact hs k hk
    simp only [hG, stab_of_stable hs', hf _ _ hr, sub_self]
  have Gbound : ∀ j η, StableOn R η → |G j η| ≤ 2 * C := by
    intro j η hs
    have h1 : |stab N R f (addParticle η j)| ≤ C := by
      rw [abs_le]
      constructor
      · have := stab_mono (W := R) hN (f := fun _ => -C) (g := f)
          (fun ζ hz => (abs_le.1 (hC ζ hz)).1) (addParticle η j)
        rwa [stab_const hN] at this
      · have := stab_mono (W := R) hN (f := f) (g := fun _ => C)
          (fun ζ hz => (abs_le.1 (hC ζ hz)).2) (addParticle η j)
        rwa [stab_const hN] at this
    have h2 := hC η hs
    calc |G j η| ≤ |stab N R f (addParticle η j)| + |f η| := abs_sub _ _
      _ ≤ 2 * C := by linarith
  -- the recursion for the differences
  have rec_ : ∀ j ∈ R, ∀ ν : (Conf V → ℝ) → ℝ, InCone N R ν →
      ν (G j) = sleepProb N j * ν (proj N R ∅ j (g j)) +
        ∑ k, N.P j k * keep N R j ν (G k) := by
    intro j hj ν hν
    set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' ν hν.lin with hL
    set H : Conf V → ℝ := fun η => ∑ k, N.P j k * G k η with hH
    have Heq : ∀ η, StableOn R η → H η = sendOut N j (stab N R f) η - f η := by
      intro η hs
      simp only [hH, hG, sendOut, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
        stab_of_stable hs]
      ring
    have gainEq : ∀ η, StableOn R η → gain N R j f η = G j η - H η := by
      intro η hs
      rw [Heq η hs]
      simp only [gain, hG]
      ring
    have point : ∀ η, StableOn R η → G j η = sleepProb N j * proj N R ∅ j (g j) η + H η -
        sleepProb N j * proj N R ∅ j H η := by
      intro η hs
      have onEmpty : ∀ ζ, StableOn R ζ → ζ j = some 0 →
          gain N R j f ζ = sleepProb N j * g j ζ + (-sleepProb N j) * H ζ := by
        intro ζ hz h0
        rw [Heq ζ hz]
        simp only [gain, hg]
        rw [stab_addParticle_empty hN hj f hz h0]
        ring
      have key : gain N R j f η =
          sleepProb N j * proj N R ∅ j (g j) η + (-sleepProb N j) * proj N R ∅ j H η := by
        rw [h2 V N hN R j hj f η hs, proj_congr (g' := fun ζ =>
          sleepProb N j * g j ζ + (-sleepProb N j) * H ζ) hj onEmpty]
        have := proj_sum (R := R) hN j (Finset.univ : Finset Bool)
          (fun b => if b then sleepProb N j else -sleepProb N j)
          (fun b => if b then g j else H) η
        simpa using this
      rw [gainEq η hs] at key
      linarith
    have e : ν (G j) = L (sleepProb N j • proj N R ∅ j (g j) + H -
        sleepProb N j • proj N R ∅ j H) := by
      change L (G j) = _
      have h1 : 0 ≤ L (G j - (sleepProb N j • proj N R ∅ j (g j) + H -
          sleepProb N j • proj N R ∅ j H)) := hν.nonneg _ fun η hs => by
        simp [point η hs]
      have h2 : 0 ≤ L ((sleepProb N j • proj N R ∅ j (g j) + H -
          sleepProb N j • proj N R ∅ j H) - G j) := hν.nonneg _ fun η hs => by
        simp [point η hs]
      rw [map_sub] at h1 h2
      linarith
    have eH : H = ∑ k, N.P j k • G k := by
      funext η; simp [hH]
    have eP : proj N R ∅ j H = ∑ k, N.P j k • proj N R ∅ j (G k) := by
      funext η
      rw [hH, proj_sum hN]
      simp
    have ek : ∀ k, keep N R j ν (G k) = L (G k) - sleepProb N j * L (proj N R ∅ j (G k)) :=
      fun k => rfl
    rw [e, map_sub, map_add, map_smul, map_smul, eP, eH]
    simp only [map_sum, map_smul, smul_eq_mul, ek, mul_sub, Finset.sum_sub_distrib,
      Finset.mul_sum]
    change sleepProb N j * L (proj N R ∅ j (g j)) + _ - _ = sleepProb N j * L _ + _
    rw [add_sub_assoc]
    congr 1
    congr 1
    exact Finset.sum_congr rfl fun k _ => by ring
  -- iterate along the walk which is killed at the sink
  have Pn : ∀ (n : ℕ) (j k : V), 0 ≤ (N.P ^ n) j k := by
    intro n
    induction n with
    | zero =>
      intro j k
      rw [pow_zero, Matrix.one_apply]
      split <;> norm_num
    | succ n ih =>
      intro j k
      rw [pow_succ', Matrix.mul_apply]
      exact Finset.sum_nonneg fun l _ => mul_nonneg (hN.nonneg _ _) (ih _ _)
  have low : ∀ (n : ℕ) (j : V) (ν : (Conf V → ℝ) → ℝ), InCone N R ν →
      -(2 * C * ν (fun _ => 1) * ∑ k, (N.P ^ n) j k) ≤ ν (G j) := by
    intro n
    induction n with
    | zero =>
      intro j ν hν
      have one : ∑ k, (N.P ^ 0) j k = 1 := by
        simp [Matrix.one_apply]
      rw [one, mul_one]
      set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' ν hν.lin with hL
      have : 0 ≤ L (G j + (2 * C) • fun _ => 1) := hν.nonneg _ fun η hs => by
        have := (abs_le.1 (Gbound j η hs)).1
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_one]
        linarith
      rw [map_add, map_smul, smul_eq_mul] at this
      change 0 ≤ ν (G j) + 2 * C * ν (fun _ => 1) at this
      linarith
    | succ n ih =>
      intro j ν hν
      have mass0 : 0 ≤ ν (fun _ => 1) := hν.nonneg _ fun _ _ => zero_le_one
      have rows : 0 ≤ ∑ k, (N.P ^ (n + 1)) j k := Finset.sum_nonneg fun k _ => Pn _ _ _
      by_cases hj : j ∈ R
      swap
      · have z : ν (G j) = 0 := by
          set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' ν hν.lin with hL
          have h1 : 0 ≤ L (G j) := hν.nonneg _ fun η hs => (out j hj η hs).ge
          have h2 : 0 ≤ L (-G j) := hν.nonneg _ fun η hs => by simp [out j hj η hs]
          rw [map_neg] at h2
          change L (G j) = 0
          linarith
        rw [z, neg_nonpos]
        exact mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hC0) mass0) rows
      have first : 0 ≤ sleepProb N j * ν (proj N R ∅ j (g j)) :=
        mul_nonneg (sleepProb_pos hN j).le (hν.proj j hj _ (gread j hj) (gpos j hj))
      obtain ⟨hk, hm⟩ := h3 V N hN R ν hν j hj
      have each : ∀ k, N.P j k * -(2 * C * ν (fun _ => 1) * ∑ l, (N.P ^ n) k l) ≤
          N.P j k * keep N R j ν (G k) := by
        intro k
        refine mul_le_mul_of_nonneg_left (le_trans ?_ (ih k _ hk)) (hN.nonneg _ _)
        refine neg_le_neg (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hm (mul_nonneg zero_le_two hC0))
          (Finset.sum_nonneg fun l _ => Pn _ _ _))
      have total : ∑ k, N.P j k * -(2 * C * ν (fun _ => 1) * ∑ l, (N.P ^ n) k l) =
          -(2 * C * ν (fun _ => 1) * ∑ l, (N.P ^ (n + 1)) j l) := by
        have : ∑ l, (N.P ^ (n + 1)) j l = ∑ k, N.P j k * ∑ l, (N.P ^ n) k l := by
          simp only [pow_succ', Matrix.mul_apply, Finset.mul_sum]
          exact Finset.sum_comm
        rw [this, Finset.mul_sum, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      rw [rec_ j hj ν hν, ← total]
      have := Finset.sum_le_sum (s := Finset.univ) fun k _ => each k
      linarith
  have lim : Tendsto (fun n => -(2 * C * μ (fun _ => 1) * ∑ k, (N.P ^ n) i k)) atTop (𝓝 0) := by
    have : Tendsto (fun n => ∑ k, (N.P ^ n) i k) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.univ : Finset V) (a := fun _ => (0 : ℝ))
        fun k _ => tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hN.transient i) k
      simpa using this
    simpa using (this.const_mul (2 * C * μ (fun _ => 1))).neg
  have pos : 0 ≤ μ (G i) := le_of_tendsto' lim fun n => low n i μ hμ
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ hμ.lin with hL
  have e : G i = (fun η => stab N R f (addParticle η i)) - f := rfl
  rw [e] at pos
  change 0 ≤ L ((fun η => stab N R f (addParticle η i)) - f) at pos
  rw [map_sub, sub_nonneg] at pos
  exact pos

end ArwMonotonicity
