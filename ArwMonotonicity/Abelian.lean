/-
Piece B: the abelian property, and what the comparison of one site more and the sampling
assertion need from it.

Instructions used at two different active sites commute as operators on functions of the state
(`commuteW`), so after `n` steps the law does not depend on the order (`diamond`).

Credit: N. Forien (changing the instructions at a vertex from infinity backwards) and, for an
earlier form of the positivity argument, Proposition 7.5 of a collection of AI-generated results
from the research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.BStatements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Moves: one instruction as a map of states -/

/-- Change the entry at one site. -/
def site (i : V) (φ : Option ℕ → Option ℕ) (η : Conf V) : Conf V := Function.update η i (φ (η i))

/-- Take one particle away. -/
def dec (o : Option ℕ) : Option ℕ := some (actives o - 1)

/-- `none` is a sleep attempt, `some none` a jump to the sink, `some (some j)` a jump to `j`. -/
abbrev Move (V : Type u) := Option (Option V)

def move (i : V) : Move V → Conf V → Conf V
  | none, η => attempt η i
  | some none, η => leave η i
  | some (some j), η => jump η i j

def localMap : Move V → Option ℕ → Option ℕ
  | none => sleepTry
  | some _ => dec

def target : Move V → Option V
  | some (some j) => some j
  | _ => none

def deliver : Option V → Conf V → Conf V
  | none, η => η
  | some j, η => site j arrive η

lemma move_eq (i : V) (m : Move V) (η : Conf V) :
    move i m η = deliver (target m) (site i (localMap m) η) := by
  rcases m with _ | _ | j <;> rfl

lemma actives_arrive_pos (o : Option ℕ) : 0 < actives (arrive o) := by
  cases o <;> simp [arrive, actives]

lemma arrive_localMap (m : Move V) (o : Option ℕ) (h : 0 < actives o) :
    arrive (localMap m o) = localMap m (arrive o) := by
  cases o with
  | none => simp [actives] at h
  | some k =>
    cases k with
    | zero => simp [actives] at h
    | succ k =>
      cases m with
      | none => cases k <;> rfl
      | some t => simp [localMap, dec, arrive, actives]

lemma site_comm_ne {i j : V} (h : i ≠ j) (φ ψ : Option ℕ → Option ℕ) (η : Conf V) :
    site i φ (site j ψ η) = site j ψ (site i φ η) := by
  unfold site
  rw [Function.update_of_ne h, Function.update_of_ne h.symm]
  exact Function.update_comm h.symm _ _ _

lemma site_comm_same (i : V) (φ ψ : Option ℕ → Option ℕ) (η : Conf V)
    (h : φ (ψ (η i)) = ψ (φ (η i))) : site i φ (site i ψ η) = site i ψ (site i φ η) := by
  simp [site, h]

lemma deliver_site (t : Option V) (i : V) (m : Move V) (η : Conf V) (h : 0 < actives (η i)) :
    site i (localMap m) (deliver t η) = deliver t (site i (localMap m) η) := by
  cases t with
  | none => rfl
  | some l =>
    change site i (localMap m) (site l arrive η) = site l arrive (site i (localMap m) η)
    by_cases hil : i = l
    · subst hil
      exact site_comm_same _ _ _ _ (arrive_localMap m _ h).symm
    · exact site_comm_ne hil _ _ _

lemma deliver_deliver (t t' : Option V) (η : Conf V) :
    deliver t (deliver t' η) = deliver t' (deliver t η) := by
  cases t with
  | none => rfl
  | some k =>
    cases t' with
    | none => rfl
    | some l =>
      change site k arrive (site l arrive η) = site l arrive (site k arrive η)
      by_cases h : k = l
      · subst h; rfl
      · exact site_comm_ne h _ _ _

lemma site_apply_ne {i j : V} (h : i ≠ j) (φ : Option ℕ → Option ℕ) (η : Conf V) :
    site j φ η i = η i := Function.update_of_ne h _ _

lemma move_comm {i j : V} (h : i ≠ j) {η : Conf V} (hi : 0 < actives (η i))
    (hj : 0 < actives (η j)) (m m' : Move V) :
    move i m (move j m' η) = move j m' (move i m η) := by
  simp only [move_eq]
  rw [deliver_site (target m') i m _ (by rwa [site_apply_ne h]), site_comm_ne h,
    deliver_deliver (target m) (target m'),
    ← deliver_site (target m) j m' _ (by rwa [site_apply_ne h.symm])]

lemma active_move {i c : V} (h : i ≠ c) {η : Conf V} (hi : 0 < actives (η i)) (m : Move V) :
    0 < actives (move c m η i) := by
  rw [move_eq]
  have h0 : site c (localMap m) η i = η i := site_apply_ne h _ _
  cases target m with
  | none => change 0 < actives (site c (localMap m) η i); rwa [h0]
  | some l =>
    change 0 < actives (site l arrive (site c (localMap m) η) i)
    by_cases hil : i = l
    · subst hil
      rw [site, Function.update_self]
      exact actives_arrive_pos _
    · rw [site_apply_ne hil, h0]; exact hi

lemma move_addParticle (j i : V) {η : Conf V} (hj : 0 < actives (η j)) (m : Move V) :
    move j m (addParticle η i) = addParticle (move j m η) i := by
  change move j m (deliver (some i) η) = deliver (some i) (move j m η)
  rw [move_eq, move_eq, deliver_site (some i) j m η hj, deliver_deliver]

/-! ### B1: two instructions commute -/

def moveWt {R : Type*} [CommRing R] (a b : V → R) (P : V → V → R) (σ : V → R) (i : V) : Move V → R
  | none => a i
  | some none => b i * σ i
  | some (some j) => b i * P i j

lemma toppleW_eq_sum {R : Type*} [CommRing R] (a b : V → R) (P : V → V → R) (σ : V → R) (i : V)
    (f : Conf V → R) (η : Conf V) :
    toppleW a b P σ i f η = ∑ m : Move V, moveWt a b P σ i m * f (move i m η) := by
  rw [Fintype.sum_option, Fintype.sum_option]
  simp only [moveWt, move, toppleW]
  rw [mul_add, Finset.mul_sum]
  simp only [mul_assoc]
  ring

lemma toppleW_comm {R : Type*} [CommRing R] (a b : V → R) (P : V → V → R) (σ : V → R) {i j : V}
    {f : Conf V → R} {η : Conf V} (h : i ≠ j) (hi : 0 < actives (η i))
    (hj : 0 < actives (η j)) :
    toppleW a b P σ i (toppleW a b P σ j f) η = toppleW a b P σ j (toppleW a b P σ i f) η := by
  simp only [toppleW_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m' _ => Finset.sum_congr rfl fun m _ => ?_
  rw [move_comm h hi hj m m']
  ring

theorem commuteW : CommuteW.{u} := fun _ _ _ _ _ a b P σ _ _ _ _ h hi hj =>
  toppleW_comm a b P σ h hi hj

variable {N : Data V} {W : Finset V}

lemma topple_comm {i j : V} {f : Conf V → ℝ} {η : Conf V} (h : i ≠ j) (hi : 0 < actives (η i))
    (hj : 0 < actives (η j)) :
    topple N i (topple N j f) η = topple N j (topple N i f) η :=
  toppleW_comm (sleepProb N) (fun k => 1 - sleepProb N k) N.P (fun k => 1 - ∑ l, N.P k l) h hi hj

lemma topple_congr_move {i : V} {f g : Conf V → ℝ} {η : Conf V}
    (h : ∀ m : Move V, f (move i m η) = g (move i m η)) : topple N i f η = topple N i g η := by
  have ha : f (attempt η i) = g (attempt η i) := h none
  have hl : f (leave η i) = g (leave η i) := h (some none)
  have hj : ∀ j, f (jump η i j) = g (jump η i j) := fun j => h (some (some j))
  unfold topple
  simp only [ha, hl, hj]

/-! ### The chosen order -/

lemma ostep_of_stable {η : Conf V} (h : StableOn W η) (f : Conf V → ℝ) :
    ostep N W f η = f η := by
  unfold ostep
  rw [dite_eq_right]
  rintro ⟨i, hi, ha⟩
  exact ha.ne' (h i hi)

lemma exists_of_not_stableOn {η : Conf V} (h : ¬ StableOn W η) :
    ∃ i, i ∈ W ∧ 0 < actives (η i) := by
  unfold StableOn at h
  push Not at h
  obtain ⟨i, hi, h0⟩ := h
  exact ⟨i, hi, Nat.pos_of_ne_zero h0⟩

lemma not_stableOn_of {η : Conf V} {i : V} (hi : i ∈ W) (ha : 0 < actives (η i)) :
    ¬ StableOn W η := fun h => ha.ne' (h i hi)

lemma ostep_choice {η : Conf V} (h : ¬ StableOn W η) :
    ∃ c, c ∈ W ∧ 0 < actives (η c) ∧ ∀ f : Conf V → ℝ, ostep N W f η = topple N c f η := by
  have hex := exists_of_not_stableOn h
  refine ⟨hex.choose, hex.choose_spec.1, hex.choose_spec.2, fun f => ?_⟩
  unfold ostep
  rw [dite_eq_left hex]

lemma onStable_of_stable {η : Conf V} (h : StableOn W η) (f : Conf V → ℝ) :
    onStable W f η = f η := ite_eq_left h

lemma onStable_of_unstable {η : Conf V} (h : ¬ StableOn W η) (f : Conf V → ℝ) :
    onStable W f η = 0 := ite_eq_right h

/-- **Order independence.** After `n + 1` steps: any active site of `W` may be used first. -/
lemma diamond (f : Conf V → ℝ) (n : ℕ) : ∀ η : Conf V, ∀ i ∈ W, 0 < actives (η i) →
    (ostep N W)^[n + 1] (onStable W f) η = topple N i ((ostep N W)^[n] (onStable W f)) η := by
  induction n with
  | zero =>
    intro η i hi ha
    obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) (not_stableOn_of hi ha)
    change ostep N W (onStable W f) η = topple N i (onStable W f) η
    rw [e]
    by_cases hci : c = i
    · rw [hci]
    have zero : ∀ a b : V, a ∈ W → a ≠ b → 0 < actives (η a) →
        topple N b (onStable W f) η = 0 := by
      intro a b haW hab haa
      rw [topple_congr_move (g := fun _ => (0 : ℝ)) fun m =>
        onStable_of_unstable (not_stableOn_of haW (active_move hab haa m)) f]
      exact topple_const b 0 η
    rw [zero i c hi (Ne.symm hci) ha, zero c i hc hci hca]
  | succ n ih =>
    intro η i hi ha
    obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) (not_stableOn_of hi ha)
    rw [Function.iterate_succ_apply' (ostep N W) (n + 1), e]
    by_cases hci : c = i
    · rw [hci]
    calc topple N c ((ostep N W)^[n + 1] (onStable W f)) η
        = topple N c (topple N i ((ostep N W)^[n] (onStable W f))) η :=
          topple_congr_move fun m => ih _ i hi (active_move (Ne.symm hci) ha m)
      _ = topple N i (topple N c ((ostep N W)^[n] (onStable W f))) η :=
          topple_comm hci hca ha
      _ = topple N i ((ostep N W)^[n + 1] (onStable W f)) η :=
          topple_congr_move fun m => (ih _ c hc (active_move hci hca m)).symm

lemma iterate_onStable_of_stable {η : Conf V} (h : StableOn W η) (f : Conf V → ℝ) (n : ℕ) :
    (ostep N W)^[n] (onStable W f) η = f η := by
  induction n with
  | zero => exact onStable_of_stable h f
  | succ n ih => rw [Function.iterate_succ_apply', ostep_of_stable h, ih]

/-! ### Bounds and linearity -/

lemma mass_move_le {i : V} {η : Conf V} (hi : 0 < actives (η i)) (m : Move V) :
    mass (move i m η) ≤ mass η := by
  rcases m with _ | _ | j
  · exact (mass_attempt η i).le
  · have := mass_leave hi
    change mass (leave η i) ≤ mass η
    omega
  · exact (mass_jump hi j).le

lemma ostep_mono_on (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) {η : Conf V} (hη : mass η ≤ m) :
    ostep N W f η ≤ ostep N W g η := by
  by_cases hs : StableOn W η
  · rw [ostep_of_stable hs, ostep_of_stable hs]; exact h η hη
  obtain ⟨c, _, hca, e⟩ := ostep_choice (N := N) hs
  rw [e, e]
  have hm : ∀ mv : Move V, f (move c mv η) ≤ g (move c mv η) :=
    fun mv => h _ ((mass_move_le hca mv).trans hη)
  exact topple_mono_of hN c (hm none) (fun j => hm (some (some j))) (hm (some none))

lemma iterate_ostep_mono_on (hN : Admissible N) {m : ℕ} {f g : Conf V → ℝ}
    (h : ∀ ζ, mass ζ ≤ m → f ζ ≤ g ζ) (n : ℕ) :
    ∀ η, mass η ≤ m → (ostep N W)^[n] f η ≤ (ostep N W)^[n] g η := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro η hη
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact ostep_mono_on hN ih hη

lemma iterate_ostep_const (c : ℝ) (n : ℕ) :
    (ostep N W)^[n] (fun _ => c) = fun _ => c := by
  refine Function.iterate_fixed ?_ n
  funext η
  by_cases hs : StableOn W η
  · rw [ostep_of_stable hs]
  obtain ⟨d, _, _, e⟩ := ostep_choice (N := N) hs
  rw [e, topple_const]

lemma ostep_add (f g : Conf V → ℝ) :
    ostep N W (fun ζ => f ζ + g ζ) = fun η => ostep N W f η + ostep N W g η := by
  funext η
  by_cases hs : StableOn W η
  · simp only [ostep_of_stable hs]
  obtain ⟨c, _, _, e⟩ := ostep_choice (N := N) hs
  simp only [e, topple_add]

lemma ostep_smul (a : ℝ) (f : Conf V → ℝ) :
    ostep N W (fun ζ => a * f ζ) = fun η => a * ostep N W f η := by
  funext η
  by_cases hs : StableOn W η
  · simp only [ostep_of_stable hs]
  obtain ⟨c, _, _, e⟩ := ostep_choice (N := N) hs
  simp only [e, topple_smul]

lemma iterate_ostep_add (f g : Conf V → ℝ) (n : ℕ) :
    (ostep N W)^[n] (fun ζ => f ζ + g ζ) =
      fun η => (ostep N W)^[n] f η + (ostep N W)^[n] g η := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ostep_add, ih]

lemma iterate_ostep_smul (a : ℝ) (f : Conf V → ℝ) (n : ℕ) :
    (ostep N W)^[n] (fun ζ => a * f ζ) = fun η => a * (ostep N W)^[n] f η := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply, ostep_smul, ih]

lemma exists_bound (f : Conf V → ℝ) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ ζ : Conf V, mass ζ ≤ m → |f ζ| ≤ C := by
  refine ⟨∑ ζ ∈ (finite_mass_le (V := V) m).toFinset, |f ζ|,
    Finset.sum_nonneg fun _ _ => abs_nonneg _, fun ζ hζ => ?_⟩
  exact Finset.single_le_sum (f := fun ξ => |f ξ|) (fun _ _ => abs_nonneg _)
    ((Set.Finite.mem_toFinset _).mpr hζ)

/-! ### The limit -/

lemma tendsto_of_nonneg (hN : Admissible N) {f : Conf V → ℝ} (h0 : ∀ ζ, 0 ≤ f ζ) (η : Conf V) :
    ∃ L, Tendsto (fun n => (ostep N W)^[n] (onStable W f) η) atTop (𝓝 L) := by
  have g0 : ∀ ζ, 0 ≤ onStable W f ζ := fun ζ => by
    unfold onStable; split
    · exact h0 ζ
    · exact le_rfl
  have g1 : ∀ ζ, onStable W f ζ ≤ ostep N W (onStable W f) ζ := by
    intro ζ
    by_cases hs : StableOn W ζ
    · rw [ostep_of_stable hs]
    rw [onStable_of_unstable hs]
    have := ostep_mono_on (W := W) hN (m := mass ζ) (f := fun _ => 0) (g := onStable W f)
      (fun ξ _ => g0 ξ) le_rfl
    have z := congrFun (iterate_ostep_const (N := N) (W := W) 0 1) ζ
    simp only [Function.iterate_one] at z
    rwa [z] at this
  have mono : Monotone fun n => (ostep N W)^[n] (onStable W f) η := by
    refine monotone_nat_of_le_succ fun n => ?_
    rw [Function.iterate_succ_apply]
    exact iterate_ostep_mono_on hN (m := mass η) (fun ζ _ => g1 ζ) n η le_rfl
  obtain ⟨C, _, hC⟩ := exists_bound (onStable W f) (mass η)
  have bdd : BddAbove (Set.range fun n => (ostep N W)^[n] (onStable W f) η) := by
    refine ⟨C, ?_⟩
    rintro _ ⟨n, rfl⟩
    have := iterate_ostep_mono_on (W := W) hN (m := mass η) (f := onStable W f) (g := fun _ => C)
      (fun ζ hζ => (le_abs_self _).trans (hC ζ hζ)) n η le_rfl
    rwa [iterate_ostep_const] at this
  exact ⟨_, tendsto_atTop_ciSup mono bdd⟩

lemma tendsto_stab (hN : Admissible N) (f : Conf V → ℝ) (η : Conf V) :
    Tendsto (fun n => (ostep N W)^[n] (onStable W f) η) atTop (𝓝 (stab N W f η)) := by
  obtain ⟨L1, h1⟩ := tendsto_of_nonneg (W := W) hN (f := fun ζ => max (f ζ) 0)
    (fun _ => le_max_right _ _) η
  obtain ⟨L2, h2⟩ := tendsto_of_nonneg (W := W) hN (f := fun ζ => max (-f ζ) 0)
    (fun _ => le_max_right _ _) η
  have split : onStable W f = fun ζ => onStable W (fun ξ => max (f ξ) 0) ζ +
      (-1) * onStable W (fun ξ => max (-f ξ) 0) ζ := by
    funext ζ
    unfold onStable
    split
    · change f ζ = max (f ζ) 0 + (-1) * max (-f ζ) 0
      rcases le_total 0 (f ζ) with h | h
      · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h)]; ring
      · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h)]; ring
    · ring
  have : Tendsto (fun n => (ostep N W)^[n] (onStable W f) η) atTop (𝓝 (L1 + (-1) * L2)) := by
    rw [split]
    simp only [iterate_ostep_add, iterate_ostep_smul]
    exact h1.add (h2.const_mul _)
  unfold stab
  rwa [this.limUnder_eq]

lemma stab_of_stable {η : Conf V} (h : StableOn W η) (f : Conf V → ℝ) : stab N W f η = f η := by
  unfold stab
  simp only [iterate_onStable_of_stable h]
  exact tendsto_const_nhds.limUnder_eq

lemma tendsto_topple {F : ℕ → Conf V → ℝ} {G : Conf V → ℝ}
    (h : ∀ ζ, Tendsto (fun n => F n ζ) atTop (𝓝 (G ζ))) (i : V) (η : Conf V) :
    Tendsto (fun n => topple N i (F n) η) atTop (𝓝 (topple N i G η)) := by
  unfold topple
  exact ((h _).const_mul _).add
    (((tendsto_finsetSum _ fun j _ => (h _).const_mul _).add ((h _).const_mul _)).const_mul _)

/-- `stab` is harmonic. -/
lemma harmonic_stab (hN : Admissible N) (f : Conf V → ℝ) : HarmonicOn N W (stab N W f) := by
  intro η i hi ha
  have h1 := tendsto_topple (N := N) (F := fun n => (ostep N W)^[n] (onStable W f))
    (fun ζ => tendsto_stab hN f ζ) i η
  have h2 : Tendsto (fun n => topple N i ((ostep N W)^[n] (onStable W f)) η) atTop
      (𝓝 (stab N W f η)) := by
    have := (tendsto_stab (W := W) hN f η).comp (tendsto_add_atTop_nat 1)
    refine this.congr fun n => ?_
    exact diamond f n η i hi ha
  exact tendsto_nhds_unique h1 h2

theorem stabSpec : StabSpec.{u} := fun _ _ _ _ hN _ f =>
  ⟨harmonic_stab hN f, fun _ h => stab_of_stable h f⟩

/-! ### Minimum principle: the stabilization ends -/

/-- At a state where a harmonic function is least among its successors, it has the same value
at every successor of positive weight. -/
lemma eq_succ_of_min (hN : Admissible N) {H : Conf V → ℝ} {i : V} {η : Conf V} {m : ℝ}
    (hH : topple N i H η = H η) (hm : H η = m) (hge : ∀ mv : Move V, m ≤ H (move i mv η)) :
    (∀ j, 0 < N.P i j → H (jump η i j) = m) ∧
      (0 < 1 - ∑ j, N.P i j → H (leave η i) = m) := by
  have ha : 0 ≤ H (attempt η i) - m := sub_nonneg.mpr (hge none)
  have hl : 0 ≤ H (leave η i) - m := sub_nonneg.mpr (hge (some none))
  have hj : ∀ j, 0 ≤ H (jump η i j) - m := fun j => sub_nonneg.mpr (hge (some (some j)))
  have h0 : topple N i (fun ζ => H ζ + (-m)) η = 0 := by
    rw [topple_add, topple_const, hH, hm]; ring
  unfold topple at h0
  simp only [← sub_eq_add_neg] at h0
  have s0 := sleepProb_pos hN i
  have s1 : 0 < 1 - sleepProb N i := sub_pos.mpr (sleepProb_lt_one hN i)
  have hsum : 0 ≤ ∑ j, N.P i j * (H (jump η i j) - m) :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hN.nonneg i j) (hj j)
  have hsink : 0 ≤ (1 - ∑ j, N.P i j) * (H (leave η i) - m) := mul_nonneg (sink_nonneg hN i) hl
  have h2 := ((add_eq_zero_iff_of_nonneg (mul_nonneg s0.le ha)
    (mul_nonneg s1.le (add_nonneg hsum hsink))).mp h0).2
  have h3 := (mul_eq_zero.mp h2).resolve_left s1.ne'
  obtain ⟨h4, h5⟩ := (add_eq_zero_iff_of_nonneg hsum hsink).mp h3
  constructor
  · intro j hPj
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun k _ => mul_nonneg (hN.nonneg i k) (hj k)).mp h4 j (Finset.mem_univ _)
    have := (mul_eq_zero.mp this).resolve_left hPj.ne'
    linarith
  · intro hs
    have := (mul_eq_zero.mp h5).resolve_left hs.ne'
    linarith

/-- Number of particles on `W`. -/
def massOn (W : Finset V) (η : Conf V) : ℕ := ∑ i ∈ W, count (η i)

lemma massOn_site (W : Finset V) (k : V) (φ : Option ℕ → Option ℕ) (η : Conf V) :
    massOn W (site k φ η) + (if k ∈ W then count (η k) else 0) =
      massOn W η + (if k ∈ W then count (φ (η k)) else 0) := by
  unfold massOn
  by_cases hk : k ∈ W
  · simp only [ite_eq_left hk]
    rw [← Finset.sum_erase_add _ _ hk, ← Finset.sum_erase_add _ _ hk]
    have : ∑ x ∈ W.erase k, count (site k φ η x) = ∑ x ∈ W.erase k, count (η x) :=
      Finset.sum_congr rfl fun x hx => by rw [site_apply_ne (Finset.ne_of_mem_erase hx)]
    rw [this]
    have : site k φ η k = φ (η k) := Function.update_self _ _ _
    rw [this]
    ring
  · simp only [ite_eq_right hk, add_zero]
    exact Finset.sum_congr rfl fun x hx => by
      rw [site_apply_ne (show x ≠ k by rintro rfl; exact hk hx)]

lemma count_dec {o : Option ℕ} (h : 0 < actives o) : count (dec o) + 1 = count o := by
  cases o with
  | none => simp [actives] at h
  | some k =>
    simp only [actives, Option.getD_some] at h
    simp only [dec, actives, Option.getD_some, count]
    omega

lemma massOn_leave {i : V} (hi : i ∈ W) {η : Conf V} (ha : 0 < actives (η i)) :
    massOn W (leave η i) + 1 = massOn W η := by
  have h := massOn_site W i dec η
  simp only [ite_eq_left hi] at h
  have := count_dec ha
  change massOn W (site i dec η) + 1 = massOn W η
  omega

lemma massOn_jump_out {i j : V} (hi : i ∈ W) (hj : j ∉ W) {η : Conf V}
    (ha : 0 < actives (η i)) : massOn W (jump η i j) + 1 = massOn W η := by
  have h := massOn_site W j arrive (leave η i)
  simp only [ite_eq_right hj, add_zero] at h
  change massOn W (site j arrive (leave η i)) + 1 = massOn W η
  rw [h]
  exact massOn_leave hi ha

lemma massOn_jump_in {i j : V} (hi : i ∈ W) (hj : j ∈ W) {η : Conf V}
    (ha : 0 < actives (η i)) : massOn W (jump η i j) = massOn W η := by
  have h := massOn_site W j arrive (leave η i)
  simp only [ite_eq_left hj, count_arrive'] at h
  have := massOn_leave hi ha
  change massOn W (site j arrive (leave η i)) = massOn W η
  omega

/-- Every stabilization ends, with probability one. -/
lemma stab_one (hN : Admissible N) (W : Finset V) (η : Conf V) :
    stab N W (fun _ => 1) η = 1 := by
  set H := stab N W (fun _ => (1 : ℝ)) with hH
  have harm : HarmonicOn N W H := harmonic_stab hN _
  have le1 : H η ≤ 1 := by
    refine le_of_tendsto' (tendsto_stab (W := W) hN (fun _ => 1) η) fun n => ?_
    have := iterate_ostep_mono_on (W := W) hN (m := mass η) (f := onStable W fun _ => 1)
      (g := fun _ => 1) (fun ζ _ => by unfold onStable; split <;> norm_num) n η le_rfl
    rwa [iterate_ostep_const] at this
  refine le_antisymm le1 ?_
  set X : Finset (Conf V) := (finite_mass_le (V := V) (mass η)).toFinset with hX
  have memX : ∀ ζ, ζ ∈ X ↔ mass ζ ≤ mass η := fun ζ => by simp [hX]
  obtain ⟨z, hzX, hmin⟩ := X.exists_min_image H ⟨η, (memX η).mpr le_rfl⟩
  refine le_trans ?_ (hmin η ((memX η).mpr le_rfl))
  by_contra hlt
  push Not at hlt
  set T := X.filter fun ζ => H ζ = H z with hT
  obtain ⟨t, htT, htmin⟩ := T.exists_min_image (massOn W)
    ⟨z, Finset.mem_filter.mpr ⟨hzX, rfl⟩⟩
  obtain ⟨htX, htz⟩ := Finset.mem_filter.mp htT
  have key : ∀ i, Exits N i → ∀ ζ : Conf V, mass ζ ≤ mass η → H ζ = H z → i ∈ W →
      0 < actives (ζ i) → ∃ ξ, mass ξ ≤ mass η ∧ H ξ = H z ∧ massOn W ξ < massOn W ζ := by
    intro i hex
    have step : ∀ (i : V) (ζ : Conf V), mass ζ ≤ mass η → H ζ = H z → i ∈ W →
        0 < actives (ζ i) →
        (∀ j, 0 < N.P i j → H (jump ζ i j) = H z) ∧
          (0 < 1 - ∑ j, N.P i j → H (leave ζ i) = H z) := by
      intro i ζ hm hz hi ha
      exact eq_succ_of_min hN (harm ζ i hi ha) hz
        fun mv => hmin _ ((memX _).mpr ((mass_move_le ha mv).trans hm))
    induction hex with
    | sink i h =>
      intro ζ hm hz hi ha
      have s := sub_pos.mpr h
      refine ⟨leave ζ i, ?_, (step i ζ hm hz hi ha).2 s, ?_⟩
      · exact (mass_move_le ha (some none)).trans hm
      · have := massOn_leave hi ha; omega
    | jump i j h _ ih =>
      intro ζ hm hz hi ha
      have hm' : mass (jump ζ i j) ≤ mass η := (mass_move_le ha (some (some j))).trans hm
      have hz' := (step i ζ hm hz hi ha).1 j h
      by_cases hj : j ∈ W
      · obtain ⟨ξ, a, b, c⟩ := ih (jump ζ i j) hm' hz' hj (actives_jump_target ζ i j)
        exact ⟨ξ, a, b, by rwa [massOn_jump_in hi hj ha] at c⟩
      · refine ⟨jump ζ i j, hm', hz', ?_⟩
        have := massOn_jump_out hi hj ha; omega
  have hun : ¬ StableOn W t := fun hs => by
    have : H t = 1 := stab_of_stable hs _
    rw [htz] at this
    exact absurd this hlt.ne
  obtain ⟨i, hi, ha⟩ := exists_of_not_stableOn hun
  obtain ⟨ξ, a, b, c⟩ := key i (exits_all hN i) t ((memX t).mp htX) htz hi ha
  exact absurd (htmin ξ (Finset.mem_filter.mpr ⟨(memX ξ).mpr a, b⟩)) (not_le.mpr c)

/-! ### B3: harmonic functions are determined by their stable values -/

lemma eq_stab_of_harmonic (hN : Admissible N) {H f : Conf V → ℝ} (hH : HarmonicOn N W H)
    (hf : ∀ η, StableOn W η → H η = f η) : H = stab N W f := by
  funext η
  have fix : ∀ n, (ostep N W)^[n] H = H := fun n => by
    refine Function.iterate_fixed ?_ n
    funext ζ
    by_cases hs : StableOn W ζ
    · rw [ostep_of_stable hs]
    obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) hs
    rw [e, hH ζ c hc hca]
  obtain ⟨C, C0, hC⟩ := exists_bound H (mass η)
  have bound : ∀ n, |H η - (ostep N W)^[n] (onStable W f) η| ≤
      C - C * (ostep N W)^[n] (onStable W fun _ => 1) η := by
    intro n
    have e1 : (ostep N W)^[n] (fun ζ => H ζ + (-1) * onStable W f ζ) η =
        H η - (ostep N W)^[n] (onStable W f) η := by
      rw [iterate_ostep_add, iterate_ostep_smul, fix n]; ring
    have e2 : (ostep N W)^[n] (fun ζ => C + (-C) * onStable W (fun _ => 1) ζ) η =
        C - C * (ostep N W)^[n] (onStable W fun _ => 1) η := by
      rw [iterate_ostep_add, iterate_ostep_smul, iterate_ostep_const]; ring
    have e3 : (ostep N W)^[n] (fun ζ => (-1) * (C + (-C) * onStable W (fun _ => 1) ζ)) η =
        -(C - C * (ostep N W)^[n] (onStable W fun _ => 1) η) := by
      rw [iterate_ostep_smul, ← e2]; ring
    have pt : ∀ ζ : Conf V, mass ζ ≤ mass η →
        |H ζ + (-1) * onStable W f ζ| ≤ C + (-C) * onStable W (fun _ => 1) ζ := by
      intro ζ hζ
      by_cases hs : StableOn W ζ
      · simp [onStable_of_stable hs, hf ζ hs]
      · simpa [onStable_of_unstable hs] using hC ζ hζ
    rw [abs_le, ← e3, ← e1, ← e2]
    constructor
    · exact iterate_ostep_mono_on hN (m := mass η)
        (fun ζ hζ => by have := (abs_le.mp (pt ζ hζ)).1; linarith) n η le_rfl
    · exact iterate_ostep_mono_on hN (m := mass η)
        (fun ζ hζ => (abs_le.mp (pt ζ hζ)).2) n η le_rfl
  have lim1 : Tendsto (fun n => C - C * (ostep N W)^[n] (onStable W fun _ => 1) η) atTop
      (𝓝 (C - C * 1)) := by
    have := tendsto_stab (W := W) hN (fun _ => (1 : ℝ)) η
    rw [stab_one hN W η] at this
    exact tendsto_const_nhds.sub (this.const_mul C)
  rw [mul_one, sub_self] at lim1
  have lim2 : Tendsto (fun n => (ostep N W)^[n] (onStable W f) η) atTop (𝓝 (H η)) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) lim1
    rw [Real.norm_eq_abs, abs_sub_comm]
    exact bound n
  exact tendsto_nhds_unique lim2 (tendsto_stab hN f η)

theorem stabUnique : StabUnique.{u} := fun _ _ _ _ hN _ _ _ hH hf => eq_stab_of_harmonic hN hH hf

/-! ### B4, B5: every legal order -/

lemma pstep_iterate {p : Conf V → V → ℝ} (hp : LegalPolicy W p) (f : Conf V → ℝ) (n : ℕ) :
    (pstep N W p)^[n] (onStable W f) = (ostep N W)^[n] (onStable W f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    funext η
    unfold pstep
    split
    next hs =>
      rw [iterate_onStable_of_stable hs, iterate_onStable_of_stable hs]
    next hs =>
      have : ∀ i, p η i * topple N i ((ostep N W)^[n] (onStable W f)) η =
          p η i * (ostep N W)^[n + 1] (onStable W f) η := by
        intro i
        by_cases h0 : p η i = 0
        · simp [h0]
        obtain ⟨hi, ha⟩ := hp.legal η i h0
        rw [diamond f n η i hi ha]
      simp only [this]
      rw [← Finset.sum_mul, hp.sum_one η hs, one_mul]

theorem anyOrder : AnyOrder.{u} := fun _ _ _ _ hN _ _ hp f η => by
  simp only [pstep_iterate hp]
  exact tendsto_stab hN f η

lemma stable_iff_stableOn (η : Conf V) : Stable η ↔ StableOn Finset.univ η := by
  simp [Stable, StableOn]

lemma ringProb_legal (hN : Admissible N) : LegalPolicy Finset.univ (ringProb N) where
  nonneg := fun η i => ringProb_nonneg hN η i
  sum_one := fun η h => sum_ringProb hN (mt (stable_iff_stableOn η).mp h)
  legal := fun _ _ h => ⟨Finset.mem_univ _,
    Nat.pos_of_ne_zero fun h0 => h (ringProb_eq_zero h0)⟩

lemma step_eq_pstep : step N = pstep N Finset.univ (ringProb N) := by
  funext f η
  unfold pstep
  by_cases h : Stable η
  · rw [step_of_stable h, ite_eq_left ((stable_iff_stableOn η).mp h)]
  · rw [step_of_unstable h, ite_eq_right (mt (stable_iff_stableOn η).mpr h)]

lemma lawFrom_eq_stab (hN : Admissible N) (η : Conf V) (x : V → Bool) :
    lawFrom N η x = stab N Finset.univ (fun ζ => if pattern ζ = x then 1 else 0) η := by
  have hp : patInd x = onStable Finset.univ (fun ζ => if pattern ζ = x then 1 else 0) := by
    funext ζ
    unfold patInd onStable
    by_cases h : Stable ζ
    · rw [ite_eq_left ((stable_iff_stableOn ζ).mp h)]
      simp [h]
    · rw [ite_eq_right (mt (stable_iff_stableOn ζ).mpr h)]
      simp [h]
  refine tendsto_nhds_unique (tendsto_lawFrom hN η x) ?_
  rw [step_eq_pstep, hp]
  exact anyOrder V N hN _ _ (ringProb_legal hN) _ η

theorem lawEqStab : LawEqStab.{u} := fun _ _ _ _ hN η x => lawFrom_eq_stab hN η x

/-! ### B6: inputs may be held -/

lemma stab_addParticle (hN : Admissible N) (i : V) (f : Conf V → ℝ) :
    (fun ζ => stab N W f (addParticle ζ i)) =
      stab N W (fun ζ => stab N W f (addParticle ζ i)) := by
  refine eq_stab_of_harmonic hN (fun η j hj ha => ?_) (fun _ _ => rfl)
  have ha' : 0 < actives (addParticle η i j) := by
    unfold addParticle
    by_cases h : j = i
    · subst h; rw [Function.update_self]; exact actives_arrive_pos _
    · rwa [Function.update_of_ne h]
  change topple N j (fun ζ => stab N W f (addParticle ζ i)) η = stab N W f (addParticle η i)
  rw [← harmonic_stab hN f (addParticle η i) j hj ha']
  unfold topple
  have e : ∀ m : Move V, addParticle (move j m η) i = move j m (addParticle η i) :=
    fun m => (move_addParticle j i ha m).symm
  have ea : addParticle (attempt η j) i = attempt (addParticle η i) j := e none
  have el : addParticle (leave η j) i = leave (addParticle η i) j := e (some none)
  have ej : ∀ k, addParticle (jump η j k) i = jump (addParticle η i) j k :=
    fun k => e (some (some k))
  simp only [ea, el, ej]

theorem heldInput : HeldInput.{u} := fun _ _ _ _ hN _ i f η =>
  congrFun (stab_addParticle hN i f) η

/-! ### B7: an active particle on every site -/

lemma le_of_allOccupied (hN : Admissible N) {H : Conf V → ℝ}
    (hH : HarmonicOn N Finset.univ H) (η : Conf V) (hη : ∀ i, 0 < actives (η i)) :
    H (fun _ => some 1) ≤ H η := by
  classical
  set X : Finset (Conf V) := (finite_mass_le (V := V) (mass η)).toFinset.filter
    fun ζ => ∀ i, 0 < actives (ζ i) with hX
  have memX : ∀ ζ, ζ ∈ X ↔ mass ζ ≤ mass η ∧ ∀ i, 0 < actives (ζ i) := fun ζ => by simp [hX]
  have hηX : η ∈ X := (memX η).mpr ⟨le_rfl, hη⟩
  obtain ⟨z, hzX, hmin⟩ := X.exists_min_image H ⟨η, hηX⟩
  refine le_trans (le_of_eq ?_) (hmin η hηX)
  set T := X.filter fun ζ => H ζ = H z with hT
  obtain ⟨t, htT, htmin⟩ := T.exists_min_image mass ⟨z, Finset.mem_filter.mpr ⟨hzX, rfl⟩⟩
  obtain ⟨htX, htz⟩ := Finset.mem_filter.mp htT
  -- a site with two particles gives a minimiser with fewer particles
  have key : ∀ i, Exits N i → ∀ ζ : Conf V, ζ ∈ X → H ζ = H z → 2 ≤ actives (ζ i) →
      ∃ ξ, ξ ∈ X ∧ H ξ = H z ∧ mass ξ < mass ζ := by
    intro i hex
    have facts : ∀ (i : V) (ζ : Conf V), ζ ∈ X → H ζ = H z → 2 ≤ actives (ζ i) →
        ((∀ j, 0 < N.P i j → H (jump ζ i j) = H z) ∧
          (0 < 1 - ∑ j, N.P i j → H (leave ζ i) = H z)) ∧
        (∀ k, 0 < actives (leave ζ i k)) := by
      intro i ζ hζ hz h2
      obtain ⟨hm, hpos⟩ := (memX ζ).mp hζ
      have ha : 0 < actives (ζ i) := hpos i
      have lpos : ∀ k, 0 < actives (leave ζ i k) := by
        intro k
        unfold leave
        by_cases h : k = i
        · subst h
          rw [Function.update_self]
          simp only [actives, Option.getD_some] at h2 ⊢
          omega
        · rw [Function.update_of_ne h]; exact hpos k
      refine ⟨eq_succ_of_min hN (hH ζ i (Finset.mem_univ _) ha) hz fun mv => ?_, lpos⟩
      refine hmin _ ((memX _).mpr ⟨(mass_move_le ha mv).trans hm, fun k => ?_⟩)
      rcases mv with _ | _ | j
      · change 0 < actives (attempt ζ i k)
        unfold attempt
        by_cases h : k = i
        · subst h
          rw [Function.update_self]
          cases hk : ζ k with
          | none => rw [hk] at h2; simp [actives] at h2
          | some n =>
            rw [hk] at h2
            simp only [actives, Option.getD_some] at h2
            obtain ⟨n', rfl⟩ : ∃ n', n = n' + 2 := ⟨n - 2, by omega⟩
            simp [sleepTry, actives]
        · rw [Function.update_of_ne h]; exact hpos k
      · exact lpos k
      · change 0 < actives (jump ζ i j k)
        unfold jump
        by_cases h : k = j
        · subst h; rw [Function.update_self]; exact actives_arrive_pos _
        · rw [Function.update_of_ne h]; exact lpos k
    induction hex with
    | sink i h =>
      intro ζ hζ hz h2
      obtain ⟨hm, hpos⟩ := (memX ζ).mp hζ
      obtain ⟨⟨_, fl⟩, lpos⟩ := facts i ζ hζ hz h2
      have := mass_leave (hpos i)
      exact ⟨leave ζ i, (memX _).mpr ⟨by omega, lpos⟩, fl (sub_pos.mpr h), by omega⟩
    | jump i j h _ ih =>
      intro ζ hζ hz h2
      obtain ⟨hm, hpos⟩ := (memX ζ).mp hζ
      obtain ⟨⟨fj, _⟩, lpos⟩ := facts i ζ hζ hz h2
      have hmass := mass_jump (hpos i) j
      have htwo : 2 ≤ actives (jump ζ i j j) := by
        unfold jump
        rw [Function.update_self]
        have := lpos j
        cases hc : leave ζ i j with
        | none => simp [arrive, actives]
        | some n =>
          rw [hc] at this
          simp only [actives, Option.getD_some] at this
          simp only [arrive, actives, Option.getD_some]
          omega
      have hX' : jump ζ i j ∈ X := by
        refine (memX _).mpr ⟨by omega, fun k => ?_⟩
        unfold jump
        by_cases hk : k = j
        · subst hk; rw [Function.update_self]; exact actives_arrive_pos _
        · rw [Function.update_of_ne hk]; exact lpos k
      obtain ⟨ξ, a, b, c⟩ := ih (jump ζ i j) hX' (fj j h) htwo
      exact ⟨ξ, a, b, by omega⟩
  have hone : t = fun _ => some 1 := by
    obtain ⟨_, hpos⟩ := (memX t).mp htX
    funext i
    have h1 : ¬ 2 ≤ actives (t i) := fun h2 => by
      obtain ⟨ξ, a, b, c⟩ := key i (exits_all hN i) t htX htz h2
      exact absurd (htmin ξ (Finset.mem_filter.mpr ⟨a, b⟩)) (not_le.mpr c)
    have h0 := hpos i
    cases hi : t i with
    | none => rw [hi] at h0; simp [actives] at h0
    | some n =>
      rw [hi] at h0 h1
      simp only [actives, Option.getD_some] at h0 h1
      congr 1
      omega
  rw [← hone, htz]

lemma eq_of_allOccupied (hN : Admissible N) {H : Conf V → ℝ}
    (hH : HarmonicOn N Finset.univ H) (η : Conf V) (hη : ∀ i, 0 < actives (η i)) :
    H η = H (fun _ => some 1) := by
  refine le_antisymm ?_ (le_of_allOccupied hN hH η hη)
  have hneg : HarmonicOn N Finset.univ (fun ζ => (-1) * H ζ) := fun ζ i hi ha => by
    rw [topple_smul, hH ζ i hi ha]
  have := le_of_allOccupied hN hneg η hη
  linarith

theorem allOccupied : AllOccupied.{u} := fun _ _ _ _ hN _ hH η hη => eq_of_allOccupied hN hH η hη

/-! ### B8: the number of instructions at one site -/

lemma tendsto_reachX (hN : Admissible N) (W : Finset V) (x : V) (hx : x ∈ W) (η : Conf V) :
    Tendsto (fun k => reachX N x (W.erase x) k η) atTop (𝓝 0) := by
  set U := W.erase x with hU
  set S : ℕ → Conf V → ℝ := fun n => (ostep N W)^[n] (onStable W fun _ => 1)
    with hS
  set r : ℕ → Conf V → ℝ := fun n ζ => 1 + (-1) * S n ζ with hr
  have S_le : ∀ n ζ, S n ζ ≤ 1 := fun n ζ => by
    have := iterate_ostep_mono_on (W := W) hN (m := mass ζ)
      (f := onStable W fun _ => 1) (g := fun _ => 1)
      (fun ξ _ => by unfold onStable; split <;> norm_num) n ζ le_rfl
    rwa [iterate_ostep_const] at this
  have r0 : ∀ n ζ, 0 ≤ r n ζ := fun n ζ => by
    have := S_le n ζ; simp only [hr]; linarith
  have rstep : ∀ n ζ i, i ∈ W → 0 < actives (ζ i) → topple N i (r n) ζ = r (n + 1) ζ := by
    intro n ζ i hi ha
    have h1 : topple N i (S n) ζ = S (n + 1) ζ :=
      (diamond (fun _ => (1 : ℝ)) n ζ i hi ha).symm
    simp only [hr, topple_add, topple_smul, topple_const, h1]
  have S_mono : ∀ ζ, Monotone fun n => S n ζ := by
    intro ζ
    refine monotone_nat_of_le_succ fun n => ?_
    simp only [hS]
    rw [Function.iterate_succ_apply]
    refine iterate_ostep_mono_on hN (m := mass ζ) (fun ξ _ => ?_) n ζ le_rfl
    by_cases hs : StableOn W ξ
    · rw [ostep_of_stable hs]
    rw [onStable_of_unstable hs]
    have := ostep_mono_on (W := W) hN (m := mass ξ) (f := fun _ => 0)
      (g := onStable W fun _ => 1)
      (fun θ _ => by unfold onStable; split <;> norm_num) le_rfl
    have z := congrFun (iterate_ostep_const (N := N) (W := W) 0 1) ξ
    simp only [Function.iterate_one] at z
    rwa [z] at this
  have r_anti : ∀ n ζ, r (n + 1) ζ ≤ r n ζ := fun n ζ => by
    have := S_mono ζ (Nat.le_succ n)
    simp only [hr]; linarith
  -- comparison of a stabilization of `U` with the superharmonic function `r n`
  have compare : ∀ (n : ℕ) (g : Conf V → ℝ), (∀ ζ, StableOn U ζ → g ζ ≤ r n ζ) →
      ∀ ζ, stab N U g ζ ≤ r n ζ := by
    intro n g hg ζ
    refine le_of_tendsto' (tendsto_stab (W := U) hN g ζ) fun k => ?_
    have super : ∀ ξ, ostep N U (r n) ξ ≤ r n ξ := fun ξ => by
      by_cases hs : StableOn U ξ
      · rw [ostep_of_stable hs]
      obtain ⟨c, hc, hca, e⟩ := ostep_choice (N := N) hs
      rw [e, rstep n ξ c (Finset.mem_of_mem_erase hc) hca]
      exact r_anti n ξ
    have it : ∀ k ξ, (ostep N U)^[k] (r n) ξ ≤ r n ξ := by
      intro k
      induction k with
      | zero => intro ξ; exact le_rfl
      | succ k ih =>
        intro ξ
        rw [Function.iterate_succ_apply]
        exact (iterate_ostep_mono_on hN (m := mass ξ) (fun θ _ => super θ) k ξ le_rfl).trans (ih ξ)
    refine le_trans (iterate_ostep_mono_on hN (m := mass ζ) (g := r n) (fun ξ _ => ?_) k ζ le_rfl)
      (it k ζ)
    by_cases hs : StableOn U ξ
    · rw [onStable_of_stable hs]; exact hg ξ hs
    · rw [onStable_of_unstable hs]; exact r0 n ξ
  have unstable_x : ∀ ζ : Conf V, 0 < actives (ζ x) → r 0 ζ = 1 := by
    intro ζ ha
    simp [hr, hS, onStable_of_unstable (not_stableOn_of (hx) ha)]
  have upper : ∀ k ζ, reachX N x U (k + 1) ζ ≤ r k ζ := by
    intro k
    induction k with
    | zero =>
      intro ζ
      refine compare 0 _ (fun ξ _ => ?_) ζ
      split
      next ha =>
        change topple N x (fun _ => 1) ξ ≤ r 0 ξ
        rw [topple_const, unstable_x ξ ha]
      next => exact r0 0 ξ
    | succ k ih =>
      intro ζ
      refine compare (k + 1) _ (fun ξ _ => ?_) ζ
      split
      next ha =>
        rw [← rstep k ξ x hx ha]
        exact topple_mono hN x ih ξ
      next => exact r0 (k + 1) ξ
  have lower : ∀ k ζ, 0 ≤ reachX N x U k ζ := by
    intro k
    induction k with
    | zero => intro ζ; exact zero_le_one
    | succ k ih =>
      intro ζ
      refine ge_of_tendsto' (tendsto_stab (W := U) hN _ ζ) fun m => ?_
      have := iterate_ostep_mono_on (W := U) hN (m := mass ζ) (f := fun _ => 0)
        (g := onStable U fun ξ => if 0 < actives (ξ x) then topple N x (reachX N x U k) ξ else 0)
        (fun ξ _ => by
          simp only [onStable]
          split_ifs
          · have := topple_mono hN x (f := fun _ => 0) (g := reachX N x U k) ih ξ
            rwa [topple_const] at this
          all_goals exact le_rfl) m ζ le_rfl
      rwa [iterate_ostep_const] at this
  have rlim : Tendsto (fun k => r k η) atTop (𝓝 0) := by
    have h := tendsto_stab (W := W) hN (fun _ => (1 : ℝ)) η
    rw [stab_one hN W η] at h
    have := (tendsto_const_nhds (x := (1 : ℝ))).add (h.const_mul (-1))
    have e : (1 : ℝ) + (-1) * 1 = 0 := by norm_num
    rwa [e] at this
  refine (tendsto_add_atTop_iff_nat 1).mp ?_
  exact squeeze_zero (fun k => lower (k + 1) η) (fun k => upper k η) rlim

theorem tailAtSite : TailAtSite.{u} := fun _ _ _ _ hN x η =>
  tendsto_reachX hN Finset.univ x (Finset.mem_univ _) η

/-! ### B9: the restricted network -/

theorem restrictStab : RestrictStab.{u} := by
  intro V _ _ N hN U f η
  have hNU : Admissible (N.restrict U) := restrictAdmissible V N hN U
  set H := stab (N.restrict U) Finset.univ f with hH
  have harm : HarmonicOn (N.restrict U) Finset.univ H := harmonic_stab hNU f
  set res : Conf V → Conf U := fun ζ u => ζ u with hres
  have r_att : ∀ (ζ : Conf V) (i : U), res (attempt ζ i) = attempt (res ζ) i := by
    intro ζ i
    funext u
    simp only [hres, attempt, Function.update_apply, Subtype.ext_iff]
  have r_leave : ∀ (ζ : Conf V) (i : U), res (leave ζ i) = leave (res ζ) i := by
    intro ζ i
    funext u
    simp only [hres, leave, Function.update_apply, Subtype.ext_iff]
  have r_in : ∀ (ζ : Conf V) (i j : U), res (jump ζ i j) = jump (res ζ) i j := by
    intro ζ i j
    funext u
    simp only [hres, jump, leave, Function.update_apply, Subtype.ext_iff]
  have r_out : ∀ (ζ : Conf V) (i : U) (j : V), j ∉ U → res (jump ζ i j) = leave (res ζ) i := by
    intro ζ i j hj
    rw [← r_leave]
    funext u
    have : (u : V) ≠ j := fun h => hj (h ▸ u.2)
    simp only [hres, jump, Function.update_of_ne this]
  have key : (fun ζ => H (res ζ)) = stab N U (fun ζ => f (res ζ)) := by
    refine eq_stab_of_harmonic hN (fun ζ i hi ha => ?_) (fun ζ hs => ?_)
    · have h := harm (res ζ) ⟨i, hi⟩ (Finset.mem_univ _) ha
      refine Eq.trans ?_ h
      have e1 := r_att ζ ⟨i, hi⟩
      have e2 := r_leave ζ ⟨i, hi⟩
      have hsplit : ∀ g : V → ℝ, ∑ j, g j = ∑ j : U, g j + ∑ j ∈ Uᶜ, g j := fun g => by
        rw [Finset.sum_coe_sort U g, Finset.sum_add_sum_compl]
      have s1 : ∑ j, N.P i j * H (res (jump ζ i j)) =
          (∑ j : U, N.P i j * H (jump (res ζ) ⟨i, hi⟩ j)) +
            (∑ j ∈ Uᶜ, N.P i j) * H (leave (res ζ) ⟨i, hi⟩) := by
        rw [hsplit fun j => N.P i j * H (res (jump ζ i j)), Finset.sum_mul]
        congr 1
        · exact Finset.sum_congr rfl fun j _ => by rw [r_in ζ ⟨i, hi⟩ j]
        · exact Finset.sum_congr rfl fun j hj => by
            rw [r_out ζ ⟨i, hi⟩ j (Finset.mem_compl.mp hj)]
      have s2 : ∑ j, N.P i j = (∑ j : U, N.P i j) + ∑ j ∈ Uᶜ, N.P i j :=
        hsplit fun j => N.P i j
      have hP : ∀ j : U, (N.restrict U).P ⟨i, hi⟩ j = N.P i j := fun j => rfl
      have hs : sleepProb (N.restrict U) ⟨i, hi⟩ = sleepProb N i := rfl
      unfold topple
      simp only [hP, hs]
      rw [s1, s2, e1, e2]
      ring
    · have : StableOn Finset.univ (res ζ) := fun u _ => hs u u.2
      exact stab_of_stable this f
  exact (congrFun key η).symm

end ArwMonotonicity
