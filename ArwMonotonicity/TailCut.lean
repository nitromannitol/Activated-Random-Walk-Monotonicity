/-
Pieces F2 and F3: the second operation on the tails and the shift by one
jump at `x`. The number of particles at the held site `x` only grows while `R` is
stabilized.
-/
import ArwMonotonicity.Avoid

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R : Finset V} {x : V}

/-! ### The held site -/

lemma arrive_held {o : Option ℕ} (h : o ≠ none) :
    arrive o ≠ none ∧ actives (arrive o) = actives o + 1 := by
  cases o with
  | none => exact absurd rfl h
  | some k => simp [arrive, actives]

lemma addParticle_held {η : Conf V} (h : η x ≠ none) (j : V) :
    addParticle η j x ≠ none ∧ actives (η x) ≤ actives (addParticle η j x) := by
  unfold addParticle
  by_cases e : x = j
  · subst e
    rw [Function.update_self]
    exact ⟨(arrive_held h).1, by rw [(arrive_held h).2]; omega⟩
  · rw [Function.update_of_ne e]
    exact ⟨h, le_rfl⟩

lemma move_held {η : Conf V} (h : η x ≠ none) {i : V} (hi : i ≠ x) (m : Move V) :
    move i m η x ≠ none ∧ actives (η x) ≤ actives (move i m η x) := by
  have e : site i (localMap m) η x = η x := by
    unfold site
    rw [Function.update_of_ne hi.symm]
  rw [move_eq]
  cases target m with
  | none =>
    change site i (localMap m) η x ≠ none ∧ _ ≤ actives (site i (localMap m) η x)
    rw [e]; exact ⟨h, le_rfl⟩
  | some j =>
    have := addParticle_held (η := site i (localMap m) η) (x := x) (by rw [e]; exact h) j
    rw [e] at this
    exact this

/-! ### `proj` on the stable states -/

lemma proj_empty {i : V} (g : Conf V → ℝ) {η : Conf V} (hs : StableOn R η) (h0 : η i = some 0) :
    proj N R ∅ i g η = g η := by
  have hs' : StableOn (R.erase i) η := fun k hk => hs k (Finset.mem_of_mem_erase hk)
  unfold proj avoid
  rw [ite_eq_left h0, stab_of_stable hs', ite_eq_left]
  intro d hd
  rw [Finset.mem_insert] at hd
  rcases hd with rfl | hd
  · exact h0
  · simp at hd

lemma proj_asleep {i : V} (g : Conf V → ℝ) {η : Conf V} (h0 : η i = none) :
    proj N R ∅ i g η = -((1 - sleepProb N i) / sleepProb N i) *
      sendOut N i (avoid N (R.erase i) (insert i ∅) g) (emptyAt i η) := by
  unfold proj
  rw [ite_eq_right (by simp [h0]), ite_eq_left h0]

lemma stable_cases {i : V} (hi : i ∈ R) {η : Conf V} (hs : StableOn R η) :
    η i = some 0 ∨ η i = none := by
  have := hs i hi
  cases h : η i with
  | none => exact Or.inr rfl
  | some k =>
    rw [h] at this
    have hk : k = 0 := this
    exact Or.inl (by rw [hk])

lemma ratio_nonneg (hN : Admissible N) (i : V) : 0 ≤ (1 - sleepProb N i) / sleepProb N i :=
  div_nonneg (sub_nonneg.2 (sleepProb_lt_one hN i).le) (sleepProb_pos hN i).le

lemma sendOut_mono (hN : Admissible N) (i : V) {F G : Conf V → ℝ} {η : Conf V}
    (h : ∀ j, F (addParticle η j) ≤ G (addParticle η j)) (h' : F η ≤ G η) :
    sendOut N i F η ≤ sendOut N i G η :=
  add_le_add
    (Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (hN.nonneg _ _))
    (mul_le_mul_of_nonneg_left h' (sub_nonneg.2 (hN.row_le_one i)))

/-- Keeping `x` free of sleepers is an invariant, enough to compare tests after `avoid`. -/
lemma avoid_nonneg (hN : Admissible N) (hx : x ∉ R) {i : V} (hi : i ∈ R) {g : Conf V → ℝ}
    (hg : ∀ η, StableOn R η → η x ≠ none → 0 ≤ g η) {ξ : Conf V} (hξ : ξ x ≠ none) :
    0 ≤ avoid N (R.erase i) (insert i ∅) g ξ := by
  have e : avoid N (R.erase i) (insert i ∅) g ξ = stab N (R.erase i)
      (fun ζ => if ζ x ≠ none then
        (if ∀ d ∈ insert i (∅ : Finset V), ζ d = some 0 then g ζ else 0) else 0) ξ := by
    refine stab_congr_on (fun ζ => ζ x ≠ none) (fun ζ hζ k hk _ m => ?_) (fun ζ hζ _ => ?_) hξ
    · exact (move_held hζ (fun c => hx (c ▸ Finset.mem_of_mem_erase hk)) m).1
    · rw [ite_eq_left hζ]
  rw [e]
  refine stab_nonneg hN (fun ζ hs => ?_) ξ
  split
  next hζ =>
    split
    next hd =>
      have h0 : ζ i = some 0 := hd i (Finset.mem_insert_self _ _)
      refine hg ζ (fun k hk => ?_) hζ
      by_cases c : k = i
      · subst c; simp [h0, actives]
      · exact hs k (Finset.mem_erase.2 ⟨c, hk⟩)
    next => exact le_rfl
  next => exact le_rfl

/-! ### F2 -/

theorem tailCut : TailCut.{u} := by
  intro V _ _ N hN R x hx μ h b
  set cut : (Conf V → ℝ) → Conf V → ℝ :=
    fun g ζ => if b ≤ actives (ζ x) then g ζ else 0 with hcut
  change InTailCone N R x (fun g => μ (cut g))
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ h.lin with hL
  have cadd : ∀ f g, cut (f + g) = cut f + cut g := fun f g => by
    funext ζ; simp only [hcut, Pi.add_apply]; split <;> simp
  have csmul : ∀ (c : ℝ) f, cut (c • f) = c • cut f := fun c f => by
    funext ζ; simp only [hcut, Pi.smul_apply]; split <;> simp
  refine ⟨⟨fun f g => ?_, fun c f => ?_⟩, fun g hg => ?_, fun i hi g hg => ?_⟩
  · change L (cut (f + g)) = L (cut f) + L (cut g)
    rw [cadd, map_add]
  · change L (cut (c • f)) = c • L (cut f)
    rw [csmul, map_smul]
  · refine h.nonneg _ fun η hs hη => ?_
    simp only [hcut]
    split
    · exact hg η hs hη
    · exact le_rfl
  have test : TailTest R x (cut g) := by
    refine ⟨fun η ζ e => ?_, fun η hs hη => ?_, fun η hs hη => ?_⟩
    · simp only [hcut]
      rw [e x (Finset.mem_insert_self _ _), hg.reads η ζ e]
    · simp only [hcut]
      split
      · exact hg.nonneg η hs hη
      · exact le_rfl
    · have ha := arrive_held hη
      have e : addParticle η x x = arrive (η x) := by simp [addParticle]
      have hs' : StableOn R (addParticle η x) := fun k hk => by
        have : k ≠ x := fun c => hx (c ▸ hk)
        rw [addParticle, Function.update_of_ne this]; exact hs k hk
      simp only [hcut, e, ha.2]
      split
      next hb =>
        rw [ite_eq_left (by omega)]
        exact hg.mono η hs hη
      next =>
        split
        · exact hg.nonneg _ hs' (by rw [e]; exact ha.1)
        · exact le_rfl
  have h1 := h.proj i hi _ test
  have h2 : 0 ≤ L (cut (proj N R ∅ i g) - proj N R ∅ i (cut g)) := by
    refine h.nonneg _ fun η hs hη => ?_
    rw [Pi.sub_apply, sub_nonneg]
    have hix : i ≠ x := fun c => hx (c ▸ hi)
    rcases stable_cases hi hs with h0 | h0
    · rw [proj_empty _ hs h0]
      simp only [hcut]
      rw [proj_empty _ hs h0]
    have ex : emptyAt i η x = η x := by rw [emptyAt, Function.update_of_ne hix.symm]
    set ξ := emptyAt i η with hξ
    have hξx : ξ x ≠ none := by rw [ex]; exact hη
    -- with enough particles at `x` already, the cut does nothing
    have same : ∀ θ : Conf V, θ x ≠ none → b ≤ actives (θ x) →
        avoid N (R.erase i) (insert i ∅) (cut g) θ = avoid N (R.erase i) (insert i ∅) g θ := by
      intro θ hθ hb
      refine stab_congr_on (fun ζ => ζ x ≠ none ∧ b ≤ actives (ζ x))
        (fun ζ hζ k hk _ m => ?_) (fun ζ hζ _ => ?_) ⟨hθ, hb⟩
      · have := move_held hζ.1 (fun c => hx (c ▸ Finset.mem_of_mem_erase hk)) m
        exact ⟨this.1, hζ.2.trans this.2⟩
      · simp only [hcut, ite_eq_left hζ.2]
    have pos : ∀ θ : Conf V, θ x ≠ none → 0 ≤ avoid N (R.erase i) (insert i ∅) (cut g) θ :=
      fun θ hθ => avoid_nonneg hN hx hi test.nonneg hθ
    rw [proj_asleep _ h0]
    simp only [hcut]
    split
    next hb =>
      rw [proj_asleep _ h0]
      refine le_of_eq ?_
      change -((1 - sleepProb N i) / sleepProb N i) *
          sendOut N i (avoid N (R.erase i) (insert i ∅) (cut g)) ξ =
        -((1 - sleepProb N i) / sleepProb N i) *
          sendOut N i (avoid N (R.erase i) (insert i ∅) g) ξ
      have hbξ : b ≤ actives (ξ x) := by rw [ex]; exact hb
      congr 1
      unfold sendOut
      rw [same ξ hξx hbξ, Finset.sum_congr rfl fun j _ => by
        rw [same _ (addParticle_held hξx j).1 (hbξ.trans (addParticle_held hξx j).2)]]
    next =>
      refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ratio_nonneg hN i)) ?_
      have := sendOut_mono hN i (F := fun _ => (0 : ℝ))
        (G := avoid N (R.erase i) (insert i ∅) (cut g)) (η := ξ)
        (fun j => pos _ (addParticle_held hξx j).1) (pos ξ hξx)
      simpa [sendOut] using this
  rw [map_sub] at h2
  change 0 ≤ L (proj N R ∅ i (cut g)) at h1
  change 0 ≤ L (cut (proj N R ∅ i g))
  linarith

/-! ### F3 -/

lemma leave_held {η : Conf V} (ha : 1 ≤ actives (η x)) : addParticle (leave η x) x = η := by
  obtain ⟨k, hk⟩ : ∃ k, η x = some (k + 1) := by
    cases h : η x with
    | none => rw [h] at ha; simp [actives] at ha
    | some n =>
      cases n with
      | zero => rw [h] at ha; simp [actives] at ha
      | succ k => exact ⟨k, rfl⟩
  unfold addParticle leave
  rw [Function.update_self, Function.update_idem]
  refine Function.update_eq_self_iff.2 ?_
  rw [hk]; rfl

lemma leave_add_held {η : Conf V} (h : η x ≠ none) : leave (addParticle η x) x = η := by
  obtain ⟨k, hk⟩ := Option.ne_none_iff_exists'.1 h
  unfold addParticle leave
  rw [Function.update_self, Function.update_idem]
  refine Function.update_eq_self_iff.2 ?_
  rw [hk]; rfl

lemma stable_leave (hx : x ∉ R) {η : Conf V} (hs : StableOn R η) : StableOn R (leave η x) :=
  fun k hk => by
    have : k ≠ x := fun c => hx (c ▸ hk)
    rw [leave, Function.update_of_ne this]; exact hs k hk

theorem tailShift : TailShift.{u} := by
  intro V _ _ N hN R x hx μ h
  set sh : (Conf V → ℝ) → Conf V → ℝ :=
    fun g ζ => if 1 ≤ actives (ζ x) then g (leave ζ x) else 0 with hsh
  change InTailCone N R x (fun g => μ (sh g))
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ h.lin with hL
  have sadd : ∀ f g, sh (f + g) = sh f + sh g := fun f g => by
    funext ζ; simp only [hsh, Pi.add_apply]; split <;> simp
  have ssmul : ∀ (c : ℝ) f, sh (c • f) = c • sh f := fun c f => by
    funext ζ; simp only [hsh, Pi.smul_apply]; split <;> simp
  have left : ∀ η : Conf V, η x ≠ none → 1 ≤ actives (η x) → leave η x x ≠ none :=
    fun η _ _ => by simp [leave]
  refine ⟨⟨fun f g => ?_, fun c f => ?_⟩, fun g hg => ?_, fun i hi g hg => ?_⟩
  · change L (sh (f + g)) = L (sh f) + L (sh g)
    rw [sadd, map_add]
  · change L (sh (c • f)) = c • L (sh f)
    rw [ssmul, map_smul]
  · refine h.nonneg _ fun η hs hη => ?_
    simp only [hsh]
    split
    next ha => exact hg _ (stable_leave hx hs) (left η hη ha)
    next => exact le_rfl
  have test : TailTest R x (sh g) := by
    refine ⟨fun η ζ e => ?_, fun η hs hη => ?_, fun η hs hη => ?_⟩
    · simp only [hsh]
      have ex := e x (Finset.mem_insert_self _ _)
      have : g (leave η x) = g (leave ζ x) := by
        refine hg.reads _ _ fun k hk => ?_
        unfold leave
        by_cases c : k = x
        · subst c
          simp [ex]
        · rw [Function.update_of_ne c, Function.update_of_ne c, e k hk]
      rw [ex, this]
    · simp only [hsh]
      split
      next ha => exact hg.nonneg _ (stable_leave hx hs) (left η hη ha)
      next => exact le_rfl
    · have ha := arrive_held hη
      have e : addParticle η x x = arrive (η x) := by simp [addParticle]
      simp only [hsh]
      rw [ite_eq_left (show 1 ≤ actives (addParticle η x x) by rw [e, ha.2]; omega),
        leave_add_held hη]
      split
      next h1 =>
        have := hg.mono _ (stable_leave hx hs) (left η hη h1)
        rwa [leave_held h1] at this
      next => exact hg.nonneg η hs hη
  have h1 := h.proj i hi _ test
  have h2 : 0 ≤ L (sh (proj N R ∅ i g) - proj N R ∅ i (sh g)) := by
    refine h.nonneg _ fun η hs hη => ?_
    rw [Pi.sub_apply, sub_nonneg]
    have hix : i ≠ x := fun c => hx (c ▸ hi)
    have ex : emptyAt i η x = η x := by rw [emptyAt, Function.update_of_ne hix.symm]
    set ξ := emptyAt i η with hξ
    have hξx : ξ x ≠ none := by rw [ex]; exact hη
    have hlv : 1 ≤ actives (η x) → leave η x i = η i := fun _ => by
      rw [leave, Function.update_of_ne hix]
    rcases stable_cases hi hs with h0 | h0
    · rw [proj_empty _ hs h0]
      simp only [hsh]
      split
      next ha => rw [proj_empty _ (stable_leave hx hs) (by rw [hlv ha, h0])]
      next => exact le_rfl
    -- with a particle at `x` already, the jump can be made before or after
    have same : ∀ θ : Conf V, θ x ≠ none → 1 ≤ actives (θ x) →
        avoid N (R.erase i) (insert i ∅) (sh g) θ =
          avoid N (R.erase i) (insert i ∅) g (leave θ x) := by
      intro θ hθ ha
      have hxW : x ∉ R.erase i := fun c => hx (Finset.mem_of_mem_erase c)
      set F : Conf V → ℝ :=
        fun ζ => if ∀ d ∈ insert i (∅ : Finset V), ζ d = some 0 then sh g ζ else 0 with hF
      change stab N (R.erase i) F θ = stab N (R.erase i)
        (fun ζ => if ∀ d ∈ insert i (∅ : Finset V), ζ d = some 0 then g ζ else 0) (leave θ x)
      conv_lhs => rw [← leave_held ha]
      rw [heldInput V N hN (R.erase i) x F (leave θ x)]
      have e1 : stab N (R.erase i) (fun ζ => stab N (R.erase i) F (addParticle ζ x))
          (leave θ x) = stab N (R.erase i) (fun ζ => F (addParticle ζ x)) (leave θ x) := by
        refine stab_congr (fun ζ hs => stab_of_stable (fun k hk => ?_) _) _
        have : k ≠ x := fun c => hxW (c ▸ hk)
        rw [addParticle, Function.update_of_ne this]; exact hs k hk
      rw [e1]
      refine stab_congr_on (fun ζ => ζ x ≠ none) (fun ζ hζ k hk _ m => ?_) (fun ζ hζ _ => ?_)
        (left θ hθ ha)
      · exact (move_held hζ (fun c => hxW (c ▸ hk)) m).1
      · have ha' := arrive_held hζ
        have e : addParticle ζ x x = arrive (ζ x) := by simp [addParticle]
        have d : (∀ d ∈ insert i (∅ : Finset V), addParticle ζ x d = some 0) ↔
            ∀ d ∈ insert i (∅ : Finset V), ζ d = some 0 := by
          refine forall₂_congr fun k hk => ?_
          have : k = i := by simpa using hk
          rw [addParticle, Function.update_of_ne (this ▸ hix)]
        simp only [hF, hsh, d]
        rw [ite_eq_left (show 1 ≤ actives (addParticle ζ x x) by rw [e, ha'.2]; omega),
          leave_add_held hζ]
    have pos : ∀ θ : Conf V, θ x ≠ none → 0 ≤ avoid N (R.erase i) (insert i ∅) (sh g) θ :=
      fun θ hθ => avoid_nonneg hN hx hi test.nonneg hθ
    rw [proj_asleep _ h0]
    simp only [hsh]
    split
    next ha =>
      rw [proj_asleep _ (by rw [hlv ha, h0])]
      refine le_of_eq ?_
      have eξ : emptyAt i (leave η x) = leave ξ x := by
        rw [hξ]
        unfold emptyAt leave
        rw [Function.update_comm hix, Function.update_of_ne hix.symm]
      rw [eξ]
      have haξ : 1 ≤ actives (ξ x) := by rw [ex]; exact ha
      have comm : ∀ j, leave (addParticle ξ j) x = addParticle (leave ξ x) j := by
        intro j
        by_cases c : j = x
        · subst c
          rw [leave_add_held hξx, leave_held haξ]
        · unfold leave addParticle
          rw [Function.update_of_ne (Ne.symm c), Function.update_of_ne c,
            Function.update_comm c]
      congr 1
      unfold sendOut
      rw [same ξ hξx haξ, Finset.sum_congr rfl fun j _ => by
        rw [same _ (addParticle_held hξx j).1 (haξ.trans (addParticle_held hξx j).2), comm]]
    next =>
      refine mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (ratio_nonneg hN i)) ?_
      have := sendOut_mono hN i (F := fun _ => (0 : ℝ))
        (G := avoid N (R.erase i) (insert i ∅) (sh g)) (η := ξ)
        (fun j => pos _ (addParticle_held hξx j).1) (pos ξ hξx)
      simpa [sendOut] using this
  rw [map_sub] at h2
  change 0 ≤ L (proj N R ∅ i (sh g)) at h1
  change 0 ≤ L (sh (proj N R ∅ i g))
  linarith

end ArwMonotonicity
