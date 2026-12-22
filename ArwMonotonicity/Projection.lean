/-
Activated random walk: the projection which avoids a site commutes with every legal instruction
(`ProjHarmonic`).
-/
import ArwMonotonicity.Avoid

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R D W : Finset V}

/-! ### Moves and additions, site by site -/

lemma addParticle_apply_self (η : Conf V) (i : V) : addParticle η i i = arrive (η i) := by
  unfold addParticle; rw [Function.update_self]

lemma addParticle_apply_ne (η : Conf V) {i k : V} (h : k ≠ i) : addParticle η i k = η k := by
  unfold addParticle; rw [Function.update_of_ne h]

lemma addParticle_comm (η : Conf V) (i j : V) :
    addParticle (addParticle η i) j = addParticle (addParticle η j) i := by
  by_cases h : i = j
  · subst h; rfl
  funext k
  unfold addParticle
  rw [Function.update_of_ne (Ne.symm h), Function.update_of_ne h]
  exact congrFun (Function.update_comm h _ _ η) k

lemma emptyAt_apply_self (η : Conf V) (i : V) : emptyAt i η i = some 0 := by
  unfold emptyAt; rw [Function.update_self]

lemma emptyAt_apply_ne (η : Conf V) {i k : V} (h : k ≠ i) : emptyAt i η k = η k := by
  unfold emptyAt; rw [Function.update_of_ne h]

lemma emptyAt_of_empty {η : Conf V} {i : V} (h : η i = some 0) : emptyAt i η = η := by
  unfold emptyAt; rw [← h, Function.update_eq_self]

lemma emptyAt_comm (η : Conf V) (i j : V) : emptyAt i (emptyAt j η) = emptyAt j (emptyAt i η) := by
  by_cases h : i = j
  · subst h; rfl
  unfold emptyAt; exact Function.update_comm (Ne.symm h) _ _ η

lemma emptyAt_addParticle_ne (η : Conf V) {i j : V} (h : j ≠ i) :
    emptyAt i (addParticle η j) = addParticle (emptyAt i η) j := by
  unfold emptyAt addParticle
  rw [Function.update_of_ne h]
  exact Function.update_comm h _ _ η

lemma arrive_ne_empty (o : Option ℕ) : arrive o ≠ some 0 := by cases o <;> simp [arrive]

lemma arrive_ne_sleeper (o : Option ℕ) : arrive o ≠ none := by cases o <;> simp [arrive]

lemma addParticle_ne_empty {η : Conf V} {d : V} (h : η d ≠ some 0) (j : V) :
    addParticle η j d ≠ some 0 := by
  by_cases hd : d = j
  · subst hd; rw [addParticle_apply_self]; exact arrive_ne_empty _
  · rwa [addParticle_apply_ne _ hd]

lemma move_apply_of_ne (m : Move V) {k d : V} (h : d ≠ k) (η : Conf V) :
    move k m η d = η d ∨ move k m η d = arrive (η d) := by
  rw [move_eq]
  have e : site k (localMap m) η d = η d := by unfold site; rw [Function.update_of_ne h]
  cases ht : target m with
  | none => left; exact e
  | some j =>
    by_cases hj : d = j
    · subst hj; right
      change Function.update (site k (localMap m) η) d (arrive (site k (localMap m) η d)) d = _
      rw [Function.update_self, e]
    · left
      change Function.update (site k (localMap m) η) j _ d = _
      rw [Function.update_of_ne hj, e]

lemma move_ne_empty (m : Move V) {k d : V} (h : d ≠ k) {η : Conf V} (hd : η d ≠ some 0) :
    move k m η d ≠ some 0 := by
  rcases move_apply_of_ne m h η with e | e <;> rw [e]
  exacts [hd, arrive_ne_empty _]

lemma move_ne_sleeper (m : Move V) {k d : V} (h : d ≠ k) {η : Conf V} (hd : η d ≠ none) :
    move k m η d ≠ none := by
  rcases move_apply_of_ne m h η with e | e <;> rw [e]
  exacts [hd, arrive_ne_sleeper _]

lemma actives_move_pos (m : Move V) {k d : V} (h : d ≠ k) {η : Conf V} (hd : 0 < actives (η d)) :
    0 < actives (move k m η d) := by
  rcases move_apply_of_ne m h η with e | e <;> rw [e]
  exacts [hd, actives_arrive_pos _]

lemma move_emptyAt (m : Move V) {k i : V} (h : k ≠ i) {η : Conf V} (hk : 0 < actives (η k))
    (ht : target m ≠ some i) : emptyAt i (move k m η) = move k m (emptyAt i η) := by
  have hk' : 0 < actives (emptyAt i η k) := by rwa [emptyAt_apply_ne _ h]
  have e : site k (localMap m) (emptyAt i η) = emptyAt i (site k (localMap m) η) := by
    unfold site
    rw [emptyAt_apply_ne _ h]
    unfold emptyAt
    exact Function.update_comm (Ne.symm h) _ _ η
  rw [move_eq, move_eq, e]
  cases hm : target m with
  | none => rfl
  | some j =>
    exact emptyAt_addParticle_ne _ (fun c => ht (by rw [hm, c]))

/-! ### `avoid` -/

/-- A held site of `D` which is not empty stays so: weight zero. -/
lemma avoid_eq_zero (hN : Admissible N) (g : Conf V → ℝ) {d : V} (hd : d ∈ D) (hdR : d ∉ R)
    {η : Conf V} (h : η d ≠ some 0) : avoid N R D g η = 0 := by
  unfold avoid
  rw [stab_congr_on (fun ζ => ζ d ≠ some 0)
    (fun ζ hζ k hk _ m => move_ne_empty m (fun c : d = k => hdR (c ▸ hk)) hζ)
    (g := fun _ => 0) (fun ζ hζ _ => ite_eq_right (fun c => hζ (c d hd))) h, stab_const hN]

lemma harmonic_avoid (hN : Admissible N) (g : Conf V → ℝ) : HarmonicOn N R (avoid N R D g) :=
  harmonic_stab hN _

/-! ### `sendOut` -/

lemma sendOut_eq_zero {F : Conf V → ℝ} {d : V} (hF : ∀ ζ : Conf V, ζ d ≠ some 0 → F ζ = 0)
    (i : V) {ξ : Conf V} (h : ξ d ≠ some 0) : sendOut N i F ξ = 0 := by
  have : ∀ j, F (addParticle ξ j) = 0 := fun j => hF _ (addParticle_ne_empty h j)
  simp [sendOut, this, hF ξ h]

/-- Sending a particle out commutes with a legal instruction. -/
lemma harmonic_addParticle {F : Conf V → ℝ} (hF : HarmonicOn N W F) (j : V) :
    HarmonicOn N W (fun ξ => F (addParticle ξ j)) := by
  intro η k hk ha
  change topple N k (fun ξ => F (addParticle ξ j)) η = F (addParticle η j)
  rw [← hF (addParticle η j) k hk (active_addParticle ha j)]
  exact (congrArg₂ (· + ·) (congrArg (sleepProb N k * F ·) (move_addParticle k j ha none).symm)
    (congrArg ((1 - sleepProb N k) * ·) (congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun l _ => congrArg (N.P k l * F ·)
        (move_addParticle k j ha (some (some l))).symm)
      (congrArg ((1 - ∑ l, N.P k l) * F ·) (move_addParticle k j ha (some none)).symm))))

lemma topple_finsetSum (k : V) {ι : Type*} (s : Finset ι) (f : ι → Conf V → ℝ) (η : Conf V) :
    topple N k (fun ζ => ∑ a ∈ s, f a ζ) η = ∑ a ∈ s, topple N k (f a) η := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [topple]
  | insert a s ha ih => simp only [Finset.sum_insert ha, topple_add, ih]

lemma harmonic_add {f g : Conf V → ℝ} (hf : HarmonicOn N W f) (hg : HarmonicOn N W g) :
    HarmonicOn N W (fun ζ => f ζ + g ζ) := fun η k hk ha => by
  rw [topple_add, hf η k hk ha, hg η k hk ha]

lemma harmonic_smul (c : ℝ) {f : Conf V → ℝ} (hf : HarmonicOn N W f) :
    HarmonicOn N W (fun ζ => c * f ζ) := fun η k hk ha => by
  rw [topple_smul, hf η k hk ha]

lemma harmonic_sendOut {F : Conf V → ℝ} (hF : HarmonicOn N W F) (i : V) :
    HarmonicOn N W (sendOut N i F) := by
  refine harmonic_add (fun η k hk ha => ?_) (harmonic_smul _ hF)
  rw [topple_finsetSum]
  exact Finset.sum_congr rfl fun j _ => harmonic_smul _ (harmonic_addParticle hF j) η k hk ha

/-! ### C1 -/

theorem projHarmonic : ProjHarmonic.{u} := by
  intro V _ _ N hN R D i hi _ g η k hk ha
  set G := avoid N (R.erase i) (insert i D) g with hG
  set c : ℝ := -((1 - sleepProb N i) / sleepProb N i) with hc
  have hGz : ∀ ζ : Conf V, ζ i ≠ some 0 → G ζ = 0 := fun ζ h =>
    avoid_eq_zero hN g (Finset.mem_insert_self i D) (Finset.notMem_erase i R) h
  have hSz : ∀ ξ : Conf V, ξ i ≠ some 0 → sendOut N i G ξ = 0 := fun ξ h =>
    sendOut_eq_zero hGz i h
  have hP0 : ∀ ζ : Conf V, ζ i = some 0 → proj N R D i g ζ = G ζ := fun ζ h => by
    simp only [proj, ite_eq_left h, ← hG]
  have hPs : ∀ ζ : Conf V, ζ i = none →
      proj N R D i g ζ = c * sendOut N i G (emptyAt i ζ) := fun ζ h => by
    simp only [proj, h, reduceCtorEq, ite_false, ite_true, ← hG, ← hc]
  have hPa : ∀ ζ : Conf V, 0 < actives (ζ i) → proj N R D i g ζ = 0 := fun ζ h => by
    have h0 : ζ i ≠ some 0 := fun e => by simp [e, actives] at h
    have h1 : ζ i ≠ none := fun e => by simp [e, actives] at h
    simp only [proj, ite_eq_right h0, ite_eq_right h1]
  by_cases hki : k = i
  · subst hki
    obtain ⟨n, hn⟩ : ∃ n, η k = some (n + 1) := by
      cases h : η k with
      | none => simp [h, actives] at ha
      | some m =>
        cases m with
        | zero => simp [h, actives] at ha
        | succ n => exact ⟨n, rfl⟩
    rw [hPa η ha]
    have hleave : leave η k k = some n := by
      unfold leave; rw [Function.update_self, hn]; rfl
    have hself : jump η k k k = arrive (some n) := by
      unfold jump; rw [Function.update_self, hleave]
    have hother : ∀ j, j ≠ k → jump η k j = addParticle (leave η k) j := fun j _ => rfl
    have hotherk : ∀ j, j ≠ k → jump η k j k = some n := fun j hj => by
      rw [hother j hj, addParticle_apply_ne _ (Ne.symm hj), hleave]
    cases n with
    | succ n =>
      have h1 : proj N R D k g (attempt η k) = 0 := hPa _ (by
        unfold attempt; rw [Function.update_self, hn]; simp [sleepTry, actives])
      have h2 : proj N R D k g (leave η k) = 0 := hPa _ (by rw [hleave]; simp [actives])
      have h3 : ∀ j, proj N R D k g (jump η k j) = 0 := fun j => hPa _ (by
        by_cases hj : j = k
        · subst hj; rw [hself]; exact actives_arrive_pos _
        · rw [hotherk j hj]; simp [actives])
      simp [topple, h1, h2, h3]
    | zero =>
      set ξ := emptyAt k η with hξ
      have hl : leave η k = ξ := by
        rw [hξ]; unfold leave emptyAt; rw [hn]; rfl
      have h0 : ξ k = some 0 := by rw [hξ, emptyAt_apply_self]
      have h1 : proj N R D k g (attempt η k) = c * sendOut N k G ξ := by
        rw [hPs _ (by unfold attempt; rw [Function.update_self, hn]; rfl)]
        congr 2
        rw [hξ]; unfold emptyAt attempt; rw [Function.update_idem]
      have h2 : proj N R D k g (leave η k) = G ξ := by rw [hl, hP0 _ h0]
      have h3 : ∀ j, proj N R D k g (jump η k j) = G (addParticle ξ j) := fun j => by
        by_cases hj : j = k
        · subst hj
          rw [hPa _ (by rw [hself]; exact actives_arrive_pos _),
            hGz _ (by rw [addParticle_apply_self]; exact arrive_ne_empty _)]
        · rw [hP0 _ (hotherk j hj), hother j hj, hl]
      have hs : sleepProb N k ≠ 0 := (sleepProb_pos hN k).ne'
      have e : topple N k (proj N R D k g) η =
          sleepProb N k * (c * sendOut N k G ξ) + (1 - sleepProb N k) * sendOut N k G ξ := by
        unfold topple
        simp only [h1, h2, h3]
        rfl
      rw [e, hc]
      field_simp
      ring
  have hkR : k ∈ R.erase i := Finset.mem_erase.mpr ⟨hki, hk⟩
  have hik : i ≠ k := Ne.symm hki
  -- a jump from `k` onto `i`
  have honto : ∀ ζ : Conf V, ζ i ≠ some 1 ∨ True → jump ζ k i i = arrive (ζ i) := fun ζ _ => by
    unfold jump leave
    rw [Function.update_self, Function.update_of_ne hik]
  cases hηi : η i with
  | some n =>
    cases n with
    | zero =>
      have hav := harmonic_avoid (R := R.erase i) (D := insert i D) hN g η k hkR ha
      rw [← hG] at hav
      rw [hP0 η hηi, ← hav]
      refine topple_congr_move fun m => ?_
      rcases move_apply_of_ne m hik η with e | e
      · exact hP0 _ (e.trans hηi)
      · have h1 : move k m η i = some 1 := by rw [e, hηi]; rfl
        rw [hPa _ (by rw [h1]; simp [actives]), hGz _ (by rw [h1]; simp)]
    | succ n =>
      have h0 : 0 < actives (η i) := by rw [hηi]; simp [actives]
      rw [hPa η h0, topple_congr_move (g := fun _ => 0)
        (fun m => hPa _ (actives_move_pos m hik h0))]
      simp [topple]
  | none =>
    have ha' : 0 < actives (emptyAt i η k) := by rwa [emptyAt_apply_ne _ hki]
    have hGh : HarmonicOn N (R.erase i) G := harmonic_avoid hN g
    have hS : topple N k (fun ζ => c * sendOut N i G ζ) (emptyAt i η) =
        c * sendOut N i G (emptyAt i η) :=
      harmonic_smul c (harmonic_sendOut hGh i) (emptyAt i η) k hkR ha'
    rw [hPs η hηi, ← hS]
    change sleepProb N k * proj N R D i g (move k none η) + (1 - sleepProb N k) *
        (∑ j, N.P k j * proj N R D i g (move k (some (some j)) η) +
          (1 - ∑ j, N.P k j) * proj N R D i g (move k (some none) η)) =
      sleepProb N k * (c * sendOut N i G (move k none (emptyAt i η))) + (1 - sleepProb N k) *
        (∑ j, N.P k j * (c * sendOut N i G (move k (some (some j)) (emptyAt i η))) +
          (1 - ∑ j, N.P k j) * (c * sendOut N i G (move k (some none) (emptyAt i η))))
    have key : ∀ m : Move V,
        proj N R D i g (move k m η) = c * sendOut N i G (move k m (emptyAt i η)) := by
      intro m
      by_cases ht : target m = some i
      · have hm : m = some (some i) := by
          rcases m with _ | _ | j
          · simp [target] at ht
          · simp [target] at ht
          · simp only [target, Option.some.injEq] at ht; rw [ht]
        subst hm
        change proj N R D i g (jump η k i) = c * sendOut N i G (jump (emptyAt i η) k i)
        rw [hPa _ (by rw [honto _ (Or.inr trivial)]; exact actives_arrive_pos _),
          hSz _ (by rw [honto _ (Or.inr trivial)]; exact arrive_ne_empty _), mul_zero]
      · have e : move k m η i = none := by
          rw [move_eq]
          have e' : site k (localMap m) η i = none := by
            unfold site; rw [Function.update_of_ne hik, hηi]
          cases hm : target m with
          | none => exact e'
          | some j =>
            have hj : i ≠ j := fun c => ht (by rw [hm, c])
            change Function.update (site k (localMap m) η) j _ i = none
            rw [Function.update_of_ne hj, e']
        rw [hPs _ e, move_emptyAt m hki ha ht]
    simp only [key]

end ArwMonotonicity
