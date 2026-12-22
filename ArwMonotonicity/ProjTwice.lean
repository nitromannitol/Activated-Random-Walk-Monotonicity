/-
Activated random walk: `Q_i Q_j μ ≤ Q_i μ` on the cone (`ProjTwice`) and `M_j` keeps the cone
(`KeepInCone`).
-/
import ArwMonotonicity.ProjComm
import ArwMonotonicity.StartCone

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R W D : Finset V}

/-! ### A functional in the cone -/

lemma InCone.mono {μ : (Conf V → ℝ) → ℝ} (h : InCone N R μ) {f g : Conf V → ℝ}
    (hfg : ∀ η, StableOn R η → f η ≤ g η) : μ f ≤ μ g := by
  have h0 : 0 ≤ μ (g - f) := h.nonneg _ fun η hs => sub_nonneg.mpr (hfg η hs)
  rw [h.lin.map_sub] at h0
  linarith

lemma InCone.eq_of_stable {μ : (Conf V → ℝ) → ℝ} (h : InCone N R μ) {f g : Conf V → ℝ}
    (hfg : ∀ η, StableOn R η → f η = g η) : μ f = μ g :=
  le_antisymm (h.mono fun η hs => (hfg η hs).le) (h.mono fun η hs => (hfg η hs).ge)

/-! ### Facts on `avoid` -/

lemma avoid_of_stable {η : Conf V} (h : StableOn W η) (g : Conf V → ℝ) :
    avoid N W D g η = if ∀ d ∈ D, η d = some 0 then g η else 0 :=
  stab_of_stable h _

/-- Stable on `W` with the sites of `D` empty is stable on `R`. -/
lemma stableOn_of_cover (h : ∀ k ∈ R, k ∈ W ∨ k ∈ D) {ζ : Conf V} (hs : StableOn W ζ)
    (hD : ∀ d ∈ D, ζ d = some 0) : StableOn R ζ := fun k hk => by
  rcases h k hk with c | c
  · exact hs k c
  · rw [hD k c]; rfl

lemma avoid_nonneg_cover (hN : Admissible N) (h : ∀ k ∈ R, k ∈ W ∨ k ∈ D) {g : Conf V → ℝ}
    (hg : NonnegOn R g) (η : Conf V) : 0 ≤ avoid N W D g η := by
  refine stab_nonneg hN (fun ζ hs => ?_) η
  split_ifs with c
  exacts [hg ζ (stableOn_of_cover h hs c), le_rfl]

/-- Avoiding one more site gives less. -/
lemma avoid_insert_le (hN : Admissible N) (h : ∀ k ∈ R, k ∈ W ∨ k ∈ D) {g : Conf V → ℝ}
    (hg : NonnegOn R g) (j : V) (η : Conf V) :
    avoid N (W.erase j) (insert j D) g η ≤ avoid N W D g η := by
  have harm : HarmonicOn N (W.erase j) (avoid N W D g) := fun ζ k hk ha =>
    harmonic_avoid hN g ζ k (Finset.mem_of_mem_erase hk) ha
  rw [← congrFun (eq_stab_of_harmonic hN harm fun _ _ => rfl).symm η]
  change stab N (W.erase j) (fun ζ => if ∀ d ∈ insert j D, ζ d = some 0 then g ζ else 0) η ≤
    stab N (W.erase j) (avoid N W D g) η
  refine stab_mono hN (fun ζ hs => ?_) η
  split_ifs with c
  · have hsW : StableOn W ζ := fun k hk => by
      by_cases e : k = j
      · subst e; rw [c k (Finset.mem_insert_self _ _)]; rfl
      · exact hs k (Finset.mem_erase.mpr ⟨e, hk⟩)
    rw [avoid_of_stable hsW, ite_eq_left fun d hd => c d (Finset.mem_insert_of_mem hd)]
  · exact avoid_nonneg_cover hN h hg ζ

/-- A harmonic function which vanishes when a particle is active at `i` is not changed by
avoiding `i`, at states without a sleeper at `i`. -/
lemma avoid_of_vanish (hN : Admissible N) {i : V} {Γ : Conf V → ℝ}
    (harm : HarmonicOn N (R.erase i) Γ) (hact : ∀ ζ : Conf V, 0 < actives (ζ i) → Γ ζ = 0)
    {ζ : Conf V} (hζ : ζ i ≠ none) : avoid N (R.erase i) (insert i ∅) Γ ζ = Γ ζ := by
  unfold avoid
  rw [stab_congr_on (fun ξ => ξ i ≠ none)
    (fun ξ hξ k hk _ m => move_ne_sleeper m
      (fun c : i = k => Finset.notMem_erase i R (by rw [← c] at hk; exact hk)) hξ)
    (g := Γ) ?_ hζ]
  · exact congrFun (eq_stab_of_harmonic hN harm fun _ _ => rfl).symm ζ
  intro ξ hξ _
  by_cases e : ξ i = some 0
  · rw [ite_eq_left]; simpa using e
  · rw [ite_eq_right (by simpa using e), hact ξ]
    cases h : ξ i with
    | none => exact absurd h hξ
    | some n =>
      cases n with
      | zero => exact absurd h e
      | succ n => simp [actives]

lemma sleepFactor_nonpos (hN : Admissible N) (i : V) :
    -((1 - sleepProb N i) / sleepProb N i) ≤ 0 :=
  neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr (sleepProb_lt_one hN i).le) (sleepProb_pos hN i).le)

/-! ### E1 -/

/-- `Q_i` is idempotent. -/
lemma proj_idem (hN : Admissible N) {i : V} (hi : i ∈ R) (g : Conf V → ℝ) {η : Conf V}
    (hη : StableOn R η) : proj N R ∅ i (proj N R ∅ i g) η = proj N R ∅ i g η := by
  set h := proj N R ∅ i g with hh
  set G := avoid N (R.erase i) (insert i ∅) g with hG
  have harm : HarmonicOn N (R.erase i) h := fun ζ k hk ha =>
    projHarmonic V N hN R ∅ i hi (Finset.disjoint_empty_right R) g ζ k
      (Finset.mem_of_mem_erase hk) ha
  have hact : ∀ ζ : Conf V, 0 < actives (ζ i) → h ζ = 0 := fun ζ c => proj_of_active g c
  have fix : ∀ ζ : Conf V, ζ i ≠ none → avoid N (R.erase i) (insert i ∅) h ζ = h ζ :=
    fun ζ c => avoid_of_vanish hN harm hact c
  have hst := hη i hi
  cases e : η i with
  | some n =>
    have h0 : η i = some 0 := by rw [e] at hst ⊢; simpa [actives] using hst
    change (if η i = some 0 then _ else _) = _
    rw [ite_eq_left h0]
    exact fix η (by rw [h0]; simp)
  | none =>
    set ξ := emptyAt i η with hξ
    have h0 : ξ i = some 0 := by rw [hξ, emptyAt_apply_self]
    have eqG : ∀ ζ : Conf V, ζ i ≠ none → h ζ = G ζ := fun ζ c => by
      cases d : ζ i with
      | none => exact absurd d c
      | some n =>
        cases n with
        | zero => simp only [hh, proj, d, ite_true, ← hG]
        | succ n =>
          have hz : G ζ = 0 := avoid_eq_zero hN g (Finset.mem_insert_self i ∅)
            (Finset.notMem_erase i R) (by rw [d]; simp)
          rw [hact ζ (by rw [d]; simp [actives]), hz]
    have hs : sendOut N i (avoid N (R.erase i) (insert i ∅) h) ξ = sendOut N i G ξ := by
      have step : ∀ ζ : Conf V, ζ i ≠ none → avoid N (R.erase i) (insert i ∅) h ζ = G ζ :=
        fun ζ c => (fix ζ c).trans (eqG ζ c)
      unfold sendOut
      refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => congrArg (N.P i j * ·)
        (step _ ?_)) (congrArg _ (step _ (by rw [h0]; simp)))
      by_cases hj : i = j
      · subst hj; rw [addParticle_apply_self]; exact arrive_ne_sleeper _
      · rw [addParticle_apply_ne _ hj, h0]; simp
    have lhs : proj N R ∅ i h η = -((1 - sleepProb N i) / sleepProb N i) *
        sendOut N i (avoid N (R.erase i) (insert i ∅) h) ξ := by
      simp only [proj, e, reduceCtorEq, ite_false, ite_true, ← hξ]
    have rhs : h η = -((1 - sleepProb N i) / sleepProb N i) * sendOut N i G ξ := by
      simp only [hh, proj, e, reduceCtorEq, ite_false, ite_true, ← hξ, ← hG]
    rw [lhs, hs, ← rhs]

/-- On stable states, projecting off `i` in the graph which avoids `j` gives at most `g`. -/
lemma proj_avoiding_le (hN : Admissible N) {i j : V} (_hij : i ≠ j) {g : Conf V → ℝ}
    (hg : NonnegOn R g) {η : Conf V} (hη : StableOn R η) (hi : i ∈ R) :
    proj N (R.erase j) {j} i g η ≤ g η := by
  have hs : StableOn ((R.erase j).erase i) η := fun k hk =>
    hη k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  have hg0 : 0 ≤ g η := hg η hη
  have hst := hη i hi
  cases e : η i with
  | some n =>
    have h0 : η i = some 0 := by rw [e] at hst ⊢; simpa [actives] using hst
    simp only [proj, h0, ite_true]
    rw [avoid_of_stable hs]
    split_ifs
    exacts [le_rfl, hg0]
  | none =>
    simp only [proj, e, reduceCtorEq, ite_false, ite_true]
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (sleepFactor_nonpos hN i) ?_) hg0
    have A : ∀ ζ : Conf V, 0 ≤ avoid N ((R.erase j).erase i) (insert i {j}) g ζ := fun ζ =>
      avoid_nonneg_cover hN (R := R) (fun k hk => by
        by_cases a : k = i
        · exact Or.inr (by simp [a])
        by_cases b : k = j
        · exact Or.inr (by simp [b])
        exact Or.inl (Finset.mem_erase.mpr ⟨a, Finset.mem_erase.mpr ⟨b, hk⟩⟩)) hg ζ
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg i k) (A _))
      (mul_nonneg (sink_nonneg hN i) (A _))

/-- On stable states with `j` empty, `Q_i` is at most the projection in the graph which avoids
`j`. -/
lemma proj_le_avoiding (hN : Admissible N) {i j : V} (_hij : i ≠ j) {g : Conf V → ℝ}
    (hg : NonnegOn R g) {η : Conf V} (hη : StableOn R η) (hi : i ∈ R) (hj0 : η j = some 0) :
    proj N R ∅ i g η ≤ proj N (R.erase j) {j} i g η := by
  have hs : StableOn (R.erase i) η := fun k hk => hη k (Finset.mem_of_mem_erase hk)
  have hs' : StableOn ((R.erase j).erase i) η := fun k hk =>
    hη k (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hk))
  have hst := hη i hi
  cases e : η i with
  | some n =>
    have h0 : η i = some 0 := by rw [e] at hst ⊢; simpa [actives] using hst
    simp only [proj, h0, ite_true]
    rw [avoid_of_stable hs, avoid_of_stable hs', ite_eq_left (by simpa using h0),
      ite_eq_left (by simpa [h0] using hj0)]
  | none =>
    simp only [proj, e, reduceCtorEq, ite_false, ite_true]
    refine mul_le_mul_of_nonpos_left ?_ (sleepFactor_nonpos hN i)
    have A : ∀ ζ : Conf V, avoid N ((R.erase j).erase i) (insert i {j}) g ζ ≤
        avoid N (R.erase i) (insert i ∅) g ζ := fun ζ => by
      have := avoid_insert_le hN (R := R) (W := R.erase i) (D := insert i ∅) (fun k hk => by
        by_cases a : k = i
        · exact Or.inr (by simp [a])
        exact Or.inl (Finset.mem_erase.mpr ⟨a, hk⟩)) hg j ζ
      rwa [Finset.erase_right_comm,
        show insert j (insert i (∅ : Finset V)) = insert i {j} by
          rw [insert_empty_eq, Finset.pair_comm]] at this
    unfold sendOut
    exact add_le_add (Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (A _) (hN.nonneg i k))
      (mul_le_mul_of_nonneg_left (A _) (sink_nonneg hN i))

theorem projTwice : ProjTwice.{u} := by
  intro V _ _ N hN R μ hμ i hi j hj g hr hg
  by_cases hij : i = j
  · subst hij
    exact (hμ.eq_of_stable fun η hη => proj_idem hN hi g hη).le
  set h := proj N R ∅ i g with hh
  set h' := proj N (R.erase j) {j} i g with hh'
  set k := proj N (R.erase i) {i} j g with hk
  have hjR : ({j} : Finset V) ⊆ R := Finset.singleton_subset_iff.mpr hj
  have hiR : ({i} : Finset V) ⊆ R := Finset.singleton_subset_iff.mpr hi
  -- first step: `Q_i Q_j μ ≤ Q_{ij} μ`
  have step1 : μ (proj N R ∅ j h) ≤ μ (proj N R ∅ j h') := by
    set F : Conf V → ℝ := fun η => if η j = some 0 then h' η - h η else 0 with hF
    have rh : ReadsOn R h := proj_readsOn subset_rfl (Finset.empty_subset R) hi hr
    have rh' : ReadsOn R h' := proj_readsOn (Finset.erase_subset j R) hjR hi hr
    have Fr : ReadsOn R F := fun η ζ a => by
      simp only [hF, a j hj, rh η ζ a, rh' η ζ a]
    have Fn : NonnegOn R F := fun η hs => by
      simp only [hF]
      split_ifs with c
      · exact sub_nonneg.mpr (proj_le_avoiding hN hij hg hs hi c)
      · exact le_rfl
    have pos := hμ.proj j hj F Fr Fn
    have e : proj N R ∅ j F = proj N R ∅ j (fun η => h' η - h η) := by
      have a : avoid N (R.erase j) (insert j ∅) F =
          avoid N (R.erase j) (insert j ∅) (fun η => h' η - h η) := by
        unfold avoid
        refine congrArg _ (funext fun ζ => ?_)
        by_cases c : ∀ d ∈ insert j (∅ : Finset V), ζ d = some 0
        · rw [ite_eq_left c, ite_eq_left c]
          simp only [hF, c j (Finset.mem_insert_self _ _), ite_true]
        · rw [ite_eq_right c, ite_eq_right c]
      funext η
      unfold proj
      rw [a]
    rw [e, proj_sub hN] at pos
    rw [show (fun η => proj N R ∅ j h' η - proj N R ∅ j h η) =
      proj N R ∅ j h' - proj N R ∅ j h from rfl, hμ.lin.map_sub] at pos
    exact sub_nonneg.mp pos
  -- second step: the same projections in the other order
  have step2 : μ (proj N R ∅ j h') = μ (proj N R ∅ i k) :=
    hμ.eq_of_stable fun η hη => projComm V N hN R i j hi hj hij g η hη
  have step3 : μ (proj N R ∅ i k) ≤ μ h := by
    have rk : ReadsOn R k := proj_readsOn (Finset.erase_subset i R) hiR hj hr
    have pos := hμ.proj i hi (fun η => g η - k η)
      (fun η ζ a => by simp only [hr η ζ a, rk η ζ a])
      (fun η hs => sub_nonneg.mpr (proj_avoiding_le hN (Ne.symm hij) hg hs hj))
    rw [proj_sub hN, show (fun η => proj N R ∅ i g η - proj N R ∅ i k η) =
      proj N R ∅ i g - proj N R ∅ i k from rfl, hμ.lin.map_sub] at pos
    exact sub_nonneg.mp pos
  exact step1.trans (step2.le.trans step3)

/-! ### E2 -/

lemma proj_le_self (hN : Admissible N) {j : V} (hj : j ∈ R) {g : Conf V → ℝ}
    (hg : NonnegOn R g) {η : Conf V} (hη : StableOn R η) : proj N R ∅ j g η ≤ g η := by
  have hs : StableOn (R.erase j) η := fun k hk => hη k (Finset.mem_of_mem_erase hk)
  have hg0 : 0 ≤ g η := hg η hη
  have hst := hη j hj
  cases e : η j with
  | some n =>
    have h0 : η j = some 0 := by rw [e] at hst ⊢; simpa [actives] using hst
    simp only [proj, h0, ite_true]
    rw [avoid_of_stable hs]
    split_ifs
    exacts [le_rfl, hg0]
  | none =>
    simp only [proj, e, reduceCtorEq, ite_false, ite_true]
    refine le_trans (mul_nonpos_of_nonpos_of_nonneg (sleepFactor_nonpos hN j) ?_) hg0
    have A : ∀ ζ : Conf V, 0 ≤ avoid N (R.erase j) (insert j ∅) g ζ := fun ζ =>
      avoid_nonneg_cover hN (R := R) (fun k hk => by
        by_cases a : k = j
        · exact Or.inr (by simp [a])
        exact Or.inl (Finset.mem_erase.mpr ⟨a, hk⟩)) hg ζ
    exact add_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hN.nonneg j k) (A _))
      (mul_nonneg (sink_nonneg hN j) (A _))

/-- `y - s x ≥ 0` if `0 ≤ s ≤ 1`, `x ≤ y` and `0 ≤ y`. -/
lemma sub_mul_nonneg_of_le {s x y : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ 1) (hxy : x ≤ y) (hy : 0 ≤ y) :
    0 ≤ y - s * x := by
  have a : s * x ≤ s * y := mul_le_mul_of_nonneg_left hxy h0
  have b : s * y ≤ y := mul_le_of_le_one_left hy h1
  linarith

theorem keepInCone : KeepInCone.{u} := by
  intro V _ _ N hN R μ hμ j hj
  have s0 := (sleepProb_pos hN j).le
  have s1 := (sleepProb_lt_one hN j).le
  refine ⟨⟨⟨fun f g => ?_, fun a f => ?_⟩, fun g hg => ?_, fun i hi g hr hg => ?_⟩, ?_⟩
  · have e : proj N R ∅ j (f + g) = proj N R ∅ j f + proj N R ∅ j g := proj_add hN j f g
    unfold keep
    rw [e, hμ.lin.map_add, hμ.lin.map_add]
    ring
  · have e : proj N R ∅ j (a • f) = a • proj N R ∅ j f := proj_smul hN j a f
    unfold keep
    rw [e, hμ.lin.map_smul, hμ.lin.map_smul]
    simp only [smul_eq_mul]
    ring
  · exact sub_mul_nonneg_of_le s0 s1 (hμ.mono fun η hη => proj_le_self hN hj hg hη)
      (hμ.nonneg g hg)
  · exact sub_mul_nonneg_of_le s0 s1 (projTwice V N hN R μ hμ i hi j hj g hr hg)
      (hμ.proj i hi g hr hg)
  · have one : 0 ≤ μ (proj N R ∅ j (fun _ => 1)) :=
      hμ.proj j hj _ (fun _ _ _ => rfl) (fun _ _ => zero_le_one)
    unfold keep
    exact sub_le_self _ (mul_nonneg s0 one)

end ArwMonotonicity
