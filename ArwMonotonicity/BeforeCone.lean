/-
Piece G0: the law just before an instruction at `x` lies in the cone of the other sites,
from the four statements on the tail cone.
-/
import ArwMonotonicity.Before

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

universe u
variable {V : Type u} [Fintype V] [DecidableEq V] {N : Data V} {R : Finset V} {x : V}

/-! ### The tail cone is a cone -/

lemma inTailCone_zero : InTailCone N R x (fun _ => 0) :=
  ⟨⟨fun _ _ => by simp, fun _ _ => by simp⟩, fun _ _ => le_rfl, fun _ _ _ _ => le_rfl⟩

lemma InTailCone.add {μ ν : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) (h' : InTailCone N R x ν) :
    InTailCone N R x (fun g => μ g + ν g) := by
  refine ⟨⟨fun f g => ?_, fun c f => ?_⟩, fun g hg => add_nonneg (h.nonneg g hg) (h'.nonneg g hg),
    fun i hi g hg => add_nonneg (h.proj i hi g hg) (h'.proj i hi g hg)⟩
  · simp only [h.lin.map_add, h'.lin.map_add]; ring
  · simp only [h.lin.map_smul, h'.lin.map_smul, smul_add]

lemma InTailCone.smul {μ : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) {c : ℝ} (hc : 0 ≤ c) :
    InTailCone N R x (fun g => c * μ g) := by
  refine ⟨⟨fun f g => ?_, fun a f => ?_⟩, fun g hg => mul_nonneg hc (h.nonneg g hg),
    fun i hi g hg => mul_nonneg hc (h.proj i hi g hg)⟩
  · simp only [h.lin.map_add]; ring
  · simp only [h.lin.map_smul, smul_eq_mul]; ring

lemma inTailCone_sum {ι : Type*} (s : Finset ι) (μ : ι → (Conf V → ℝ) → ℝ)
    (h : ∀ a ∈ s, InTailCone N R x (μ a)) : InTailCone N R x (fun g => ∑ a ∈ s, μ a g) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using inTailCone_zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self _ _)).add
      (ih fun b hb => h b (Finset.mem_insert_of_mem hb))

/-- The cone sees only the states which are stable on `R` with no sleeper at `x`. -/
lemma InTailCone.congr {μ : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) {f g : Conf V → ℝ}
    (e : ∀ η, StableOn R η → η x ≠ none → f η = g η) : μ f = μ g := by
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ h.lin
  have h1 : 0 ≤ L (f - g) := h.nonneg _ fun η hs hx => by simp [e η hs hx]
  have h2 : 0 ≤ L (g - f) := h.nonneg _ fun η hs hx => by simp [e η hs hx]
  rw [map_sub] at h1 h2
  change L f = L g
  linarith

lemma InTailCone.inCone {μ : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) (hx : x ∉ R) :
    InCone N R μ := by
  refine ⟨h.lin, fun g hg => h.nonneg g fun η hs _ => hg η hs,
    fun i hi g hr hg => h.proj i hi g ⟨fun η ζ e => ?_, fun η hs _ => hg η hs, fun η _ _ => ?_⟩⟩
  · exact hr η ζ fun j hj => e j (Finset.mem_insert_of_mem hj)
  · refine (hr _ _ fun j hj => ?_).le
    have : j ≠ x := fun c => hx (c ▸ hj)
    simp [addParticle, Function.update_of_ne this]

/-! ### `before` -/

/-- `before` is a mean over the stabilization of `R`, so stabilizing again changes nothing. -/
lemma stab_before (k : ℕ) (g : Conf V → ℝ) :
    stab N R (before N x R k g) = before N x R k g := by
  funext η
  cases k with
  | zero => exact stab_congr (fun ζ hs => stab_of_stable hs _) η
  | succ k => exact stab_congr (fun ζ hs => stab_of_stable hs _) η

lemma before_inactive (k : ℕ) (g : Conf V → ℝ) {θ : Conf V} (hs : StableOn R θ)
    (ha : actives (θ x) = 0) : before N x R k g θ = 0 := by
  cases k with
  | zero =>
    change stab N R _ θ = 0
    rw [stab_of_stable hs]
    simp [ha]
  | succ k =>
    change stab N R _ θ = 0
    rw [stab_of_stable hs]
    simp [ha]

/-- One instruction at `x` turns a member of the tail cone into another one. -/
lemma exists_next (hA : TailAdd.{u}) (hC : TailCut.{u}) (hS : TailShift.{u}) (hN : Admissible N)
    (hx : x ∉ R) {μ : (Conf V → ℝ) → ℝ} (h : InTailCone N R x μ) :
    ∃ lam : (Conf V → ℝ) → ℝ, InTailCone N R x lam ∧
      ∀ (k : ℕ) (g : Conf V → ℝ), μ (before N x R (k + 1) g) = lam (before N x R k g) := by
  set two : (Conf V → ℝ) → ℝ := fun g => μ (fun ζ => if 2 ≤ actives (ζ x) then g ζ else 0)
    with htwo
  set ν : (Conf V → ℝ) → ℝ := fun g => μ (fun ζ => if 1 ≤ actives (ζ x) then g (leave ζ x) else 0)
    with hν
  set ρ : V → (Conf V → ℝ) → ℝ := fun j g => ν (fun ζ => stab N R g (addParticle ζ j)) with hρ
  have c2 : InTailCone N R x two := hC V N hN R x hx μ h 2
  have c1 : InTailCone N R x ν := hS V N hN R x hx μ h
  have cj : ∀ j, InTailCone N R x (fun g => N.P x j * ρ j g) := by
    intro j
    by_cases hj : j = x
    · subst hj
      simpa [hN.zero_diag] using (inTailCone_zero (N := N) (R := R) (x := j))
    · exact (hA V N hN R x hx ν c1 j hj).smul (hN.nonneg _ _)
  have hs0 := (sleepProb_pos hN x).le
  have hs1 := sub_nonneg.2 (sleepProb_lt_one hN x).le
  refine ⟨fun g => sleepProb N x * two g +
      (1 - sleepProb N x) * ((∑ j, N.P x j * ρ j g) + (1 - ∑ j, N.P x j) * ν g),
    (c2.smul hs0).add (((inTailCone_sum _ _ fun j _ => cj j).add
      (c1.smul (sub_nonneg.2 (hN.row_le_one x)))).smul hs1), fun k g => ?_⟩
  set F := before N x R k g with hF
  set L : (Conf V → ℝ) →ₗ[ℝ] ℝ := IsLinearMap.mk' μ h.lin with hL
  set a2 : Conf V → ℝ := fun ζ => if 2 ≤ actives (ζ x) then F ζ else 0 with ha2
  set a1 : Conf V → ℝ := fun ζ => if 1 ≤ actives (ζ x) then F (leave ζ x) else 0 with ha1
  set b : V → Conf V → ℝ := fun j ζ =>
    if 1 ≤ actives (ζ x) then F (addParticle (leave ζ x) j) else 0 with hb
  have eρ : ∀ j, ρ j F = L (b j) := by
    intro j
    change ν (fun ζ => stab N R F (addParticle ζ j)) = μ (b j)
    rw [hF, stab_before]
  have e2 : two F = L a2 := rfl
  have e1 : ν F = L a1 := rfl
  change μ (before N x R (k + 1) g) = sleepProb N x * two F +
      (1 - sleepProb N x) * ((∑ j, N.P x j * ρ j F) + (1 - ∑ j, N.P x j) * ν F)
  have key : μ (before N x R (k + 1) g) = L (sleepProb N x • a2 +
      (1 - sleepProb N x) • ((∑ j, N.P x j • b j) + (1 - ∑ j, N.P x j) • a1)) := by
    refine h.congr fun ζ hs hζ => ?_
    change stab N R _ ζ = _
    rw [stab_of_stable hs]
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, ha2, ha1, hb, ← hF]
    obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hζ
    have hact : actives (ζ x) = n := by rw [hn]; rfl
    rcases n with _ | n
    · simp [hact]
    have h1 : 1 ≤ n + 1 := by omega
    have att : F (attempt ζ x) = if 2 ≤ n + 1 then F ζ else 0 := by
      rcases n with _ | n
      · have hstab : StableOn R (attempt ζ x) := fun i hi => by
          have : i ≠ x := fun c => hx (c ▸ hi)
          rw [attempt, Function.update_of_ne this]; exact hs i hi
        rw [ite_eq_right (by omega), hF]
        refine before_inactive k g hstab ?_
        simp [attempt, hn, sleepTry, actives]
      · have : attempt ζ x = ζ := by
          unfold attempt
          rw [hn]
          exact Function.update_eq_self_iff.2 (by rw [hn]; rfl)
        rw [this, ite_eq_left (by omega)]
    simp only [hact, ite_eq_left h1, Nat.succ_pos, ite_eq_left (Nat.succ_pos n)]
    unfold topple
    rw [att]
    rfl
  rw [key, map_add, map_smul, map_smul, map_add, map_smul, map_sum, e2, e1]
  simp only [map_smul, smul_eq_mul, eρ]

theorem beforeInCone_of (h0 : TailStart.{u}) (hA : TailAdd.{u}) (hC : TailCut.{u})
    (hS : TailShift.{u}) : BeforeInCone.{u} := by
  intro V _ _ N hN R x hx η hη k
  -- composing any member of the tail cone with `before` stays in the tail cone
  have main : ∀ (k : ℕ) (μ : (Conf V → ℝ) → ℝ), InTailCone N R x μ →
      InTailCone N R x (fun g => μ (before N x R k g)) := by
    intro k
    induction k with
    | zero =>
      intro μ h
      have e : (fun g => μ (before N x R 0 g)) =
          fun g => μ (fun ζ => if 1 ≤ actives (ζ x) then g ζ else 0) := by
        funext g
        refine h.congr fun ζ hs _ => ?_
        change stab N R _ ζ = _
        rw [stab_of_stable hs]
        exact if_congr Nat.lt_iff_add_one_le rfl rfl
      rw [e]
      exact hC V N hN R x hx μ h 1
    | succ k ih =>
      intro μ h
      obtain ⟨lam, hlam, e⟩ := exists_next hA hC hS hN hx h
      simp only [e]
      exact ih lam hlam
  have e : (fun g => before N x R k g η) = fun g => stab N R (before N x R k g) η := by
    funext g
    rw [stab_before]
  rw [e]
  exact (main k _ (h0 V N hN R x hx η hη)).inCone hx

end ArwMonotonicity
