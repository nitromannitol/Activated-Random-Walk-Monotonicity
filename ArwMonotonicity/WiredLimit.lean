/-
Activated random walk: domination of the wired laws and the infinite-volume limit
from `LawIsProbability` and
`DomainMonotonicity`, which are the definitions of `Statements.lean`.

The limit law is a limit point by compactness of the probability measures on `{0,1}^{ℤ^d}`.
-/
import ArwMonotonicity.Relabel
import ArwMonotonicity.Grid

open Filter MeasureTheory
open scoped Topology ENNReal BoundedContinuousFunction

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

/-- The expectation of `f` under a marginal is the expectation of `f` after restriction. -/
lemma sum_mul_marginal {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ι : β → α) (μ : (α → Bool) → ℝ) (f : (β → Bool) → ℝ) :
    ∑ y, f y * marginal ι μ y = ∑ x, f (x ∘ ι) * μ x := by
  unfold marginal
  rw [← Finset.sum_fiberwise Finset.univ (fun x : α → Bool => x ∘ ι)
    (fun x => f (x ∘ ι) * μ x)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [(Finset.mem_filter.mp hx).2]

variable {d : ℕ} {lam : ℝ}

/-! ### Domination -/

theorem wiredDomination_of (_h1 : LawIsProbability.{0}) (h2 : DomainMonotonicity.{0}) :
    WiredDomination := by
  intro d hd lam hlam U V hUV f hf
  set U' : Finset V := Finset.univ.filter (fun v : V => (v : Site d) ∈ U) with hU'
  have mem' : ∀ v : V, v ∈ U' ↔ (v : Site d) ∈ U := fun v => by simp [hU']
  let e : U ≃ U' :=
    { toFun := fun u => ⟨⟨u, hUV u.2⟩, (mem' _).mpr u.2⟩
      invFun := fun v => ⟨((v : V) : Site d), (mem' _).mp v.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hgrid : ((grid d lam V).restrict U').relabel e = grid d lam U := rfl
  have hw : ∀ x : U' → Bool, wired d lam U (x ∘ e)
      = law ((grid d lam V).restrict U') (fun _ => 1) x := by
    intro x
    unfold wired
    rw [← hgrid]
    exact law_relabel ((grid d lam V).restrict U') e (fun _ => 1) x
  set g : (U' → Bool) → ℝ := fun x => f (x ∘ e) with hg
  have hgm : Monotone g := fun a b hab => hf fun u => hab (e u)
  have key := h2 V (grid d lam V) (gridAdmissible d hd lam hlam V) (fun _ => 1) U' g hgm
  have hL : ∑ y : U → Bool, f y * wired d lam U y
      = ∑ x : U' → Bool, g x * law ((grid d lam V).restrict U') (fun _ => 1) x := by
    rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))
      (fun y => f y * wired d lam U y)]
    refine Finset.sum_congr rfl fun x _ => ?_
    have : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) x = x ∘ e := rfl
    rw [this, hw]
  rw [hL, sum_mul_marginal]
  refine key.trans_eq ?_
  rw [sum_mul_marginal]
  rfl

/-! ### The wired laws as measures on `{0,1}^{ℤ^d}` -/

/-- A pattern on `V`, read as vacant outside `V`. -/
def extPat (V : Finset (Site d)) (x : V → Bool) : Site d → Bool :=
  fun z => if h : z ∈ V then x ⟨z, h⟩ else false

lemma extPat_of_mem {V : Finset (Site d)} (x : V → Bool) {z : Site d} (h : z ∈ V) :
    extPat V x z = x ⟨z, h⟩ := dite_eq_left h

lemma extPat_of_notMem {V : Finset (Site d)} (x : V → Bool) {z : Site d} (h : z ∉ V) :
    extPat V x z = false := dite_eq_right h

/-- The probability under `π_V` of a set of configurations on `ℤ^d`. -/
noncomputable def prob (lam : ℝ) (V : Finset (Site d)) (s : Set (Site d → Bool)) : ℝ :=
  open Classical in
  ∑ x : V → Bool, if extPat V x ∈ s then wired d lam V x else 0

/-- All sites of `T` are occupied. -/
def allOn (T : Finset (Site d)) : Set (Site d → Bool) := {ω | ∀ t ∈ T, ω t = true}

/-- The cylinder set of the pattern `σ` on `W`. -/
def cyl (W : Finset (Site d)) (σ : W → Bool) : Set (Site d → Bool) := {ω | ∀ w : W, ω w = σ w}

lemma wiredCyl_eq_prob (V W : Finset (Site d)) (σ : W → Bool) :
    wiredCyl d lam V W σ = prob lam V (cyl W σ) := by
  classical
  unfold wiredCyl prob
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine if_congr ?_ rfl rfl
  exact Iff.rfl

lemma isClopen_coord (t : Site d) (b : Bool) : IsClopen {ω : Site d → Bool | ω t = b} :=
  (isClopen_discrete ({b} : Set Bool)).preimage (continuous_apply t)

lemma isClopen_allOn (T : Finset (Site d)) : IsClopen (allOn T) := by
  have : allOn T = ⋂ t ∈ T, {ω : Site d → Bool | ω t = true} := by
    ext ω; simp [allOn]
  rw [this]
  exact isClopen_biInter_finset fun t _ => isClopen_coord t true

lemma isClopen_cyl (W : Finset (Site d)) (σ : W → Bool) : IsClopen (cyl W σ) := by
  have : cyl W σ = ⋂ w : W, {ω : Site d → Bool | ω w = σ w} := by
    ext ω; simp [cyl]
  rw [this]
  exact isClopen_iInter_of_finite fun w => isClopen_coord _ _

section WithLaw

variable (h1 : LawIsProbability.{0}) (hd : 1 ≤ d) (hlam : 0 < lam)
include h1 hd hlam

lemma wired_nonneg (V : Finset (Site d)) (x : V → Bool) : 0 ≤ wired d lam V x :=
  (h1 V (grid d lam V) (gridAdmissible d hd lam hlam V) (fun _ => 1)).1 x

lemma sum_wired (V : Finset (Site d)) : ∑ x, wired d lam V x = 1 :=
  (h1 V (grid d lam V) (gridAdmissible d hd lam hlam V) (fun _ => 1)).2

lemma prob_le_one (V : Finset (Site d)) (s : Set (Site d → Bool)) : prob lam V s ≤ 1 := by
  classical
  rw [← sum_wired h1 hd hlam V]
  refine Finset.sum_le_sum fun x _ => ?_
  split
  · exact le_rfl
  · exact wired_nonneg h1 hd hlam V x

/-- `π_V`, extended by vacancies outside `V`. -/
noncomputable def wiredMeasure (V : Finset (Site d)) : ProbabilityMeasure (Site d → Bool) :=
  ⟨∑ x : V → Bool, ENNReal.ofReal (wired d lam V x) • Measure.dirac (extPat V x), by
    constructor
    rw [Measure.finsetSum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ => wired_nonneg h1 hd hlam V x),
      sum_wired h1 hd hlam V, ENNReal.ofReal_one]⟩

lemma wiredMeasure_real (V : Finset (Site d)) {s : Set (Site d → Bool)} (hs : MeasurableSet s) :
    (wiredMeasure h1 hd hlam V : Measure (Site d → Bool)).real s = prob lam V s := by
  classical
  have hterm : ∀ x : V → Bool,
      (ENNReal.ofReal (wired d lam V x) • Measure.dirac (extPat V x)) s
        = ENNReal.ofReal (if extPat V x ∈ s then wired d lam V x else 0) := by
    intro x
    rw [Measure.smul_apply, Measure.dirac_apply' _ hs, smul_eq_mul]
    by_cases h : extPat V x ∈ s <;> simp [h]
  have hnn : ∀ x : V → Bool, 0 ≤ if extPat V x ∈ s then wired d lam V x else 0 := by
    intro x
    split
    · exact wired_nonneg h1 hd hlam V x
    · exact le_rfl
  show ((∑ x : V → Bool,
    ENNReal.ofReal (wired d lam V x) • Measure.dirac (extPat V x)) s).toReal = _
  rw [Measure.finsetSum_apply, Finset.sum_congr rfl fun x _ => hterm x,
    ← ENNReal.ofReal_sum_of_nonneg (fun x _ => hnn x),
    ENNReal.toReal_ofReal (Finset.sum_nonneg fun x _ => hnn x)]
  rfl

/-- A limit point of the wired laws gives to a clopen set the limit of its probabilities. -/
lemma real_eq_of_tendsto (F : Filter (Finset (Site d))) [F.NeBot] (hF : F ≤ atTop)
    (μ : ProbabilityMeasure (Site d → Bool))
    (hμ : Tendsto (wiredMeasure h1 hd hlam) F (𝓝 μ))
    {s : Set (Site d → Bool)} (hs : IsClopen s) {L : ℝ}
    (hL : Tendsto (fun V => prob lam V s) atTop (𝓝 L)) :
    (μ : Measure (Site d → Bool)).real s = L := by
  have hsm : MeasurableSet s := hs.isOpen.measurableSet
  let f : (Site d → Bool) →ᵇ ℝ := BoundedContinuousFunction.mkOfCompact
    ⟨s.indicator (fun _ => (1 : ℝ)), continuous_const.indicator (by simp [hs.frontier_eq])⟩
  have hint : ∀ ν : Measure (Site d → Bool), ∫ ω, f ω ∂ν = ν.real s :=
    fun ν => integral_indicator_one hsm
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) f
  simp only [hint, wiredMeasure_real h1 hd hlam _ hsm] at h
  exact tendsto_nhds_unique h (hL.mono_left hF)

end WithLaw

/-! ### The limit -/

lemma extPat_mono (V : Finset (Site d)) : Monotone (extPat V) := by
  intro a b hab z
  by_cases h : z ∈ V
  · rw [extPat_of_mem a h, extPat_of_mem b h]; exact hab _
  · rw [extPat_of_notMem a h, extPat_of_notMem b h]

/-- The probability that all sites of `T` are occupied increases with `V`. -/
lemma prob_allOn_mono (h1 : LawIsProbability.{0}) (h2 : DomainMonotonicity.{0}) (hd : 1 ≤ d)
    (hlam : 0 < lam) (T : Finset (Site d)) : Monotone fun V => prob lam V (allOn T) := by
  classical
  intro U V hUV
  change prob lam U (allOn T) ≤ prob lam V (allOn T)
  by_cases hT : T ⊆ U
  swap
  · obtain ⟨t, ht, htU⟩ := Finset.not_subset.mp hT
    have h0 : prob lam U (allOn T) = 0 := by
      refine Finset.sum_eq_zero fun x _ => ite_eq_right fun h => ?_
      have := h t ht
      rw [extPat_of_notMem x htU] at this
      exact Bool.false_ne_true this
    rw [h0]
    refine Finset.sum_nonneg fun x _ => ?_
    split
    · exact wired_nonneg h1 hd hlam V x
    · exact le_rfl
  set f : (U → Bool) → ℝ := fun x => if extPat U x ∈ allOn T then 1 else 0 with hf
  have hfm : Monotone f := by
    intro a b hab
    simp only [hf]
    by_cases ha : extPat U a ∈ allOn T
    · have hb : extPat U b ∈ allOn T := by
        intro t ht
        have h := extPat_mono U hab t
        rw [ha t ht] at h
        exact top_le_iff.mp h
      rw [ite_eq_left ha, ite_eq_left hb]
    · rw [ite_eq_right ha]
      split <;> norm_num
  have key := wiredDomination_of h1 h2 d hd lam hlam U V hUV f hfm
  rw [sum_mul_marginal] at key
  have hL : ∑ x, f x * wired d lam U x = prob lam U (allOn T) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, ite_mul, one_mul, zero_mul]
  have hR : ∑ x : V → Bool, f (x ∘ fun u : U => (⟨u, hUV u.2⟩ : V)) * wired d lam V x
      = prob lam V (allOn T) := by
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [hf, ite_mul, one_mul, zero_mul]
    refine if_congr ?_ rfl rfl
    refine forall_congr' fun t => forall_congr' fun ht => ?_
    rw [extPat_of_mem _ (hT ht), extPat_of_mem _ (hUV (hT ht))]
    rfl
  rwa [hL, hR] at key

/-- The supremum of the probabilities that all sites of `T` are occupied. -/
noncomputable def supOn (lam : ℝ) (T : Finset (Site d)) : ℝ := ⨆ V, prob lam V (allOn T)

lemma tendsto_supOn (h1 : LawIsProbability.{0}) (h2 : DomainMonotonicity.{0}) (hd : 1 ≤ d)
    (hlam : 0 < lam) (T : Finset (Site d)) :
    Tendsto (fun V => prob lam V (allOn T)) atTop (𝓝 (supOn lam T)) :=
  tendsto_atTop_ciSup (prob_allOn_mono h1 h2 hd hlam T)
    ⟨1, by rintro _ ⟨V, rfl⟩; exact prob_le_one h1 hd hlam V _⟩

/-- Inclusion and exclusion: a cylinder probability from the probabilities of `allOn`. -/
lemma prob_split (V : Finset (Site d)) (T1 T0 : Finset (Site d)) :
    prob lam V {ω | (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ T0, ω t = false}
      = ∑ S ∈ T0.powerset, (-1 : ℝ) ^ S.card * prob lam V (allOn (T1 ∪ S)) := by
  classical
  unfold prob
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  set ω := extPat V x with hω
  set w := wired d lam V x with hw
  set a : Site d → ℝ := fun t => if ω t = true then 1 else 0 with ha
  have hprod : ∀ S : Finset (Site d), ∏ t ∈ S, a t = if ∀ t ∈ S, ω t = true then 1 else 0 :=
    fun S => Finset.prod_boole
  have hterm : ∀ S : Finset (Site d),
      (-1 : ℝ) ^ S.card * (if ω ∈ allOn (T1 ∪ S) then w else 0)
        = w * (∏ t ∈ T1, a t) * ∏ t ∈ S, (-a t) := by
    intro S
    have hU : (if ω ∈ allOn (T1 ∪ S) then w else 0)
        = w * (∏ t ∈ T1, a t) * ∏ t ∈ S, a t := by
      rw [hprod, hprod]
      have : ω ∈ allOn (T1 ∪ S) ↔ (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ S, ω t = true := by
        simp only [allOn, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
      rw [if_congr this rfl rfl, ite_and]
      split_ifs <;> simp
    rw [hU, Finset.prod_neg]
    ring
  simp only [hterm]
  rw [← Finset.mul_sum, ← Finset.prod_one_add]
  have h0 : ∏ t ∈ T0, (1 + -a t) = if ∀ t ∈ T0, ω t = false then 1 else 0 := by
    rw [← Finset.prod_boole]
    refine Finset.prod_congr rfl fun t _ => ?_
    simp only [ha]
    cases ω t <;> simp
  rw [h0, hprod]
  have hmem : ω ∈ {ω : Site d → Bool | (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ T0, ω t = false}
      ↔ (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ T0, ω t = false := Iff.rfl
  by_cases h : (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ T0, ω t = false
  · rw [ite_eq_left (hmem.mpr h), ite_eq_left h.1, ite_eq_left h.2]
    ring
  rw [ite_eq_right (mt hmem.mp h)]
  by_cases hA : ∀ t ∈ T1, ω t = true
  · rw [ite_eq_left hA, ite_eq_right (fun hB => h ⟨hA, hB⟩), mul_zero]
  · rw [ite_eq_right hA, mul_zero, zero_mul]

lemma cyl_eq_split (W : Finset (Site d)) (σ : W → Bool) : ∃ T1 T0 : Finset (Site d),
    cyl W σ = {ω | (∀ t ∈ T1, ω t = true) ∧ ∀ t ∈ T0, ω t = false} := by
  classical
  set σ' : Site d → Bool := fun z => if h : z ∈ W then σ ⟨z, h⟩ else false with hσ
  have hσ' : ∀ w : W, σ' w = σ w := fun w => by simp [hσ]
  refine ⟨W.filter (fun t => σ' t = true), W.filter (fun t => σ' t = false), ?_⟩
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, Finset.mem_filter]
  constructor
  · intro h
    refine ⟨fun t ht => ?_, fun t ht => ?_⟩
    · rw [h ⟨t, ht.1⟩, ← hσ' ⟨t, ht.1⟩]; exact ht.2
    · rw [h ⟨t, ht.1⟩, ← hσ' ⟨t, ht.1⟩]; exact ht.2
  · rintro ⟨hA, hB⟩ w
    rw [← hσ' w]
    cases hw : σ' w with
    | true => exact hA w ⟨w.2, hw⟩
    | false => exact hB w ⟨w.2, hw⟩

lemma exists_tendsto_cyl (h1 : LawIsProbability.{0}) (h2 : DomainMonotonicity.{0}) (hd : 1 ≤ d)
    (hlam : 0 < lam) (W : Finset (Site d)) (σ : W → Bool) :
    ∃ L, Tendsto (fun V => prob lam V (cyl W σ)) atTop (𝓝 L) := by
  obtain ⟨T1, T0, h⟩ := cyl_eq_split W σ
  refine ⟨∑ S ∈ T0.powerset, (-1 : ℝ) ^ S.card * supOn lam (T1 ∪ S), ?_⟩
  simp only [h, prob_split]
  exact tendsto_finsetSum _ fun S _ => (tendsto_supOn h1 h2 hd hlam _).const_mul _

/-! ### Translations -/

lemma adj_add_right (x y z : Site d) : Adj (x + z) (y + z) ↔ Adj x y := by
  unfold Adj
  simp only [Pi.add_apply, add_sub_add_right_eq_sub]

lemma prob_allOn_translate (z : Site d) (V T : Finset (Site d)) :
    prob lam (V.map (Equiv.addRight z).toEmbedding) (allOn (T.map (Equiv.addRight z).toEmbedding))
      = prob lam V (allOn T) := by
  classical
  set V2 := V.map (Equiv.addRight z).toEmbedding with hV2
  have mem : ∀ a : Site d, a + z ∈ V2 ↔ a ∈ V := fun a =>
    Finset.mem_map' (Equiv.addRight z).toEmbedding
  let e : V ≃ V2 := (Equiv.addRight z).subtypeEquiv (fun a => (mem a).symm)
  have hgrid : (grid d lam V2).relabel e = grid d lam V := by
    unfold grid Data.relabel
    congr 1
    ext i j
    exact if_congr (adj_add_right (i : Site d) (j : Site d) z) rfl rfl
  have hw : ∀ x : V2 → Bool, wired d lam V (x ∘ e) = wired d lam V2 x := by
    intro x
    unfold wired
    rw [← hgrid]
    exact law_relabel (grid d lam V2) e (fun _ => 1) x
  unfold prob
  rw [← Equiv.sum_comp (Equiv.arrowCongr e.symm (Equiv.refl Bool))
    (fun y => if extPat V y ∈ allOn T then wired d lam V y else 0)]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hc : (Equiv.arrowCongr e.symm (Equiv.refl Bool)) x = x ∘ e := rfl
  rw [hc, hw]
  refine if_congr ?_ rfl rfl
  have hval : ∀ t : Site d, extPat V2 x (t + z) = extPat V (x ∘ e) t := by
    intro t
    by_cases ht : t ∈ V
    · rw [extPat_of_mem _ ((mem t).mpr ht), extPat_of_mem _ ht]; rfl
    · rw [extPat_of_notMem _ (mt (mem t).mp ht), extPat_of_notMem _ ht]
  unfold allOn
  simp only [Set.mem_ofPred_eq, Finset.forall_mem_map, Equiv.toEmbedding_apply,
    Equiv.coe_addRight, hval]

lemma supOn_translate (z : Site d) (T : Finset (Site d)) :
    supOn lam (T.map (Equiv.addRight z).toEmbedding) = supOn lam T := by
  unfold supOn
  rw [← Equiv.iSup_comp (g := fun V => prob lam V (allOn (T.map (Equiv.addRight z).toEmbedding)))
    (Equiv.finsetCongr (Equiv.addRight z))]
  simp only [Equiv.finsetCongr_apply, prob_allOn_translate]

/-- The events that all sites of `T` are occupied determine a finite measure. -/
lemma ext_of_allOn {μ ν : Measure (Site d → Bool)} [IsFiniteMeasure μ]
    (h : ∀ T, μ (allOn T) = ν (allOn T)) (huniv : μ Set.univ = ν Set.univ) : μ = ν := by
  classical
  set C : Set (Set (Site d → Bool)) := Set.range allOn with hC
  have hpi : IsPiSystem C := by
    rintro _ ⟨T, rfl⟩ _ ⟨T', rfl⟩ _
    refine ⟨T ∪ T', ?_⟩
    ext ω
    simp only [allOn, Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union, or_imp, forall_and]
  have hgen : (inferInstance : MeasurableSpace (Site d → Bool))
      = MeasurableSpace.generateFrom C := by
    refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
    · have hid : @Measurable (Site d → Bool) (Site d → Bool)
          (MeasurableSpace.generateFrom C) MeasurableSpace.pi (fun ω => ω) := by
        let : MeasurableSpace (Site d → Bool) := MeasurableSpace.generateFrom C
        refine Measurable.of_eval fun t => ?_
        refine measurable_to_countable' fun b => ?_
        have htrue : MeasurableSet[MeasurableSpace.generateFrom C]
            ((fun ω : Site d → Bool => ω t) ⁻¹' {true}) := by
          refine MeasurableSpace.measurableSet_generateFrom ⟨{t}, ?_⟩
          ext ω
          simp [allOn]
        cases b
        · have : (fun ω : Site d → Bool => ω t) ⁻¹' {false}
              = ((fun ω : Site d → Bool => ω t) ⁻¹' {true})ᶜ := by
            ext ω; simp
          rw [this]
          exact htrue.compl
        · exact htrue
      exact fun s hs => hid hs
    · rintro _ ⟨T, rfl⟩
      exact (isClopen_allOn T).isOpen.measurableSet
  exact ext_of_generate_finite C hgen hpi (by rintro _ ⟨T, rfl⟩; exact h T) huniv

/-! ### The theorem -/

theorem wiredLimit_of (h1 : LawIsProbability.{0}) (h2 : DomainMonotonicity.{0}) :
    WiredLimit := by
  intro d hd lam hlam
  set F : Ultrafilter (Finset (Site d)) := Ultrafilter.of atTop with hFdef
  have hF : (F : Filter (Finset (Site d))) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨μ, _, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure (Site d → Bool))).ultrafilter_le_nhds
    (F.map (wiredMeasure h1 hd hlam)) (by simp)
  have hμ' : Tendsto (wiredMeasure h1 hd hlam) (F : Filter (Finset (Site d))) (𝓝 μ) := hμ
  have hon : ∀ T : Finset (Site d), (μ : Measure (Site d → Bool)).real (allOn T) = supOn lam T :=
    fun T => real_eq_of_tendsto h1 hd hlam F hF μ hμ' (isClopen_allOn T)
      (tendsto_supOn h1 h2 hd hlam T)
  refine ⟨(μ : Measure (Site d → Bool)), inferInstance, fun z => ?_, fun W σ => ?_⟩
  · have hm : Measurable (fun (ω : Site d → Bool) y => ω (y + z)) :=
      Measurable.of_eval fun y => measurable_pi_apply _
    have : IsProbabilityMeasure ((μ : Measure (Site d → Bool)).map (fun ω y => ω (y + z))) :=
      (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
    refine ext_of_allOn (fun T => ?_) (by rw [measure_univ, measure_univ])
    have hpre : (fun (ω : Site d → Bool) y => ω (y + z)) ⁻¹' allOn T
        = allOn (T.map (Equiv.addRight z).toEmbedding) := by
      ext ω
      simp only [allOn, Set.mem_preimage, Set.mem_ofPred_eq, Finset.forall_mem_map,
        Equiv.toEmbedding_apply, Equiv.coe_addRight]
    rw [Measure.map_apply hm (isClopen_allOn T).isOpen.measurableSet, hpre,
      ← measureReal_eq_measureReal_iff, hon, hon, supOn_translate]
  · obtain ⟨L, hL⟩ := exists_tendsto_cyl h1 h2 hd hlam W σ
    have h := real_eq_of_tendsto h1 hd hlam F hF μ hμ' (isClopen_cyl W σ) hL
    simp only [wiredCyl_eq_prob]
    change Tendsto _ atTop (𝓝 ((μ : Measure (Site d → Bool)).real (cyl W σ)))
    rw [h]
    exact hL

end ArwMonotonicity
