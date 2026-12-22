/-
What piece B must give to the comparison of one site more and to the sampling assertion.
Definitions and statements only.

The abelian property is proved from this: instructions used at two different active sites commute
as operators on functions of the state.
-/
import ArwMonotonicity.Absorption

open Filter
open scoped Topology

namespace ArwMonotonicity

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- One instruction at `i` over any commutative ring: `a` is the weight of a sleep attempt, `b`
of a jump, and `σ` of a jump to the sink (so exits can carry a weight `z`). -/
def toppleW {R : Type*} [CommRing R] (a b : V → R) (P : V → V → R) (σ : V → R) (i : V)
    (f : Conf V → R) (η : Conf V) : R :=
  a i * f (attempt η i) + b i * (∑ j, P i j * f (jump η i j) + σ i * f (leave η i))

/-- No site of `W` is active. Sites outside `W` are held. -/
def StableOn (W : Finset V) (η : Conf V) : Prop := ∀ i ∈ W, actives (η i) = 0

instance (W : Finset V) (η : Conf V) : Decidable (StableOn W η) := by
  unfold StableOn; infer_instance

/-- `H` does not change in mean when an instruction is used at any active site of `W`. -/
def HarmonicOn (N : Data V) (W : Finset V) (H : Conf V → ℝ) : Prop :=
  ∀ η, ∀ i ∈ W, 0 < actives (η i) → topple N i H η = H η

/-- One instruction at some chosen active site of `W`, if there is one. -/
noncomputable def ostep (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  open Classical in
  if h : ∃ i, i ∈ W ∧ 0 < actives (η i) then topple N h.choose f η else f η

/-- `f` on the states which are stable on `W`, zero elsewhere. -/
noncomputable def onStable (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if StableOn W η then f η else 0

/-- Mean of `f` over the final state when the sites of `W` are stabilized from `η`. -/
noncomputable def stab (N : Data V) (W : Finset V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  limUnder atTop fun n => (ostep N W)^[n] (onStable W f) η

/-- One step in which the site is drawn from a policy `p`. -/
noncomputable def pstep (N : Data V) (W : Finset V) (p : Conf V → V → ℝ) (f : Conf V → ℝ)
    (η : Conf V) : ℝ :=
  if StableOn W η then f η else ∑ i, p η i * topple N i f η

/-- A legal (possibly random) order on `W`. -/
structure LegalPolicy (W : Finset V) (p : Conf V → V → ℝ) : Prop where
  nonneg : ∀ η i, 0 ≤ p η i
  sum_one : ∀ η, ¬ StableOn W η → ∑ i, p η i = 1
  legal : ∀ η i, p η i ≠ 0 → i ∈ W ∧ 0 < actives (η i)

/-- A new active particle at `i`. -/
def addParticle (η : Conf V) (i : V) : Conf V := Function.update η i (arrive (η i))

/-! ### The statements of piece B -/

/-- B1. Instructions at two active sites commute, also with weighted exits. -/
def CommuteW : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (R : Type u) [CommRing R]
    (a b : V → R) (P : V → V → R) (σ : V → R) (i j : V) (f : Conf V → R) (η : Conf V),
    i ≠ j → 0 < actives (η i) → 0 < actives (η j) →
    toppleW a b P σ i (toppleW a b P σ j f) η = toppleW a b P σ j (toppleW a b P σ i f) η

/-- B2. `stab` is harmonic and has the right values on the stable states. -/
def StabSpec : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W : Finset V) (f : Conf V → ℝ),
    HarmonicOn N W (stab N W f) ∧ ∀ η, StableOn W η → stab N W f η = f η

/-- B3. A harmonic function is determined by its values on the stable states. -/
def StabUnique : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W : Finset V) (H f : Conf V → ℝ), HarmonicOn N W H → (∀ η, StableOn W η → H η = f η) →
    H = stab N W f

/-- B4. Every legal order ends and gives the same law. -/
def AnyOrder : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W : Finset V) (p : Conf V → V → ℝ), LegalPolicy W p → ∀ (f : Conf V → ℝ) (η : Conf V),
    Tendsto (fun n => (pstep N W p)^[n] (onStable W f) η) atTop (𝓝 (stab N W f η))

/-- B5. In particular `lawFrom` of `Statements.lean` is the stabilization of all of `V`. -/
def LawEqStab : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (η : Conf V) (x : V → Bool),
    lawFrom N η x = stab N Finset.univ (fun ζ => if pattern ζ = x then 1 else 0) η

/-- B6. Particles may be held for later delivery. -/
def HeldInput : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (W : Finset V) (i : V) (f : Conf V → ℝ) (η : Conf V),
    stab N W f (addParticle η i) = stab N W (fun ζ => stab N W f (addParticle ζ i)) η

/-- B7. With a single active particle at least on every site the law is the wired law. -/
def AllOccupied : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (H : Conf V → ℝ), HarmonicOn N Finset.univ H → ∀ η : Conf V, (∀ i, 0 < actives (η i)) →
    H η = H (fun _ => some 1)

/-- Probability that at least `k` instructions are used at `x`, stabilizing `U` in between. -/
noncomputable def reachX (N : Data V) (x : V) (U : Finset V) : ℕ → Conf V → ℝ
  | 0 => fun _ => 1
  | k + 1 => stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (reachX N x U k) ζ else 0)

/-- B8. The tail of the number of instructions at `x` goes to zero. -/
def TailAtSite : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (x : V) (η : Conf V),
    Tendsto (fun k => reachX N x (Finset.univ.erase x) k η) atTop (𝓝 0)

/-- B9. Stabilizing `U` inside `V` is stabilizing in the network restricted to `U`. -/
def RestrictStab : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (U : Finset V) (f : Conf U → ℝ) (η : Conf V),
    stab N U (fun ζ => f (fun u => ζ u)) η = stab (N.restrict U) Finset.univ f (fun u => η u)

/-! ### The modified experiments, for the comparison of one site more -/

/-- Remove all particles from `x`. -/
def emptyAt (x : V) (η : Conf V) : Conf V := Function.update η x (some 0)

/-- `modified N x U k f η` is the mean of `f(ξ_{k+1})`: the first `k` instructions at `x` are
the ordinary ones, all later ones are jumps to the sink. `U` is stabilized first and again after
each instruction at `x`. -/
noncomputable def modified (N : Data V) (x : V) (U : Finset V) : ℕ → (Conf V → ℝ) → Conf V → ℝ
  | 0, f => stab N U (fun ζ => if 0 < actives (ζ x) then f (emptyAt x ζ) else f ζ)
  | k + 1, f =>
    stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (modified N x U k f) ζ else f ζ)

/-- The unnormalized law just before the `(k+1)`st instruction at `x` (weight zero if it is never
reached), tested on `g`. -/
noncomputable def before (N : Data V) (x : V) (U : Finset V) : ℕ → (Conf V → ℝ) → Conf V → ℝ
  | 0, g => stab N U (fun ζ => if 0 < actives (ζ x) then g ζ else 0)
  | k + 1, g =>
    stab N U (fun ζ => if 0 < actives (ζ x) then topple N x (before N x U k g) ζ else 0)

end ArwMonotonicity
