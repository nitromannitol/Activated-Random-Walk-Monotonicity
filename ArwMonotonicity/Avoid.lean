/-
Pieces C to G of activated random walk: definitions and exact statements.
Definitions and statements only; nothing is proved in this file.

How things are represented:
* Everything is written on functions of the state, with `stab` and `HarmonicOn` of BStatements.lean.
  A measure `μ` is the functional `g ↦ ∑ μ(x) g(x)`.
* Outcomes with a jump into `D` get weight zero: the sites of `D` are held empty and the
  test function is zero as soon as one of them is occupied.
* The exits to a held site `x` are counted by the number of particles at `x`.
* The projection `q_i` is defined by its explicit formula. That it commutes with all additions is
  the statement `ProjHarmonic`: it is checked instruction by instruction, with `StabUnique`.

Credit: N. Forien (the idea of changing the instructions at a vertex) and, for an earlier form
of the positivity argument, Proposition 7.5 of a collection of AI-generated results from the
research programme directed by J. Richey. Full references are in README.md.
-/
import ArwMonotonicity.Sampling

open Filter
open scoped Topology

namespace ArwMonotonicity

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-! ### Definitions -/

/-- `g` looks only at the sites of `R`. -/
def ReadsOn (R : Finset V) (g : Conf V → ℝ) : Prop :=
  ∀ η ζ : Conf V, (∀ i ∈ R, η i = ζ i) → g η = g ζ

/-- `g` is nonnegative on the states which are stable on `R`. -/
def NonnegOn (R : Finset V) (g : Conf V → ℝ) : Prop := ∀ η, StableOn R η → 0 ≤ g η

/-- Filling an empty site of `R` with a sleeper does not lower `g`, as for an increasing test. -/
def IncreasingOn (R : Finset V) (g : Conf V → ℝ) : Prop :=
  ∀ η, StableOn R η → ∀ i ∈ R, η i = some 0 → g η ≤ g (Function.update η i none)

/-- The operator `B_i`: the particle at `i` is sent out by one jump. -/
noncomputable def sendOut (N : Data V) (i : V) (F : Conf V → ℝ) (ξ : Conf V) : ℝ :=
  ∑ j, N.P i j * F (addParticle ξ j) + (1 - ∑ j, N.P i j) * F ξ

/-- Stabilize the sites of `R`; outcomes in which a site of `D` is not empty get weight zero. -/
noncomputable def avoid (N : Data V) (R D : Finset V) (g : Conf V → ℝ) : Conf V → ℝ :=
  stab N R (fun ζ => if ∀ d ∈ D, ζ d = some 0 then g ζ else 0)

/-- The projection `Q_i` in the graph which avoids `D`, on functions, and extended to
all states: zero when a particle is active at `i`. -/
noncomputable def proj (N : Data V) (R D : Finset V) (i : V) (g : Conf V → ℝ) (η : Conf V) : ℝ :=
  if η i = some 0 then avoid N (R.erase i) (insert i D) g η
  else if η i = none then
    -((1 - sleepProb N i) / sleepProb N i) *
      sendOut N i (avoid N (R.erase i) (insert i D) g) (emptyAt i η)
  else 0

/-- `A_i - B_i` on functions: the value when a particle is added at `i`, minus the value when the
new particle first makes one jump from `i`. -/
noncomputable def gain (N : Data V) (R : Finset V) (i : V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  stab N R f (addParticle η i) - sendOut N i (stab N R f) η

/-- The cone `K` for the sites `R`. -/
structure InCone (N : Data V) (R : Finset V) (μ : (Conf V → ℝ) → ℝ) : Prop where
  lin : IsLinearMap ℝ μ
  nonneg : ∀ g, NonnegOn R g → 0 ≤ μ g
  proj : ∀ i ∈ R, ∀ g, ReadsOn R g → NonnegOn R g → 0 ≤ μ (proj N R ∅ i g)

/-- The operator `M_j = id - s_j Q_j`. -/
noncomputable def keep (N : Data V) (R : Finset V) (j : V) (μ : (Conf V → ℝ) → ℝ)
    (g : Conf V → ℝ) : ℝ := μ g - sleepProb N j * μ (proj N R ∅ j g)

/-- `g ≥ 0` where the held site `x` has no sleeper, and `g` does not fall when one more particle
is at `x`. These are the tests which see the tails of the exit count. -/
structure TailTest (R : Finset V) (x : V) (g : Conf V → ℝ) : Prop where
  reads : ReadsOn (insert x R) g
  nonneg : ∀ η, StableOn R η → η x ≠ none → 0 ≤ g η
  mono : ∀ η, StableOn R η → η x ≠ none → g η ≤ g (addParticle η x)

/-- The tail condition for the exits from `R` to the held site `x`. -/
structure InTailCone (N : Data V) (R : Finset V) (x : V) (μ : (Conf V → ℝ) → ℝ) : Prop where
  lin : IsLinearMap ℝ μ
  nonneg : ∀ g, (∀ η, StableOn R η → η x ≠ none → 0 ≤ g η) → 0 ≤ μ g
  proj : ∀ i ∈ R, ∀ g, TailTest R x g → 0 ≤ μ (proj N R ∅ i g)

/-! ### Pieces C and D: the projection which avoids a site -/

/-- C1. The projection commutes with every legal instruction. -/
def ProjHarmonic : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R D : Finset V) (i : V), i ∈ R → Disjoint R D → ∀ g : Conf V → ℝ,
    HarmonicOn N R (proj N R D i g)

/-- C2. Two particles at `i` force a jump. -/
def ForcedJump : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (i : V), i ∈ R → ∀ (f : Conf V → ℝ) (η : Conf V), 0 < actives (η i) →
    gain N R i f η = 0

/-- C3. `(A_i - B_i)(id - Q_i) = 0`. -/
def GainProj : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (i : V), i ∈ R → ∀ (f : Conf V → ℝ) (η : Conf V), StableOn R η →
    gain N R i f η = proj N R ∅ i (gain N R i f) η

/-- C4. Avoiding first `j` and then `i` is the same as the other order. -/
def ProjComm : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (i j : V), i ∈ R → j ∈ R → i ≠ j → ∀ (g : Conf V → ℝ) (η : Conf V),
    StableOn R η →
    proj N R ∅ j (proj N (R.erase j) {j} i g) η = proj N R ∅ i (proj N (R.erase i) {i} j g) η

/-! ### Piece E: the cone and monotonicity -/

/-- E0. The law from active particles only lies in the cone. -/
def StartInCone : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (η : Conf V), (∀ i ∈ R, η i ≠ none) → InCone N R (fun g => stab N R g η)

/-- E1. `Q_i Q_j μ ≤ Q_i μ` on the cone. -/
def ProjTwice : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (μ : (Conf V → ℝ) → ℝ), InCone N R μ → ∀ i ∈ R, ∀ j ∈ R, ∀ g : Conf V → ℝ,
    ReadsOn R g → NonnegOn R g → μ (proj N R ∅ j (proj N R ∅ i g)) ≤ μ (proj N R ∅ i g)

/-- E2. `M_j` keeps the cone and does not raise the mass. -/
def KeepInCone : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (μ : (Conf V → ℝ) → ℝ), InCone N R μ → ∀ j ∈ R,
    InCone N R (keep N R j μ) ∧ keep N R j μ (fun _ => 1) ≤ μ (fun _ => 1)

/-- E3. One more particle raises the mean of an increasing test. -/
def ConeIncrease : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (μ : (Conf V → ℝ) → ℝ), InCone N R μ → ∀ f : Conf V → ℝ,
    ReadsOn R f → IncreasingOn R f → ∀ i ∈ R, μ f ≤ μ (fun η => stab N R f (addParticle η i))

/-! ### Piece F: the tails of the exit counts -/

/-- F0. The start has the tail property. -/
def TailStart : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ η : Conf V, (∀ i ∈ insert x R, η i ≠ none) →
    InTailCone N R x (fun g => stab N R g η)

/-- F1. First operation: add a particle at `j`, stabilize, count the exits. -/
def TailAdd : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ μ : (Conf V → ℝ) → ℝ, InTailCone N R x μ → ∀ j, j ≠ x →
    InTailCone N R x (fun g => μ (fun ζ => stab N R g (addParticle ζ j)))

/-- F2. Second operation: drop the outcomes with fewer than `b` at `x`. -/
def TailCut : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ μ : (Conf V → ℝ) → ℝ, InTailCone N R x μ → ∀ b : ℕ,
    InTailCone N R x (fun g => μ (fun ζ => if b ≤ actives (ζ x) then g ζ else 0))

/-- F3. A jump at `x` lowers the number there by one. -/
def TailShift : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ μ : (Conf V → ℝ) → ℝ, InTailCone N R x μ →
    InTailCone N R x (fun g => μ (fun ζ => if 1 ≤ actives (ζ x) then g (leave ζ x) else 0))

/-! ### Piece G: one site more -/

/-- G0. The law just before an instruction at `x` lies in the cone of the
other sites. The mean over the words of instructions is taken at once. -/
def BeforeInCone : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ η : Conf V, (∀ i ∈ insert x R, η i ≠ none) → ∀ k : ℕ,
    InCone N R (fun g => before N x R k g η)

/-- G1. `ξ_{k+1}` and `ξ_{k+2}` differ only in one instruction. -/
def Telescope : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ (k : ℕ) (f : Conf V → ℝ) (η : Conf V),
    modified N x R (k + 1) f η - modified N x R k f η =
      before N x R k (fun ζ => topple N x (modified N x R 0 f) ζ - f (emptyAt x ζ)) η

/-- G2. `ξ_k` tends to the unmodified result. -/
def ModifiedLimit : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ (f : Conf V → ℝ) (η : Conf V),
    Tendsto (fun k => modified N x R k f η) atTop (𝓝 (stab N (insert x R) f η))

/-- G3. One more site raises the mean of an increasing test. -/
def OneSite : Prop := ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
  ∀ (R : Finset V) (x : V), x ∉ R → ∀ η : Conf V, (∀ i ∈ insert x R, η i ≠ none) →
    ∀ f : Conf V → ℝ, ReadsOn R f → IncreasingOn R f → stab N R f η ≤ stab N (insert x R) f η

end ArwMonotonicity
