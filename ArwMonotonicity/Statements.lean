/-
Activated random walk: monotonicity in input and domain, and the infinite-volume limit.

STATEMENTS ONLY: definitions and `def ... : Prop`. Nothing here is proved.
The theorem on the variance in dimension one is not formalized here.

How the finite chain is modelled. Each active particle at `i` rings at rate
`1 + lam i` (jump rate 1 plus sleep rate `lam i`). A ring is a sleep attempt with probability
`s i = lam i / (1 + lam i)` and otherwise a jump. The terminal law of this continuous-time
chain is the absorption law of its jump chain, and that is what `law` computes. So the
definition uses no stacks of instructions and no abelian property; both belong to the proof.
-/
import Mathlib

open Filter MeasureTheory
open scoped Topology

namespace ArwMonotonicity

universe u

/-! ### Finite networks -/

/-- Jump probabilities and sleep rates on a finite vertex set. The sink is not a vertex:
from `i` a particle jumps to the sink with probability `1 - ∑ j, P i j`. -/
structure Data (V : Type u) where
  P : Matrix V V ℝ
  lam : V → ℝ

variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The hypotheses on a network. The condition on the spectral radius is written as `P ^ n → 0`,
which is equivalent for a finite matrix. -/
structure Admissible (N : Data V) : Prop where
  nonneg : ∀ i j, 0 ≤ N.P i j
  row_le_one : ∀ i, ∑ j, N.P i j ≤ 1
  zero_diag : ∀ i, N.P i i = 0
  transient : Tendsto (fun n : ℕ => N.P ^ n) atTop (𝓝 0)
  lam_pos : ∀ i, 0 < N.lam i

/-- The induced network on `U`: the matrix is restricted and jumps leaving `U` go to the sink. -/
def Data.restrict (N : Data V) (U : Finset V) : Data U :=
  ⟨N.P.submatrix Subtype.val Subtype.val, fun u => N.lam u⟩

/-! ### The finite chain -/

/-- State of the network. At a vertex, `none` is one sleeping particle and `some k` is `k`
active particles (`some 0` is an empty vertex). A sleeper is always alone. -/
abbrev Conf (V : Type u) := V → Option ℕ

/-- Number of active particles at a vertex. -/
def actives (o : Option ℕ) : ℕ := o.getD 0

/-- No active particle anywhere. -/
def Stable (η : Conf V) : Prop := ∀ i, actives (η i) = 0

instance (η : Conf V) : Decidable (Stable η) := by unfold Stable; infer_instance

/-- One more particle arrives; it wakes a sleeper. -/
def arrive : Option ℕ → Option ℕ
  | none => some 2
  | some k => some (k + 1)

/-- A sleep attempt succeeds only for a lone particle. -/
def sleepTry : Option ℕ → Option ℕ
  | some 1 => none
  | o => o

/-- One active particle leaves `i` (for the sink). -/
def leave (η : Conf V) (i : V) : Conf V := Function.update η i (some (actives (η i) - 1))

/-- One active particle jumps from `i` to `j`. -/
def jump (η : Conf V) (i j : V) : Conf V :=
  Function.update (leave η i) j (arrive (leave η i j))

/-- A sleep attempt at `i`. -/
def attempt (η : Conf V) (i : V) : Conf V := Function.update η i (sleepTry (η i))

/-- Total ringing rate of the active particles at `i`. -/
def rate (N : Data V) (η : Conf V) (i : V) : ℝ := (1 + N.lam i) * actives (η i)

/-- One step of the jump chain acting on functions: `step N f η` is the expectation of `f`
after one step from `η`. Stable states are absorbing. The divisions are by positive numbers
when `N` is admissible and `η` is not stable. -/
noncomputable def step (N : Data V) (f : Conf V → ℝ) (η : Conf V) : ℝ :=
  if Stable η then f η else
    ∑ i, rate N η i / (∑ k, rate N η k) *
      (N.lam i / (1 + N.lam i) * f (attempt η i)
        + (1 - N.lam i / (1 + N.lam i)) *
          (∑ j, N.P i j * f (jump η i j) + (1 - ∑ j, N.P i j) * f (leave η i)))

/-- The stable pattern: `true` for a sleeper, `false` for a vacancy. -/
def pattern (η : Conf V) : V → Bool := fun i => (η i).isNone

/-- The probability that the chain started from the state `η` ends in the stable pattern `x`.
It is the supremum over `n` of the probability of being stable with pattern `x` after `n`
steps. A supremum of an unbounded real family would be `0` in Lean; `LawIsProbability` below
rules out any such accident. -/
noncomputable def lawFrom (N : Data V) (η : Conf V) (x : V → Bool) : ℝ :=
  ⨆ n : ℕ, (step N)^[n] (fun ζ => if Stable ζ ∧ pattern ζ = x then 1 else 0) η

/-- `L_V(h)`: the law of the final pattern when `h v` active particles start at each `v`, none
of them asleep. -/
noncomputable def law (N : Data V) (h : V → ℕ) : (V → Bool) → ℝ :=
  lawFrom N (fun i => some (h i))

/-- The stable state with pattern `x`. -/
def ofPattern (x : V → Bool) : Conf V := fun i => if x i then none else some 0

/-- The addition operator at `i` on laws of stable patterns: add one active particle at `i`
and stabilize. -/
noncomputable def addAt (N : Data V) (i : V) (μ : (V → Bool) → ℝ) (y : V → Bool) : ℝ :=
  ∑ x, μ x * lawFrom N (Function.update (ofPattern x) i (arrive (ofPattern x i))) y

/-! ### Stochastic order and marginals -/

/-- Stochastic order `μ ≤st ν`, tested against every increasing real function. Constants are
increasing, so this forces `μ` and `ν` to have the same total mass. -/
def StochLE {α : Type*} [Fintype α] [Preorder α] (μ ν : α → ℝ) : Prop :=
  ∀ f : α → ℝ, Monotone f → ∑ x, f x * μ x ≤ ∑ x, f x * ν x

/-- Image of a law of patterns under `x ↦ x ∘ ι` (restriction of the coordinates). -/
def marginal {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ι : β → α) (μ : (α → Bool) → ℝ) (y : β → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x => x ∘ ι = y), μ x

/-! ### Statements on finite networks -/

/-- The chain is absorbed, so `L_V(h)` is a probability law. -/
def LawIsProbability : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N → ∀ h : V → ℕ,
    (∀ x, 0 ≤ law N h x) ∧ ∑ x, law N h x = 1

/-- Implicit in the definition of the induced network: it satisfies the hypotheses again. -/
def RestrictAdmissible : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N → ∀ U : Finset V,
    Admissible (N.restrict U)

/-- Monotonicity in the input: a larger input gives a stochastically larger law. -/
def InputMonotonicity : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ h h' : V → ℕ, h ≤ h' → StochLE (law N h) (law N h')

/-- Monotonicity in the domain: a larger network gives a stochastically larger law on the smaller
one. `U = ∅` and `U = univ` are allowed; both cases are easy and neither makes the rest
easy. -/
def DomainMonotonicity : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    ∀ (h : V → ℕ) (U : Finset V),
      StochLE (law (N.restrict U) (fun u => h u)) (marginal Subtype.val (law N h))

/-- The sampling assertion (Levine and Silvestri, Proposition 10 of arXiv:2306.01698) in this
form: the law from one active particle per site is invariant under every single addition, and the
product of the addition operators over all sites, each once, sends every law to it. Hence it is the
only law invariant under every addition. Uniqueness for the chain that adds at one fixed site is not
claimed; it fails on disconnected sets. Not needed for monotonicity or the limit; it characterizes
`π_V`. -/
def WiredSampling : Prop :=
  ∀ (V : Type u) [Fintype V] [DecidableEq V] (N : Data V), Admissible N →
    (∀ i : V, addAt N i (law N (fun _ => 1)) = law N (fun _ => 1)) ∧
    ∀ μ : (V → Bool) → ℝ, (∀ x, 0 ≤ μ x) → ∑ x, μ x = 1 →
      (Finset.univ : Finset V).toList.foldr (addAt N) μ = law N (fun _ => 1)

/-! ### `ℤ^d` -/

/-- A site of `ℤ^d`. -/
abbrev Site (d : ℕ) := Fin d → ℤ

/-- Nearest neighbours. -/
def Adj {d : ℕ} (x y : Site d) : Prop := ∑ k, (x k - y k).natAbs = 1

instance {d : ℕ} (x y : Site d) : Decidable (Adj x y) := by unfold Adj; infer_instance

/-- The wired network on `V`: symmetric nearest-neighbour walk, constant sleep
rate `lam`, particles killed on leaving `V`. -/
noncomputable def grid (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : Data V :=
  ⟨fun i j => if Adj (i : Site d) (j : Site d) then 1 / (2 * d) else 0, fun _ => lam⟩

/-- `π_V`: one active particle at every site of `V`, then stabilize. -/
noncomputable def wired (d : ℕ) (lam : ℝ) (V : Finset (Site d)) : (V → Bool) → ℝ :=
  law (grid d lam V) (fun _ => 1)

/-- The probability under `π_V` of the pattern `σ` on `W`, with the sites of `W` outside `V`
read as vacant. Along `V → ∞` eventually `W ⊆ V`, so the convention does not affect limits. -/
noncomputable def wiredCyl (d : ℕ) (lam : ℝ) (V W : Finset (Site d)) (σ : W → Bool) : ℝ :=
  ∑ x ∈ Finset.univ.filter (fun x : V → Bool =>
      ∀ w : W, (if h : (w : Site d) ∈ V then x ⟨w, h⟩ else false) = σ w),
    wired d lam V x

/-- The finite restrictions of the walk are admissible networks. -/
def GridAdmissible : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ V : Finset (Site d), Admissible (grid d lam V)

/-- Domination of the wired laws: `π_U ≤st π_V |_U` for `U ⊆ V`. -/
def WiredDomination : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam → ∀ (U V : Finset (Site d)) (hUV : U ⊆ V),
    StochLE (wired d lam U)
      (marginal (fun u : U => (⟨u, hUV u.2⟩ : V)) (wired d lam V))

/-- The infinite-volume limit. `atTop` on finite
sets covers every exhaustion: a sequence `V_n` that eventually contains every
fixed finite set tends to `atTop`. The limit is unique because the cylinder values are fixed. -/
def WiredLimit : Prop :=
  ∀ d : ℕ, 1 ≤ d → ∀ lam : ℝ, 0 < lam →
    ∃ μ : Measure (Site d → Bool), IsProbabilityMeasure μ ∧
      (∀ z : Site d, μ.map (fun ω y => ω (y + z)) = μ) ∧
      ∀ (W : Finset (Site d)) (σ : W → Bool),
        Tendsto (fun V : Finset (Site d) => wiredCyl d lam V W σ) atTop
          (𝓝 (μ.real {ω | ∀ w : W, ω w = σ w}))

end ArwMonotonicity
