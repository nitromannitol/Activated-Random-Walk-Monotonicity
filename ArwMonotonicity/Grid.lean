/-
Activated random walk: every finite piece of `ℤ^d`, `d ≥ 1`, is an admissible network.

Transience is proved with the function `R^2 - x_0^2`, which the walk lowers by `1/d` at each
step.
-/
import ArwMonotonicity.Statements

open Filter
open scoped Topology

namespace ArwMonotonicity

set_option linter.unusedSectionVars false

/-- The neighbour of `x` in direction `k`, up or down. -/
def nbr {d : ℕ} (x : Site d) (p : Fin d × Bool) : Site d :=
  Function.update x p.1 (x p.1 + if p.2 then 1 else -1)

lemma exists_nbr_of_adj {d : ℕ} {x y : Site d} (h : Adj x y) : ∃ p, y = nbr x p := by
  unfold Adj at h
  obtain ⟨k, hk⟩ : ∃ k, (x k - y k).natAbs ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [Finset.sum_eq_zero (fun k _ => h0 k)] at h
    exact absurd h (by decide)
  have hsplit := Finset.sum_erase_add Finset.univ (fun k => (x k - y k).natAbs) (Finset.mem_univ k)
  have hk1 : (x k - y k).natAbs = 1 := by omega
  have hrest : ∑ j ∈ Finset.univ.erase k, (x j - y j).natAbs = 0 := by omega
  have hother : ∀ j, j ≠ k → y j = x j := by
    intro j hj
    have := Finset.sum_eq_zero_iff.mp hrest j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)
    omega
  have hcases : y k = x k + 1 ∨ y k = x k + -1 := by omega
  rcases hcases with hc | hc
  · refine ⟨(k, true), funext fun j => ?_⟩
    by_cases hj : j = k
    · subst hj; simp [nbr, hc]
    · simp [nbr, hj, hother j hj]
  · refine ⟨(k, false), funext fun j => ?_⟩
    by_cases hj : j = k
    · subst hj; simp [nbr, hc]
    · simp [nbr, hj, hother j hj]

/-- A sum over the neighbours of `x` inside `V` is at most the sum over all `2d` neighbours. -/
lemma sum_adj_le {d : ℕ} (V : Finset (Site d)) (x : Site d) (g : Site d → ℝ)
    (hg : ∀ p, 0 ≤ g (nbr x p)) :
    ∑ y ∈ V.filter (fun y => Adj x y), g y ≤ ∑ p, g (nbr x p) := by
  classical
  have hsub : V.filter (fun y => Adj x y) ⊆ Finset.univ.image (nbr x) := by
    intro y hy
    obtain ⟨p, hp⟩ := exists_nbr_of_adj (Finset.mem_filter.mp hy).2
    exact Finset.mem_image.mpr ⟨p, Finset.mem_univ _, hp.symm⟩
  have hg' : ∀ y ∈ Finset.univ.image (nbr x), 0 ≤ g y := by
    intro y hy
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
    exact hg p
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun y hy _ => hg' y hy).trans ?_
  exact Finset.sum_image_le_of_nonneg hg'

theorem gridAdmissible : GridAdmissible := by
  intro d hd lam hlam V
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have h2d : (0 : ℝ) < 2 * d := by positivity
  have hP : ∀ i j : V, (grid d lam V).P i j
      = if Adj (i : Site d) (j : Site d) then 1 / (2 * (d : ℝ)) else 0 := fun _ _ => rfl
  have nonneg : ∀ i j : V, 0 ≤ (grid d lam V).P i j := by
    intro i j
    rw [hP]
    split
    · positivity
    · exact le_rfl
  -- a row of `P` applied to a function which is nonnegative on the neighbours
  have row : ∀ (i : V) (g : Site d → ℝ), (∀ p, 0 ≤ g (nbr (i : Site d) p)) →
      ∑ j : V, (grid d lam V).P i j * g j ≤ (∑ p, g (nbr (i : Site d) p)) / (2 * d) := by
    intro i g hg
    have h1 : ∑ j : V, (grid d lam V).P i j * g j
        = (∑ y ∈ V.filter (fun y => Adj (i : Site d) y), g y) / (2 * d) := by
      simp only [hP]
      rw [Finset.sum_coe_sort V (fun y => (if Adj (i : Site d) y then 1 / (2 * (d : ℝ)) else 0)
        * g y), Finset.sum_filter, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ => ?_
      split
      · ring
      · simp
    rw [h1]
    exact div_le_div_of_nonneg_right (sum_adj_le V _ g hg) h2d.le
  refine
    { nonneg := nonneg
      row_le_one := fun i => ?_
      zero_diag := fun i => ?_
      transient := ?_
      lam_pos := fun _ => hlam }
  · have h := row i (fun _ => 1) (fun _ => zero_le_one)
    simp only [mul_one] at h
    refine h.trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_mul, Nat.cast_ofNat, mul_comm,
      div_self h2d.ne']
  · rw [hP, ite_eq_right]
    simp [Adj]
  · set k0 : Fin d := ⟨0, hd⟩ with hk0
    set M : ℕ := V.sup (fun x => (x k0).natAbs) with hM
    set R : ℝ := (M : ℝ) + 1 with hR
    set u : Site d → ℝ := fun x => R ^ 2 - (x k0 : ℝ) ^ 2 with hu
    have hR1 : 1 ≤ R := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      linarith
    have hbound : ∀ i : V, |((i : Site d) k0 : ℝ)| ≤ M := by
      intro i
      have h : ((i : Site d) k0).natAbs ≤ M :=
        Finset.le_sup (f := fun x : Site d => (x k0).natAbs) i.2
      have h' : (((i : Site d) k0).natAbs : ℝ) ≤ M := by exact_mod_cast h
      rwa [Nat.cast_natAbs, Int.cast_abs] at h'
    have hu1 : ∀ i : V, 1 ≤ u i := by
      intro i
      have h := hbound i
      have hsq : (((i : Site d) k0 : ℝ)) ^ 2 ≤ (M : ℝ) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h 2
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      simp only [hu, hR]
      nlinarith
    have hnbr0 : ∀ (i : V) (p : Fin d × Bool), 0 ≤ u (nbr (i : Site d) p) := by
      intro i p
      have h := abs_le.mp (hbound i)
      have habs : |((nbr (i : Site d) p) k0 : ℝ)| ≤ R := by
        unfold nbr
        rw [Function.update_apply]
        split
        · rename_i hk
          rw [← hk]
          rw [abs_le]
          split <;> push_cast <;> constructor <;> linarith [h.1, h.2]
        · rw [abs_le]
          constructor <;> linarith [h.1, h.2]
      have hsq : (((nbr (i : Site d) p) k0 : ℝ)) ^ 2 ≤ R ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      simp only [hu]
      linarith
    have hsum : ∀ x : Site d, ∑ p, u (nbr x p) = 2 * d * u x - 2 := by
      intro x
      have h1 : ∀ k : Fin d, ∑ b : Bool, u (nbr x (k, b))
          = 2 * u x - if k = k0 then 2 else 0 := by
        intro k
        rw [Fintype.sum_bool]
        unfold nbr
        simp only [hu, Function.update_apply]
        by_cases hk : k = k0
        · subst hk
          simp only [ite_true, Bool.false_eq_true, ite_false]
          push_cast
          ring
        · rw [ite_eq_right (Ne.symm hk), ite_eq_right (Ne.symm hk), ite_eq_right hk]
          ring
      rw [Fintype.sum_prod_type]
      simp only [h1]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.sum_ite_eq' Finset.univ k0,
        ite_eq_left (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    set θ : ℝ := 1 - 1 / (d * R ^ 2) with hθ
    have hdR : 1 ≤ (d : ℝ) * R ^ 2 := by
      have h1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
      have h2 : 1 ≤ R ^ 2 := one_le_pow₀ hR1
      nlinarith
    have θ0 : 0 ≤ θ := by
      have : 1 / ((d : ℝ) * R ^ 2) ≤ 1 := by
        rw [div_le_one (by linarith)]
        exact hdR
      linarith
    have θ1 : θ < 1 := by
      have : 0 < 1 / ((d : ℝ) * R ^ 2) := by
        apply div_pos one_pos
        linarith
      linarith
    have contract : ∀ i : V, ∑ j : V, (grid d lam V).P i j * u j ≤ θ * u i := by
      intro i
      refine (row i u (hnbr0 i)).trans ?_
      rw [hsum]
      have hule : u i ≤ R ^ 2 := by
        simp only [hu]
        nlinarith [sq_nonneg (((i : Site d) k0 : ℝ))]
      have h1 : u i / (d * R ^ 2) ≤ 1 / d := by
        rw [div_le_div_iff₀ (by linarith) hd0]
        nlinarith [mul_le_mul_of_nonneg_left hule hd0.le]
      have h2 : (2 * (d : ℝ) * u i - 2) / (2 * d) = u i - 1 / d := by
        field_simp
      have h3 : θ * u i = u i - u i / (d * R ^ 2) := by
        rw [hθ]; ring
      rw [h2, h3]
      linarith
    have pow_nonneg' : ∀ n (i j : V), 0 ≤ ((grid d lam V).P ^ n) i j := by
      intro n
      induction n with
      | zero => intro i j; rw [pow_zero, Matrix.one_apply]; split <;> norm_num
      | succ n ih =>
        intro i j
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (ih i k) (nonneg k j)
    have decay : ∀ n (i : V), ∑ j : V, ((grid d lam V).P ^ n) i j * u j ≤ θ ^ n * u i := by
      intro n
      induction n with
      | zero => intro i; simp [Matrix.one_apply]
      | succ n ih =>
        intro i
        have h1 : ∑ j : V, ((grid d lam V).P ^ (n + 1)) i j * u j
            = ∑ l : V, ((grid d lam V).P ^ n) i l * ∑ j : V, (grid d lam V).P l j * u j := by
          simp only [pow_succ, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
          exact Finset.sum_comm
        rw [h1]
        calc ∑ l : V, ((grid d lam V).P ^ n) i l * ∑ j : V, (grid d lam V).P l j * u j
            ≤ ∑ l : V, ((grid d lam V).P ^ n) i l * (θ * u l) :=
              Finset.sum_le_sum fun l _ =>
                mul_le_mul_of_nonneg_left (contract l) (pow_nonneg' n i l)
          _ = θ * ∑ l : V, ((grid d lam V).P ^ n) i l * u l := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun l _ => by ring
          _ ≤ θ * (θ ^ n * u i) := mul_le_mul_of_nonneg_left (ih i) θ0
          _ = θ ^ (n + 1) * u i := by ring
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have hlim : Tendsto (fun n : ℕ => θ ^ n * u a) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one θ0 θ1).mul_const (u a)
      rwa [zero_mul] at this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun n => pow_nonneg' n a b) (fun n => ?_)
    calc ((grid d lam V).P ^ n) a b
        ≤ ((grid d lam V).P ^ n) a b * u b :=
          le_mul_of_one_le_right (pow_nonneg' n a b) (hu1 b)
      _ ≤ ∑ j : V, ((grid d lam V).P ^ n) a j * u j :=
          Finset.single_le_sum (f := fun j : V => ((grid d lam V).P ^ n) a j * u j)
            (fun j _ => mul_nonneg (pow_nonneg' n a j) (le_trans zero_le_one (hu1 j)))
            (Finset.mem_univ b)
      _ ≤ θ ^ n * u a := decay n a

end ArwMonotonicity
