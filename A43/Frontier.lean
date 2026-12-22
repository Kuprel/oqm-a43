import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# A weighted estimate for a partial swap circuit

StripEntropy.tex bounds the sum of nonnegative swap coefficients on an
order ideal. This file checks the finite inequality used at each induction
step. The spin encoding, the inequalities from removing gates and the
summable cost of those removals are explicit hypotheses. Geometry and the
derivation of these hypotheses from the random gates are in the paper.
-/
noncomputable section
namespace A43.Frontier

open Finset Real
variable {X E J : Type} [Fintype X] [Fintype E] [Fintype J]

/-- One root bit and the set of disagreeing edges determine the spin word.
Summing instead over all such codes bounds its weighted partition function. -/
theorem code_weight (code : X → Bool × Finset E) (v : E → ℝ)
    (hc : Function.Injective code) :
    (∑ x, exp (-(∑ e ∈ (code x).2, v e))) ≤
      exp (log 2 + ∑ e, exp (-v e)) := by
  classical
  let W := fun z : Bool × Finset E => ∏ e ∈ z.2, exp (-v e)
  have hs : univ.image code ⊆ (univ : Finset Bool) ×ˢ (univ : Finset E).powerset := by
    intro y _
    simp
  calc
    _ = ∑ x, W (code x) := by simp [W, ← Real.exp_sum]
    _ = ∑ y ∈ univ.image code, W y := (sum_image hc.injOn).symm
    _ ≤ ∑ y ∈ (univ : Finset Bool) ×ˢ (univ : Finset E).powerset, W y :=
      sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => by unfold W; positivity)
    _ = 2 * ∏ e, (1 + exp (-v e)) := by
      rw [sum_product, prod_one_add]
      simp [W, two_mul]
    _ ≤ _ := by
      rw [exp_add, exp_log (by norm_num : (0:ℝ) < 2), Real.exp_sum]
      gcongr with e
      simpa [add_comm] using Real.add_one_le_exp (exp (-v e))

/-- The exponential form of the cost of one rollback controls the expected
number of disagreements. The weights need not be normalized. -/
theorem mean_energy (a energy : X → ℝ) (d : ℝ) (ha : ∀ x, 0 ≤ a x)
    (h : (∑ x, a x * exp (energy x)) ≤ (∑ x, a x) * exp d) :
    (∑ x, a x * energy x) ≤ (∑ x, a x) * d := by
  have h1 : (∑ x, a x * (energy x - d + 1)) ≤ ∑ x, a x * exp (energy x - d) :=
    sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (ha x)
  have h2 : (∑ x, a x * exp (energy x - d)) ≤ ∑ x, a x := by
    simp_rw [exp_sub, ← mul_div_assoc]
    rw [← sum_div]
    exact (div_le_iff₀ (exp_pos d)).mpr h
  simp only [mul_add, mul_sub, mul_one, sum_add_distrib, sum_sub_distrib, ← sum_mul] at h1
  linarith

/-- A form of the entropy bound that avoids taking the logarithm of
individual coefficients, including zero coefficients. -/
theorem log_weight (a energy : X → ℝ) (C : ℝ)
    (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1) (hz : 0 < ∑ x, a x)
    (he : (∑ x, exp (-energy x)) ≤ exp C) :
    log (∑ x, a x) ≤ C + (∑ x, a x * energy x) / (∑ x, a x) := by
  have h := mean_energy a (fun x => -energy x) (C - log (∑ x, a x)) ha (by
    rw [exp_sub, exp_log hz, mul_div_cancel₀ _ hz.ne']
    exact (sum_le_sum (fun x _ => mul_le_of_le_one_left (exp_pos _).le (hu x))).trans he)
  simp only [mul_neg, sum_neg_distrib] at h
  rw [← sub_le_iff_le_add', le_div_iff₀ hz]
  nlinarith

/-- Induction step in Sections 5-6. Here W is the cost allowance KF of
the paper. d j bounds the increase K(F_j - F), t j is the multiplier
sqrt(1+j)/lambda, and energy j x includes lambda. Small-height edges may
be accommodated by their trivial bounds. -/
theorem induction_step (a : X → ℝ) (code : X → Bool × Finset E) (v : E → ℝ)
    (energy : J → X → ℝ) (t d : J → ℝ) (W : ℝ)
    (hc : Function.Injective code)
    (ha : ∀ x, 0 ≤ a x) (hu : ∀ x, a x ≤ 1) (hz : 0 < ∑ x, a x)
    (ht : ∀ j, 0 ≤ t j)
    (hedge : ∀ x, (∑ e ∈ (code x).2, v e) ≤ ∑ j, t j * energy j x)
    (rollback : ∀ j, (∑ x, a x * exp (energy j x)) ≤ exp (log 2 + W + d j))
    (budget : (∑ e, exp (-v e)) + (∑ j, t j * d j) ≤ W) :
    log (∑ x, a x) ≤ log 2 + W := by
  by_contra! big
  have hsmall : exp (log 2 + W) ≤ ∑ x, a x := by
    simpa [exp_log hz] using (Real.exp_le_exp.mpr big.le)
  have hav (j : J) : (∑ x, a x * energy j x) ≤ (∑ x, a x) * d j := by
    apply mean_energy a (energy j) _ ha
    refine (rollback j).trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right hsmall (exp_pos _).le
  have htot :
      (∑ x, a x * (∑ e ∈ (code x).2, v e)) ≤ (∑ j, t j * d j) * (∑ x, a x) := by
    calc
      _ ≤ ∑ x, a x * (∑ j, t j * energy j x) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hedge x) (ha x)
      _ = ∑ j, t j * ∑ x, a x * energy j x := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun x _ => by ring
      _ ≤ ∑ j, t j * ((∑ x, a x) * d j) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hav j) (ht j)
      _ = _ := by
        rw [sum_mul]
        exact sum_congr rfl fun j _ => by ring
  have hlog := log_weight a (fun x => ∑ e ∈ (code x).2, v e) _ ha hu hz
    (code_weight code v hc)
  have he := (div_le_iff₀ hz).mpr htot
  linarith

end A43.Frontier
