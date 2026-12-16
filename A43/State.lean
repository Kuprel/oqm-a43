import A43.Basic

/-! The postselection state of equation (2), for an arbitrary array of amplitudes. -/
noncomputable section
namespace A43

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

/-- The squared norm of the unnormalized branch after measuring B. -/
def weight (M : Matrix I J ℂ) : ℝ := (M * Mᴴ).trace.re

/-- The reduced state on A, normalized by the branch weight.
Only positive-weight branches enter the probability statement. -/
def background (M : Matrix I J ℂ) : Matrix I I ℂ := (weight M)⁻¹ • (M * Mᴴ)

/-- The non-smooth quantum min-entropy in bits. The norm is the Euclidean operator norm. -/
def minEntropy [DecidableEq I] (ρ : Matrix I I ℂ) : ℝ := -Real.logb 2 ‖ρ‖

theorem weight_eq (M : Matrix I J ℂ) :
    weight M = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  simp [weight, Matrix.trace, Matrix.mul_apply, Complex.re_sum, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, -Complex.ofReal_pow]

theorem background_apply (M : Matrix I J ℂ) (i i' : I) :
    background M i i' = (weight M)⁻¹ • ∑ j, M i j * star (M i' j) := by
  simp [background, Matrix.mul_apply]

theorem background_psd (M : Matrix I J ℂ) : (background M).PosSemidef := by
  have h := posSemidef_self_mul_conjTranspose M
  exact h.smul (inv_nonneg.mpr (Complex.nonneg_iff.mp h.trace_nonneg).1)

theorem background_trace (M : Matrix I J ℂ) (hw : 0 < weight M) :
    (background M).trace = 1 := by
  have him := (Complex.nonneg_iff.mp (posSemidef_self_mul_conjTranspose M).trace_nonneg).2
  rw [background, trace_smul]
  apply Complex.ext
  · simpa [weight] using inv_mul_cancel₀ hw.ne'
  · simp [← him]

variable [DecidableEq I] [DecidableEq J]

private theorem diagonal_le (T : Matrix J J ℂ) (j : J) : (T j j).re ≤ ‖T‖ := by
  let v : EuclideanSpace ℂ J := PiLp.single 2 j 1
  have h := (PiLp.norm_apply_le _ j).trans (T.l2_opNorm_mulVec v)
  change ‖(T *ᵥ v.ofLp) j‖ ≤ ‖T‖ * ‖v‖ at h
  refine (Complex.re_le_norm _).trans ?_
  simpa [v, PiLp.ofLp_single, Matrix.mulVec_single_one, Matrix.col] using h

/-- Bound the trace on the *column* space. The two Gram matrices have equal norm. -/
theorem weight_le (M : Matrix I J ℂ) :
    weight M ≤ (Fintype.card J : ℝ) * ‖M * Mᴴ‖ := by
  have heq : ‖Mᴴ * M‖ = ‖M * Mᴴ‖ := by
    have h := l2_opNorm_conjTranspose_mul_self Mᴴ
    rw [conjTranspose_conjTranspose, l2_opNorm_conjTranspose] at h
    exact (l2_opNorm_conjTranspose_mul_self M).trans h.symm
  rw [weight, trace_mul_comm, ← heq, Matrix.trace, Complex.re_sum]
  calc
    _ ≤ ∑ _ : J, ‖Mᴴ * M‖ := Finset.sum_le_sum fun j _ => diagonal_le (Mᴴ * M) j
    _ = _ := by simp

theorem norm_background_lower (M : Matrix I J ℂ) (hw : 0 < weight M)
    (hj : 0 < Fintype.card J) :
    (Fintype.card J : ℝ)⁻¹ ≤ ‖background M‖ := by
  rw [inv_le_iff_one_le_mul₀' (by exact_mod_cast hj), background, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
  calc
    (1 : ℝ) = (weight M)⁻¹ * weight M := (inv_mul_cancel₀ hw.ne').symm
    _ ≤ (weight M)⁻¹ * ((Fintype.card J : ℝ) * ‖M * Mᴴ‖) :=
      mul_le_mul_of_nonneg_left (weight_le M) (by positivity)
    _ = _ := by ring

/-- A subsystem purified by q qubits has min-entropy at most q. -/
theorem entropy_le_qubits (M : Matrix I J ℂ) (hw : 0 < weight M) (q : ℕ)
    (hdim : Fintype.card J = 2 ^ q) : minEntropy (background M) ≤ q := by
  have hn := norm_background_lower M hw (by rw [hdim]; positivity)
  rw [hdim] at hn
  push_cast at hn
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_inv, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h
  unfold minEntropy
  linarith

end A43
