import A43.State
import Mathlib.Analysis.Matrix.Spectrum

/-! Min-entropy in bits from a bound on the rank of the branch matrix. -/
noncomputable section
namespace A43

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]

/-- Only nonzero eigenvalues contribute to the trace. -/
theorem trace_le_rank_mul_norm (T : Matrix I I ℂ) (h : T.IsHermitian) :
    T.trace.re ≤ (T.rank : ℝ) * ‖T‖ := by
  cases isEmpty_or_nonempty I with
  | inl hI => simp [Matrix.trace]; positivity
  | inr hI =>
    have he (i : I) : h.eigenvalues i ≤ ‖T‖ :=
      (Real.le_norm_self _).trans (spectrum.norm_le_norm_of_mem (h.eigenvalues_mem_spectrum_real i))
    rw [h.trace_eq_sum_eigenvalues, Complex.re_sum, h.rank_eq_card_non_zero_eigs,
      Fintype.card_subtype]
    simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
    rw [← Finset.sum_filter_ne_zero]
    exact (Finset.sum_le_sum (fun i _ => he i)).trans_eq (by simp)

/-- A rank bound need not be rounded up to a power of two. -/
theorem entropy_le_log_of_rank (M : Matrix I J ℂ) (hw : 0 < weight M) (r : ℕ)
    (hr : M.rank ≤ r) : minEntropy (background M) ≤ Real.logb 2 r := by
  have hw' : weight M ≤ (r : ℝ) * ‖M * Mᴴ‖ := by
    have h := trace_le_rank_mul_norm _ (posSemidef_self_mul_conjTranspose M).isHermitian
    apply h.trans
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast (rank_mul_le_left M Mᴴ).trans hr)
      (norm_nonneg _)
  have hr' : 0 < (r : ℝ) := pos_of_mul_pos_left (hw.trans_le hw') (norm_nonneg _)
  have hn : ((r : ℝ))⁻¹ ≤ ‖background M‖ := by
    rw [inv_le_iff_one_le_mul₀' (by positivity), background, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hw.le)]
    calc
      (1 : ℝ) = (weight M)⁻¹ * weight M := (inv_mul_cancel₀ hw.ne').symm
      _ ≤ (weight M)⁻¹ * ((r : ℝ) * ‖M * Mᴴ‖) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) hn
  rw [Real.logb_inv] at h
  exact neg_le.mp h

/-- The intrinsic rank of the rectangular branch matrix suffices. -/
theorem entropy_le_log_rank (M : Matrix I J ℂ) (hw : 0 < weight M) :
    minEntropy (background M) ≤ Real.logb 2 M.rank :=
  entropy_le_log_of_rank M hw _ le_rfl

/-- Postselection of positive weight on a branch of matrix rank at most
`2 ^ q` leaves at most `q` bits of min-entropy, regardless of the ambient dimensions. -/
theorem entropy_le_of_rank (M : Matrix I J ℂ) (hw : 0 < weight M) (q : ℕ)
    (hr : M.rank ≤ 2 ^ q) : minEntropy (background M) ≤ q := by
  have h := entropy_le_log_of_rank M hw _ hr
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num),
    mul_one] at h
  exact h

end A43
