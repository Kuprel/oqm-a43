import A43.Rank
import Mathlib.Analysis.Matrix.PosDef

/-!
# From the largest Schmidt coefficient to an entropy failure probability

We split the columns of a normalized coefficient matrix into blocks M x,
one for each outcome x of measuring B. No estimate on an individual
outcome's weight is necessary.
-/
noncomputable section
namespace A43.Tail

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J X : Type} [Fintype I] [Fintype J] [Fintype X]
  [DecidableEq I] [DecidableEq J]

theorem gram_norm (T : Matrix I J ℂ) : ‖T * Tᴴ‖ = ‖T‖ ^ 2 := by
  simpa only [conjTranspose_conjTranspose, l2_opNorm_conjTranspose, sq] using
    l2_opNorm_conjTranspose_mul_self Tᴴ

theorem left_norm (T : Matrix I J ℂ) {U : Matrix I I ℂ} (h : Uᴴ * U = 1) :
    ‖U * T‖ = ‖T‖ := by
  have hh := l2_opNorm_conjTranspose_mul_self (U * T)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Uᴴ, h, Matrix.one_mul,
    l2_opNorm_conjTranspose_mul_self] at hh
  nlinarith [norm_nonneg T, norm_nonneg (U * T)]

theorem right_norm (T : Matrix I J ℂ) {U : Matrix J J ℂ} (h : U * Uᴴ = 1) :
    ‖T * U‖ = ‖T‖ := by
  have hh := gram_norm (T * U)
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, h, Matrix.one_mul,
    gram_norm] at hh
  nlinarith [norm_nonneg T, norm_nonneg (T * U)]

omit [DecidableEq J] in
theorem psd_norm_le_trace {T : Matrix I I ℂ} (h : T.PosSemidef) : ‖T‖ ≤ T.trace.re := by
  have hh := h.isHermitian
  conv_lhs => rw [hh.spectral_theorem, Unitary.conjStarAlgAut_apply]
  have hl : (hh.eigenvectorUnitary.val)ᴴ * hh.eigenvectorUnitary.val = 1 :=
    hh.eigenvectorUnitary.property.1
  rw [right_norm _ (by
    change hh.eigenvectorUnitary.valᴴ * (hh.eigenvectorUnitary.valᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose, hl]), left_norm _ hl, l2_opNorm_diagonal,
    hh.trace_eq_sum_eigenvalues, Complex.re_sum]
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_re]
  apply (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg (fun i _ => h.eigenvalues_nonneg i))).mpr
  intro i
  simp only [Function.comp_apply, Complex.norm_real,
    Real.norm_of_nonneg (h.eigenvalues_nonneg i)]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Born mass of the branches that miss the given entropy threshold in bits.
Zero-weight outcomes contribute nothing. -/
def failure (M : X → Matrix I J ℂ) (t : ℝ) : ℝ :=
  ∑ x, if minEntropy (background (M x)) < t then weight (M x) else 0

omit [DecidableEq J] in
theorem one_branch (M : Matrix I J ℂ) (t : ℝ) :
    ‖M * Mᴴ‖ ≤ (if minEntropy (background M) < t then weight M else 0) +
      weight M * (2 : ℝ) ^ (-t) := by
  have hu : ‖M * Mᴴ‖ ≤ weight M := psd_norm_le_trace (posSemidef_self_mul_conjTranspose M)
  have hw := (norm_nonneg _).trans hu
  by_cases hf : minEntropy (background M) < t
  · rw [if_pos hf]
    exact hu.trans (le_add_of_nonneg_right (by positivity))
  rw [if_neg hf, zero_add]
  have hh : ‖background M‖ ≤ (2 : ℝ) ^ (-t) := by
    rcases (norm_nonneg (background M)).eq_or_lt with hz | hp
    · rw [← hz]; positivity
    apply (Real.logb_le_iff_le_rpow (by norm_num) hp).mp
    unfold minEntropy at hf
    linarith
  rcases hw.eq_or_lt with hz | hp
  · simpa [← hz] using hu
  rw [background, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hp.le)] at hh
  exact (inv_mul_le_iff₀ hp).mp hh

omit [DecidableEq J] in
/-- A lower bound on the probability of missing t bits, after averaging over
all Born outcomes on B, from the unmeasured operator norm. -/
theorem failure_lower {K : Type} [Fintype K] [DecidableEq K] (T : Matrix I K ℂ)
    (M : X → Matrix I J ℂ) (t : ℝ) (hn : ∑ x, weight (M x) = 1)
    (hblocks : T * Tᴴ = ∑ x, M x * (M x)ᴴ) :
    ‖T‖ ^ 2 - (2 : ℝ) ^ (-t) ≤ failure M t := by
  rw [sub_le_iff_le_add, ← gram_norm, hblocks]
  apply (norm_sum_le _ _).trans
  apply (Finset.sum_le_sum (fun x _ => one_branch (M x) t)).trans_eq
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, hn, one_mul, failure]

omit [Fintype I] [DecidableEq I] [DecidableEq J] in
/-- In particular the block identity is automatic for a pair of column indices. -/
theorem column_blocks (T : Matrix I (X × J) ℂ) :
    T * Tᴴ = ∑ x, (T.submatrix id (Prod.mk x)) * (T.submatrix id (Prod.mk x))ᴴ := by
  ext i j
  simp [Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]

end A43.Tail
