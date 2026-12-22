import A43.Clifford.Discrete
import A43.Cut

/-!
# Flat spectra and Pauli purities

A positive matrix whose Pauli means are discrete is a multiple of a
projector, so its purity is the inverse of its rank. For a wave with
discrete means, the purity of a region is computed from the Pauli means of
the labels supported there, and equals the inverse Schmidt rank across the
region. The stabilizing labels form a subgroup; counting them gives
subadditivity and the cost of adding qubits.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit
open scoped ComplexOrder

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Every Pauli mean of a matrix is 0 or plus or minus its trace. -/
def DiscreteM (X : Matrix (Word W) (Word W) ℂ) : Prop :=
  ∀ a, (pauli a * X).trace = 0 ∨ (pauli a * X).trace = X.trace ∨
    (pauli a * X).trace = -X.trace

/-- Labels with a nonzero mean. -/
def stabM (X : Matrix (Word W) (Word W) ℂ) : Finset (Label W) :=
  Finset.univ.filter fun a => (pauli a * X).trace ≠ 0

/-- Pauli purity of a matrix on a region, normalized by the squared trace. -/
def purM (E : Finset W) (X : Matrix (Word W) (Word W) ℂ) : ℝ :=
  ((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, ‖(pauli a * X).trace‖ ^ 2 / ‖X.trace‖ ^ 2

/-- Pauli purity of a wave on a region. -/
def pur (E : Finset W) (φ : Wave W) : ℝ :=
  ((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, ‖expect a φ‖ ^ 2 / ‖norm2 φ‖ ^ 2

/-- Amplitudes as a matrix across a region and its complement. -/
def reshape (R : Finset W) (φ : Wave W) : Matrix (↥R → Bool) (↥Rᶜ → Bool) ℂ :=
  branch R Rᶜ φ (fun _ => false)

/-- A positive semidefinite matrix factors as `Bᴴ * B`, using the spectral theorem. -/
private theorem flatM_psd_factor {n : Type} [Fintype n] [DecidableEq n] {X : Matrix n n ℂ}
    (hX : X.PosSemidef) : ∃ B : Matrix n n ℂ, X = Bᴴ * B := by
  set U := hX.isHermitian.eigenvectorUnitary
  refine ⟨diagonal (fun i => ((Real.sqrt (hX.isHermitian.eigenvalues i) : ℝ) : ℂ)) *
    star (U : Matrix n n ℂ), ?_⟩
  conv_lhs => rw [hX.isHermitian.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, conjTranspose_mul, diagonal_conjTranspose]
  rw [Matrix.star_eq_conjTranspose, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (diagonal (star _)), diagonal_mul_diagonal]
  congr 3
  funext i
  simp only [Function.comp_apply, Pi.star_apply, RCLike.star_def, Complex.conj_ofReal]
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hX.eigenvalues_nonneg i)]
  rfl

private theorem flatM_sgn_mul_self (e : Bool) : sgn e * sgn e = 1 := by
  cases e <;> simp [sgn]

private theorem flatM_star_sgn (e : Bool) : star (sgn e) = sgn e := by
  cases e <;> simp [sgn]

private theorem flatM_sgn_ne_zero (e : Bool) : sgn e ≠ 0 := by
  cases e <;> simp [sgn]

/-- A mean of modulus one for a positive matrix forces an eigenspace. -/
theorem eigenM {X : Matrix (Word W) (Word W) ℂ} (hX : X.PosSemidef) {a : Label W} {e : Bool}
    (h : (pauli a * X).trace = sgn e * X.trace) : pauli a * X = sgn e • X := by
  obtain ⟨B, hB⟩ := flatM_psd_factor hX
  have hs := flatM_sgn_mul_self e
  set s := sgn e with hs_def
  set P := pauli a with hP
  -- `Q = 1 - s P` is twice the projector onto the `-s` eigenspace of `P`.
  set Q : Matrix (Word W) (Word W) ℂ := 1 - s • P with hQ
  have hQH : Qᴴ = Q := by
    rw [hQ, conjTranspose_sub, conjTranspose_one, conjTranspose_smul, hP, pauli_conjTranspose,
      hs_def, flatM_star_sgn]
  have hQQ : Q * Q = (2 : ℂ) • Q := by
    rw [hQ, sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hP, pauli_mul_self, hs, one_smul]
    rw [two_smul]
    abel
  have htrQ : (Q * X).trace = 0 := by
    rw [hQ, sub_mul, Matrix.one_mul, Matrix.smul_mul, trace_sub, trace_smul, h, smul_eq_mul,
      ← mul_assoc, hs, one_mul, sub_self]
  have hBQ : B * Q = 0 := by
    rw [← trace_conjTranspose_mul_self_eq_zero_iff, conjTranspose_mul, hQH]
    calc (Q * Bᴴ * (B * Q)).trace = (Q * X * Q).trace := by
          rw [hB]; simp only [Matrix.mul_assoc]
      _ = (Q * Q * X).trace := by rw [trace_mul_cycle]
      _ = 0 := by rw [hQQ, Matrix.smul_mul, trace_smul, htrQ, smul_zero]
  have hQX : Q * X = 0 := by
    rw [hB, ← Matrix.mul_assoc]
    conv_lhs => rw [← hQH, ← conjTranspose_mul, hBQ]
    rw [conjTranspose_zero, Matrix.zero_mul]
  have hX' : X = s • (P * X) := by
    rw [hQ, sub_mul, Matrix.one_mul, Matrix.smul_mul] at hQX
    exact sub_eq_zero.mp hQX
  calc P * X = (s * s) • (P * X) := by rw [hs, one_smul]
    _ = s • (s • (P * X)) := by rw [smul_smul]
    _ = s • X := by rw [← hX']

/-- A nonzero mean of a positive matrix with discrete means is a signed trace, and the
matrix lies in the corresponding eigenspace. -/
private theorem flatM_eigen_of_mem {X : Matrix (Word W) (Word W) ℂ} (hX : X.PosSemidef)
    (hd : DiscreteM X) {a : Label W} (ha : (pauli a * X).trace ≠ 0) :
    ∃ e : Bool, (pauli a * X).trace = sgn e * X.trace ∧ pauli a * X = sgn e • X := by
  rcases hd a with h | h | h
  · exact absurd h ha
  · have h' : (pauli a * X).trace = sgn false * X.trace := by simp [sgn, h]
    exact ⟨false, h', eigenM hX h'⟩
  · have h' : (pauli a * X).trace = sgn true * X.trace := by simp [sgn, h]
    exact ⟨true, h', eigenM hX h'⟩

theorem stabM_isSub {X : Matrix (Word W) (Word W) ℂ} (hX : X.PosSemidef) (hd : DiscreteM X)
    (h0 : X.trace ≠ 0) : IsSub (stabM X) := by
  refine ⟨?_, ?_⟩
  · simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [pauli_zero, Matrix.one_mul]
    exact h0
  · intro a ha b hb
    simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb ⊢
    obtain ⟨e1, -, h1⟩ := flatM_eigen_of_mem hX hd ha
    obtain ⟨e2, -, h2⟩ := flatM_eigen_of_mem hX hd hb
    obtain ⟨c, hc4, hc⟩ := pauli_mul a b
    have hc0 : c ≠ 0 := by
      rintro rfl
      norm_num at hc4
    have hcX : c • (pauli (a + b) * X) = (sgn e1 * sgn e2) • X := by
      rw [← Matrix.smul_mul, ← hc, Matrix.mul_assoc, h2, Matrix.mul_smul, h1, smul_smul,
        mul_comm]
    intro h
    have ht := congrArg trace hcX
    rw [trace_smul, trace_smul, h, smul_zero, smul_eq_mul] at ht
    exact mul_ne_zero (mul_ne_zero (flatM_sgn_ne_zero e1) (flatM_sgn_ne_zero e2)) h0 ht.symm

/-- A positive matrix with discrete means has a flat spectrum. -/
theorem flat {X : Matrix (Word W) (Word W) ℂ} (hX : X.PosSemidef) (hd : DiscreteM X) :
    (X * X).trace * X.rank = X.trace ^ 2 := by
  by_cases h0 : X.trace = 0
  · have hX0 : X = 0 := hX.trace_eq_zero_iff.mp h0
    subst hX0
    simp
  set f : Label W → ℂ := fun a => if (pauli a * X).trace = 0 then 0 else X.trace with hf
  have key : ∀ a, (pauli a * X).trace • (pauli a * X) = f a • X := by
    intro a
    by_cases ha : (pauli a * X).trace = 0
    · rw [ha, zero_smul, hf]
      simp only [ha, if_pos, zero_smul]
    · obtain ⟨e, he, hPX⟩ := flatM_eigen_of_mem hX hd ha
      rw [hf]
      simp only [ha, if_false]
      rw [he, hPX, smul_smul]
      congr 1
      linear_combination X.trace * flatM_sgn_mul_self e
  -- Pauli expansion: `X * X` is a multiple of `X`.
  set κ : ℂ := ((2 : ℂ) ^ Fintype.card W)⁻¹ * ∑ a, f a with hκ
  have hXX : X * X = κ • X := by
    calc X * X = (((2 : ℂ) ^ Fintype.card W)⁻¹ • ∑ a, (pauli a * X).trace • pauli a) * X := by
          rw [← expand X]
      _ = ((2 : ℂ) ^ Fintype.card W)⁻¹ • ∑ a, (pauli a * X).trace • (pauli a * X) := by
          rw [Matrix.smul_mul, Finset.sum_mul]
          simp_rw [Matrix.smul_mul]
      _ = ((2 : ℂ) ^ Fintype.card W)⁻¹ • ∑ a, f a • X := by
          rw [Finset.sum_congr rfl (fun a _ => key a)]
      _ = κ • X := by rw [← Finset.sum_smul, smul_smul]
  -- Every eigenvalue is `0` or `κ`.
  have hH := hX.isHermitian
  have heig : ∀ i, (hH.eigenvalues i : ℂ) = 0 ∨ (hH.eigenvalues i : ℂ) = κ := by
    intro i
    have hv := hH.mulVec_eigenvectorBasis i
    rw [← Complex.coe_smul] at hv
    set v := (hH.eigenvectorBasis i).ofLp with hv_def
    have hv0 : v ≠ 0 := by
      rw [hv_def, Ne, WithLp.ofLp_eq_zero]
      exact hH.eigenvectorBasis.orthonormal.ne_zero i
    set l : ℂ := (hH.eigenvalues i : ℂ) with hl
    have h1 : (X * X) *ᵥ v = (l * l) • v := by
      rw [← mulVec_mulVec, hv, mulVec_smul, hv, smul_smul]
    have h2 : (X * X) *ᵥ v = (κ * l) • v := by
      rw [hXX, smul_mulVec, hv, smul_smul]
    have h3 : (l * (l - κ)) • v = 0 := by
      rw [mul_sub, sub_smul, ← h1, mul_comm l κ, ← h2, sub_self]
    rcases smul_eq_zero.mp h3 with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact Or.inl h
      · exact Or.inr (sub_eq_zero.mp h)
    · exact absurd h hv0
  -- Hence the trace is the rank times `κ`.
  have htr : X.trace = (X.rank : ℂ) * κ := by
    have hcases : ∀ i, (hH.eigenvalues i : ℂ) = if hH.eigenvalues i ≠ 0 then κ else 0 := by
      intro i
      split_ifs with h
      · rcases heig i with h' | h'
        · exact absurd (by exact_mod_cast h') h
        · exact h'
      · rw [not_not] at h
        simp [h]
    rw [hH.trace_eq_sum_eigenvalues, hH.rank_eq_card_non_zero_eigs, Fintype.card_subtype]
    simp only [RCLike.ofReal_eq_complex_ofReal]
    rw [Finset.sum_congr rfl (fun i _ => hcases i), Finset.sum_ite, Finset.sum_const_zero,
      add_zero, Finset.sum_const, nsmul_eq_mul]
  rw [hXX, trace_smul, smul_eq_mul, htr]
  ring

theorem purM_eq_card {X : Matrix (Word W) (Word W) ℂ} (hd : DiscreteM X) (h0 : X.trace ≠ 0)
    (E : Finset W) :
    purM E X = ((2 : ℝ) ^ E.card)⁻¹ * (stabM X ∩ supported E).card := by
  unfold purM
  congr 1
  have hT : ‖X.trace‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr h0)
  have hterm : ∀ a, ‖(pauli a * X).trace‖ ^ 2 / ‖X.trace‖ ^ 2 =
      if a ∈ stabM X then 1 else 0 := by
    intro a
    simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases hd a with h | h | h
    · rw [h]
      simp
    · rw [h, if_pos h0, div_self hT]
    · rw [h, if_pos (neg_ne_zero.mpr h0), norm_neg, div_self hT]
  rw [Finset.sum_congr rfl (fun a _ => hterm a), Finset.sum_boole, Finset.filter_mem_eq_inter,
    Finset.inter_comm]

theorem purM_smul (E : Finset W) (X : Matrix (Word W) (Word W) ℂ) {c : ℂ} (hc : c ≠ 0) :
    purM E (c • X) = purM E X := by
  unfold purM
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, norm_mul, norm_mul,
    mul_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hc))]

theorem DiscreteM.smul {X : Matrix (Word W) (Word W) ℂ} (hd : DiscreteM X) (c : ℂ) :
    DiscreteM (c • X) := by
  intro a
  rw [Matrix.mul_smul, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul]
  rcases hd a with h | h | h
  · left
    rw [h, mul_zero]
  · right; left
    rw [h]
  · right; right
    rw [h, mul_neg]

theorem purM_smul_real (E : Finset W) (X : Matrix (Word W) (Word W) ℂ) {r : ℝ} (hr : r ≠ 0) :
    purM E (r • X) = purM E X := by
  rw [← Complex.coe_smul]
  exact purM_smul E X (Complex.ofReal_ne_zero.mpr hr)

theorem DiscreteM.smul_real {X : Matrix (Word W) (Word W) ℂ} (hd : DiscreteM X) (r : ℝ) :
    DiscreteM (r • X) := by
  rw [← Complex.coe_smul]
  exact hd.smul _

/-- For a positive matrix with discrete means, purity times rank is one. -/
theorem purM_mul_rank {X : Matrix (Word W) (Word W) ℂ} (hX : X.PosSemidef) (hd : DiscreteM X)
    (h0 : X.trace ≠ 0) : purM Finset.univ X * X.rank = 1 := by
  have hfl := flat hX hd
  have hT : X.trace = ((X.trace.re : ℝ) : ℂ) := by
    have him := (Complex.nonneg_iff.mp hX.trace_nonneg).2
    exact Complex.ext (by simp) (by simp [← him])
  have hre0 : X.trace.re ≠ 0 := by
    intro h
    apply h0
    rw [hT, h, Complex.ofReal_zero]
  -- Parseval: the purity on the whole register is the normalized trace of `X * X`.
  have hpar := parseval X
  rw [hX.isHermitian.eq] at hpar
  set c : ℝ := ((2 : ℝ) ^ Fintype.card W)⁻¹ * ∑ a, ‖(pauli a * X).trace‖ ^ 2 with hc
  have hXX : (X * X).trace = (c : ℂ) := by
    rw [hpar, hc]
    push_cast
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [RCLike.star_def, RCLike.mul_conj]
    rfl
  have hcr : c * X.rank = X.trace.re ^ 2 := by
    rw [hXX] at hfl
    rw [hT] at hfl
    exact_mod_cast hfl
  have hnorm : ‖X.trace‖ ^ 2 = X.trace.re ^ 2 := by
    conv_lhs => rw [hT]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hpur : purM Finset.univ X = c / ‖X.trace‖ ^ 2 := by
    unfold purM
    rw [supported_univ, Finset.card_univ, hc, mul_div_assoc, Finset.sum_div]
  rw [hpur, hnorm, div_mul_eq_mul_div, hcr, div_self (pow_ne_zero 2 hre0)]

end A43.Clifford
