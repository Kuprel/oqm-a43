import A43.Typical.Pair
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The variance of the mean score of an ensemble

All members of an ensemble are rotated by the same Haar random unitary matrix. The mean score of
the rotated ensemble has expectation equal to the benchmark. Its variance is at most a constant
times the square of the benchmark times the purity of the mean state.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical
open Finset Matrix MeasureTheory
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Type} [MeasurableSpace Ω]

/-! ### Boundedness and measurability -/

theorem norm_le_one_of_normed {x : n → ℂ} (hx : Normed x) (i : n) : ‖x i‖ ≤ 1 := by
  have h := single_le_sum (f := fun i => ‖x i‖ ^ 2) (fun i _ => sq_nonneg _) (mem_univ i)
  rw [(normed_iff_sum x).1 hx] at h
  exact (sq_le_one_iff₀ (norm_nonneg _)).1 h

/-- The scores of all unit vectors are bounded by the sum of the entries of the test. -/
theorem abs_score_le {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {x : n → ℂ} (hx : Normed x) :
    |score O x| ≤ ∑ I, ∑ J, ‖O I J‖ := by
  have hk : ∀ I, ‖kvec k x I‖ ≤ 1 := fun I => by
    rw [kvec, norm_prod]
    exact prod_le_one (fun _ _ => norm_nonneg _) fun a _ => norm_le_one_of_normed hx (I a)
  refine (Complex.abs_re_le_norm _).trans ((norm_sum_le _ _).trans (sum_le_sum fun I _ => ?_))
  rw [norm_mul, Pi.star_apply, norm_star]
  refine (mul_le_of_le_one_left (norm_nonneg _) (hk I)).trans ?_
  refine (norm_sum_le _ _).trans (sum_le_sum fun J _ => ?_)
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (hk J)

theorem measurable_score_rot {X : Type} [MeasurableSpace X] {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) {V : X → UG n} (hV : Measurable V) {x : X → n → ℂ}
    (hx : Measurable x) : Measurable fun p => score O (rot (V p) (x p)) :=
  (continuous_score O).measurable.comp (continuous_rot.measurable.comp (hV.prodMk hx))

theorem integrable_score_rot {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {V : X → UG n} (hV : Measurable V)
    {x : X → n → ℂ} (hx : Measurable x) (hn : ∀ p, Normed (x p)) :
    Integrable (fun p => score O (rot (V p) (x p))) μ :=
  Integrable.of_bound (measurable_score_rot O hV hx).aestronglyMeasurable _
    (Filter.Eventually.of_forall fun p => abs_score_le O (normed_rot (hn p) (V p)))

theorem integrable_score_mul {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {V : X → UG n} (hV : Measurable V)
    {x y : X → n → ℂ} (hx : Measurable x) (hy : Measurable y) (hn : ∀ p, Normed (x p))
    (hm : ∀ p, Normed (y p)) :
    Integrable (fun p => score O (rot (V p) (x p)) * score O (rot (V p) (y p))) μ := by
  refine Integrable.of_bound ((measurable_score_rot O hV hx).mul
    (measurable_score_rot O hV hy)).aestronglyMeasurable
    ((∑ I, ∑ J, ‖O I J‖) * ∑ I, ∑ J, ‖O I J‖) (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul (abs_score_le O (normed_rot (hn p) (V p)))
    (abs_score_le O (normed_rot (hm p) (V p))) (abs_nonneg _) (by positivity)

/-- The mean score of an ensemble is continuous in the rotation. -/
theorem continuous_ensemble_score (E : Ensemble n Ω) {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) : Continuous (E.score O) := by
  refine continuous_of_dominated (bound := fun _ => ∑ I, ∑ J, ‖O I J‖) ?_ ?_
    (integrable_const _) ?_
  · exact fun V => (measurable_score_rot O measurable_const E.meas).aestronglyMeasurable
  · exact fun V => Filter.Eventually.of_forall fun ω => abs_score_le O (normed_rot (E.unit ω) V)
  · exact Filter.Eventually.of_forall fun ω => continuous_score_rot O (E.vec ω)

/-- The mean score of an ensemble, averaged over the rotation, is the benchmark. -/
theorem mean_score (E : Ensemble n Ω) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    ∫ V, E.score O V ∂haarU n = bench O := by
  have hi : Integrable (fun p : UG n × Ω => score O (rot p.1 (E.vec p.2)))
      ((haarU n).prod E.law) :=
    integrable_score_rot O measurable_fst (E.meas.comp measurable_snd) fun p => E.unit p.2
  simp only [Ensemble.score]
  rw [integral_integral_swap hi]
  simp only [integral_score O (E.unit _)]
  simp

/-! ### The purity of the mean state -/

theorem measurable_vec_apply (E : Ensemble n Ω) (i : n) : Measurable fun ω => E.vec ω i :=
  (measurable_pi_apply i).comp E.meas

theorem integrable_entry (E : Ensemble n Ω) (i j : n) :
    Integrable (fun ω => E.vec ω i * star (E.vec ω j)) E.law := by
  refine Integrable.of_bound ((measurable_vec_apply E i).mul
    (continuous_star.measurable.comp (measurable_vec_apply E j))).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [norm_mul, norm_star]
  exact mul_le_one₀ (norm_le_one_of_normed (E.unit ω) i) (norm_nonneg _)
    (norm_le_one_of_normed (E.unit ω) j)

/-- The purity of the mean state is the mean squared overlap of two independent members. -/
theorem purity_eq (E : Ensemble n Ω) :
    (E.state * E.state).trace.re =
      ∫ p : Ω × Ω, ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2 ∂E.law.prod E.law := by
  have h : (E.state * E.state).trace =
      ((∫ p : Ω × Ω, ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2 ∂E.law.prod E.law : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    have h1 : ∀ p : Ω × Ω, ((‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2 : ℝ) : ℂ) =
        ∑ i, ∑ j, (E.vec p.1 i * star (E.vec p.1 j)) * (E.vec p.2 j * star (E.vec p.2 i)) := by
      intro p
      rw [Complex.ofReal_pow, ← Complex.conj_mul', ← Complex.star_def, ← star_dotProduct,
        dotProduct, dotProduct, sum_mul_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      simp only [Pi.star_apply]
      ring
    simp only [h1]
    have hint : ∀ i j, Integrable (fun p : Ω × Ω =>
        (E.vec p.1 i * star (E.vec p.1 j)) * (E.vec p.2 j * star (E.vec p.2 i)))
        (E.law.prod E.law) := fun i j => (integrable_entry E i j).mul_prod (integrable_entry E j i)
    rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint i j]
    refine sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ fun j _ => hint i j]
    refine sum_congr rfl fun j _ => ?_
    exact (integral_prod_mul (fun ω => E.vec ω i * star (E.vec ω j))
      (fun ω => E.vec ω j * star (E.vec ω i))).symm
  rw [h, Complex.ofReal_re]

theorem state_trace (E : Ensemble n Ω) : E.state.trace = 1 := by
  have h : E.state.trace = ∫ ω, ∑ i, E.vec ω i * star (E.vec ω i) ∂E.law := by
    rw [integral_finsetSum _ fun i _ => integrable_entry E i i]
    rfl
  have h1 : ∀ ω, ∑ i, E.vec ω i * star (E.vec ω i) = 1 := by
    intro ω
    have := E.unit ω
    rw [Normed, dotProduct_comm] at this
    exact this
  rw [h]
  simp only [h1]
  simp

theorem state_star (E : Ensemble n Ω) (i j : n) : star (E.state i j) = E.state j i := by
  simp only [Ensemble.state, Matrix.of_apply, Complex.star_def]
  rw [← integral_conj]
  congr 1
  funext ω
  simp [mul_comm]

/-- The purity of the mean state is at least the reciprocal of the dimension. -/
theorem one_le_card_mul_purity (E : Ensemble n Ω) :
    1 ≤ Fintype.card n * (E.state * E.state).trace.re := by
  have h1 : (E.state * E.state).trace.re = ∑ i, ∑ j, ‖E.state i j‖ ^ 2 := by
    have : (E.state * E.state).trace = ((∑ i, ∑ j, ‖E.state i j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      refine sum_congr rfl fun i _ => ?_
      rw [diag_apply, mul_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [← state_star E i j, Complex.star_def, Complex.mul_conj']
    rw [this, Complex.ofReal_re]
  have h2 : ∑ i, ‖E.state i i‖ ^ 2 ≤ ∑ i, ∑ j, ‖E.state i j‖ ^ 2 :=
    sum_le_sum fun i _ => single_le_sum (f := fun j => ‖E.state i j‖ ^ 2)
      (fun j _ => sq_nonneg _) (mem_univ i)
  have h3 : (∑ i, ‖E.state i i‖) ^ 2 ≤ Fintype.card n * ∑ i, ‖E.state i i‖ ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := (univ : Finset n)) (f := fun i => ‖E.state i i‖)
  have h4 : 1 ≤ ∑ i, ‖E.state i i‖ := by
    have := norm_sum_le univ fun i => E.state i i
    have ht : ∑ i, E.state i i = 1 := state_trace E
    rwa [ht, norm_one] at this
  rw [h1]
  calc (1 : ℝ) ≤ (∑ i, ‖E.state i i‖) ^ 2 := one_le_pow₀ h4
    _ ≤ _ := h3.trans (by gcongr)

/-! ### The variance -/

theorem score_sq_eq (E : Ensemble n Ω) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (V : UG n) :
    E.score O V ^ 2 = ∫ p : Ω × Ω, score O (rot V (E.vec p.1)) * score O (rot V (E.vec p.2))
      ∂E.law.prod E.law := by
  rw [sq]
  exact (integral_prod_mul (fun ω => score O (rot V (E.vec ω)))
    fun ω => score O (rot V (E.vec ω))).symm

theorem integrable_pair (E : Ensemble n Ω) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Integrable (fun q : UG n × (Ω × Ω) => score O (rot q.1 (E.vec q.2.1)) *
      score O (rot q.1 (E.vec q.2.2))) ((haarU n).prod (E.law.prod E.law)) :=
  integrable_score_mul O measurable_fst (E.meas.comp (measurable_fst.comp measurable_snd))
    (E.meas.comp (measurable_snd.comp measurable_snd)) (fun q => E.unit q.2.1)
    fun q => E.unit q.2.2

theorem overlap_le_one (hD : 2 ≤ Fintype.card n) {ψ φ : n → ℂ} (hψ : Normed ψ) (hφ : Normed φ) :
    ‖star ψ ⬝ᵥ φ‖ ^ 2 ≤ 1 := by
  obtain ⟨_, b, _, _, _, hb⟩ := exists_split hD hψ hφ
  nlinarith [sq_nonneg ‖b‖]

theorem measurable_overlap (E : Ensemble n Ω) :
    Measurable fun p : Ω × Ω => ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2 := by
  have h1 : Continuous fun q : (n → ℂ) × (n → ℂ) => ‖star q.1 ⬝ᵥ q.2‖ ^ 2 :=
    ((continuous_fst.star.dotProduct continuous_snd).norm).pow 2
  have h2 : Measurable fun p : Ω × Ω => (E.vec p.1, E.vec p.2) :=
    (E.meas.comp measurable_fst).prodMk (E.meas.comp measurable_snd)
  have h3 := h1.measurable.comp h2
  simp only [Function.comp_def] at h3
  exact h3

theorem integrable_overlap (hD : 2 ≤ Fintype.card n) (E : Ensemble n Ω) :
    Integrable (fun p : Ω × Ω => ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2) (E.law.prod E.law) := by
  refine Integrable.of_bound (measurable_overlap E).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact overlap_le_one hD (E.unit p.1) (E.unit p.2)

/-- The second moment of the mean score over the rotation. -/
theorem second_moment_le (hD : 2 ≤ Fintype.card n) (E : Ensemble n Ω) {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    ∫ V, E.score O V ^ 2 ∂haarU n ≤ bench O ^ 2 *
      (1 + k / (Fintype.card n - 1) + pairConst k * (E.state * E.state).trace.re) := by
  have hi := integrable_pair E O
  have ho := (integrable_overlap hD E).const_mul (pairConst k)
  have hr : Integrable (fun p : Ω × Ω => bench O ^ 2 * (1 + k / (Fintype.card n - 1) +
      pairConst k * ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2)) (E.law.prod E.law) :=
    ((integrable_const _).add ho).const_mul _
  simp only [score_sq_eq]
  rw [integral_integral_swap hi, purity_eq]
  have hl : Integrable (fun p : Ω × Ω => ∫ V, score O (rot V (E.vec p.1)) *
      score O (rot V (E.vec p.2)) ∂haarU n) (E.law.prod E.law) := hi.integral_prod_right
  have hle : ∀ p : Ω × Ω, ∫ V, score O (rot V (E.vec p.1)) * score O (rot V (E.vec p.2)) ∂haarU n ≤
      bench O ^ 2 * (1 + k / (Fintype.card n - 1) +
        pairConst k * ‖star (E.vec p.1) ⬝ᵥ E.vec p.2‖ ^ 2) :=
    fun p => pair_le hD hO (E.unit p.1) (E.unit p.2)
  refine (integral_mono hl hr hle).trans_eq ?_
  rw [integral_const_mul, integral_add (integrable_const _) ho, integral_const_mul,
    integral_const, probReal_univ, one_smul]

/-- **The variance of the mean score over a common rotation.** -/
theorem variance_le (hD : 2 ≤ Fintype.card n) (E : Ensemble n Ω) {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    ∫ V, (E.score O V - bench O) ^ 2 ∂haarU n ≤
      varConst k * bench O ^ 2 * (E.state * E.state).trace.re := by
  have hc := continuous_ensemble_score E O
  have i1 : Integrable (fun V => E.score O V ^ 2) (haarU n) := integrable_of_continuous (hc.pow 2)
  have i2 : Integrable (fun V => 2 * bench O * E.score O V) (haarU n) :=
    (integrable_of_continuous hc).const_mul _
  have h1 : ∫ V, (E.score O V - bench O) ^ 2 ∂haarU n =
      ∫ V, E.score O V ^ 2 ∂haarU n - bench O ^ 2 := by
    have : ∀ V, (E.score O V - bench O) ^ 2 =
        (E.score O V ^ 2 - 2 * bench O * E.score O V) + bench O ^ 2 := fun V => by ring
    simp only [this]
    have i3 : Integrable (fun V => E.score O V ^ 2 - 2 * bench O * E.score O V) (haarU n) :=
      i1.sub i2
    rw [integral_add i3 (integrable_const _), integral_sub i1 i2, integral_const_mul,
      mean_score]
    simp
    ring
  have h2 := second_moment_le hD E hO
  have h3 := one_le_card_mul_purity E
  set P := (E.state * E.state).trace.re with hP
  have hD' : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hD
  have h4 : (k : ℝ) / (Fintype.card n - 1) ≤ 2 * k * P := by
    rw [div_le_iff₀ (by linarith)]
    have hP0 : 0 ≤ P := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have h5 : 1 ≤ 2 * P * (Fintype.card n - 1) := by nlinarith
    calc (k : ℝ) = k * 1 := (mul_one _).symm
      _ ≤ k * (2 * P * (Fintype.card n - 1)) := by gcongr
      _ = _ := by ring
  have h6 := mul_le_mul_of_nonneg_left h4 (sq_nonneg (bench O))
  rw [h1, varConst]
  calc _ ≤ bench O ^ 2 * (1 + k / (Fintype.card n - 1) + pairConst k * P) - bench O ^ 2 := by
        linarith
    _ = bench O ^ 2 * (k / (Fintype.card n - 1)) + bench O ^ 2 * (pairConst k * P) := by ring
    _ ≤ bench O ^ 2 * (2 * k * P) + bench O ^ 2 * (pairConst k * P) := by linarith
    _ = _ := by ring

end A43.Typical
