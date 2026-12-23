import A43.Typical.Moments
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# The Scrooge ensemble of a density matrix

The Scrooge ensemble of `ρ` is the uniform ensemble pushed through `√ρ`: a
uniformly random unit vector `φ`, weighted by `D ⟨φ|ρ|φ⟩`, is mapped to `√ρ φ`
and scaled to norm one. It is an ensemble of unit vectors with mean state `ρ`,
and its score depends measurably on the state and on the common rotation.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory

variable {n : Type} [Fintype n] [DecidableEq n]

theorem measurable_rot (e : n → ℂ) : Measurable fun W : UG n => rot W e :=
  (continuous_rot.comp (continuous_id.prodMk continuous_const)).measurable

/-- The score is jointly measurable in the rotation and the vector. -/
theorem measurable_score_rot_pair {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Measurable fun p : UG n × (n → ℂ) => score O (rot p.1 p.2) :=
  ((continuous_score O).comp continuous_rot).measurable

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

/-- A density matrix. -/
def IsState (ρ : Matrix n n ℂ) : Prop := ρ.PosSemidef ∧ ρ.trace = 1

/-- A vector scaled to norm one, or a fixed unit vector `e` if it vanishes. -/
def unitize (e x : n → ℂ) : n → ℂ :=
  if x = 0 then e else ((Real.sqrt (star x ⬝ᵥ x).re : ℝ) : ℂ)⁻¹ • x

/-! ### Scaling a vector to norm one -/

/-- The inner product of a vector with itself is its real part, which is not negative. -/
theorem dot_self_eq (x : n → ℂ) :
    0 ≤ (star x ⬝ᵥ x).re ∧ star x ⬝ᵥ x = (((star x ⬝ᵥ x).re : ℝ) : ℂ) := by
  have h : 0 ≤ star x ⬝ᵥ x := dotProduct_star_self_nonneg x
  have h' := Complex.nonneg_iff.mp h
  exact ⟨h'.1, Complex.ext rfl h'.2.symm⟩

theorem normed_unitize {e : n → ℂ} (he : Normed e) (x : n → ℂ) : Normed (unitize e x) := by
  unfold unitize
  split_ifs with h
  · exact he
  · obtain ⟨h0, h1⟩ := dot_self_eq x
    have hne : (star x ⬝ᵥ x).re ≠ 0 := fun h2 => h (by
      rw [h2, Complex.ofReal_zero] at h1
      exact dotProduct_star_self_eq_zero.mp h1)
    unfold Normed
    generalize (star x ⬝ᵥ x).re = t at h0 h1 hne ⊢
    rw [star_smul, smul_dotProduct, dotProduct_smul, h1, smul_eq_mul, smul_eq_mul, star_inv₀,
      Complex.star_def, Complex.conj_ofReal, ← mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
      Real.mul_self_sqrt h0, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hne)]

theorem measurable_unitize (e : n → ℂ) : Measurable (unitize e) := by
  unfold unitize
  refine Measurable.ite (measurableSet_singleton 0) measurable_const ?_
  have h : Continuous fun x : n → ℂ => (star x ⬝ᵥ x).re :=
    Complex.continuous_re.comp (by simp only [dotProduct, Pi.star_apply]; fun_prop)
  exact ((Complex.measurable_ofReal.comp h.measurable.sqrt).inv).smul measurable_id

/-- Weighted by its squared norm, the scaled vector gives back the entries of the vector. -/
theorem unitize_entry (e x : n → ℂ) (i j : n) :
    (((star x ⬝ᵥ x).re : ℝ) : ℂ) * (unitize e x i * star (unitize e x j)) = x i * star (x j) := by
  unfold unitize
  split_ifs with h
  · subst h; simp
  · obtain ⟨h0, h1⟩ := dot_self_eq x
    have hne : (star x ⬝ᵥ x).re ≠ 0 := fun h2 => h (by
      rw [h2, Complex.ofReal_zero] at h1
      exact dotProduct_star_self_eq_zero.mp h1)
    have h2 : ((Real.sqrt (star x ⬝ᵥ x).re : ℝ) : ℂ) * ((Real.sqrt (star x ⬝ᵥ x).re : ℝ) : ℂ) =
        (((star x ⬝ᵥ x).re : ℝ) : ℂ) := by rw [← Complex.ofReal_mul, Real.mul_self_sqrt h0]
    have h3 : ((Real.sqrt (star x ⬝ᵥ x).re : ℝ) : ℂ) ≠ 0 := by
      rw [Complex.ofReal_ne_zero]
      exact (Real.sqrt_pos.mpr (lt_of_le_of_ne h0 (Ne.symm hne))).ne'
    simp only [Pi.smul_apply, smul_eq_mul, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_ofReal]
    rw [← h2]
    field_simp

/-! ### One copy of a uniformly random vector -/

/-- The mean state of a uniformly random unit vector is maximally mixed. -/
theorem integral_rot_entry {e : n → ℂ} (he : Normed e) (i j : n) :
    ∫ W, rot W e i * star (rot W e j) ∂haarU n =
      (Fintype.card n : ℂ)⁻¹ * if i = j then 1 else 0 := by
  have h := integral_entries (k := 1) he (fun _ => i) (fun _ => j)
  simpa [Nat.ascFactorial_succ, funext_iff] using h

private theorem norm_entry_le {x : n → ℂ} (hx : Normed x) (i : n) : ‖x i‖ ≤ 1 := by
  have h1 : star x ⬝ᵥ x = ((∑ s, ‖x s‖ ^ 2 : ℝ) : ℂ) := by
    rw [dotProduct]
    push_cast
    exact Finset.sum_congr rfl fun s _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [Normed, h1, ← Complex.ofReal_one, Complex.ofReal_inj] at hx
  have h2 : ‖x i‖ ^ 2 ≤ 1 := by
    rw [← hx]
    exact Finset.single_le_sum (f := fun s => ‖x s‖ ^ 2) (fun s _ => by positivity)
      (Finset.mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h2

private theorem integrable_rot_entry {e : n → ℂ} (he : Normed e) (i j : n) :
    Integrable (fun W => rot W e i * star (rot W e j)) (haarU n) := by
  refine Integrable.of_bound (C := 1) ?_ (Filter.Eventually.of_forall fun W => ?_)
  · have h := measurable_rot e
    exact (((measurable_pi_apply i).comp h).mul
      (continuous_star.measurable.comp ((measurable_pi_apply j).comp h))).aestronglyMeasurable
  · rw [norm_mul, norm_star]
    exact mul_le_one₀ (norm_entry_le (normed_rot he W) i) (norm_nonneg _)
      (norm_entry_le (normed_rot he W) j)

/-- The mean state of the image of a uniformly random unit vector under a matrix. -/
theorem integral_mulVec_entry {e : n → ℂ} (he : Normed e) (A : Matrix n n ℂ) (i j : n) :
    ∫ W, (A *ᵥ rot W e) i * star ((A *ᵥ rot W e) j) ∂haarU n =
      (Fintype.card n : ℂ)⁻¹ * (A * Aᴴ) i j := by
  have h1 : ∀ W : UG n, (A *ᵥ rot W e) i * star ((A *ᵥ rot W e) j) =
      ∑ s, ∑ t, (A i s * star (A j t)) * (rot W e s * star (rot W e t)) := by
    intro W
    simp only [mulVec, dotProduct, star_sum, Finset.sum_mul_sum, star_mul']
    exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
  simp_rw [h1]
  rw [integral_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
    (integrable_rot_entry he s t).const_mul _]
  simp_rw [integral_finsetSum Finset.univ fun t _ =>
    (integrable_rot_entry he _ t).const_mul _, integral_const_mul, integral_rot_entry he]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true,
    Matrix.mul_apply, conjTranspose_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ => by ring

/-! ### The ensemble -/

theorem sqrt_mul_sqrt {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) : CFC.sqrt ρ * CFC.sqrt ρ = ρ :=
  CFC.sqrt_mul_sqrt_self ρ hρ.nonneg

theorem sqrt_conjTranspose (ρ : Matrix n n ℂ) : (CFC.sqrt ρ)ᴴ = CFC.sqrt ρ :=
  (CFC.sqrt_nonneg ρ).posSemidef.isHermitian

/-- The weight `⟨φ|ρ|φ⟩` is the squared norm of `√ρ φ`. -/
theorem weight_eq {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (x : n → ℂ) :
    star x ⬝ᵥ (ρ *ᵥ x) = star (CFC.sqrt ρ *ᵥ x) ⬝ᵥ (CFC.sqrt ρ *ᵥ x) := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, sqrt_conjTranspose, sqrt_mul_sqrt hρ]

theorem measurable_weight (ρ : Matrix n n ℂ) (e : n → ℂ) :
    Measurable fun W : UG n => (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) := by
  have h : Continuous fun x : n → ℂ => (star x ⬝ᵥ (ρ *ᵥ x)).re :=
    Complex.continuous_re.comp (by
      simp only [dotProduct, mulVec, Pi.star_apply]; fun_prop)
  exact (h.measurable.comp (measurable_rot e)).const_mul _

theorem weight_nonneg {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (x : n → ℂ) :
    0 ≤ (Fintype.card n * (star x ⬝ᵥ (ρ *ᵥ x)).re : ℝ) := by
  rw [weight_eq hρ]
  exact mul_nonneg (Nat.cast_nonneg _) (dot_self_eq _).1

/-- An integral against the law of the Scrooge ensemble. -/
theorem integral_scrooge_law {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (e : n → ℂ)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : UG n → E) :
    ∫ W, g W ∂((haarU n).withDensity fun W =>
        ENNReal.ofReal (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re)) =
      ∫ W, (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) • g W ∂haarU n := by
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_weight ρ e).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun W => by
    simp only [ENNReal.toReal_ofReal (weight_nonneg hρ _)])

private theorem card_ne_zero {e : n → ℂ} (he : Normed e) : (Fintype.card n : ℂ) ≠ 0 := by
  rw [Nat.cast_ne_zero]
  intro h
  have := Fintype.card_eq_zero_iff.mp h
  simp [Normed, dotProduct] at he

private theorem weight_entry {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) (e x : n → ℂ) (i j : n) :
    (Fintype.card n * (star x ⬝ᵥ (ρ *ᵥ x)).re : ℝ) •
        (unitize e (CFC.sqrt ρ *ᵥ x) i * star (unitize e (CFC.sqrt ρ *ᵥ x) j)) =
      (Fintype.card n : ℂ) * ((CFC.sqrt ρ *ᵥ x) i * star ((CFC.sqrt ρ *ᵥ x) j)) := by
  rw [weight_eq hρ, ← unitize_entry e (CFC.sqrt ρ *ᵥ x) i j, Complex.real_smul]
  push_cast
  ring

private theorem integral_weight_entry {ρ : Matrix n n ℂ} (hρ : ρ.PosSemidef) {e : n → ℂ}
    (he : Normed e) (i j : n) :
    ∫ W, (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) •
        (unitize e (CFC.sqrt ρ *ᵥ rot W e) i * star (unitize e (CFC.sqrt ρ *ᵥ rot W e) j))
        ∂haarU n = ρ i j := by
  simp_rw [weight_entry hρ]
  rw [integral_const_mul, integral_mulVec_entry he, sqrt_conjTranspose, sqrt_mul_sqrt hρ,
    mul_inv_cancel_left₀ (card_ne_zero he)]

/-- The weights of the uniform unit vectors have mean one. -/
theorem integral_weight {ρ : Matrix n n ℂ} (hρ : IsState ρ) {e : n → ℂ} (he : Normed e) :
    ∫ W, (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) ∂haarU n = 1 := by
  have hint : ∀ i, Integrable (fun W : UG n =>
      (CFC.sqrt ρ *ᵥ rot W e) i * star ((CFC.sqrt ρ *ᵥ rot W e) i)) (haarU n) := by
    intro i
    have h1 : ∀ W : UG n, (CFC.sqrt ρ *ᵥ rot W e) i * star ((CFC.sqrt ρ *ᵥ rot W e) i) =
        ∑ s, ∑ t, (CFC.sqrt ρ i s * star (CFC.sqrt ρ i t)) * (rot W e s * star (rot W e t)) := by
      intro W
      simp only [mulVec, dotProduct, star_sum, Finset.sum_mul_sum, star_mul']
      exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => by ring
    simp_rw [h1]
    exact integrable_finsetSum _ fun s _ => integrable_finsetSum _ fun t _ =>
      (integrable_rot_entry he s t).const_mul _
  have h : ∀ W : UG n, (((Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ)) : ℂ) =
      ∑ i, (Fintype.card n : ℂ) *
        ((CFC.sqrt ρ *ᵥ rot W e) i * star ((CFC.sqrt ρ *ᵥ rot W e) i)) := by
    intro W
    rw [← Finset.mul_sum, weight_eq hρ.1, Complex.ofReal_mul, ← (dot_self_eq _).2]
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_natCast]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => mul_comm _ _)
  have h2 : ((∫ W, (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) ∂haarU n : ℝ) : ℂ)
      = 1 := by
    refine integral_complex_ofReal.symm.trans ?_
    simp_rw [h]
    rw [integral_finsetSum _ fun i _ => (hint i).const_mul _]
    simp_rw [integral_const_mul, integral_mulVec_entry he, sqrt_conjTranspose, sqrt_mul_sqrt hρ.1,
      mul_inv_cancel_left₀ (card_ne_zero he)]
    exact hρ.2
  exact_mod_cast h2

private theorem scrooge_prob {ρ : Matrix n n ℂ} (hρ : IsState ρ) {e : n → ℂ} (he : Normed e) :
    IsProbabilityMeasure ((haarU n).withDensity fun W =>
      ENNReal.ofReal (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re)) := by
  constructor
  have hi := integral_weight hρ he
  rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal
      (not_imp_comm.mp integral_undef (by rw [hi]; exact one_ne_zero))
      (Filter.Eventually.of_forall fun W => weight_nonneg hρ.1 _), hi, ENNReal.ofReal_one]

private theorem measurable_mulVec (A : Matrix n n ℂ) : Measurable fun x : n → ℂ => A *ᵥ x :=
  (Continuous.matrix_mulVec continuous_const continuous_id).measurable

/-- The Scrooge ensemble of `ρ`: the vector `√ρ φ` scaled to norm one, where `φ = W e` is a random
unit vector with density `D ⟨φ|ρ|φ⟩` with respect to the uniform law. -/
def scrooge (ρ : Matrix n n ℂ) (hρ : IsState ρ) (e : n → ℂ) (he : Normed e) :
    Ensemble n (UG n) where
  law := (haarU n).withDensity fun W =>
    ENNReal.ofReal (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re)
  prob := scrooge_prob hρ he
  vec W := unitize e (CFC.sqrt ρ *ᵥ rot W e)
  meas := (measurable_unitize e).comp ((measurable_mulVec _).comp (measurable_rot e))
  unit _ := normed_unitize he _

/-- The mean state of the Scrooge ensemble of `ρ` is `ρ`. -/
theorem scrooge_state (ρ : Matrix n n ℂ) (hρ : IsState ρ) (e : n → ℂ) (he : Normed e) :
    (scrooge ρ hρ e he).state = ρ := by
  ext i j
  exact (integral_scrooge_law hρ.1 e _).trans (integral_weight_entry hρ.1 he i j)

/-- The score of the Scrooge ensemble as an integral over the unitary group. -/
theorem scrooge_score {ρ : Matrix n n ℂ} (hρ : IsState ρ) {e : n → ℂ} (he : Normed e) {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) (V : UG n) :
    (scrooge ρ hρ e he).score O V =
      ∫ W, (Fintype.card n * (star (rot W e) ⬝ᵥ (ρ *ᵥ rot W e)).re : ℝ) •
        score O (rot V (unitize e (CFC.sqrt ρ *ᵥ rot W e))) ∂haarU n :=
  integral_scrooge_law hρ.1 e _

/-! ### Dependence on the state -/

/-- The square root of a density matrix depends measurably on its entries. -/
theorem measurable_sqrt_entry {W : Type} [MeasurableSpace W] {ρ : W → Matrix n n ℂ}
    (hρ : ∀ w, (ρ w).PosSemidef) (hm : ∀ i j, Measurable fun w => ρ w i j) (i j : n) :
    Measurable fun w => CFC.sqrt (ρ w) i j := by
  let _ : MeasurableSpace (Matrix n n ℂ) := MeasurableSpace.pi (X := fun _ : n => n → ℂ)
  have : BorelSpace (Matrix n n ℂ) := inferInstanceAs (BorelSpace (n → n → ℂ))
  have hc : Continuous fun A : {A : Matrix n n ℂ | 0 ≤ A} => CFC.sqrt A.1 :=
    continuousOn_iff_continuous_domRestrict.mp CFC.continuousOn_sqrt
  have hc' : Continuous fun A : {A : Matrix n n ℂ | 0 ≤ A} => CFC.sqrt A.1 i j :=
    (continuous_apply_apply i j).comp hc
  have hs : Measurable fun w => (⟨ρ w, (hρ w).nonneg⟩ : {A : Matrix n n ℂ | 0 ≤ A}) :=
    Measurable.subtype_mk (measurable_pi_lambda _ fun a => measurable_pi_lambda _ fun b => hm a b)
  exact hc'.measurable.comp hs

private theorem measurable_mulVec_of_entry {X : Type} [MeasurableSpace X] {A : X → Matrix n n ℂ}
    {x : X → n → ℂ} (hA : ∀ i j, Measurable fun q => A q i j) (hx : Measurable x) :
    Measurable fun q => A q *ᵥ x q := by
  refine measurable_pi_lambda _ fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_fun_sum _ fun j _ => (hA i j).mul ((measurable_pi_apply j).comp hx)

private theorem measurable_dot_mulVec {X : Type} [MeasurableSpace X] {A : X → Matrix n n ℂ}
    {x : X → n → ℂ} (hx : Measurable x) (hA : ∀ i j, Measurable fun q => A q i j) :
    Measurable fun q => star (x q) ⬝ᵥ (A q *ᵥ x q) := by
  have h := measurable_mulVec_of_entry hA hx
  simp only [dotProduct, Pi.star_apply]
  exact Finset.measurable_fun_sum _ fun i _ =>
    (continuous_star.measurable.comp ((measurable_pi_apply i).comp hx)).mul
      ((measurable_pi_apply i).comp h)

section Parameters

variable {W : Type} [MeasurableSpace W] {ρ : W → Matrix n n ℂ}

private theorem measurable_weight_prod (hm : ∀ i j, Measurable fun w => ρ w i j) (e : n → ℂ) :
    Measurable fun q : (UG n × W) × UG n =>
      (Fintype.card n * (star (rot q.2 e) ⬝ᵥ (ρ q.1.2 *ᵥ rot q.2 e)).re : ℝ) :=
  (Complex.measurable_re.comp (measurable_dot_mulVec ((measurable_rot e).comp measurable_snd)
    fun i j => (hm i j).comp (measurable_snd.comp measurable_fst))).const_mul _

private theorem measurable_unitize_prod (hρ : ∀ w, IsState (ρ w))
    (hm : ∀ i j, Measurable fun w => ρ w i j) (e : n → ℂ) :
    Measurable fun q : (UG n × W) × UG n => unitize e (CFC.sqrt (ρ q.1.2) *ᵥ rot q.2 e) := by
  have h : Measurable fun q : (UG n × W) × UG n => CFC.sqrt (ρ q.1.2) *ᵥ rot q.2 e :=
    measurable_mulVec_of_entry (fun i j => (measurable_sqrt_entry (fun w => (hρ w).1) hm i j).comp
      (measurable_snd.comp measurable_fst)) ((measurable_rot e).comp measurable_snd)
  exact (measurable_unitize e).comp h

private theorem measurable_score_prod (hρ : ∀ w, IsState (ρ w))
    (hm : ∀ i j, Measurable fun w => ρ w i j) (e : n → ℂ) {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Measurable fun q : (UG n × W) × UG n =>
      score O (rot q.1.1 (unitize e (CFC.sqrt (ρ q.1.2) *ᵥ rot q.2 e))) := by
  have h : Measurable fun q : (UG n × W) × UG n =>
      (q.1.1, unitize e (CFC.sqrt (ρ q.1.2) *ᵥ rot q.2 e)) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_unitize_prod hρ hm e)
  have h' := (measurable_score_rot_pair O).comp h
  exact h'

private theorem measurable_integral_prod (hρ : ∀ w, IsState (ρ w))
    (hm : ∀ i j, Measurable fun w => ρ w i j) (e : n → ℂ) {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Measurable fun p : UG n × W =>
      ∫ U, (Fintype.card n * (star (rot U e) ⬝ᵥ (ρ p.2 *ᵥ rot U e)).re : ℝ) •
        score O (rot p.1 (unitize e (CFC.sqrt (ρ p.2) *ᵥ rot U e))) ∂haarU n := by
  have h := (measurable_weight_prod hm e).smul (measurable_score_prod hρ hm e O)
  have h' := h.stronglyMeasurable.integral_prod_right' (ν := haarU n)
  exact h'.measurable

end Parameters

/-- The score depends measurably on the state and the rotation. -/
theorem measurable_scrooge {W : Type} [MeasurableSpace W] {ρ : W → Matrix n n ℂ}
    (hρ : ∀ w, IsState (ρ w)) (hm : ∀ i j, Measurable fun w => ρ w i j) (e : n → ℂ)
    (he : Normed e) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Measurable fun p : UG n × W => (scrooge (ρ p.2) (hρ p.2) e he).score O p.1 := by
  have h : (fun p : UG n × W => (scrooge (ρ p.2) (hρ p.2) e he).score O p.1) = _ :=
    funext fun p => scrooge_score (hρ p.2) he O p.1
  rw [h]
  exact measurable_integral_prod hρ hm e O

end A43.Typical
