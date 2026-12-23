import A43.Typical.Family
import A43.Typical.Scrooge
import A43.Born

/-!
# Projected ensembles

A matrix `M` of amplitudes, with rows for the system and columns for the measured rest,
gives the ensemble of its normalized columns with their Born weights. The matrix may
depend on further random data `y`, which then belong to the ensemble. If all these
matrices have the same reduced state, it is the mean state of the ensemble.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [MeasurableSpace J] [DiscreteMeasurableSpace J] {Y : Type} [MeasurableSpace Y]

/-- The law of the data and the measured outcome. -/
def outcomeLaw (Λ : Measure Y) (M : Y → Matrix I J ℂ) : Measure (Y × J) :=
  (Λ.prod Measure.count).withDensity fun p => ENNReal.ofReal (Born.prob (M p.1) p.2)

theorem dot_column (M : Matrix I J ℂ) (j : J) :
    (star (fun i => M i j) ⬝ᵥ fun i => M i j).re = weight (Born.column M j) := by
  rw [Born.column_weight, dotProduct, Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

section parameters
variable {X : Type} [MeasurableSpace X] {M : X → Matrix I J ℂ}

theorem measurable_weight_of (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun x => weight (M x) := by
  simp only [A43.weight_eq]
  exact Finset.measurable_fun_sum _ fun i _ => Finset.measurable_fun_sum _ fun j _ =>
    (hM i j).norm.pow_const 2

theorem measurable_prob (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun p : X × J => Born.prob (M p.1) p.2 := by
  refine measurable_from_prod_countable_left fun j => ?_
  unfold Born.prob
  refine Measurable.div ?_ (measurable_weight_of hM)
  simp only [Born.column_weight]
  exact Finset.measurable_fun_sum _ fun i _ => (hM i j).norm.pow_const 2

theorem measurable_column (hM : ∀ i j, Measurable fun x => M x i j) :
    Measurable fun p : X × J => fun i => M p.1 i p.2 :=
  measurable_pi_lambda _ fun i => measurable_from_prod_countable_left fun j => hM i j

theorem measurable_prob_of {N : X → Matrix I J ℂ} (hN : ∀ i j, Measurable fun x => N x i j)
    {g : X → J} (hg : Measurable g) : Measurable fun x => Born.prob (N x) (g x) := by
  have h : Measurable fun x => (x, g x) := measurable_id.prodMk hg
  have h' := (measurable_prob hN).comp h
  exact h'

theorem measurable_column_of {N : X → Matrix I J ℂ} (hN : ∀ i j, Measurable fun x => N x i j)
    {g : X → J} (hg : Measurable g) : Measurable fun x => fun i => N x i (g x) := by
  have h : Measurable fun x => (x, g x) := measurable_id.prodMk hg
  have h' := (measurable_column hN).comp h
  exact h'

end parameters

theorem integral_outcomeLaw {Λ : Measure Y} [IsProbabilityMeasure Λ] {M : Y → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun y => M y i j) {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Y × J → E) :
    ∫ p, g p ∂outcomeLaw Λ M =
      ∫ p, Born.prob (M p.1) p.2 • g p ∂Λ.prod Measure.count := by
  rw [outcomeLaw, integral_withDensity_eq_integral_toReal_smul (measurable_prob hM).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun p => ?_)
  simp only [ENNReal.toReal_ofReal (Born.prob_nonneg _ _)]

theorem outcomeLaw_prob {Λ : Measure Y} [IsProbabilityMeasure Λ] {M : Y → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun y => M y i j) (h0 : ∀ y, 0 < weight (M y)) :
    IsProbabilityMeasure (outcomeLaw Λ M) := by
  constructor
  rw [outcomeLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_prob hM).ennreal_ofReal.aemeasurable]
  have h1 : ∀ y, ∫⁻ j, ENNReal.ofReal (Born.prob (M y) j) ∂Measure.count = 1 := by
    intro y
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun j _ =>
      Born.prob_nonneg _ _, Born.prob_sum _ (h0 y), ENNReal.ofReal_one]
  simp [h1]

/-- The projected ensemble: the data `y` have law `Λ`, the column `j` has its Born weight,
and the vector is the normalized column. The unit vector `e` replaces a zero column,
which has weight zero. -/
def projected (Λ : Measure Y) [IsProbabilityMeasure Λ] (M : Y → Matrix I J ℂ)
    (hM : ∀ i j, Measurable fun y => M y i j) (h0 : ∀ y, 0 < weight (M y)) (e : I → ℂ)
    (he : Normed e) : Ensemble I (Y × J) where
  law := outcomeLaw Λ M
  prob := outcomeLaw_prob hM h0
  vec p := unitize e fun i => M p.1 i p.2
  meas := (measurable_unitize e).comp (measurable_column hM)
  unit _ := normed_unitize he _

/-- The mean state of a projected ensemble is the reduced state. -/
theorem projected_state {Λ : Measure Y} [IsProbabilityMeasure Λ] {M : Y → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun y => M y i j) (h0 : ∀ y, 0 < weight (M y)) {e : I → ℂ}
    (he : Normed e) {ρ : Matrix I I ℂ} (hρ : ∀ y, background (M y) = ρ) :
    (projected Λ M hM h0 e he).state = ρ := by
  ext i i'
  have hE := integrable_entry (projected Λ M hM h0 e he) i i'
  have h1 : ∀ p : Y × J, Born.prob (M p.1) p.2 • (unitize e (fun i => M p.1 i p.2) i *
      star (unitize e (fun i => M p.1 i p.2) i')) =
        ((weight (M p.1))⁻¹ : ℝ) • (M p.1 i p.2 * star (M p.1 i' p.2)) := by
    intro p
    have h := unitize_entry e (fun i => M p.1 i p.2) i i'
    rw [dot_column] at h
    rw [Born.prob, div_eq_inv_mul, mul_smul, Complex.real_smul (x := weight _), h]
  show ∫ p, _ ∂outcomeLaw Λ M = _
  have h2 : Integrable (fun p : Y × J => Born.prob (M p.1) p.2 •
      (unitize e (fun i => M p.1 i p.2) i * star (unitize e (fun i => M p.1 i p.2) i')))
      (Λ.prod Measure.count) := by
    have h3 : Integrable _ (outcomeLaw Λ M) := hE
    rw [outcomeLaw, integrable_withDensity_iff_integrable_smul' (measurable_prob hM).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at h3
    refine h3.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (Born.prob_nonneg _ _)]
    rfl
  refine (integral_outcomeLaw hM _).trans ((integral_prod _ h2).trans ?_)
  have h4 : ∀ y, ∫ j, Born.prob (M y) j • (unitize e (fun i => M y i j) i *
      star (unitize e (fun i => M y i j) i')) ∂Measure.count = ρ i i' := by
    intro y
    rw [integral_count, ← hρ y, background_apply, smul_sum]
    exact sum_congr rfl fun j _ => h1 (y, j)
  refine (integral_congr_ae (Filter.Eventually.of_forall h4)).trans ?_
  simp

/-- The score of a projected ensemble. -/
theorem projected_score {Λ : Measure Y} [IsProbabilityMeasure Λ] {M : Y → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun y => M y i j) (h0 : ∀ y, 0 < weight (M y)) {e : I → ℂ}
    (he : Normed e) {k : ℕ} (O : Matrix (Fin k → I) (Fin k → I) ℂ) (V : UG I) :
    (projected Λ M hM h0 e he).score O V = ∫ p : Y × J, Born.prob (M p.1) p.2 *
      score O (rot V (unitize e fun i => M p.1 i p.2)) ∂Λ.prod Measure.count :=
  integral_outcomeLaw hM _

theorem measurable_section {W : Type} [MeasurableSpace W] {M : W → Y → Matrix I J ℂ}
    (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j) (w : W) (i j) :
    Measurable fun y => M w y i j := (hM i j).comp (measurable_prodMk_left (x := w))

section joint
variable {W : Type} [MeasurableSpace W] {M : W → Y → Matrix I J ℂ}

private theorem measurable_prob_joint (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j) :
    Measurable fun q : (UG I × W) × (Y × J) => Born.prob (M q.1.2 q.2.1) q.2.2 := by
  have h1 : Measurable fun q : (UG I × W) × (Y × J) => (q.1.2, q.2.1) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun q : (UG I × W) × (Y × J) => q.2.2 := measurable_snd.comp measurable_snd
  exact measurable_prob_of (N := fun q : (UG I × W) × (Y × J) => M q.1.2 q.2.1)
    (fun i j => (hM i j).comp h1) h2

private theorem measurable_unit_joint (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j)
    (e : I → ℂ) : Measurable fun q : (UG I × W) × (Y × J) =>
      unitize e fun i => M q.1.2 q.2.1 i q.2.2 := by
  have h1 : Measurable fun q : (UG I × W) × (Y × J) => (q.1.2, q.2.1) :=
    (measurable_snd.comp measurable_fst).prodMk (measurable_fst.comp measurable_snd)
  have h2 : Measurable fun q : (UG I × W) × (Y × J) => q.2.2 := measurable_snd.comp measurable_snd
  exact (measurable_unitize e).comp
    (measurable_column_of (N := fun q : (UG I × W) × (Y × J) => M q.1.2 q.2.1)
      (fun i j => (hM i j).comp h1) h2)

private theorem measurable_score_joint (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j)
    (e : I → ℂ) {k : ℕ} (O : Matrix (Fin k → I) (Fin k → I) ℂ) :
    Measurable fun q : (UG I × W) × (Y × J) =>
      score O (rot q.1.1 (unitize e fun i => M q.1.2 q.2.1 i q.2.2)) := by
  have h : Measurable fun q : (UG I × W) × (Y × J) =>
      (q.1.1, unitize e fun i => M q.1.2 q.2.1 i q.2.2) :=
    (measurable_fst.comp measurable_fst).prodMk (measurable_unit_joint hM e)
  have h' := (measurable_score_rot_pair O).comp h
  exact h'

private theorem measurable_integral_joint (Λ : Measure Y) [IsProbabilityMeasure Λ]
    (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j)
    (e : I → ℂ) {k : ℕ} (O : Matrix (Fin k → I) (Fin k → I) ℂ) :
    Measurable fun p : UG I × W => ∫ q : Y × J, Born.prob (M p.2 q.1) q.2 *
      score O (rot p.1 (unitize e fun i => M p.2 q.1 i q.2)) ∂Λ.prod Measure.count := by
  have h := (measurable_prob_joint hM).mul (measurable_score_joint hM e O)
  have h' := h.stronglyMeasurable.integral_prod_right' (ν := Λ.prod (Measure.count (α := J)))
  exact h'.measurable

/-- The score depends measurably on the rotation and on parameters of the matrices. -/
theorem measurable_projected {Λ : Measure Y} [IsProbabilityMeasure Λ]
    (hM : ∀ i j, Measurable fun p : W × Y => M p.1 p.2 i j) (h0 : ∀ w y, 0 < weight (M w y))
    {e : I → ℂ} (he : Normed e) :
    JointlyMeasurable fun w => projected Λ (M w) (measurable_section hM w) (h0 w) e he := by
  intro k O
  have h : (fun p : UG I × W => (projected Λ (M p.2) (measurable_section hM p.2)
      (h0 p.2) e he).score O p.1) = _ :=
    funext fun p => projected_score (measurable_section hM p.2) (h0 p.2) he O p.1
  rw [h]
  exact measurable_integral_joint Λ hM e O

end joint

end A43.Typical
