import A43.Entropy.Haar
import A43.Entropy.Suffix
import A43.Typical.Projected

/-!
# Typical tests for the measured strips

The data are the gates and the outcome on `B`, with their joint law. They select the
projected ensemble on `A` and the Scrooge ensemble with the same mean state. The two
ensembles give nearly the same scores for most rotations of a test, chosen before the
data. This holds for uniform Clifford gates and for Haar gates, and it does not matter
whether the gates outside the light cone of `A ∪ B` are kept or redrawn.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford MeasureTheory
open scoped ENNReal ComplexOrder
open A43.Typical (UG haarU Ensemble Agree JointlyMeasurable Normed IsState varConst)

variable {L d : ℕ}

/-! ### The two gate laws -/

/-- A choice of members of the family, as unitary gates. -/
def pick {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ} (hU : Uniform mat)
    (ω : Op L d → ι) : Op L d → UG Pair := fun o =>
  ⟨mat (ω o), Matrix.mem_unitaryGroup_iff'.mpr (hU.clifford _).1⟩

/-- Independent uniform Clifford gates, one for every layer and pair of sites. -/
def cliffordGates {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ} (hU : Uniform mat)
    (L d : ℕ) : Measure (Op L d → UG Pair) :=
  (Fintype.card (Op L d → ι) : ℝ≥0∞)⁻¹ • ∑ ω : Op L d → ι, Measure.dirac (pick hU ω)

/-- The law of the gates: independent uniform Clifford gates or independent Haar gates. -/
inductive GateLaw (L d : ℕ) : Measure (Op L d → UG Pair) → Prop
  | clifford {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ} (hU : Uniform mat) :
      GateLaw L d (cliffordGates hU L d)
  | haar : GateLaw L d (haarGates L d)

theorem GateLaw.prob {Γ : Measure (Op L d → UG Pair)} (h : GateLaw L d Γ) :
    IsProbabilityMeasure Γ := by
  classical
  cases h with
  | haar => infer_instance
  | @clifford ι _ mat hU =>
    have := hU.nonempty
    constructor
    have h1 : (Fintype.card (Op L d → ι) : ℝ≥0∞) ≠ 0 := by
      exact_mod_cast Fintype.card_ne_zero
    rw [cliffordGates, Measure.smul_apply, Measure.finsetSum_apply]
    simp only [measure_univ, sum_const, card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    exact ENNReal.inv_mul_cancel h1 (ENNReal.natCast_ne_top _)

theorem integrable_law {Γ : Measure (Op L d → UG Pair)} (h : GateLaw L d Γ)
    {f : (Op L d → UG Pair) → ℝ} (hf : Continuous f) : Integrable f Γ :=
  have := h.prob
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integral_clifford {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}
    (hU : Uniform mat) (f : (Op L d → UG Pair) → ℝ) :
    ∫ G, f G ∂cliffordGates hU L d = mean fun ω => f (pick hU ω) := by
  classical
  rw [cliffordGates, integral_smul_measure, integral_finsetSum_measure fun ω _ =>
    integrable_dirac enorm_lt_top]
  simp only [integral_dirac, mean, ENNReal.toReal_inv, ENNReal.toReal_natCast, smul_eq_mul]

theorem continuous_normSum {m : Thick.Shape} (P : Pattern m.L d) :
    Continuous fun G : Op m.L d → UG Pair => normSum (P.circuit (mats G)) := by
  refine continuous_finsetSum _ fun x _ => Real.continuous_sqrt.comp ?_
  have h := continuous_branch P x
  exact Complex.continuous_re.comp
    ((h.matrix_mul h.matrix_conjTranspose).matrix_mul
      (h.matrix_mul h.matrix_conjTranspose).matrix_conjTranspose).matrix_trace

/-- The decay of the norm for either gate law. -/
theorem norm_decay_law : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ γ ≤ 1 ∧ 4 ≤ γ * L₀ ∧
    ∀ (d : ℕ), d₀ ≤ d → ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}, GateLaw m.L d Γ →
      ∫ G, normSum (P.circuit (mats G)) ∂Γ ≤ 2 ^ (-(2 * γ * m.L)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, h⟩ := entropy_tail
  have hg : 0 < min γ 1 := lt_min hγ one_pos
  refine ⟨b₀, d₀, max L₀ ⌈4 / min γ 1⌉₊, min γ 1, hg, min_le_right _ _, ?_, ?_⟩
  · have h1 := (Nat.le_ceil (4 / min γ 1)).trans
      (Nat.cast_le (α := ℝ).mpr (le_max_right L₀ ⌈4 / min γ 1⌉₊))
    rwa [div_le_iff₀' hg] at h1
  · intro d hd m hL hh hB hA P Γ hΓ
    obtain ⟨h1, h2, -⟩ := h d hd m ((le_max_left _ _).trans hL) hh hB hA P
    have h3 : (2 : ℝ) ^ (-(2 * γ * m.L)) ≤ 2 ^ (-(2 * min γ 1 * m.L)) := by
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg ?_)
      have := min_le_left γ 1
      gcongr
    refine le_trans ?_ h3
    cases hΓ with
    | haar => exact h2
    | clifford hU =>
      rw [integral_clifford hU]
      exact (h1 hU).1

/-! ### The gates outside the light cone -/

/-- The gates outside the light cone of `A ∪ B` are kept, or redrawn inside the ensemble. -/
inductive Suffix
  | kept
  | redrawn

variable {m : Thick.Shape}

open Classical in
/-- The gates of one member of the ensemble. `G'` is the new draw. -/
def Suffix.mix (s : Suffix) (P : Pattern m.L d) (G G' : Op m.L d → UG Pair) :
    Op m.L d → UG Pair :=
  match s with
  | .kept => G
  | .redrawn => fun o => if P.inner (Thick.A m ∪ Thick.B m) o then G o else G' o

theorem Suffix.measurable_mix (s : Suffix) (P : Pattern m.L d) :
    Measurable fun p : (Op m.L d → UG Pair) × (Op m.L d → UG Pair) => s.mix P p.1 p.2 := by
  cases s with
  | kept => exact measurable_fst
  | redrawn =>
    refine measurable_pi_lambda _ fun o => ?_
    simp only [Suffix.mix]
    split_ifs
    · exact (measurable_pi_apply o).comp measurable_fst
    · exact (measurable_pi_apply o).comp measurable_snd

theorem unitary_circuit (P : Pattern m.L d) (G : Op m.L d → UG Pair) :
    unitaryLayers (P.circuit (mats G)) := by
  intro l hl g hg
  obtain ⟨s, rfl⟩ := List.mem_ofFn.mp hl
  obtain ⟨e, -, rfl⟩ := List.mem_map.mp hg
  exact mats_unitary G (s, e)

/-- The reduced state on `A` does not depend on the convention. -/
theorem Suffix.gram (s : Suffix) (P : Pattern m.L d) (G G' : Op m.L d → UG Pair)
    (x : ↥(Thick.B m) → Bool) :
    Thick.branchOf (P.circuit (mats (s.mix P G G'))) x *
        (Thick.branchOf (P.circuit (mats (s.mix P G G'))) x)ᴴ =
      Thick.branchOf (P.circuit (mats G)) x * (Thick.branchOf (P.circuit (mats G)) x)ᴴ := by
  cases s with
  | kept => rfl
  | redrawn =>
    refine gram_resample (unitary_circuit P _) (unitary_circuit P _)
      (P.resample _ fun o ho => ?_) x
    simp only [mats, Suffix.mix, if_pos ho]

/-! ### The data and their law -/

/-- The gates and the outcome on `B`. -/
abbrev Data (m : Thick.Shape) (d : ℕ) := (Op m.L d → UG Pair) × (↥(Thick.B m) → Bool)

/-- The matrix of amplitudes on `A` and `C` for the data. -/
def amp (P : Pattern m.L d) (w : Data m d) : Matrix (↥(Thick.A m) → Bool) (↥(Thick.C m) → Bool) ℂ :=
  Thick.branchOf (P.circuit (mats w.1)) w.2

/-- The joint law of the gates and the outcome on `B`: the outcome has its Born weight. -/
def dataLaw (P : Pattern m.L d) (Γ : Measure (Op m.L d → UG Pair)) : Measure (Data m d) :=
  (Γ.prod Measure.count).withDensity fun w => ENNReal.ofReal (weight (amp P w))

theorem measurable_amp (P : Pattern m.L d) (i j) : Measurable fun w : Data m d => amp P w i j :=
  measurable_from_prod_countable_left fun x =>
    ((continuous_apply_apply i j).comp (continuous_branch P x)).measurable

theorem measurable_weight_amp (P : Pattern m.L d) :
    Measurable fun w : Data m d => weight (amp P w) :=
  Typical.measurable_weight_of (measurable_amp P)

theorem sum_weight_amp (P : Pattern m.L d) (G : Op m.L d → UG Pair) :
    ∑ x, weight (amp P (G, x)) = 1 := by
  have h := born_normalization (Thick.disjoint_AB m) (Thick.disjoint_BC m).symm
    (Thick.disjoint_AC m) (Thick.cover m) _ (unitary_circuit P G)
  exact h

theorem dataLaw_prob (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    [IsProbabilityMeasure Γ] : IsProbabilityMeasure (dataLaw P Γ) := by
  constructor
  rw [dataLaw, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_prod _ (measurable_weight_amp P).ennreal_ofReal.aemeasurable]
  have h1 : ∀ G, ∫⁻ x, ENNReal.ofReal (weight (amp P (G, x))) ∂Measure.count = 1 := by
    intro G
    rw [lintegral_count, tsum_fintype, ← ENNReal.ofReal_sum_of_nonneg fun x _ =>
      Born.weight_nonneg _, sum_weight_amp, ENNReal.ofReal_one]
  simp [h1]

/-- An integral over the data. -/
theorem integral_dataLaw (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    [IsProbabilityMeasure Γ] {f : Data m d → ℝ} (hf : Integrable f (dataLaw P Γ)) :
    ∫ w, f w ∂dataLaw P Γ = ∫ G, ∑ x, weight (amp P (G, x)) * f (G, x) ∂Γ := by
  have h1 : Integrable (fun w => weight (amp P w) * f w) (Γ.prod Measure.count) := by
    rw [dataLaw, integrable_withDensity_iff_integrable_smul'
      (measurable_weight_amp P).ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hf
    refine hf.congr (Filter.Eventually.of_forall fun p => ?_)
    simp only [ENNReal.toReal_ofReal (Born.weight_nonneg _), smul_eq_mul]
  rw [dataLaw, integral_withDensity_eq_integral_toReal_smul
    (measurable_weight_amp P).ennreal_ofReal
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (Born.weight_nonneg _), smul_eq_mul]
  rw [integral_prod _ h1]
  simp only [integral_count]

/-! ### The two ensembles -/

/-- The unit vector of the all-zero string. -/
def zeroVec (A : Finset (Site L)) : (↥A → Bool) → ℂ := Pi.single (fun _ => false) 1

theorem normed_zeroVec (A : Finset (Site L)) : Normed (zeroVec A) := by
  simp [Normed, zeroVec]

open Classical in
/-- The matrix `M`, or a fixed matrix of weight one if `M` has weight zero. An outcome of
weight zero has probability zero, so the choice does not matter. -/
def safe {A C : Finset (Site L)} (M : Matrix (↥A → Bool) (↥C → Bool) ℂ) :
    Matrix (↥A → Bool) (↥C → Bool) ℂ :=
  if weight M = 0 then Matrix.single (fun _ => false) (fun _ => false) 1 else M

theorem safe_pos {A C : Finset (Site L)} (M : Matrix (↥A → Bool) (↥C → Bool) ℂ) :
    0 < weight (safe M) := by
  classical
  unfold safe
  split_ifs with h
  · rw [weight, conjTranspose_single, single_mul_single_same, trace_single_eq_same]
    simp
  · exact lt_of_le_of_ne (Born.weight_nonneg M) (Ne.symm h)

theorem safe_eq {A C : Finset (Site L)} {M : Matrix (↥A → Bool) (↥C → Bool) ℂ}
    (h : 0 < weight M) : safe M = M := by
  unfold safe
  rw [if_neg h.ne']

theorem background_safe {A C : Finset (Site L)} {M M' : Matrix (↥A → Bool) (↥C → Bool) ℂ}
    (h : M' * M'ᴴ = M * Mᴴ) : background (safe M') = background (safe M) := by
  have h1 : weight M' = weight M := by unfold weight; rw [h]
  unfold safe
  split_ifs with h2 h3 h3
  · rfl
  · exact absurd (h1.symm.trans h2) h3
  · exact absurd (h1.trans h3) h2
  · unfold background
    rw [h1, h]

theorem measurable_safe {X : Type} [MeasurableSpace X] {A C : Finset (Site L)}
    {M : X → Matrix (↥A → Bool) (↥C → Bool) ℂ} (hM : ∀ i j, Measurable fun x => M x i j) (i j) :
    Measurable fun x => safe (M x) i j := by
  have h : (fun x => safe (M x) i j) = fun x => if weight (M x) = 0 then
      (Matrix.single (fun _ => false) (fun _ => false) 1 : Matrix (↥A → Bool) (↥C → Bool) ℂ) i j
      else M x i j := by
    funext x
    unfold safe
    split_ifs <;> rfl
  rw [h]
  exact Measurable.ite (measurableSet_eq_fun (Typical.measurable_weight_of hM) measurable_const)
    measurable_const (hM i j)

/-- The reduced state on `A` given the data. -/
def stateA (P : Pattern m.L d) (w : Data m d) :
    Matrix (↥(Thick.A m) → Bool) (↥(Thick.A m) → Bool) ℂ := background (safe (amp P w))

theorem stateA_isState (P : Pattern m.L d) (w : Data m d) : IsState (stateA P w) :=
  ⟨background_psd _, background_trace _ (safe_pos _)⟩

theorem measurable_stateA (P : Pattern m.L d) (i i') :
    Measurable fun w : Data m d => stateA P w i i' := by
  have h := measurable_safe (measurable_amp P)
  simp only [stateA, background_apply, Complex.real_smul]
  refine Measurable.mul (Complex.measurable_ofReal.comp (Typical.measurable_weight_of h).inv) ?_
  exact Finset.measurable_fun_sum _ fun j _ =>
    (h i j).mul (continuous_star.measurable.comp (h i' j))

/-- The amplitudes when the gates of the draw `G'` are used outside the light cone. -/
def mixed (P : Pattern m.L d) (s : Suffix) (w : Data m d) (G' : Op m.L d → UG Pair) :
    Matrix (↥(Thick.A m) → Bool) (↥(Thick.C m) → Bool) ℂ :=
  safe (amp P (s.mix P w.1 G', w.2))

theorem measurable_mixed (P : Pattern m.L d) (s : Suffix) (i j) :
    Measurable fun p : Data m d × (Op m.L d → UG Pair) => mixed P s p.1 p.2 i j := by
  have h1 : Measurable fun p : Data m d × (Op m.L d → UG Pair) => (s.mix P p.1.1 p.2, p.1.2) :=
    ((s.measurable_mix P).comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd)).prodMk
      (measurable_snd.comp measurable_fst)
  have h2 := (measurable_safe (measurable_amp P) i j).comp h1
  exact h2

theorem mixed_pos (P : Pattern m.L d) (s : Suffix) (w : Data m d) (G' : Op m.L d → UG Pair) :
    0 < weight (mixed P s w G') := safe_pos _

theorem background_mixed (P : Pattern m.L d) (s : Suffix) (w : Data m d)
    (G' : Op m.L d → UG Pair) : background (mixed P s w G') = stateA P w := by
  have h := background_safe (s.gram P w.1 G' w.2)
  exact h

/-- The projected ensemble on `A`, given the gates and the outcome on `B`: a member is given
by the new draw of the gates and the outcome on `C`. -/
def projectedOn (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)} (hΓ : GateLaw m.L d Γ)
    (s : Suffix) (w : Data m d) :
    Ensemble (↥(Thick.A m) → Bool) ((Op m.L d → UG Pair) × (↥(Thick.C m) → Bool)) :=
  have := hΓ.prob
  Typical.projected Γ (mixed P s w) (Typical.measurable_section (measurable_mixed P s) w)
    (mixed_pos P s w) (zeroVec _) (normed_zeroVec _)

/-- The Scrooge ensemble of the reduced state on `A`. -/
def scroogeOn (P : Pattern m.L d) (w : Data m d) :
    Ensemble (↥(Thick.A m) → Bool) (UG (↥(Thick.A m) → Bool)) :=
  Typical.scrooge (stateA P w) (stateA_isState P w) (zeroVec _) (normed_zeroVec _)

theorem projectedOn_state (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    (hΓ : GateLaw m.L d Γ) (s : Suffix) (w : Data m d) :
    (projectedOn P hΓ s w).state = stateA P w :=
  have := hΓ.prob
  Typical.projected_state (Typical.measurable_section (measurable_mixed P s) w)
    (mixed_pos P s w) (normed_zeroVec _) (background_mixed P s w)

theorem scroogeOn_state (P : Pattern m.L d) (w : Data m d) :
    (scroogeOn P w).state = stateA P w := Typical.scrooge_state _ _ _ _

theorem measurable_projectedOn (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    (hΓ : GateLaw m.L d Γ) (s : Suffix) : JointlyMeasurable (projectedOn P hΓ s) :=
  have := hΓ.prob
  Typical.measurable_projected (measurable_mixed P s) (mixed_pos P s) (normed_zeroVec _)

theorem measurable_scroogeOn (P : Pattern m.L d) : JointlyMeasurable (scroogeOn P) :=
  fun O => Typical.measurable_scrooge (stateA_isState P) (measurable_stateA P) _ _ O

/-! ### The purity -/

theorem two_le_card (hA : m.H < m.L) : 2 ≤ Fintype.card (↥(Thick.A m) → Bool) := by
  have h : (⟨⟨0, by omega⟩, ⟨m.H, hA⟩⟩ : Site m.L) ∈ Thick.A m := by simp [Thick.A]
  have : 0 < Fintype.card ↥(Thick.A m) := Fintype.card_pos_iff.mpr ⟨⟨_, h⟩⟩
  rw [Fintype.card_fun, Fintype.card_bool]
  calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this

theorem pur_le_one {n : Type} [Fintype n] [DecidableEq n] {Ω : Type} [MeasurableSpace Ω]
    (hD : 2 ≤ Fintype.card n) (E : Ensemble n Ω) : E.pur ≤ 1 := by
  rw [Ensemble.pur, Typical.purity_eq]
  refine (integral_mono (Typical.integrable_overlap hD E) (integrable_const (1 : ℝ))
    fun p => Typical.overlap_le_one hD (E.unit p.1) (E.unit p.2)).trans ?_
  simp

/-- The weight of an outcome times the purity is at most the norm of the unnormalized state. -/
theorem weight_mul_pur (hA : m.H < m.L) (P : Pattern m.L d) (w : Data m d) :
    weight (amp P w) * (scroogeOn P w).pur ≤
      √(((amp P w * (amp P w)ᴴ) * (amp P w * (amp P w)ᴴ)ᴴ).trace.re) := by
  rcases (Born.weight_nonneg (amp P w)).eq_or_lt with h | h
  · rw [← h, zero_mul]
    exact Real.sqrt_nonneg _
  · have h1 := pur_le_one (two_le_card hA) (scroogeOn P w)
    have h0 := (scroogeOn P w).pur_nonneg
    have h2 : (scroogeOn P w).pur = (weight (amp P w))⁻¹ ^ 2 *
        ((amp P w * (amp P w)ᴴ) * (amp P w * (amp P w)ᴴ)ᴴ).trace.re := by
      rw [Ensemble.pur, scroogeOn_state, stateA, safe_eq h, background, conjTranspose_mul,
        conjTranspose_conjTranspose, smul_mul_smul_comm, trace_smul, Complex.real_smul,
        Complex.re_ofReal_mul, pow_two]
    refine Real.le_sqrt_of_sq_le ?_
    have h3 : ((amp P w * (amp P w)ᴴ) * (amp P w * (amp P w)ᴴ)ᴴ).trace.re =
        weight (amp P w) ^ 2 * (scroogeOn P w).pur := by
      rw [h2]
      field_simp
    rw [h3, mul_pow]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    nlinarith

theorem integrable_pur (hA : m.H < m.L) (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    [IsProbabilityMeasure Γ] :
    Integrable (fun w => (scroogeOn P w).pur) (dataLaw P Γ) := by
  have := dataLaw_prob P (Γ := Γ)
  have hm : Measurable fun w : Data m d => (scroogeOn P w).pur := by
    simp only [Ensemble.pur, scroogeOn_state, Matrix.trace, diag_apply, mul_apply]
    exact Complex.measurable_re.comp (Finset.measurable_fun_sum _ fun i _ =>
      Finset.measurable_fun_sum _ fun j _ =>
        (measurable_stateA P i j).mul (measurable_stateA P j i))
  refine Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (scroogeOn P w).pur_nonneg]
  exact pur_le_one (two_le_card hA) _

/-- The mean purity is at most the mean of the norm sum. -/
theorem mean_pur_le (hA : m.H < m.L) (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    (hΓ : GateLaw m.L d Γ) :
    ∫ w, (scroogeOn P w).pur ∂dataLaw P Γ ≤ ∫ G, normSum (P.circuit (mats G)) ∂Γ := by
  have := hΓ.prob
  rw [integral_dataLaw P (integrable_pur hA P)]
  refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun G => ?_)
    (integrable_law hΓ (continuous_normSum P)) (Filter.Eventually.of_forall fun G => ?_)
  · exact sum_nonneg fun x _ => mul_nonneg (Born.weight_nonneg _) (scroogeOn P (G, x)).pur_nonneg
  · exact sum_le_sum fun x _ => weight_mul_pur hA P (G, x)

/-! ### The theorems -/

/-- **Typical tests on the strips.** Fix a positive test on `k` copies. Outside a set of
rotations of measure `2 C_k 2^(-γL)`, the score of the projected ensemble agrees with the
score of the Scrooge ensemble within relative error `4 · 2^(-γL/4)`, except with probability
`2^(-γL/2)` over the gates and the outcome on `B`. All copies have the same rotation, and
it is chosen before the gates. -/
theorem typical_test : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)} (hΓ : GateLaw m.L d Γ) (s : Suffix)
      {k : ℕ} {O : Matrix (Fin k → ↥(Thick.A m) → Bool) (Fin k → ↥(Thick.A m) → Bool) ℂ},
      O.PosSemidef →
      (haarU (↥(Thick.A m) → Bool)).real {V | 2 ^ (-(γ * m.L / 2)) < (dataLaw P Γ).real
        {w | ¬ Agree (projectedOn P hΓ s w) (scroogeOn P w) O (4 * 2 ^ (-(γ * m.L / 4))) V}} ≤
      2 * varConst k * 2 ^ (-(γ * m.L)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, -, h4, h⟩ := norm_decay_law
  refine ⟨b₀, d₀, L₀, γ, hγ, fun d hd m hL hh hB hA P Γ hΓ s k O hO => ?_⟩
  have := hΓ.prob
  have := dataLaw_prob P (Γ := Γ)
  have hγL : 4 ≤ γ * m.L := h4.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) hγ.le)
  have hs : ∀ w, (scroogeOn P w).state = (projectedOn P hΓ s w).state := fun w => by
    rw [scroogeOn_state, projectedOn_state]
  have hκ := (mean_pur_le hA P hΓ).trans (h d hd m hL hh hB hA P hΓ)
  rw [mul_assoc] at hκ
  exact Typical.most_agree_decay (two_le_card hA) hs (measurable_projectedOn P hΓ s)
    (measurable_scroogeOn P) (integrable_pur hA P) hγL hκ hO

/-- **Typical subspaces on the strips.** Fix a subspace of dimension `q` with
`q^k ≤ 2^(γL/8)`, the image of an isometry `S`. Outside a set of rotations of measure
`32 C_k 2^(-γL/2)`, all positive tests on `k` copies of the rotated subspace have relative
error at most `4 · 2^(-γL/4)` at once, except with probability `2^(-γL/2)` over the gates
and the outcome on `B`. -/
theorem typical_subspace : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ γ ≤ 1 ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)} (hΓ : GateLaw m.L d Γ) (s : Suffix)
      {q k : ℕ}, 0 < q → (q : ℝ) ^ k ≤ 2 ^ (γ * m.L / 8) →
      ∀ {S : Matrix (↥(Thick.A m) → Bool) (Fin q) ℂ}, Sᴴ * S = 1 →
      (haarU (↥(Thick.A m) → Bool)).real {V | 2 ^ (-(γ * m.L / 2)) < (dataLaw P Γ).real
        {w | ∃ O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ, O.PosSemidef ∧
          ¬ Agree (projectedOn P hΓ s w) (scroogeOn P w) (Typical.lift S O)
            (4 * 2 ^ (-(γ * m.L / 4))) V}} ≤
      32 * varConst k * 2 ^ (-(γ * m.L / 2)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, hγ1, h4, h⟩ := norm_decay_law
  refine ⟨b₀, d₀, L₀, γ, hγ, hγ1,
    fun d hd m hL hh hB hA P Γ hΓ s q k hq hqk S hS => ?_⟩
  have := hΓ.prob
  have := dataLaw_prob P (Γ := Γ)
  have hγL : 4 ≤ γ * m.L := h4.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hL) hγ.le)
  have hs : ∀ w, (scroogeOn P w).state = (projectedOn P hΓ s w).state := fun w => by
    rw [scroogeOn_state, projectedOn_state]
  have hκ := (mean_pur_le hA P hΓ).trans (h d hd m hL hh hB hA P hΓ)
  rw [mul_assoc] at hκ
  exact Typical.most_agree_subspace_decay (two_le_card hA) hs (measurable_projectedOn P hΓ s)
    (measurable_scroogeOn P) (integrable_pur hA P) hγL hκ hq hqk hS

/-- Subspaces of the required dimensions exist: any `q ≤ 2^L` is allowed. -/
theorem exists_frame (hA : m.H < m.L) {q : ℕ} (hq : q ≤ 2 ^ m.L) :
    ∃ S : Matrix (↥(Thick.A m) → Bool) (Fin q) ℂ, Sᴴ * S = 1 := by
  classical
  let r : Fin m.L ↪ ↥(Thick.A m) := ⟨fun c => ⟨(c, ⟨m.H, hA⟩), by simp [Thick.A]⟩, fun a b h =>
    congrArg (fun p : ↥(Thick.A m) => p.1.1) h⟩
  have h1 : q ≤ Fintype.card (↥(Thick.A m) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]
    refine hq.trans (Nat.pow_le_pow_right (by norm_num) ?_)
    simpa using Fintype.card_le_of_embedding r
  obtain ⟨f⟩ : Nonempty (Fin q ↪ (↥(Thick.A m) → Bool)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h1)
  refine ⟨Matrix.of fun i a => if i = f a then 1 else 0, ?_⟩
  ext a b
  simp only [mul_apply, conjTranspose_apply, of_apply, one_apply]
  simp [f.injective.eq_iff, eq_comm]

end A43.Entropy
