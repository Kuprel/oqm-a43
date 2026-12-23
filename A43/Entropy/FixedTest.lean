import A43.Entropy.Rotated
import A43.Typical.FourCopy

/-!
# A prescribed test that fails

For uniform Clifford gates one fixed positive test on four copies scores one on the
projected ensemble. On the Scrooge ensemble of the same mean state it scores
`4 / (r + 3)`, where `r` is the rank of the state, and `r` is exponentially large with high
probability. So a statement for most rotations does not give one for a prescribed test.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford MeasureTheory
open scoped ENNReal ComplexOrder
open A43.Typical (UG haarU Ensemble Normed IsState)

variable {L d : ℕ} {m : Thick.Shape}
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

/-! ### Low entropy over the data -/

theorem measurableSet_low (P : Pattern m.L d) (s : ℝ) :
    MeasurableSet {w : Data m d | minEntropy (background (amp P w)) < s} :=
  measurableSet_lt (measurable_from_prod_countable_left fun x => measurable_minEntropy P x)
    measurable_const

/-- The probability of low entropy over the data. -/
theorem dataLaw_low (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}
    [IsProbabilityMeasure Γ] (s : ℝ) :
    (dataLaw P Γ).real {w | minEntropy (background (amp P w)) < s} =
      ∫ G, lowMass s (P.circuit (mats G)) ∂Γ := by
  classical
  have := dataLaw_prob P (Γ := Γ)
  have h1 := measurableSet_low P s
  have h2 := integral_dataLaw P (Γ := Γ) ((integrable_const (1 : ℝ)).indicator h1)
  refine (integral_indicator_one h1).symm.trans (h2.trans ?_)
  refine integral_congr_ae (Filter.Eventually.of_forall fun G => ?_)
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (G, x) ∈ {w : Data m d | minEntropy (background (amp P w)) < s}
  · rw [Set.indicator_of_mem h, mul_one]
    exact (if_pos h).symm
  · rw [Set.indicator_of_notMem h, mul_zero]
    exact (if_neg h).symm

/-- **Min-entropy over the data, for either gate law.** The state on `A` given the gates and
the outcome on `B` has min-entropy at least `γL` bits, except with probability `2^(-γL)`. -/
theorem entropy_data : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {Γ : Measure (Op m.L d → UG Pair)}, GateLaw m.L d Γ →
      (dataLaw P Γ).real {w | minEntropy (background (amp P w)) < γ * m.L} ≤
        2 ^ (-(γ * m.L)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, h⟩ := entropy_tail
  refine ⟨b₀, d₀, L₀, γ, hγ, fun d hd m hL hh hB hA P Γ hΓ => ?_⟩
  obtain ⟨h1, -, h2⟩ := h d hd m hL hh hB hA P
  have := hΓ.prob
  rw [dataLaw_low]
  cases hΓ with
  | haar => exact h2
  | clifford hU =>
    rw [integral_clifford hU]
    exact (h1 hU).2

/-! ### Clifford gates -/

/-- The gates are Clifford gates almost surely. -/
theorem ae_clifford (hU : Uniform mat) :
    ∀ᵐ G ∂cliffordGates hU L d, ∀ o, CliffordMat (mats G o) := by
  classical
  have h1 : ∀ᵐ G ∂cliffordGates hU L d, G ∈ Set.range (pick (L := L) (d := d) hU) := by
    rw [ae_iff, cliffordGates, Measure.smul_apply, Measure.finsetSum_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ (sum_eq_zero fun ω _ => ?_)
    rw [Measure.dirac_apply]
    exact Set.indicator_of_notMem (show pick (L := L) (d := d) hU ω ∉
      {G | ¬ G ∈ Set.range (pick (L := L) (d := d) hU)} from fun h => h ⟨ω, rfl⟩) _
  filter_upwards [h1] with G hG
  obtain ⟨ω, rfl⟩ := hG
  exact fun o => hU.clifford _

/-- The redrawn circuit is a Clifford circuit if both draws are. -/
theorem Suffix.clifford (s : Suffix) (P : Pattern m.L d) {G G' : Op m.L d → UG Pair}
    (h : ∀ o, CliffordMat (mats G o)) (h' : ∀ o, CliffordMat (mats G' o)) (o) :
    CliffordMat (mats (s.mix P G G') o) := by
  classical
  cases s with
  | kept => exact h o
  | redrawn =>
    unfold mats Suffix.mix
    dsimp only
    split_ifs
    · exact h o
    · exact h' o

theorem discreteM_background {ls : List (Layer m.L)} (hls : Strip.Valid d ls)
    (x : ↥(Thick.B m) → Bool) : DiscreteM (background (Thick.branchOf ls x)) := by
  unfold background
  apply DiscreteM.smul_real
  unfold Thick.branchOf
  apply discreteM_gram (Thick.disjoint_AC m)
  exact (Thick.discrete_evolve hls).proj _ _

theorem discreteM_column {ls : List (Layer m.L)} (hls : Strip.Valid d ls)
    (x : ↥(Thick.B m) → Bool) (j) :
    DiscreteM (background (Born.column (Thick.branchOf ls x) j)) := by
  unfold background
  apply DiscreteM.smul_real
  unfold Thick.branchOf
  rw [column_gram]
  apply discreteM_gram (Finset.disjoint_empty_right _)
  exact (Thick.discrete_evolve hls).proj _ _

/-- A normalized column of positive weight, as a density matrix. -/
theorem vecMulVec_unitize {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (M : Matrix I J ℂ) (j : J) (e : I → ℂ) (h : 0 < weight (Born.column M j)) :
    vecMulVec (Typical.unitize e fun i => M i j) (star (Typical.unitize e fun i => M i j)) =
      background (Born.column M j) := by
  let _ : MeasurableSpace J := ⊤
  have : DiscreteMeasurableSpace J := ⟨fun _ => trivial⟩
  ext i i'
  have h1 := Typical.unitize_entry e (fun i => M i j) i i'
  rw [Typical.dot_column] at h1
  have h2 : ((weight (Born.column M j) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  rw [background_apply, vecMulVec_apply, Pi.star_apply]
  obtain ⟨c, hc⟩ : ∃ c, c = weight (Born.column M j) := ⟨_, rfl⟩
  rw [← hc] at h1 h2 ⊢
  simp only [Born.column, of_apply, univ_unique, sum_singleton, Complex.real_smul]
  refine mul_left_cancel₀ h2 (h1.trans ?_)
  rw [Complex.ofReal_inv, mul_inv_cancel_left₀ h2]

theorem isStab_unit {W : Type} [Fintype W] [DecidableEq W] {x : Word W → ℂ} (hx : Normed x)
    (hd : DiscreteM (vecMulVec x (star x))) : IsStab (vecMulVec x (star x)) := by
  refine ⟨?_, ?_, ?_, hd⟩
  · rw [IsHermitian, conjTranspose_vecMulVec, star_star]
  · rw [vecMulVec_mul_vecMulVec, hx, one_smul]
  · rw [trace_vecMulVec, dotProduct_comm]
    exact hx

/-- For Clifford gates every member of the projected ensemble scores one. -/
theorem score_projected (hU : Uniform mat) (P : Pattern m.L d) (s : Suffix) {w : Data m d}
    (hw : ∀ o, CliffordMat (mats w.1 o)) (h0 : 0 < weight (amp P w)) :
    (projectedOn P (.clifford hU) s w).score (test univ) 1 = 1 := by
  classical
  have := (GateLaw.clifford (L := m.L) (d := d) hU).prob
  obtain ⟨M, hM⟩ : ∃ M, M = mixed P s w := ⟨_, rfl⟩
  have hp0 : ∀ G', 0 < weight (M G') := fun G' => hM ▸ mixed_pos P s w G'
  have hm : ∀ i j, Measurable fun G' => M G' i j := fun i j => by
    rw [hM]
    exact Typical.measurable_section (measurable_mixed P s) w i j
  have h1 : (projectedOn P (.clifford hU) s w).score (test univ) 1 =
      ∫ p : (Op m.L d → UG Pair) × (↥(Thick.C m) → Bool), Born.prob (M p.1) p.2 *
        Typical.score (test univ) (Typical.rot 1 (Typical.unitize (zeroVec _) fun i => M p.1 i p.2))
        ∂(cliffordGates hU m.L d).prod Measure.count := by
    subst hM
    exact Typical.projected_score hm hp0 (normed_zeroVec _) _ _
  have h2 : ∫ p : (Op m.L d → UG Pair) × (↥(Thick.C m) → Bool), Born.prob (M p.1) p.2
      ∂(cliffordGates hU m.L d).prod Measure.count = 1 := by
    have h3 := Typical.integral_outcomeLaw (Λ := cliffordGates hU m.L d) hm
      (fun _ : (Op m.L d → UG Pair) × (↥(Thick.C m) → Bool) => (1 : ℝ))
    have := Typical.outcomeLaw_prob (Λ := cliffordGates hU m.L d) hm hp0
    simpa using h3.symm
  rw [h1, ← h2]
  refine integral_congr_ae ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae (ae_clifford hU)] with p hp
  rcases (Born.prob_nonneg (M p.1) p.2).eq_or_lt with h3 | h3
  · simp only [← h3, zero_mul]
  · have h4 : 0 < weight (Born.column (M p.1) p.2) := by
      unfold Born.prob at h3
      exact (div_pos_iff_of_pos_right (hp0 _)).mp h3
    have h5 : 0 < weight (amp P (s.mix P w.1 p.1, w.2)) := by
      have h6 := s.gram P w.1 p.1 w.2
      unfold weight amp at h0 ⊢
      rw [h6]
      exact h0
    have h7 : M p.1 = Thick.branchOf (P.circuit (mats (s.mix P w.1 p.1))) w.2 := by
      rw [hM]
      exact safe_eq h5
    have h8 : Typical.rot (1 : UG (↥(Thick.A m) → Bool))
        (Typical.unitize (zeroVec _) fun i => M p.1 i p.2) =
        Typical.unitize (zeroVec _) fun i => M p.1 i p.2 := by
      simp [Typical.rot]
    have h9 : Typical.score (test univ) (Typical.unitize (zeroVec _) fun i => M p.1 i p.2) = 1 := by
      refine Typical.score_stab (isStab_unit (Typical.normed_unitize (normed_zeroVec _) _) ?_)
      rw [vecMulVec_unitize _ _ _ h4, h7]
      exact discreteM_column (P.valid (s.clifford P hw hp)) w.2 p.2
    show Born.prob (M p.1) p.2 * _ = _
    rw [h8, h9, mul_one]

open scoped Matrix.Norms.L2Operator in
/-- The rank is at least two to the power of the min-entropy. -/
theorem rank_ge {W : Type} [Fintype W] [DecidableEq W] {ρ : Matrix (Word W) (Word W) ℂ}
    (hρ : IsState ρ) (hd : DiscreteM ρ) {s : ℝ} (h : s ≤ minEntropy ρ) :
    (2 : ℝ) ^ s ≤ ρ.rank := by
  have h1 := Typical.sq_of_discrete hρ hd
  have hne : ρ ≠ 0 := by
    intro h0
    have := hρ.2
    rw [h0, trace_zero] at this
    exact zero_ne_one this
  have hn : 0 < ‖ρ‖ := norm_pos_iff.mpr hne
  have h2 : (ρ.rank : ℝ) * ‖ρ‖ = 1 := by
    have h3 : ‖ρᴴ * ρ‖ = ‖ρ‖ * ‖ρ‖ := l2_opNorm_conjTranspose_mul_self ρ
    rw [hρ.1.isHermitian.eq] at h3
    have h4 := congrArg norm h1
    rw [norm_smul, h3, Complex.norm_natCast, ← mul_assoc] at h4
    exact mul_right_cancel₀ hn.ne' (h4.trans (one_mul _).symm)
  have h5 : ‖ρ‖ ≤ 2 ^ (-s) := by
    rw [← Real.logb_le_iff_le_rpow (by norm_num) hn]
    unfold minEntropy at h
    linarith
  have h6 : (1 : ℝ) ≤ ρ.rank * 2 ^ (-s) :=
    h2.symm.le.trans (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _))
  rwa [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul] at h6

/-- **A prescribed test fails for Clifford gates.** The test `test univ` on four copies is
fixed and positive. Except with probability `2^(-γL)` over the gates and the outcome on `B`,
it scores one on the projected ensemble and at most `4 · 2^(-γL)` on the Scrooge ensemble with
the same mean state. -/
theorem prescribed_test_fails : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}
      (hU : Uniform mat) (s : Suffix),
      (test (univ : Finset ↥(Thick.A m))).PosSemidef ∧
      (dataLaw P (cliffordGates hU m.L d)).real
        {w | ¬ ((projectedOn P (.clifford hU) s w).score (test univ) 1 = 1 ∧
          (scroogeOn P w).score (test univ) 1 ≤ 4 * 2 ^ (-(γ * m.L)))} ≤ 2 ^ (-(γ * m.L)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, h⟩ := entropy_data
  refine ⟨b₀, d₀, L₀, γ, hγ, fun d hd m hL hh hB hA P ι _ mat hU s =>
    ⟨test_posSemidef _, le_trans ?_ (h d hd m hL hh hB hA P (.clifford hU))⟩⟩
  have := (GateLaw.clifford (L := m.L) (d := d) hU).prob
  have := dataLaw_prob P (Γ := cliffordGates hU m.L d)
  have h1 : ∀ᵐ w ∂dataLaw P (cliffordGates hU m.L d), ∀ o, CliffordMat (mats w.1 o) :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (Measure.quasiMeasurePreserving_fst.ae (ae_clifford hU))
  have h2 : ∀ᵐ w ∂dataLaw P (cliffordGates hU m.L d), 0 < weight (amp P w) := by
    rw [dataLaw, ae_withDensity_iff (measurable_weight_amp P).ennreal_ofReal]
    refine Filter.Eventually.of_forall fun w hw => ?_
    simpa using hw
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [h1, h2] with w h3 h4 h5
  by_contra h6
  refine h5 ⟨score_projected hU P s h3 h4, ?_⟩
  have h7 : γ * m.L ≤ minEntropy (stateA P w) := by
    rw [stateA, safe_eq h4]
    exact not_lt.mp h6
  have h8 : DiscreteM (stateA P w) := by
    rw [stateA, safe_eq h4]
    exact discreteM_background (P.valid h3) w.2
  have h9 := rank_ge (stateA_isState P w) h8 h7
  have h10 : (scroogeOn P w).score (test univ) 1 = 4 / (((stateA P w).rank : ℝ) + 3) :=
    Typical.scrooge_test _ h8 _
  rw [h10, Real.rpow_neg (by norm_num), ← div_eq_mul_inv]
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (h9.trans (by linarith))

end A43.Entropy
