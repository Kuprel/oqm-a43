import A43.Typical.Subspace
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Typical rotations

For most rotations the score of a test on an ensemble is close to its benchmark, by Chebyshev
and the variance estimate. Two ensembles that are both close to the benchmark are close to each
other. On a small subspace finitely many tests control all tests at once.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
  {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The purity of the mean state. -/
def Ensemble.pur (E : Ensemble n Ω) : ℝ := (E.state * E.state).trace.re

/-- The score is within relative error `δ` of the benchmark. -/
def Near (E : Ensemble n Ω) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (δ : ℝ)
    (V : UG n) : Prop :=
  |E.score O V - bench O| ≤ δ * bench O

/-- The purity is not negative. -/
theorem Ensemble.pur_nonneg (E : Ensemble n Ω) : 0 ≤ E.pur := by
  have h : ∀ i j, E.state j i = star (E.state i j) := fun i j => by
    simp only [Ensemble.state, of_apply, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => by simp [mul_comm])
  rw [Ensemble.pur, Matrix.trace, Complex.re_sum]
  refine sum_nonneg fun i _ => ?_
  rw [diag_apply, mul_apply, Complex.re_sum]
  refine sum_nonneg fun j _ => ?_
  rw [h i j, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
  exact Complex.normSq_nonneg _

private theorem varConst_nonneg (k : ℕ) : 0 ≤ varConst k := by
  unfold varConst pairConst
  positivity

/-- Chebyshev: outside a small set of rotations the score is near the benchmark. -/
theorem chebyshev (hD : 2 ≤ Fintype.card n) (E : Ensemble n Ω) {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {δ : ℝ} (hδ : 0 < δ) :
    (haarU n).real {V | ¬ Near E O δ V} ≤ varConst k / δ ^ 2 * E.pur := by
  have hb := bench_nonneg hO
  have hv := variance_le hD E hO
  have hc : Continuous fun V => (E.score O V - bench O) ^ 2 :=
    ((continuous_ensemble_score E O).sub continuous_const).pow 2
  have hi : Integrable (fun V => (E.score O V - bench O) ^ 2) (haarU n) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hr : 0 ≤ varConst k / δ ^ 2 * E.pur :=
    mul_nonneg (div_nonneg (varConst_nonneg k) (sq_nonneg δ)) E.pur_nonneg
  rcases hb.eq_or_lt with h0 | h0
  · have hz : (fun V => (E.score O V - bench O) ^ 2) =ᵐ[haarU n] 0 := by
      rw [← integral_eq_zero_iff_of_nonneg (fun V => sq_nonneg _) hi]
      refine le_antisymm (hv.trans ?_) (integral_nonneg fun V => sq_nonneg _)
      rw [← h0]; simp
    have : (haarU n) {V | ¬ Near E O δ V} = 0 := by
      rw [← ae_iff]
      filter_upwards [hz] with V hV
      have : E.score O V - bench O = 0 := by simpa using hV
      rw [Near, this, abs_zero]
      positivity
    rw [measureReal_def, this]
    simpa using hr
  · have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun V => sq_nonneg _) hi
      ((δ * bench O) ^ 2)
    have hs : (haarU n).real {V | ¬ Near E O δ V} ≤
        (haarU n).real {V | (δ * bench O) ^ 2 ≤ (E.score O V - bench O) ^ 2} := by
      refine measureReal_mono fun V hV => ?_
      have hV : δ * bench O < |E.score O V - bench O| := not_le.mp hV
      have hp : 0 < δ * bench O := by positivity
      change (δ * bench O) ^ 2 ≤ (E.score O V - bench O) ^ 2
      rw [sq_le_sq, abs_of_pos hp]
      exact hV.le
    have hp : 0 < (δ * bench O) ^ 2 := by positivity
    calc _ ≤ _ := hs
      _ ≤ (varConst k * bench O ^ 2 * E.pur) / (δ * bench O) ^ 2 := by
          rw [le_div_iff₀' hp]; exact hm.trans hv
      _ = _ := by field_simp

set_option linter.unusedVariables false in
/-- Two scores near the same benchmark are close to each other. -/
theorem compare_of_near {E : Ensemble n Ω} {F : Ensemble n Ω'} {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ < 1)
    {V : UG n} (hE : Near E O δ V) (hF : Near F O δ V) :
    |E.score O V - F.score O V| ≤ 2 * δ / (1 - δ) * F.score O V := by
  have h1 : 0 < 1 - δ := by linarith
  have hE := abs_le.mp hE
  have hF := abs_le.mp hF
  have h2 : 2 * δ * bench O ≤ 2 * δ / (1 - δ) * F.score O V := by
    rw [div_mul_eq_mul_div, le_div_iff₀ h1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith [hF.1]) (by positivity)
  rw [abs_le]
  constructor <;> linarith [hE.1, hE.2, hF.1, hF.2]

/-- If the finitely many tests are near their benchmarks, all tests on the subspace agree. -/
theorem subspace_of_near {q k : ℕ} {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) {t : ℝ} (ht : 0 < t)
    (ht1 : t < 1) {E : Ensemble n Ω} {F : Ensemble n Ω'} {V : UG n}
    (hE : ∀ O ∈ netTests (k := k) S, Near E O (t / (4 * q ^ k)) V)
    (hF : ∀ O ∈ netTests (k := k) S, Near F O (t / (4 * q ^ k)) V)
    {O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ} (hO : O.PosSemidef) :
    |E.score (lift S O) V - F.score (lift S O) V| ≤ 2 * t / (1 - t) * F.score (lift S O) V :=
  compare_of_near (lift_posSemidef S hO) ht ht1
    (near_lift hS ht (fun p => hE _ (mem_netTests S p)) hO)
    (near_lift hS ht (fun p => hF _ (mem_netTests S p)) hO)

/-- Averaging over data `w` and exchanging the order: outside a small set of rotations the
conditional failure probability is small. -/
theorem markov_swap {G W : Type} [MeasurableSpace G] [MeasurableSpace W] (μ : Measure G)
    [IsProbabilityMeasure μ] (P : Measure W) [IsProbabilityMeasure P] {bad : Set (G × W)}
    (hbad : MeasurableSet bad) {f : W → ℝ} (hf : Integrable f P)
    (h : ∀ w, μ.real {V | (V, w) ∈ bad} ≤ f w) {ε : ℝ} (hε : 0 < ε) :
    μ.real {V | ε < P.real {w | (V, w) ∈ bad}} ≤ (∫ w, f w ∂P) / ε := by
  have hi : Integrable (bad.indicator fun _ => (1 : ℝ)) (μ.prod P) :=
    (integrable_const 1).indicator hbad
  have e1 : ∀ V, ∫ w, bad.indicator (fun _ => (1 : ℝ)) (V, w) ∂P = P.real {w | (V, w) ∈ bad} :=
    fun V => by
      exact integral_indicator_one (hbad.preimage measurable_prodMk_left)
  have e2 : ∀ w, ∫ V, bad.indicator (fun _ => (1 : ℝ)) (V, w) ∂μ = μ.real {V | (V, w) ∈ bad} :=
    fun w => by
      exact integral_indicator_one (hbad.preimage measurable_prodMk_right)
  have hg : Integrable (fun V => P.real {w | (V, w) ∈ bad}) μ := by
    simpa only [e1] using hi.integral_prod_left
  have hg' : Integrable (fun w => μ.real {V | (V, w) ∈ bad}) P := by
    simpa only [e2] using hi.integral_prod_right
  have hs : ∫ V, P.real {w | (V, w) ∈ bad} ∂μ = ∫ w, μ.real {V | (V, w) ∈ bad} ∂P := by
    simp only [← e1, ← e2]
    exact integral_integral_swap hi
  have hm := mul_meas_ge_le_integral_of_nonneg (.of_forall fun V => measureReal_nonneg) hg ε
  rw [le_div_iff₀' hε]
  calc ε * μ.real {V | ε < P.real {w | (V, w) ∈ bad}}
      ≤ ε * μ.real {V | ε ≤ P.real {w | (V, w) ∈ bad}} :=
        mul_le_mul_of_nonneg_left (measureReal_mono fun V (hV : ε < _) => hV.le) hε.le
    _ ≤ _ := hm
    _ ≤ _ := hs.trans_le (integral_mono hg' hf h)

end A43.Typical
