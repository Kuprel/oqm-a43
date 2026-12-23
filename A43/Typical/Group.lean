import A43.Typical.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# The unitary matrices as a compact group

The unitary matrices form a compact group with a countable basis of open sets. It
carries a unique left-invariant probability measure, which is also invariant under
right multiplication and inversion. The group acts transitively on unit vectors.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory

variable {n : Type} [Fintype n] [DecidableEq n]

private theorem norm_entry_le {U : Matrix n n ℂ} (hU : U ∈ Matrix.unitaryGroup n ℂ)
    (i j : n) : ‖U i j‖ ≤ 1 := by
  have h : ∑ x, ‖U i x‖ ^ 2 = 1 := by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp hU) i) i
    simp only [mul_apply, star_apply, Complex.star_def, Complex.mul_conj', one_apply_eq] at h1
    exact_mod_cast h1
  have h2 : ‖U i j‖ ^ 2 ≤ 1 :=
    h ▸ Finset.single_le_sum (f := fun x => ‖U i x‖ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h2

private theorem isCompact_unitary :
    IsCompact (Matrix.unitaryGroup n ℂ : Set (Matrix n n ℂ)) := by
  have hK : IsCompact (Set.univ.pi fun _ : n => Set.univ.pi fun _ : n =>
      Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hK.of_isClosed_subset (isClosed_unitary (R := Matrix n n ℂ)) ?_
  intro U hU i _ j _
  simpa using norm_entry_le hU i j

instance : CompactSpace (UG n) := isCompact_iff_compactSpace.mp isCompact_unitary

instance : SecondCountableTopology (UG n) :=
  have : SecondCountableTopology (Matrix n n ℂ) :=
    inferInstanceAs (SecondCountableTopology (n → n → ℂ))
  TopologicalSpace.Subtype.secondCountableTopology _

/-- The Haar probability measure on the unitary matrices. -/
def haarU (n : Type) [Fintype n] [DecidableEq n] : Measure (UG n) := Measure.haarMeasure ⊤

private instance : (haarU n).IsHaarMeasure := by unfold haarU; infer_instance

instance : IsProbabilityMeasure (haarU n) :=
  ⟨by simpa [haarU] using Measure.haarMeasure_self (G := UG n) (K₀ := ⊤)⟩

instance : (haarU n).IsMulLeftInvariant := by unfold haarU; infer_instance

/-- Any left-invariant probability measure is the Haar measure. -/
theorem haarU_unique (μ : Measure (UG n)) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] :
    μ = haarU n := by
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace μ (haarU n)
  have h1 := congrArg (fun ν : Measure (UG n) => ν Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at h1
  rw [h]
  ext s _
  simp [ENNReal.smul_def, ← h1]

instance : (haarU n).IsMulRightInvariant := by
  refine ⟨fun g => ?_⟩
  have hm : Measurable fun x : UG n => x * g := (continuous_mul_const g).measurable
  have : IsProbabilityMeasure (Measure.map (· * g) (haarU n)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have : (Measure.map (· * g) (haarU n)).IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    have ha : Measurable fun x : UG n => a * x := (continuous_const_mul a).measurable
    rw [Measure.map_map ha hm]
    have : ((fun x => a * x) ∘ fun x => x * g) = (fun x : UG n => x * g) ∘ fun x => a * x := by
      funext x; simp [mul_assoc]
    rw [this, ← Measure.map_map hm ha, map_mul_left_eq_self]
  exact haarU_unique _

instance : (haarU n).IsInvInvariant := by
  refine ⟨?_⟩
  have hm : Measurable (Inv.inv : UG n → UG n) := continuous_inv.measurable
  have : IsProbabilityMeasure (haarU n).inv :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  have : (haarU n).inv.IsMulLeftInvariant := by
    refine ⟨fun a => ?_⟩
    have ha : Measurable fun x : UG n => a * x := (continuous_const_mul a).measurable
    have hb : Measurable fun x : UG n => x * a⁻¹ := (continuous_mul_const a⁻¹).measurable
    unfold Measure.inv
    rw [Measure.map_map ha hm]
    have : ((fun x => a * x) ∘ Inv.inv) = Inv.inv ∘ fun x : UG n => x * a⁻¹ := by
      funext x; simp
    rw [this, ← Measure.map_map hm hb, map_mul_right_eq_self]
  exact haarU_unique _

theorem normed_rot {x : n → ℂ} (h : Normed x) (V : UG n) : Normed (rot V x) := by
  have hV : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := Unitary.coe_star_mul_self V
  unfold Normed rot at *
  rw [star_mulVec, dotProduct_mulVec, vecMul_vecMul, hV, vecMul_one, h]

theorem rot_mul (V W : UG n) (x : n → ℂ) : rot (V * W) x = rot V (rot W x) := by
  simp [rot, mulVec_mulVec]

theorem continuous_rot : Continuous fun p : UG n × (n → ℂ) => rot p.1 p.2 := by
  unfold rot
  exact (continuous_subtype_val.comp continuous_fst).matrix_mulVec continuous_snd

theorem continuous_score {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Continuous (score O) := by
  have h : Continuous fun x : n → ℂ => kvec k x := by unfold kvec; fun_prop
  unfold score
  exact Complex.continuous_re.comp
    (h.star.dotProduct (continuous_const.matrix_mulVec h))

/-- Every unit vector is a column of a unitary matrix. -/
theorem exists_column {x : n → ℂ} (hx : Normed x) (i : n) :
    ∃ V : UG n, rot V (Pi.single i 1) = x := by
  let v : n → EuclideanSpace ℂ n := fun _ => WithLp.toLp 2 x
  have hv : Orthonormal ℂ (({i} : Set n).domRestrict v) := by
    refine ⟨fun j => ?_, fun j l hjl => absurd (Subsingleton.elim j l) hjl⟩
    have h : inner ℂ (WithLp.toLp 2 x) (WithLp.toLp 2 x) = (1 : ℂ) := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      exact hx
    have h2 : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ ^ 2 = 1 := by
      rw [inner_self_eq_norm_sq_to_K] at h
      exact Complex.ofReal_injective (by simpa using h)
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h2
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  refine ⟨⟨_, (EuclideanSpace.basisFun n ℂ).toMatrix_orthonormalBasis_mem_unitary b⟩, ?_⟩
  funext j
  have := hb i rfl
  simp [rot, Module.Basis.toMatrix_apply, this, v]

/-- The unitary group acts transitively on unit vectors. -/
theorem exists_rot {x y : n → ℂ} (hx : Normed x) (hy : Normed y) :
    ∃ V : UG n, rot V x = y := by
  have hn : Nonempty n := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [Normed, dotProduct] at hx
  obtain ⟨i⟩ := hn
  obtain ⟨A, hA⟩ := exists_column hx i
  obtain ⟨B, hB⟩ := exists_column hy i
  refine ⟨B * A⁻¹, ?_⟩
  rw [← hA, ← rot_mul, inv_mul_cancel_right, hB]

end A43.Typical
