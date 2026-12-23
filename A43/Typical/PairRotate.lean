import A43.Typical.PairSquare
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Rotating pairs of vectors

The unitary group acts transitively on orthonormal pairs. A unit vector is a combination of a given
unit vector and a unit vector orthogonal to it. The integral over the rotation of the scores of two
rotated unit vectors expands in the overlap of the two vectors, with nonnegative coefficients.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical
open Finset Matrix MeasureTheory
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]

theorem integrable_of_continuous {f : UG n → ℝ} (hf : Continuous f) : Integrable f (haarU n) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem continuous_rot_vec (x : n → ℂ) : Continuous fun V : UG n => rot V x :=
  continuous_rot.comp (continuous_id.prodMk continuous_const)

theorem rot_add_smul (V : UG n) (a b : ℂ) (x z : n → ℂ) :
    rot V (a • x + b • z) = a • rot V x + b • rot V z := by
  simp [rot, mulVec_add, mulVec_smul]

theorem rot_smul (V : UG n) (b : ℂ) (z : n → ℂ) : rot V (b • z) = b • rot V z := by
  simp [rot, mulVec_smul]

theorem rot_dotProduct (V : UG n) (x y : n → ℂ) : star (rot V x) ⬝ᵥ rot V y = star x ⬝ᵥ y := by
  have h : (V : Matrix n n ℂ)ᴴ * (V : Matrix n n ℂ) = 1 := mem_unitaryGroup_iff'.1 V.2
  rw [rot, rot, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

theorem normed_iff_sum (x : n → ℂ) : Normed x ↔ ∑ i, ‖x i‖ ^ 2 = 1 := by
  have h : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun i _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  rw [Normed, h]
  exact_mod_cast Iff.rfl

theorem normed_single (i : n) : Normed (Pi.single i 1 : n → ℂ) := by simp [Normed]

/-- Any orthonormal pair is the image of two basis vectors under a unitary matrix. -/
theorem exists_rot_basis {i₀ i₁ : n} (hi : i₀ ≠ i₁) {ψ z : n → ℂ} (hψ : Normed ψ) (hz : Normed z)
    (hψz : star ψ ⬝ᵥ z = 0) :
    ∃ V : UG n, rot V (Pi.single i₀ 1) = ψ ∧ rot V (Pi.single i₁ 1) = z := by
  have hzψ : star z ⬝ᵥ ψ = 0 := by
    have := congrArg star hψz
    rwa [star_dotProduct, star_star, star_zero, dotProduct_comm, ← dotProduct_comm] at this
  let v : n → EuclideanSpace ℂ n := fun i => if i = i₀ then WithLp.toLp 2 ψ else WithLp.toLp 2 z
  have hin : ∀ x y : n → ℂ,
      inner ℂ (WithLp.toLp 2 x : EuclideanSpace ℂ n) (WithLp.toLp 2 y) = star x ⬝ᵥ y := by
    intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hv : Orthonormal ℂ (({i₀, i₁} : Set n).domRestrict v) := by
    rw [orthonormal_iff_ite]
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    simp only [Set.domRestrict_apply, Subtype.mk.injEq, v]
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp [-inner_self_eq_norm_sq_to_K, hi, hi.symm, hin, hψz, hzψ,
        show star ψ ⬝ᵥ ψ = 1 from hψ, show star z ⬝ᵥ z = 1 from hz]
  obtain ⟨b, hb⟩ := hv.exists_orthonormalBasis_extension_of_card_eq (by simp)
  let M : Matrix n n ℂ := Matrix.of fun i j => (b j).ofLp i
  have hM : M ∈ unitaryGroup n ℂ := by
    rw [mem_unitaryGroup_iff']
    ext i j
    have := orthonormal_iff_ite.1 b.orthonormal i j
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm] at this
    rw [mul_apply, one_apply, ← this]
    rfl
  refine ⟨⟨M, hM⟩, ?_, ?_⟩
  · funext i
    have := hb i₀ (by simp)
    simp [rot, M, this, v]
  · funext i
    have := hb i₁ (by simp)
    simp [rot, M, this, v, hi.symm]

/-- The unitary group acts transitively on orthonormal pairs. -/
theorem exists_rot_pair {ψ z ψ' z' : n → ℂ} (hD : 2 ≤ Fintype.card n) (hψ : Normed ψ)
    (hz : Normed z) (h : star ψ ⬝ᵥ z = 0) (hψ' : Normed ψ') (hz' : Normed z')
    (h' : star ψ' ⬝ᵥ z' = 0) : ∃ W : UG n, rot W ψ = ψ' ∧ rot W z = z' := by
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  obtain ⟨V, h1, h2⟩ := exists_rot_basis hi hψ hz h
  obtain ⟨V', h1', h2'⟩ := exists_rot_basis hi hψ' hz' h'
  refine ⟨V' * V⁻¹, ?_, ?_⟩
  · rw [← h1, ← rot_mul, inv_mul_cancel_right, h1']
  · rw [← h2, ← rot_mul, inv_mul_cancel_right, h2']

/-- The integral of a function of a rotated orthonormal pair does not depend on the pair. -/
theorem integral_pair_eq {ψ z ψ' z' : n → ℂ} (hD : 2 ≤ Fintype.card n) (hψ : Normed ψ)
    (hz : Normed z) (h : star ψ ⬝ᵥ z = 0) (hψ' : Normed ψ') (hz' : Normed z')
    (h' : star ψ' ⬝ᵥ z' = 0) (F : (n → ℂ) → (n → ℂ) → ℝ) :
    ∫ V, F (rot V ψ) (rot V z) ∂haarU n = ∫ V, F (rot V ψ') (rot V z') ∂haarU n := by
  obtain ⟨W, h1, h2⟩ := exists_rot_pair hD hψ hz h hψ' hz' h'
  rw [← integral_mul_right_eq_self (fun V => F (rot V ψ) (rot V z)) W]
  simp only [rot_mul, h1, h2]

/-- The integral of a function of a rotated unit vector does not depend on the vector. -/
theorem integral_rot_eq {ψ φ : n → ℂ} (hψ : Normed ψ) (hφ : Normed φ) (F : (n → ℂ) → ℝ) :
    ∫ V, F (rot V ψ) ∂haarU n = ∫ V, F (rot V φ) ∂haarU n := by
  obtain ⟨W, h1⟩ := exists_rot hψ hφ
  rw [← integral_mul_right_eq_self (fun V => F (rot V ψ)) W]
  simp only [rot_mul, h1]

/-- There is a unit vector orthogonal to a given one. -/
theorem exists_orthogonal (hD : 2 ≤ Fintype.card n) {ψ : n → ℂ} (hψ : Normed ψ) :
    ∃ z, Normed z ∧ star ψ ⬝ᵥ z = 0 := by
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  obtain ⟨V, hV⟩ := exists_rot (normed_single i₀) hψ
  refine ⟨rot V (Pi.single i₁ 1), normed_rot (normed_single i₁) V, ?_⟩
  rw [← hV, rot_dotProduct]
  simp [hi]

/-- A unit vector is a multiple of `ψ` plus a multiple of a unit vector orthogonal to `ψ`. -/
theorem exists_split (hD : 2 ≤ Fintype.card n) {ψ φ : n → ℂ} (hψ : Normed ψ) (hφ : Normed φ) :
    ∃ (z : n → ℂ) (b : ℂ), Normed z ∧ star ψ ⬝ᵥ z = 0 ∧ φ = (star ψ ⬝ᵥ φ) • ψ + b • z ∧
      ‖b‖ ^ 2 = 1 - ‖star ψ ⬝ᵥ φ‖ ^ 2 := by
  set c := star ψ ⬝ᵥ φ with hc
  set y := φ - c • ψ with hy
  have hψ1 : star ψ ⬝ᵥ ψ = 1 := hψ
  have hφ1 : star φ ⬝ᵥ φ = 1 := hφ
  have hoy : star ψ ⬝ᵥ y = 0 := by
    rw [hy, dotProduct_sub, dotProduct_smul, hψ1, ← hc]; simp
  have hcs : star φ ⬝ᵥ ψ = star c := by
    rw [hc, star_dotProduct]
  have hyy : star y ⬝ᵥ y = ((1 - ‖c‖ ^ 2 : ℝ) : ℂ) := by
    have h1 : star y ⬝ᵥ y = star φ ⬝ᵥ y := by
      have h2 : star y = star φ - star c • star ψ := by rw [hy, star_sub, star_smul]
      rw [h2, sub_dotProduct, smul_dotProduct, hoy, smul_zero, sub_zero]
    rw [h1, hy, dotProduct_sub, dotProduct_smul, hφ1, hcs, smul_eq_mul, Complex.star_def,
      Complex.mul_conj']
    push_cast; rfl
  have hsum : star y ⬝ᵥ y = ((∑ i, ‖y i‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact sum_congr rfl fun i _ => by
      rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']
  have hr : ∑ i, ‖y i‖ ^ 2 = 1 - ‖c‖ ^ 2 := by exact_mod_cast hsum.symm.trans hyy
  have h0 : 0 ≤ 1 - ‖c‖ ^ 2 := by rw [← hr]; positivity
  rcases h0.eq_or_lt with h | h
  · obtain ⟨z, hz, hzo⟩ := exists_orthogonal hD hψ
    refine ⟨z, 0, hz, hzo, ?_, by simpa using h⟩
    have hy0 : y = 0 := by
      funext i
      have := (sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖y i‖)).1 (hr.trans h.symm) i
        (mem_univ i)
      simpa using this
    rw [zero_smul, add_zero]
    exact sub_eq_zero.1 hy0
  · set s := Real.sqrt (1 - ‖c‖ ^ 2) with hs
    have hs0 : 0 < s := Real.sqrt_pos.2 h
    have hs2 : s ^ 2 = 1 - ‖c‖ ^ 2 := Real.sq_sqrt h0
    have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast hs0.ne'
    refine ⟨(s : ℂ)⁻¹ • y, s, ?_, ?_, ?_, ?_⟩
    · rw [normed_iff_sum]
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, norm_inv, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos hs0]
      rw [← mul_sum, hr, ← hs2]
      field_simp
    · rw [dotProduct_smul, hoy, smul_zero]
    · rw [smul_smul, mul_inv_cancel₀ hsc, one_smul, hy]
      abel
    · rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs0, hs2]

theorem continuous_mixed (k j : ℕ) :
    Continuous fun p : (n → ℂ) × (n → ℂ) => mixed k j p.1 p.2 := by
  unfold mixed
  fun_prop

theorem continuous_part {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (j : ℕ) :
    Continuous fun p : (n → ℂ) × (n → ℂ) => part O j p.1 p.2 := by
  have h := continuous_mixed (n := n) k j
  exact Complex.continuous_re.comp
    (h.star.dotProduct (Continuous.matrix_mulVec continuous_const h))

/-- The coefficients of the expansion in the overlap. -/
def coef {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (j : ℕ) (ψ z : n → ℂ) : ℝ :=
  ∫ V, score O (rot V ψ) * part O j (rot V ψ) (rot V z) ∂haarU n

theorem coef_nonneg {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) (j : ℕ)
    (ψ z : n → ℂ) : 0 ≤ coef O j ψ z :=
  integral_nonneg fun _ => mul_nonneg (score_nonneg hO _) (part_nonneg hO _ _ _)

theorem coef_zero {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (ψ z : n → ℂ) :
    coef O 0 ψ z = ∫ V, score O (rot V ψ) * score O (rot V z) ∂haarU n := by
  simp only [coef, part_zero]

theorem continuous_score_rot {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (x : n → ℂ) :
    Continuous fun V : UG n => score O (rot V x) :=
  (continuous_score O).comp (continuous_rot_vec x)

/-- The pair integral expands in the overlap of the two vectors. -/
theorem pair_expansion {k : ℕ} (hD : 2 ≤ Fintype.card n) (O : Matrix (Fin k → n) (Fin k → n) ℂ)
    {ψ z : n → ℂ} (hψ : Normed ψ) (hz : Normed z) (h : star ψ ⬝ᵥ z = 0) (a b : ℂ) :
    ∫ V, score O (rot V ψ) * score O (rot V (a • ψ + b • z)) ∂haarU n =
      ∑ j ∈ range (k + 1), ‖a‖ ^ (2 * j) * ‖b‖ ^ (2 * (k - j)) * coef O j ψ z := by
  obtain ⟨ω, hω⟩ : ∃ ω : ℂ, IsPrimitiveRoot ω (k + 1) :=
    ⟨_, Complex.isPrimitiveRoot_exp (k + 1) (by omega)⟩
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have h1 : ∀ m ∈ range (k + 1),
      ∫ V, score O (rot V ψ) * score O (a • rot V ψ + b • (ω ^ m • rot V z)) ∂haarU n =
      ∫ V, score O (rot V ψ) * score O (rot V (a • ψ + b • z)) ∂haarU n := by
    intro m _
    have hz' : Normed (ω ^ m • z) := by
      rw [normed_iff_sum] at hz ⊢
      simpa [hn] using hz
    have := integral_pair_eq hD hψ hz' (by rw [dotProduct_smul, h, smul_zero]) hψ hz h
      fun u v => score O u * score O (a • u + b • v)
    simpa only [rot_add_smul, rot_smul] using this
  have h2 : (k + 1 : ℝ) * ∫ V, score O (rot V ψ) * score O (rot V (a • ψ + b • z)) ∂haarU n =
      (k + 1 : ℝ) * ∑ j ∈ range (k + 1), ‖a‖ ^ (2 * j) * ‖b‖ ^ (2 * (k - j)) * coef O j ψ z := by
    calc _ = ∑ m ∈ range (k + 1),
          ∫ V, score O (rot V ψ) * score O (a • rot V ψ + b • (ω ^ m • rot V z)) ∂haarU n := by
          rw [sum_congr rfl h1, sum_const, card_range, nsmul_eq_mul]; push_cast; rfl
      _ = ∫ V, score O (rot V ψ) *
          ∑ m ∈ range (k + 1), score O (a • rot V ψ + b • (ω ^ m • rot V z)) ∂haarU n := by
          rw [← integral_finsetSum]
          · simp only [mul_sum]
          · intro m _
            refine integrable_of_continuous ((continuous_score_rot O ψ).mul
              ((continuous_score O).comp ?_))
            have h3 : Continuous fun V : UG n => a • rot V ψ := (continuous_rot_vec ψ).const_smul a
            have h4 : Continuous fun V : UG n => b • (ω ^ m • rot V z) :=
              ((continuous_rot_vec z).const_smul (ω ^ m)).const_smul b
            exact h3.add h4
      _ = ∫ V, ∑ j ∈ range (k + 1), ((k + 1 : ℝ) * (‖a‖ ^ (2 * j) * ‖b‖ ^ (2 * (k - j)))) *
          (score O (rot V ψ) * part O j (rot V ψ) (rot V z)) ∂haarU n := by
          congr 1; funext V
          rw [phase_average O hω, mul_sum, mul_sum]
          exact sum_congr rfl fun j _ => by ring
      _ = _ := by
          rw [integral_finsetSum]
          · rw [mul_sum]
            refine sum_congr rfl fun j _ => ?_
            rw [integral_const_mul, coef]; ring
          · intro j _
            exact integrable_of_continuous (((continuous_score_rot O ψ).mul
              ((continuous_part O j).comp ((continuous_rot_vec ψ).prodMk
                (continuous_rot_vec z)))).const_mul _)
  exact mul_left_cancel₀ (by positivity) h2

end A43.Typical
