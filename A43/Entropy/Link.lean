import A43.Entropy.Norm
import A43.Thick.Comparison

/-!
# From the norm to the min-entropy

For the filter `1` the norm `N` is the sum over outcomes of the Hilbert-Schmidt
norm of the unnormalized reduced state. This norm bounds the operator norm, so
outcomes of small min-entropy carry a total weight controlled by `N`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford
open scoped Matrix.Norms.L2Operator

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Labels of a region are the labels of `V` supported on it. -/
theorem sum_ext (P : Finset V) (f : Label V → ℝ) :
    ∑ b : Label ↥P, f (ext P b) = ∑ a ∈ supported P, f a := by
  refine sum_nbij' (ext P) (fun c => (fun w => c.1 w.1, fun w => c.2 w.1)) ?_ ?_ ?_ ?_ ?_
  · intro b _
    exact mem_supported.mpr fun w hw => by simp [Clifford.ext, hw]
  · exact fun _ _ => mem_univ _
  · intro b _
    exact Prod.ext (funext fun w => by simp [Clifford.ext]) (funext fun w => by simp [Clifford.ext])
  · intro c hc
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · by_cases hP : w ∈ P
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (supported_apply hc hP).1]
    · by_cases hP : w ∈ P
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (supported_apply hc hP).2]
  · exact fun _ _ => rfl

/-- The unfiltered norm is the sum over outcomes of the Hilbert-Schmidt norm of the unnormalized
state on `P`. -/
theorem norm_one {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) :
    N P (P ∪ Q)ᶜ (fun _ => 1) ψ = ∑ x ∈ words (P ∪ Q)ᶜ,
      √(((branch P Q ψ x * (branch P Q ψ x)ᴴ) *
        (branch P Q ψ x * (branch P Q ψ x)ᴴ)ᴴ).trace.re) := by
  unfold N
  refine sum_congr rfl fun x _ => ?_
  congr 1
  have h1 : ∀ b : Label ↥P, (pauli b * (branch P Q ψ x * (branch P Q ψ x)ᴴ)).trace *
      star (pauli b * (branch P Q ψ x * (branch P Q ψ x)ᴴ)).trace =
        (((expect (ext P b) (proj (P ∪ Q)ᶜ x ψ)).re ^ 2 : ℝ) : ℂ) := by
    intro b
    rw [trace_pauli_gram hPQ]
    have h : expect (ext P b) (proj (P ∪ Q)ᶜ x ψ) =
        ((expect (ext P b) (proj (P ∪ Q)ᶜ x ψ)).re : ℂ) := Complex.ext rfl (expect_im _ _)
    rw [h, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_re]
    push_cast
    ring
  have h2 : ((2 : ℂ) ^ P.card)⁻¹ = (((2 : ℝ) ^ P.card)⁻¹ : ℝ) := by push_cast; rfl
  rw [parseval, sum_congr rfl fun b _ => h1 b, Fintype.card_coe, h2, ← Complex.ofReal_sum,
    ← Complex.ofReal_mul, Complex.ofReal_re,
    sum_ext P fun a => (expect a (proj (P ∪ Q)ᶜ x ψ)).re ^ 2]
  congr 1
  refine sum_congr rfl fun a ha => ?_
  have haB : ∀ v ∈ (P ∪ Q)ᶜ, a.1 v = false := fun v hv =>
    (supported_apply ha fun h => mem_compl.mp hv (mem_union_left _ h)).1
  rw [expect_proj haB, coef]
  simp only [one_mul]

/-- The operator norm is at most the Hilbert-Schmidt norm. -/
theorem opNorm_le_sqrt {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J ℂ) : ‖M‖ ≤ √(M * Mᴴ).trace.re := by
  change ‖M‖ ≤ √(weight M)
  rw [l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  change ‖WithLp.toLp 2 (M *ᵥ v.ofLp)‖ ≤ _
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, ← Real.sqrt_mul (Born.weight_nonneg M),
    weight_eq, sum_mul]
  refine Real.sqrt_le_sqrt (sum_le_sum fun i _ => ?_)
  calc ‖∑ j, M i j * v.ofLp j‖ ^ 2 ≤ (∑ j, ‖M i j‖ * ‖v.ofLp j‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        exact sum_congr rfl fun j _ => norm_mul _ _
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

/-- The weight of an outcome of min-entropy below `t`. -/
theorem weight_le_of_entropy {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (M : Matrix I J ℂ) {t : ℝ} (ht : minEntropy (background M) < t) :
    weight M ≤ 2 ^ t * √((M * Mᴴ) * (M * Mᴴ)ᴴ).trace.re := by
  rcases (Born.weight_nonneg M).eq_or_lt with h0 | hw
  · rw [← h0]
    positivity
  have hρ : 0 < ‖background M‖ := by
    refine norm_pos_iff.mpr fun h => ?_
    have := background_trace M hw
    simp [h] at this
  have h1 : (2 : ℝ) ^ (-t) < ‖background M‖ := by
    rw [← Real.lt_logb_iff_rpow_lt (by norm_num) hρ]
    unfold minEntropy at ht
    linarith
  have h2 : weight M * ‖background M‖ = ‖M * Mᴴ‖ := by
    rw [background, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hw.le),
      mul_inv_cancel_left₀ hw.ne']
  have h3 : (2 : ℝ) ^ t * 2 ^ (-t) = 1 := by
    rw [← Real.rpow_add (by norm_num), add_neg_cancel, Real.rpow_zero]
  calc weight M = 2 ^ t * (weight M * 2 ^ (-t)) := by rw [mul_left_comm, h3, mul_one]
    _ ≤ 2 ^ t * ‖M * Mᴴ‖ := by
        rw [← h2]
        gcongr
    _ ≤ _ := by
        gcongr
        exact opNorm_le_sqrt _

/-- Outcomes on a set are the bit strings vanishing off it. -/
theorem sum_extend (E : Finset V) (f : Word V → ℝ) :
    ∑ x : ↥E → Bool, f (extend E x) = ∑ x ∈ words E, f x := by
  refine sum_nbij' (extend E) (fun s w => s w.1) ?_ ?_ ?_ ?_ ?_
  · intro x _
    exact mem_words.mpr fun v hv => by simp [extend, pin, hv]
  · exact fun _ _ => mem_univ _
  · intro x _
    funext w
    simp [extend, pin]
  · intro s hs
    funext v
    by_cases hv : v ∈ E
    · simp [extend, pin, hv]
    · simp [extend, pin, hv, mem_words.mp hs v hv]
  · exact fun _ _ => rfl

open Classical in
/-- Outcomes of small min-entropy have small total weight. -/
theorem low_entropy_le {m : A43.Thick.Shape} (ls : List (Circuit.Layer m.L)) (t : ℝ) :
    (∑ x : ↥(A43.Thick.B m) → Bool,
      if minEntropy (background (A43.Thick.branchOf ls x)) < t then
        weight (A43.Thick.branchOf ls x) else 0) ≤
      2 ^ t * N (A43.Thick.A m) (A43.Thick.B m) (fun _ => 1)
        (Circuit.evolve ls Circuit.vacuum) := by
  have h := norm_one (Thick.disjoint_AC m) (Circuit.evolve ls Circuit.vacuum)
  rw [Thick.compl_AC, ← sum_extend] at h
  rw [h, mul_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with hx
  · have h1 := weight_le_of_entropy (Thick.branchOf ls x) hx
    unfold Thick.branchOf at h1 ⊢
    exact h1
  · positivity

end A43.Entropy
