import A43.Typical.Moments
import Mathlib.Analysis.Matrix.Order

/-!
# Algebra behind the pair estimate

The score of `a x + b z`, averaged over the phase of `b`, is a sum of nonnegative terms, one for
each number of copies that carry `x`. A test may be replaced by its compression to the symmetric
subspace, and the square of a score is a score on twice as many copies.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical
open Finset Matrix MeasureTheory
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]

/-- A positive test has a nonnegative score. -/
theorem score_nonneg {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef)
    (x : n → ℂ) : 0 ≤ score O x :=
  (Complex.le_def.1 (hO.dotProduct_mulVec_nonneg (kvec k x))).1

/-! ### Mixed tensor powers -/

/-- The sum of all products of `k` factors, `j` of them `x` and the others `z`. -/
def mixed (k j : ℕ) (x z : n → ℂ) : (Fin k → n) → ℂ := fun I =>
  ∑ S ∈ powersetCard j univ, (∏ a ∈ S, x (I a)) * ∏ a ∈ univ \ S, z (I a)

theorem mixed_zero (k : ℕ) (x z : n → ℂ) : mixed k 0 x z = kvec k z := by
  funext I
  simp [mixed, kvec]

theorem kvec_add (k : ℕ) (a b : ℂ) (x z : n → ℂ) :
    kvec k (a • x + b • z) = ∑ j ∈ range (k + 1), (a ^ j * b ^ (k - j)) • mixed k j x z := by
  funext I
  simp only [kvec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mixed, prod_add]
  rw [Finset.sum_powerset]
  simp only [card_univ, Fintype.card_fin]
  refine sum_congr rfl fun j _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun S hS => ?_
  have hc := (mem_powersetCard.1 hS).2
  have hc' : (univ \ S).card = k - j := by rw [← compl_eq_univ_sdiff, card_compl, hc]; simp
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, hc, hc']
  ring

/-- The part of the score of `a x + b z` with `j` copies of `x` on both sides. -/
def part {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (j : ℕ) (x z : n → ℂ) : ℝ :=
  (star (mixed k j x z) ⬝ᵥ (O *ᵥ mixed k j x z)).re

theorem part_nonneg {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) (j : ℕ)
    (x z : n → ℂ) : 0 ≤ part O j x z :=
  (Complex.le_def.1 (hO.dotProduct_mulVec_nonneg _)).1

theorem part_zero {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (x z : n → ℂ) :
    part O 0 x z = score O z := by
  rw [part, mixed_zero, score]

/-- Orthogonality of the powers of a root of unity. -/
theorem root_sum {k : ℕ} {ω : ℂ} (hω : IsPrimitiveRoot ω (k + 1)) {i j : ℕ} (hi : i ≤ k)
    (hj : j ≤ k) :
    ∑ m ∈ range (k + 1), star ((ω ^ m) ^ i) * (ω ^ m) ^ j = if i = j then (k + 1 : ℂ) else 0 := by
  have h0 : ω ≠ 0 := hω.ne_zero (by omega)
  have hn : ‖ω‖ = 1 := hω.norm'_eq_one (by omega)
  have hs : star ω = ω⁻¹ := (Complex.inv_eq_conj hn).symm
  have ht : ∀ m, star ((ω ^ m) ^ i) * (ω ^ m) ^ j = ((ω⁻¹) ^ i * ω ^ j) ^ m := by
    intro m
    rw [star_pow, star_pow, hs, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
      mul_comm m i, mul_comm m j]
  simp only [ht]
  split_ifs with h
  · subst h
    rw [← mul_pow, inv_mul_cancel₀ h0]
    simp
  · have h1 : (ω⁻¹) ^ i * ω ^ j ≠ 1 := by
      intro h1
      apply h
      have : ω ^ j = ω ^ i := by
        rw [inv_pow] at h1
        field_simp at h1
        exact h1
      exact (hω.pow_inj (by omega) (by omega) this).symm
    have h2 : ((ω⁻¹) ^ i * ω ^ j) ^ (k + 1) = 1 := by
      rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm i, mul_comm j, pow_mul, pow_mul, hω.pow_eq_one,
        inv_pow, hω.pow_eq_one]
      simp
    rw [geom_sum_eq h1, h2]
    simp

theorem form_sum {N : Type} [Fintype N] (O : Matrix N N ℂ) (s : Finset ℕ) (c : ℕ → ℂ)
    (u : ℕ → N → ℂ) :
    star (∑ i ∈ s, c i • u i) ⬝ᵥ (O *ᵥ ∑ j ∈ s, c j • u j) =
      ∑ i ∈ s, ∑ j ∈ s, star (c i) * c j * (star (u i) ⬝ᵥ (O *ᵥ u j)) := by
  rw [star_sum, sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.mulVec_sum, dotProduct_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mulVec_smul, dotProduct_smul, star_smul, smul_dotProduct]
  simp only [smul_eq_mul]
  ring

/-- Averaged over the phase of `b`, the score of `a x + b z` is a sum of nonnegative parts. -/
theorem phase_average {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {ω : ℂ}
    (hω : IsPrimitiveRoot ω (k + 1)) (a b : ℂ) (x z : n → ℂ) :
    ∑ m ∈ range (k + 1), score O (a • x + b • (ω ^ m • z)) =
      (k + 1) * ∑ j ∈ range (k + 1), ‖a‖ ^ (2 * j) * ‖b‖ ^ (2 * (k - j)) * part O j x z := by
  have key : ∑ m ∈ range (k + 1), star (kvec k (a • x + b • (ω ^ m • z))) ⬝ᵥ
      (O *ᵥ kvec k (a • x + b • (ω ^ m • z))) =
      (k + 1) * ∑ j ∈ range (k + 1), ((‖a‖ ^ (2 * j) * ‖b‖ ^ (2 * (k - j)) : ℝ) : ℂ) *
        (star (mixed k j x z) ⬝ᵥ (O *ᵥ mixed k j x z)) := by
    have h1 : ∀ m, star (kvec k (a • x + b • (ω ^ m • z))) ⬝ᵥ
        (O *ᵥ kvec k (a • x + b • (ω ^ m • z))) =
        ∑ i ∈ range (k + 1), ∑ j ∈ range (k + 1),
          (star (a ^ i * b ^ (k - i)) * (a ^ j * b ^ (k - j)) *
            (star (mixed k i x z) ⬝ᵥ (O *ᵥ mixed k j x z))) *
          (star ((ω ^ m) ^ (k - i)) * (ω ^ m) ^ (k - j)) := by
      intro m
      rw [smul_smul, kvec_add, form_sum]
      refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
      rw [mul_pow, mul_pow]
      simp only [star_mul']
      ring
    simp only [h1]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm]
    have h2 : ∀ j ∈ range (k + 1), ∑ m ∈ range (k + 1),
        (star (a ^ i * b ^ (k - i)) * (a ^ j * b ^ (k - j)) *
            (star (mixed k i x z) ⬝ᵥ (O *ᵥ mixed k j x z))) *
          (star ((ω ^ m) ^ (k - i)) * (ω ^ m) ^ (k - j)) =
        if i = j then (star (a ^ i * b ^ (k - i)) * (a ^ j * b ^ (k - j)) *
            (star (mixed k i x z) ⬝ᵥ (O *ᵥ mixed k j x z))) * (k + 1) else 0 := by
      intro j hj
      rw [mem_range] at hi hj
      rw [← mul_sum, root_sum hω (by omega) (by omega)]
      by_cases h : i = j
      · subst h; simp
      · rw [if_neg h, if_neg (by omega), mul_zero]
    rw [sum_congr rfl h2, sum_ite_eq, if_pos hi]
    have h3 : star (a ^ i * b ^ (k - i)) * (a ^ i * b ^ (k - i)) =
        ((‖a‖ ^ (2 * i) * ‖b‖ ^ (2 * (k - i)) : ℝ) : ℂ) := by
      have := Complex.conj_mul' (a ^ i * b ^ (k - i))
      rw [Complex.star_def, this, norm_mul, norm_pow, norm_pow]
      push_cast
      ring
    rw [h3]
    ring
  have := congrArg Complex.re key
  rw [Complex.re_sum] at this
  simp only [score, part]
  rw [this]
  have hc : (k + 1 : ℂ) = ((k + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul, Complex.re_sum]
  simp only [Complex.re_ofReal_mul]

end A43.Typical
