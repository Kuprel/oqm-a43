import A43.Clifford.Flat
import A43.Born

/-!
# Moments and the four-copy Pauli test

The `k`-th moment of a state `σ` against an observable `O` on `k` copies is
`tr (O σ^{⊗k})`. The test of a region averages the fourth tensor powers of
the Pauli strings supported there. It is positive semidefinite, and on a
state whose Pauli means are discrete its score is the Pauli purity of the
region.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit
open scoped ComplexOrder

variable {I : Type} [Fintype I] [DecidableEq I]

/-- The `k`-fold tensor power, with `k` copies indexed by tuples. -/
def kpow (k : ℕ) (σ : Matrix I I ℂ) : Matrix (Fin k → I) (Fin k → I) ℂ :=
  Matrix.of fun i j => ∏ c, σ (i c) (j c)

/-- The `k`-th moment of a state against an observable on `k` copies. -/
def moment (k : ℕ) (O : Matrix (Fin k → I) (Fin k → I) ℂ) (σ : Matrix I I ℂ) : ℂ :=
  (O * kpow k σ).trace

theorem kpow_mul (k : ℕ) (σ τ : Matrix I I ℂ) : kpow k σ * kpow k τ = kpow k (σ * τ) := by
  ext i j
  simp only [kpow, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

theorem trace_kpow (k : ℕ) (σ : Matrix I I ℂ) : (kpow k σ).trace = σ.trace ^ k := by
  simp only [Matrix.trace, kpow, Matrix.diag_apply, Matrix.of_apply]
  rw [← Fin.prod_const, Fintype.prod_sum]

theorem kpow_conjTranspose (k : ℕ) (σ : Matrix I I ℂ) : (kpow k σ)ᴴ = kpow k σᴴ := by
  ext i j
  simp only [kpow, conjTranspose_apply, of_apply, star_prod, RCLike.star_def]

theorem kpow_smul (k : ℕ) (c : ℂ) (σ : Matrix I I ℂ) : kpow k (c • σ) = c ^ k • kpow k σ := by
  ext i j
  simp only [kpow, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, of_apply]

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The four-copy test of a region: the average of the fourth tensor powers
of the Pauli strings supported in the region. -/
def test (E : Finset W) : Matrix (Fin 4 → Word W) (Fin 4 → Word W) ℂ :=
  ((2 : ℂ) ^ E.card)⁻¹ • ∑ a ∈ supported E, kpow 4 (pauli a)

private theorem label_add_add (a b : Label W) : a + (a + b) = b := by
  have h : a + a = 0 :=
    Prod.ext (funext fun _ => BooleanRing.add_self _) (funext fun _ => BooleanRing.add_self _)
  rw [← add_assoc, h, zero_add]

private theorem kpow_pauli_mul (a b : Label W) :
    kpow 4 (pauli a) * kpow 4 (pauli b) = kpow 4 (pauli (a + b)) := by
  obtain ⟨c, hc, h⟩ := pauli_mul a b
  rw [kpow_mul, h, kpow_smul, hc, one_smul]

/-- Multiplying the sum by one of its terms permutes the terms. -/
private theorem kpow_pauli_mul_sum (E : Finset W) {a : Label W} (ha : a ∈ supported E) :
    kpow 4 (pauli a) * ∑ b ∈ supported E, kpow 4 (pauli b) =
      ∑ b ∈ supported E, kpow 4 (pauli b) := by
  rw [Matrix.mul_sum]
  simp_rw [kpow_pauli_mul]
  exact Finset.sum_nbij' (a + ·) (a + ·) (fun b hb => add_mem_supported ha hb)
    (fun b hb => add_mem_supported ha hb) (fun b _ => label_add_add a b)
    (fun b _ => label_add_add a b) (fun b _ => rfl)

private theorem sum_kpow_conjTranspose (E : Finset W) :
    (∑ a ∈ supported E, kpow 4 (pauli a))ᴴ = ∑ a ∈ supported E, kpow 4 (pauli a) := by
  rw [conjTranspose_sum]
  simp only [kpow_conjTranspose, pauli_conjTranspose]

private theorem sum_kpow_mul_self (E : Finset W) :
    (∑ a ∈ supported E, kpow 4 (pauli a))ᴴ * (∑ a ∈ supported E, kpow 4 (pauli a)) =
      ((4 : ℝ) ^ E.card) • ∑ a ∈ supported E, kpow 4 (pauli a) := by
  rw [sum_kpow_conjTranspose, Finset.sum_mul,
    Finset.sum_congr rfl fun a ha => kpow_pauli_mul_sum E ha, Finset.sum_const, card_supported,
    ← Nat.cast_smul_eq_nsmul ℝ]
  push_cast
  rfl

private theorem sum_kpow_posSemidef (E : Finset W) :
    (∑ a ∈ supported E, kpow 4 (pauli a)).PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self (∑ a ∈ supported E, kpow 4 (pauli a))).smul
    (show 0 ≤ ((4 : ℝ) ^ E.card)⁻¹ by positivity)
  rwa [sum_kpow_mul_self, smul_smul, inv_mul_cancel₀ (by positivity), one_smul] at h

theorem test_posSemidef (E : Finset W) : (test E).PosSemidef := by
  have h : test E = ((2 : ℝ) ^ E.card)⁻¹ • ∑ a ∈ supported E, kpow 4 (pauli a) := by
    rw [test, ← Complex.coe_smul]
    push_cast
    rfl
  rw [h]
  exact (sum_kpow_posSemidef E).smul (by positivity)

theorem moment_test (E : Finset W) (σ : Matrix (Word W) (Word W) ℂ) :
    moment 4 (test E) σ = ((2 : ℂ) ^ E.card)⁻¹ * ∑ a ∈ supported E, (pauli a * σ).trace ^ 4 := by
  unfold moment test
  rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum, smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [kpow_mul, trace_kpow]

/-- Pauli means of a Hermitian matrix are real. -/
private theorem trace_pauli_mul_re {σ : Matrix (Word W) (Word W) ℂ} (hσ : σ.IsHermitian)
    (a : Label W) : (((pauli a * σ).trace.re : ℝ) : ℂ) = (pauli a * σ).trace := by
  have h : star (pauli a * σ).trace = (pauli a * σ).trace := by
    rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hσ.eq, pauli_conjTranspose,
      Matrix.trace_mul_comm]
  rw [Complex.star_def] at h
  exact Complex.conj_eq_iff_re.mp h

theorem moment_test_im (E : Finset W) {σ : Matrix (Word W) (Word W) ℂ} (hσ : σ.IsHermitian) :
    (moment 4 (test E) σ).im = 0 := by
  have h : ((2 : ℂ) ^ E.card)⁻¹ * ∑ a ∈ supported E, (pauli a * σ).trace ^ 4 =
      ((((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, (pauli a * σ).trace.re ^ 4 : ℝ) : ℂ) := by
    push_cast
    simp only [trace_pauli_mul_re hσ]
  rw [moment_test, h, Complex.ofReal_im]

/-- On a unit-trace state with discrete means the test reads out the purity. -/
theorem moment_test_eq {σ : Matrix (Word W) (Word W) ℂ} (hd : DiscreteM σ) (ht : σ.trace = 1)
    (E : Finset W) : moment 4 (test E) σ = (purM E σ : ℂ) := by
  rw [moment_test, purM, ht]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rcases hd a with h | h | h
  · rw [h]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, norm_zero,
      Complex.ofReal_zero, norm_one, Complex.ofReal_one, one_pow, div_one]
  · rw [h, ht]
    simp only [one_pow, norm_one, Complex.ofReal_one, ne_eq, one_ne_zero, not_false_eq_true,
      div_self]
  · rw [h, ht]
    simp only [norm_neg, norm_one, Complex.ofReal_one, one_pow, ne_eq, one_ne_zero,
      not_false_eq_true, div_self]
    exact Even.neg_one_pow ⟨2, rfl⟩

variable {J : Type} [Fintype J]

/-- The `k`-th moment of the Born-weighted ensemble of the column states. -/
def ensembleMoment (k : ℕ) (O : Matrix (Fin k → I) (Fin k → I) ℂ) (M : Matrix I J ℂ) : ℂ :=
  ∑ j, (Born.prob M j : ℂ) * moment k O (background (Born.column M j))

end A43.Clifford
