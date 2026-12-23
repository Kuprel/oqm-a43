import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic

/-!
# Scores of tests on tensor powers of a rotated state

A test is a matrix `O` on `k` copies of a system with basis `n`. Its score on a
vector `x` is `⟨x^⊗k| O |x^⊗k⟩`. An ensemble is a family of unit vectors on a
probability space. All copies are rotated by the same unitary matrix.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The unitary matrices with rows and columns indexed by `n`. -/
abbrev UG (n : Type) [Fintype n] [DecidableEq n] := Matrix.unitaryGroup n ℂ

instance : MeasurableSpace (UG n) := borel _
instance : BorelSpace (UG n) := ⟨rfl⟩

/-- The rotated vector. -/
def rot (V : UG n) (x : n → ℂ) : n → ℂ := (V : Matrix n n ℂ) *ᵥ x

/-- A vector of norm one. -/
def Normed (x : n → ℂ) : Prop := star x ⬝ᵥ x = 1

/-- The tensor power `x^⊗k`. -/
def kvec (k : ℕ) (x : n → ℂ) : (Fin k → n) → ℂ := fun I => ∏ a, x (I a)

/-- The score `⟨x^⊗k| O |x^⊗k⟩`. -/
def score {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (x : n → ℂ) : ℝ :=
  (star (kvec k x) ⬝ᵥ (O *ᵥ kvec k x)).re

/-- The trace of `O` against the projector on the symmetric subspace of `k` copies. -/
def symTr {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) : ℝ :=
  (k.factorial : ℝ)⁻¹ * ∑ π : Equiv.Perm (Fin k), (∑ I, O I (I ∘ π)).re

/-- The dimension of the symmetric subspace of `k` copies of a `D`-dimensional space. -/
def dsym (D k : ℕ) : ℕ := (D + k - 1).choose k

/-- The benchmark: the mean score of a uniformly random unit vector. -/
def bench {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) : ℝ :=
  symTr O / dsym (Fintype.card n) k

/-- An ensemble of unit vectors. -/
structure Ensemble (n : Type) [Fintype n] (Ω : Type) [MeasurableSpace Ω] where
  law : Measure Ω
  prob : IsProbabilityMeasure law
  vec : Ω → n → ℂ
  meas : Measurable vec
  unit : ∀ ω, Normed (vec ω)

attribute [instance] Ensemble.prob

variable {Ω : Type} [MeasurableSpace Ω]

/-- The mean state of an ensemble. -/
def Ensemble.state (E : Ensemble n Ω) : Matrix n n ℂ :=
  Matrix.of fun i j => ∫ ω, E.vec ω i * star (E.vec ω j) ∂E.law

/-- The mean score of an ensemble whose members are all rotated by `V`. -/
def Ensemble.score (E : Ensemble n Ω) {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ)
    (V : UG n) : ℝ := ∫ ω, Typical.score O (rot V (E.vec ω)) ∂E.law

/-- The constant of the pair estimate. -/
def pairConst (k : ℕ) : ℝ := 2 ^ k * (2 * k).factorial

/-- The constant of the variance estimate. -/
def varConst (k : ℕ) : ℝ := 2 * k + pairConst k

end A43.Typical
