import A43.Basic
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FinCases

/-!
# A positive four-copy observable for a subsystem

The unsigned Hermitian Pauli strings form an operator basis. Fourth tensor
powers remove the phases in the multiplication table. Their sum is positive,
and on reduced stabilizer states its expectation is a dimension times purity.
All the matrices below act on the tested subsystem. On the rest, the
observable acts by the identity.
-/
noncomputable section
namespace A43.Four

open Matrix
open scoped Kronecker ComplexOrder

variable {I G J H : Type} [Fintype I] [Fintype G] [Fintype J] [Fintype H]
  [DecidableEq I] [DecidableEq J]

/-- Pauli multiplication modulo fourth roots of unity, with the entrywise
form of completeness. The instances below start at a single qubit. -/
structure Frame (I G : Type) [Fintype I] [Fintype G] [DecidableEq I] where
  P : G → Matrix I I ℂ
  adj : ∀ g, (P g)ᴴ = P g
  shift : ∀ g, ∃ e : G ≃ G, ∀ h, ∃ z : ℂ, z ^ 4 = 1 ∧ P g * P h = z • P (e h)
  complete : ∀ i j k l : I, ∑ g, P g i j * P g k l =
    if i = l ∧ j = k then (Fintype.card I : ℂ) else 0

def pauli : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![1, 0; 0, 1], !![0, 1; 1, 0], !![0, -Complex.I; Complex.I, 0], !![1, 0; 0, -1]]

private def index : Fin 4 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

private def phase : Fin 4 → Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]]

private theorem phase_four (g h : Fin 4) : phase g h ^ 4 = 1 := by
  fin_cases g <;> fin_cases h <;> norm_num [phase] <;> simp [show (-Complex.I) ^ 4 = 1 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, neg_sq, Complex.I_sq]; norm_num]

set_option maxHeartbeats 1200000 in
private theorem pauli_mul (g h : Fin 4) : pauli g * pauli h = phase g h • pauli (index g h) := by
  ext i j
  fin_cases g <;> fin_cases h <;> fin_cases i <;> fin_cases j <;>
    norm_num [pauli, phase, index, Matrix.mul_apply, Fin.sum_univ_two, Complex.I_mul_I,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- The four Hermitian matrices I, X, Y, Z. -/
def qubit : Frame (Fin 2) (Fin 4) where
  P := pauli
  adj := by
    intro g
    ext i j
    fin_cases g <;> fin_cases i <;> fin_cases j <;> norm_num [pauli, Complex.star_def]
  shift := by
    intro g
    have h : Function.Involutive (index g) := by
      intro i
      fin_cases g <;> fin_cases i <;> rfl
    exact ⟨⟨index g, index g, h, h⟩, fun j => ⟨phase g j, phase_four g j, pauli_mul g j⟩⟩
  complete := by
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      norm_num [pauli, Fin.sum_univ_four, Complex.I_mul_I, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail]

/-- Closure gives the frame for any register of qubits. -/
def Frame.tensor (P : Frame I G) (Q : Frame J H) : Frame (I × J) (G × H) where
  P g := P.P g.1 ⊗ₖ Q.P g.2
  adj g := by rw [conjTranspose_kronecker, P.adj, Q.adj]
  shift := by
    rintro ⟨a, b⟩
    obtain ⟨e, he⟩ := P.shift a
    obtain ⟨f, hf⟩ := Q.shift b
    refine ⟨Equiv.prodCongr e f, ?_⟩
    rintro ⟨c, d⟩
    obtain ⟨x, hx, h₁⟩ := he c
    obtain ⟨y, hy, h₂⟩ := hf d
    refine ⟨x * y, by rw [mul_pow, hx, hy, mul_one], ?_⟩
    dsimp
    rw [← mul_kronecker_mul, h₁, h₂, smul_kronecker, kronecker_smul, smul_smul]
    rfl
  complete := by
    rintro ⟨i, i'⟩ ⟨j, j'⟩ ⟨k, k'⟩ ⟨l, l'⟩
    simp only [kronecker_apply, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul]
    simp_rw [mul_mul_mul_comm (P.P _ _ _) (Q.P _ _ _) (P.P _ _ _) (Q.P _ _ _),
      ← Finset.mul_sum, ← Finset.sum_mul, P.complete, Q.complete]
    simp only [Prod.mk.injEq]
    split_ifs <;> first | tauto | ring

abbrev Quad (I : Type) := (I × I) × (I × I)
def fourth (M : Matrix I I ℂ) : Matrix (Quad I) (Quad I) ℂ :=
  (M ⊗ₖ M) ⊗ₖ (M ⊗ₖ M)

omit [DecidableEq I] in
theorem fourth_mul (M N : Matrix I I ℂ) : fourth M * fourth N = fourth (M * N) := by
  simp only [fourth, mul_kronecker_mul]

omit [Fintype I] [DecidableEq I] in
theorem fourth_phase {z : ℂ} (hz : z ^ 4 = 1) (M : Matrix I I ℂ) :
    fourth (z • M) = fourth M := by
  simp only [fourth, smul_kronecker, kronecker_smul, smul_smul]
  rw [show z * z * (z * z) = 1 by convert hz using 1; ring, one_smul]

def Frame.test (P : Frame I G) := ∑ g, fourth (P.P g)

theorem Frame.square (P : Frame I G) : P.testᴴ * P.test = Fintype.card G • P.test := by
  have hadj : P.testᴴ = P.test := by
    simp only [test, conjTranspose_sum, fourth, conjTranspose_kronecker, P.adj]
  rw [hadj]
  have h (g : G) : fourth (P.P g) * P.test = P.test := by
    obtain ⟨e, he⟩ := P.shift g
    rw [test, Matrix.mul_sum, ← Equiv.sum_comp e (fun i => fourth (P.P i))]
    apply Finset.sum_congr rfl
    intro i _
    obtain ⟨z, hz, hm⟩ := he i
    rw [fourth_mul, hm, fourth_phase hz]
  calc
    _ = ∑ g, fourth (P.P g) * P.test := Matrix.sum_mul _ _ _
    _ = _ := by simp only [h, Finset.sum_const, Finset.card_univ]

theorem Frame.positive [Nonempty G] (P : Frame I G) : P.test.PosSemidef := by
  have h := (posSemidef_conjTranspose_mul_self P.test).smul
    (show 0 ≤ (Fintype.card G : ℝ)⁻¹ by positivity)
  rw [P.square, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (by positivity), one_smul] at h
  exact h

theorem Frame.expand (P : Frame I G) (M : Matrix I I ℂ) :
    ∑ g, (P.P g * M).trace • P.P g = (Fintype.card I : ℂ) • M := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, trace, diag_apply,
    Matrix.mul_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ (α := G)) (t := Finset.univ (α := I)),
    mul_right_comm (P.P _ _ _) (M _ _) (P.P _ _ _), ← Finset.sum_mul, P.complete]
  simp [ite_mul, ite_and, Finset.sum_ite_irrel]

/-- Reduced stabilizer states have only zero, one and minus one as Pauli means. -/
def Frame.Discrete (P : Frame I G) (M : Matrix I I ℂ) : Prop :=
  ∀ g, (P.P g * M).trace ∈ ({0, 1, -1} : Set ℂ)

theorem Frame.readout (P : Frame I G) (M : Matrix I I ℂ) (h : P.Discrete M) :
    (P.test * fourth M).trace = Fintype.card I * (M * M).trace := by
  have he := congrArg (fun A => (A * M).trace) (P.expand M)
  simp only [Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul] at he
  rw [test, Matrix.sum_mul, trace_sum]
  apply Eq.trans _ he
  apply Finset.sum_congr rfl
  intro g _
  rw [fourth_mul, fourth, trace_kronecker, trace_kronecker]
  have hv := h g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with h | h | h <;> rw [h] <;> norm_num

end A43.Four
