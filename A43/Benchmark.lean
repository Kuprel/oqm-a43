import A43.FourCopy

/-!
# Expected subsystem purity on a code

The input is the two-copy formula for a projective 2-design on a support
of dimension D with normalized projector ρ. For the stabilizer Scrooge law
this formula follows from Liu et al., Lemma 2, and the qubit stabilizer
design theorem. The contraction, including both partial traces, is proved here.
-/
noncomputable section
namespace A43.Four

open Matrix

variable {I J G X : Type} [Fintype I] [Fintype J] [Fintype G] [Fintype X]

def left (M : Matrix (I × J) (I × J) ℂ) : Matrix I I ℂ :=
  Matrix.of fun i j => ∑ a, M (i, a) (j, a)

def right (M : Matrix (I × J) (I × J) ℂ) : Matrix J J ℂ :=
  Matrix.of fun a b => ∑ i, M (i, a) (i, b)

def purity (M : Matrix I I ℂ) : ℂ := (M * M).trace

def Second (D : ℕ) (ρ : Matrix I I ℂ) (p : X → ℝ) (σ : X → Matrix I I ℂ) : Prop :=
  ∀ i j k l, ∑ x, (p x : ℂ) * (σ x i j * σ x k l) =
    (D / (D + 1 : ℂ)) * (ρ i j * ρ k l + ρ i l * ρ k j)

theorem purity_left (M : Matrix (I × J) (I × J) ℂ) :
    purity (left M) = ∑ i : I × J, ∑ j : I × J, M i (j.1, i.2) * M j (i.1, j.2) := by
  simp only [purity, left, trace, diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem purity_right (M : Matrix (I × J) (I × J) ℂ) :
    purity (right M) = ∑ i : I × J, ∑ j : I × J, M i (i.1, j.2) * M j (j.1, i.2) := by
  simp only [purity, right, trace, diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Fintype.sum_prod_type, Finset.sum_mul_sum]
  conv_lhs =>
    arg 2
    ext
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm

theorem Second.mean_purity {D : ℕ} {ρ : Matrix (I × J) (I × J) ℂ} {p : X → ℝ}
    {σ : X → Matrix (I × J) (I × J) ℂ} (h : Second D ρ p σ) :
    ∑ x, (p x : ℂ) * purity (left (σ x)) =
      (D / (D + 1 : ℂ)) * (purity (left ρ) + purity (right ρ)) := by
  simp only [purity_left, purity_right, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => h i (j.1, i.2) j (i.1, j.2)

variable [DecidableEq I]

/-- The four-copy score divided by the dimension of the tested subsystem.
The observable on the full state acts trivially on the other subsystem. -/
def score (P : Frame I G) (p : X → ℝ) (σ : X → Matrix (I × J) (I × J) ℂ) : ℂ :=
  (Fintype.card I : ℂ)⁻¹ * ∑ x, (p x : ℂ) * (P.test * fourth (left (σ x))).trace

theorem score_eq [Nonempty I] (P : Frame I G) (p : X → ℝ)
    (σ : X → Matrix (I × J) (I × J) ℂ) (hs : ∀ x, P.Discrete (left (σ x))) :
    score P p σ = ∑ x, (p x : ℂ) * purity (left (σ x)) := by
  rw [score, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [P.readout _ (hs x), purity]
  have : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

theorem benchmark [Nonempty I] (P : Frame I G) {D : ℕ} {ρ : Matrix (I × J) (I × J) ℂ}
    {p : X → ℝ} {σ : X → Matrix (I × J) (I × J) ℂ}
    (hs : ∀ x, P.Discrete (left (σ x))) (h : Second D ρ p σ) :
    score P p σ = (D / (D + 1 : ℂ)) * (purity (left ρ) + purity (right ρ)) := by
  exact (score_eq P p σ hs).trans h.mean_purity

end A43.Four
