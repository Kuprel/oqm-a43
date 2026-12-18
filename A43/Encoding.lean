import A43.Benchmark

/-!
# Encoding a logical two-design and evaluating products

The two-copy formula passes through any code isometry. We do not even
need the isometry hypothesis for this algebraic identity.
-/
noncomputable section
namespace A43.Four

open Matrix
open scoped Kronecker

variable {I J K X : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype X]

omit [Fintype J] in
/-- Apply the two copies of the code matrix on the left. -/
private theorem second_left {D : ℕ} {ρ : Matrix I I ℂ} {p : X → ℝ}
    {σ : X → Matrix I I ℂ} (h : Second D ρ p σ) (V : Matrix J I ℂ) (u v : J) (j l : I) :
    ∑ x, (p x : ℂ) * ((V * σ x) u j * (V * σ x) v l) =
      (D / (D + 1 : ℂ)) * ((V * ρ) u j * (V * ρ) v l + (V * ρ) u l * (V * ρ) v j) := by
  simp only [Matrix.mul_apply, Finset.sum_mul_sum]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (V u i * V v k) * ∑ x, (p x : ℂ) * (σ x i j * σ x k l) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [h i j k l]; ring

omit [Fintype J] in
/-- In particular the identity for a maximally mixed logical input
gives the identity on a normalised stabilizer code projector. -/
theorem Second.encode {D : ℕ} {ρ : Matrix I I ℂ} {p : X → ℝ}
    {σ : X → Matrix I I ℂ} (h : Second D ρ p σ) (V : Matrix J I ℂ) :
    Second D (V * ρ * Vᴴ) p (fun x => V * σ x * Vᴴ) := by
  intro u j v l
  have hp (M : Matrix I I ℂ) (a b : J) :
      (V * M * Vᴴ) a b = ∑ i, (V * M) a i * Vᴴ i b := Matrix.mul_apply
  simp only [hp, Finset.sum_mul_sum]
  conv_rhs =>
    arg 2
    arg 2
    rw [Finset.sum_comm]
  simp only [← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro k _
  calc
    _ = (Vᴴ i j * Vᴴ k l) * ∑ x, (p x : ℂ) * ((V * σ x) u i * (V * σ x) v k) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    _ = _ := by rw [second_left h V u v i k]; ring

theorem purity_tensor (A : Matrix I I ℂ) (B : Matrix J J ℂ) :
    purity (A ⊗ₖ B) = purity A * purity B := by
  rw [purity, ← mul_kronecker_mul, trace_kronecker]
  rfl

theorem purity_encode [DecidableEq I] (M : Matrix I I ℂ) (V : Matrix J I ℂ)
    (hV : Vᴴ * V = 1) : purity (V * M * Vᴴ) = purity M := by
  unfold purity
  calc
    _ = (V * (M * (Vᴴ * V) * M) * Vᴴ).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hV, Matrix.mul_one, trace_mul_cycle, hV, Matrix.one_mul]

theorem constant_score {G : Type} [Fintype G] [Nonempty I] [DecidableEq I]
    (P : Frame I G) (p : X → ℝ) (σ : X → Matrix (I × J) (I × J) ℂ) {t : ℂ}
    (hp : ∑ x, p x = 1) (hs : ∀ x, P.Discrete (left (σ x)))
    (ht : ∀ x, purity (left (σ x)) = t) : score P p σ = t := by
  rw [score_eq P p σ hs]
  simp_rw [ht]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, hp, Complex.ofReal_one, one_mul]

end A43.Four
