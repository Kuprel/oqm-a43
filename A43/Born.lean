import A43.BranchMass
import A43.Cut

/-!
# The conditional Born ensemble

A column corresponds to one readout on C after fixing the readout on B.
The normalized average of the resulting pure states coincides with the
normalized Gram matrix used in the cut proof. Zero columns make no
contribution. No uniformity assumption on the outcomes is involved.
-/

noncomputable section
namespace A43.Born

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J]

def column (M : Matrix I J ℂ) (j : J) : Matrix I Unit ℂ := Matrix.of fun i _ => M i j

def prob (M : Matrix I J ℂ) (j : J) : ℝ := weight (column M j) / weight M

def average (M : Matrix I J ℂ) : Matrix I I ℂ :=
  ∑ j, prob M j • background (column M j)

theorem weight_nonneg (M : Matrix I J ℂ) : 0 ≤ weight M := by
  rw [weight_eq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Fintype J] in
theorem column_weight (M : Matrix I J ℂ) (j : J) :
    weight (column M j) = ∑ i, ‖M i j‖ ^ 2 := by
  simp [weight_eq, column]

theorem total_weight (M : Matrix I J ℂ) : ∑ j, weight (column M j) = weight M := by
  simp only [column_weight]
  rw [weight_eq, Finset.sum_comm]

theorem prob_nonneg (M : Matrix I J ℂ) (j : J) : 0 ≤ prob M j :=
  div_nonneg (weight_nonneg _) (weight_nonneg _)

theorem prob_sum (M : Matrix I J ℂ) (hw : 0 < weight M) : ∑ j, prob M j = 1 := by
  simp only [prob, ← Finset.sum_div, total_weight, div_self hw.ne']

theorem gram (M : Matrix I J ℂ) : weight M • background M = M * Mᴴ := by
  classical
  rcases (weight_nonneg M).eq_or_lt with h | h
  · have he : M * Mᴴ = 0 := norm_le_zero_iff.mp
      ((Tail.psd_norm_le_trace (posSemidef_self_mul_conjTranspose M)).trans h.ge)
    rw [← h, zero_smul, he]
  · rw [background, smul_smul, mul_inv_cancel₀ h.ne', one_smul]

/-- A positive-probability column gives a trace-one positive matrix of
rank at most one. The trace excludes the zero matrix. -/
theorem pure_column (M : Matrix I J ℂ) (j : J) (hp : 0 < prob M j) :
    (background (column M j)).PosSemidef ∧
    (background (column M j)).trace = 1 ∧ (background (column M j)).rank ≤ 1 := by
  have hw : 0 < weight (column M j) :=
    pos_of_mul_pos_left (by simpa only [prob, div_eq_mul_inv] using hp)
      (inv_nonneg.mpr (weight_nonneg M))
  refine ⟨background_psd _, background_trace _ hw, ?_⟩
  rw [background, ← Matrix.smul_mul]
  exact (rank_mul_le_left _ _).trans (by simpa using
    (rank_le_card_width ((weight (column M j))⁻¹ • column M j)))

omit [Fintype I] in
/-- Entrywise form of the partial trace, including any zero columns. -/
theorem gram_columns (M : Matrix I J ℂ) :
    ∑ j, column M j * (column M j)ᴴ = M * Mᴴ := by
  ext i k
  simp [Matrix.sum_apply, Matrix.mul_apply, column]

theorem average_eq (M : Matrix I J ℂ) : average M = background M := by
  calc
    _ = ∑ j, (weight M)⁻¹ • (column M j * (column M j)ᴴ) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [prob, div_eq_mul_inv, mul_comm, mul_smul, gram]
    _ = _ := by rw [← Finset.smul_sum, gram_columns, background]

/-- A unitary on the column subsystem preserves the background and
the probability of the fixed B outcome, even when the ensemble changes. -/
theorem column_unitary [DecidableEq J] (M : Matrix I J ℂ) (U : Matrix J J ℂ)
    (hu : U * Uᴴ = 1) :
    weight (M * U) = weight M ∧ average (M * U) = average M := by
  have h : M * U * (M * U)ᴴ = M * Mᴴ := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U, hu, Matrix.one_mul]
  have hw : weight (M * U) = weight M := by rw [weight, h, weight]
  exact ⟨hw, by rw [average_eq, average_eq, background, hw, h, background]⟩

end A43.Born

namespace A43.Circuit
open Matrix
variable {V : Type} [DecidableEq V] {P B Q : Finset V}

/-- A string on B, extended by zero off B. The branch overwrites those
outside bits with the two matrix indices when the regions partition V. -/
def extend (B : Finset V) (b : ↥B → Bool) : Word V := pin B b (fun _ => false)

/-- Index a full string once by its measured bits, row and column. -/
def readoutEquiv (hp : Disjoint P B) (hq : Disjoint Q B) (hpq : Disjoint P Q)
    [Fintype V] (cov : P ∪ B ∪ Q = Finset.univ) :
    ((↥B → Bool) × (↥P → Bool) × (↥Q → Bool)) ≃ Word V where
  toFun r := pin P r.2.1 (pin Q r.2.2 (extend B r.1))
  invFun w := (fun b => w b, fun i => w i, fun j => w j)
  left_inv := by
    rintro ⟨b,i,j⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext v
      have hn : v.val ∉ P := fun h => Finset.disjoint_left.mp hp h v.property
      have hn' : v.val ∉ Q := fun h => Finset.disjoint_left.mp hq h v.property
      simp [extend, pin, hn, hn', v.property]
    · funext v
      simp [pin, v.property]
    · funext v
      have hn : v.val ∉ P := fun h => Finset.disjoint_left.mp hpq h v.property
      simp [pin, hn, v.property]
  right_inv w := by
    funext v
    have hv : v ∈ P ∪ B ∪ Q := cov.symm ▸ Finset.mem_univ v
    simp only [Finset.mem_union] at hv
    simp only [extend, pin]
    split_ifs <;> first | rfl | tauto

variable [Fintype V]

def mass (ψ : Wave V) : ℝ := ∑ w, ‖ψ w‖ ^ 2

theorem sum_branches (hp : Disjoint P B) (hq : Disjoint Q B) (hpq : Disjoint P Q)
    (cov : P ∪ B ∪ Q = Finset.univ) (ψ : Wave V) :
    ∑ b : ↥B → Bool, weight (branch P Q ψ (extend B b)) = mass ψ := by
  unfold mass
  rw [← Equiv.sum_comp (readoutEquiv hp hq hpq cov)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_prod_type, weight_eq]
  rfl

theorem mass_vacuum : mass (vacuum : Wave V) = 1 := by
  simp [mass, vacuum, apply_ite (fun z : ℂ => ‖z‖ ^ 2)]

end A43.Circuit
