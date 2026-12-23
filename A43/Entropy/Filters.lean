import A43.Entropy.Norm
import A43.Entropy.Start

/-!
# Support filters and the triangle inequality

A filter asks that a string has nonidentity support in each of several sets and
none in another set. The norm `N` is subadditive in the filter.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford Circuit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The string is not the identity on `U`. -/
def Hit (U : Finset V) (y : Label V) : Prop := ∃ v ∈ U, cell y v ≠ idc

open Classical in
/-- One if the string meets every set of `Hs` and misses `Ms`, and zero otherwise. -/
def ind (Hs : Finset (Finset V)) (Ms : Finset V) (y : Label V) : ℝ :=
  if (∀ U ∈ Hs, Hit U y) ∧ ∀ v ∈ Ms, cell y v = idc then 1 else 0

theorem ind_nonneg (Hs : Finset (Finset V)) (Ms) (y) : 0 ≤ ind Hs Ms y := by
  unfold ind; split_ifs <;> norm_num
theorem ind_le_one (Hs : Finset (Finset V)) (Ms) (y) : ind Hs Ms y ≤ 1 := by
  unfold ind; split_ifs <;> norm_num
theorem ind_ne_zero {Hs : Finset (Finset V)} {Ms} {y} (h : ind Hs Ms y ≠ 0) :
    (∀ U ∈ Hs, Hit U y) ∧ ∀ v ∈ Ms, cell y v = idc := by
  unfold ind at h
  by_contra h'
  exact h (if_neg h')

theorem suppOnly_ind (Hs : Finset (Finset V)) : SuppOnly (ind Hs ∅) := by
  intro x y h
  have h1 : ∀ U, Hit U x ↔ Hit U y := fun U =>
    ⟨fun ⟨v, hv, hx⟩ => ⟨v, hv, fun hy => hx ((h v).mpr hy)⟩,
      fun ⟨v, hv, hy⟩ => ⟨v, hv, fun hx => hy ((h v).mp hx)⟩⟩
  classical
  unfold ind
  exact if_congr (and_congr (forall₂_congr fun U _ => h1 U) (by simp)) rfl rfl

theorem ind_congr {Hs : Finset (Finset V)} {Ms : Finset V} {x y : Label V}
    (h1 : ∀ U ∈ Hs, ∀ v ∈ U, cell x v = cell y v) (h2 : ∀ v ∈ Ms, cell x v = cell y v) :
    ind Hs Ms x = ind Hs Ms y := by
  have e1 : (∀ U ∈ Hs, Hit U x) ↔ ∀ U ∈ Hs, Hit U y := by
    refine forall₂_congr fun U hU => ?_
    unfold Hit
    refine exists_congr fun v => and_congr_right fun hv => ?_
    rw [h1 U hU v hv]
  have e2 : (∀ v ∈ Ms, cell x v = idc) ↔ ∀ v ∈ Ms, cell y v = idc :=
    forall₂_congr fun v hv => by rw [h2 v hv]
  classical
  unfold ind
  exact if_congr (and_congr e1 e2) rfl rfl

/-! ### The triangle inequality -/

theorem sqrt_sum_le {I K : Type} (s : Finset I) (t : Finset K) (f : I → K → ℝ) :
    √(∑ a ∈ t, (∑ i ∈ s, f i a) ^ 2) ≤ ∑ i ∈ s, √(∑ a ∈ t, f i a ^ 2) := by
  classical
  have h : ∀ g : K → ℝ, √(∑ a ∈ t, g a ^ 2) =
      ‖(WithLp.toLp 2 (fun a : ↥t => g a.1) : EuclideanSpace ℝ ↥t)‖ := by
    intro g
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [← sum_coe_sort t]
    exact sum_congr rfl fun a _ => by simp
  simp only [h]
  refine le_trans (le_of_eq ?_) (norm_sum_le _ _)
  congr 1
  ext a
  simp

theorem N_sum {I : Type} (s : Finset I) (A B : Finset V) (c : I → ℝ) (m : I → Label V → ℝ)
    (ψ : Wave V) : N A B (fun y => ∑ i ∈ s, c i * m i y) ψ ≤ ∑ i ∈ s, |c i| * N A B (m i) ψ := by
  unfold N
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun x _ => ?_
  have h1 : ∀ a, coef B (fun y => ∑ i ∈ s, c i * m i y) ψ x a =
      ∑ i ∈ s, c i * coef B (m i) ψ x a := by
    intro a
    unfold coef
    simp only [mul_sum, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun z _ => by ring
  simp only [h1, ← mul_sum]
  rw [Real.sqrt_mul (by positivity)]
  refine (mul_le_mul_of_nonneg_left (sqrt_sum_le s _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  refine sum_le_sum fun i _ => le_of_eq ?_
  simp only [mul_pow, ← mul_sum]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Real.sqrt_mul (by positivity)]
  ring

theorem N_nonneg (A B : Finset V) (m : Label V → ℝ) (ψ : Wave V) : 0 ≤ N A B m ψ :=
  sum_nonneg fun _ _ => Real.sqrt_nonneg _

end A43.Entropy
