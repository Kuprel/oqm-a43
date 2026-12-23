import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Averages over independent choices

`Ω = O → ι` assigns one of finitely many gates to each operation, uniformly and
independently. Running the operations of a duplicate-free list `os` on an input
that does not depend on them has the same mean as averaging gate by gate.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

/-- Uniform mean over a finite type. -/
def mean {ι : Type} [Fintype ι] (f : ι → ℝ) : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ i, f i

section
variable {ι : Type} [Fintype ι]

theorem mean_mono {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) : mean f ≤ mean g :=
  mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h i) (by positivity)

theorem mean_nonneg {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) : 0 ≤ mean f :=
  mul_nonneg (by positivity) (sum_nonneg fun i _ => h i)

theorem mean_const [Nonempty ι] (c : ℝ) : mean (fun _ : ι => c) = c := by
  simp [mean]

theorem mean_mul_left (c : ℝ) (f : ι → ℝ) : mean (fun i => c * f i) = c * mean f := by
  simp only [mean, ← mul_sum]
  ring

theorem mean_sum {K : Type} (s : Finset K) (f : K → ι → ℝ) :
    mean (fun i => ∑ k ∈ s, f k i) = ∑ k ∈ s, mean (f k) := by
  simp only [mean]
  rw [sum_comm, mul_sum]

theorem mean_add (f g : ι → ℝ) : mean (fun i => f i + g i) = mean f + mean g := by
  simp [mean, sum_add_distrib, mul_add]

/-- The square of a mean is at most the mean of the squares. -/
theorem mean_sq_le [Nonempty ι] (f : ι → ℝ) : mean f ^ 2 ≤ mean fun i => f i ^ 2 := by
  have hc : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1 : ℝ)) f
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one] at h
  simp only [mean, mul_pow]
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)]
  calc _ ≤ (Fintype.card ι : ℝ) * ∑ i, f i ^ 2 := h
    _ = _ := by field_simp

/-- Jensen for the square root. -/
theorem mean_sqrt_le [Nonempty ι] {f : ι → ℝ} (h : ∀ i, 0 ≤ f i) :
    mean (fun i => √(f i)) ≤ √(mean f) := by
  apply Real.le_sqrt_of_sq_le
  refine (mean_sq_le _).trans (le_of_eq ?_)
  exact congrArg mean (funext fun i => Real.sq_sqrt (h i))

end

variable {O ι : Type} [Fintype O] [DecidableEq O] [Fintype ι] [Nonempty ι]

/-- Redrawing one coordinate does not change a uniform mean. -/
theorem mean_update (o : O) (F : ι → (O → ι) → ℝ)
    (hF : ∀ g ω g', F g (Function.update ω o g') = F g ω) :
    mean (fun ω => F (ω o) ω) = mean fun ω => mean fun g => F g ω := by
  classical
  have hc : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have key : ∑ ω : O → ι, ∑ g, F g ω = (Fintype.card ι : ℝ) * ∑ ω, F (ω o) ω := by
    -- the map `(ω, g) ↦ (update ω o g, ω o)` is an involution
    have h2 : ∑ z : (O → ι) × ι, F z.2 z.1 = ∑ z : (O → ι) × ι, F (z.1 o) z.1 := by
      refine sum_bij' (fun z _ => (Function.update z.1 o z.2, z.1 o))
        (fun z _ => (Function.update z.1 o z.2, z.1 o)) ?_ ?_ ?_ ?_ ?_
      · intros; exact mem_univ _
      · intros; exact mem_univ _
      · rintro ⟨ω, g⟩ _
        simp
      · rintro ⟨ω, g⟩ _
        simp
      · rintro ⟨ω, g⟩ _
        simp [hF]
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h2
    rw [h2, mul_sum]
    exact sum_congr rfl fun ω _ => by simp
  simp only [mean, ← mul_sum]
  rw [key]
  field_simp

/-- Average over the gates of a list, gate by gate, starting with the first. -/
def avg {S E : Type} (act : E → ι → S → S) : List E → (S → ℝ) → S → ℝ
  | [], F, φ => F φ
  | e :: l, F, φ => mean fun g => avg act l F (act e g φ)

variable {S E : Type} {act : E → ι → S → S}

theorem avg_mono {l : List E} {F G : S → ℝ} (h : ∀ φ, F φ ≤ G φ) (φ) :
    avg act l F φ ≤ avg act l G φ := by
  induction l generalizing φ with
  | nil => exact h φ
  | cons e l ih => exact mean_mono fun g => ih _

theorem avg_nonneg {l : List E} {F : S → ℝ} (h : ∀ φ, 0 ≤ F φ) (φ) : 0 ≤ avg act l F φ := by
  induction l generalizing φ with
  | nil => exact h φ
  | cons e l ih => exact mean_nonneg fun g => ih _

theorem avg_sum {K : Type} (s : Finset K) (l : List E) (F : K → S → ℝ) (φ) :
    avg act l (fun φ => ∑ k ∈ s, F k φ) φ = ∑ k ∈ s, avg act l (F k) φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons e l ih =>
    simp only [avg, ih]
    rw [mean_sum]

theorem avg_mul_left (l : List E) (c : ℝ) (F : S → ℝ) (φ) :
    avg act l (fun φ => c * F φ) φ = c * avg act l F φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons e l ih =>
    simp only [avg, ih]
    rw [mean_mul_left]

theorem avg_sqrt_le {l : List E} {F : S → ℝ} (h : ∀ φ, 0 ≤ F φ) (φ) :
    avg act l (fun φ => √(F φ)) φ ≤ √(avg act l F φ) := by
  induction l generalizing φ with
  | nil => exact le_rfl
  | cons e l ih =>
    exact (mean_mono fun g => ih _).trans (mean_sqrt_le fun g => avg_nonneg h _)

/-- Independence: the operations of `os` may be averaged one at a time, with the
rest of the assignment held fixed in the input. -/
theorem mean_run (os : List O) (hn : os.Nodup) (edge : O → E) (F : S → ℝ) (Φ : (O → ι) → S)
    (hΦ : ∀ o ∈ os, ∀ ω g, Φ (Function.update ω o g) = Φ ω) :
    mean (fun ω => F (os.foldl (fun φ o => act (edge o) (ω o) φ) (Φ ω))) =
      mean fun ω => avg act (os.map edge) F (Φ ω) := by
  induction os generalizing Φ with
  | nil => rfl
  | cons o os ih =>
    rw [List.nodup_cons] at hn
    have h1 := ih hn.2 (fun ω => act (edge o) (ω o) (Φ ω)) (by
      intro o' ho' ω g
      have hne : o ≠ o' := fun h => hn.1 (h ▸ ho')
      simp only [Function.update_of_ne hne, hΦ o' (List.mem_cons_of_mem _ ho')])
    simp only [List.foldl_cons, List.map_cons]
    rw [h1]
    exact mean_update o (fun g ω => avg act (os.map edge) F (act (edge o) g (Φ ω)))
      fun g ω g' => by rw [hΦ o List.mem_cons_self]

end A43.Entropy
