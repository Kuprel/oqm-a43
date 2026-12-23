import A43.Entropy.Twist

/-! # Kinds of sites before averaging -/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Circuit Clifford

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A site is kept, measured, measured after a random rotation, or carries the
identity. -/
inductive Kind | keep | meas | mixed | none
  deriving DecidableEq

def fac : Kind → Cell → ℝ
  | .keep, _ => 1 / 2
  | .meas, c => if c.1 = false then 1 else 0
  | .mixed, c => if c = idc then 1 else 1 / 3
  | .none, c => if c = idc then 1 else 0

theorem fac_nonneg (k c) : 0 ≤ fac k c := by
  cases k <;> simp only [fac] <;> (try split_ifs) <;> norm_num

/-- The weight on strings before averaging. -/
def base (k : V → Kind) (y : Label V) : ℝ := ∏ v, fac (k v) (cell y v)

theorem base_nonneg (k : V → Kind) (y) : 0 ≤ base k y := prod_nonneg fun _ _ => fac_nonneg _ _

/-- `c` pairs with the squared means of every wave to at most `K`. -/
def Cap (c : Label V → ℝ) (K : ℝ) : Prop :=
  ∀ ψ : Wave V, ∑ y, c y * sq ψ y ≤ K * (norm2 ψ).re ^ 2

end A43.Entropy
