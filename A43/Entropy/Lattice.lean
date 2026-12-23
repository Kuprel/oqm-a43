import A43.Entropy.Words
import A43.Grid

/-!
# The grid graph and distances from a box

Edges are oriented to the right or upwards, so that each nearest-neighbour pair
occurs once. `rad b v` is the maximum-coordinate distance from the box `b`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

/-- Nearest-neighbour pairs, oriented to the right or upwards. -/
def edges (L : ℕ) : Finset (Site L × Site L) :=
  univ.filter fun e =>
    (e.2.1.val = e.1.1.val + 1 ∧ e.2.2.val = e.1.2.val) ∨
    (e.2.1.val = e.1.1.val ∧ e.2.2.val = e.1.2.val + 1)

/-- A box of sites, given by inclusive coordinate ranges. -/
structure Box where
  x0 : ℕ
  x1 : ℕ
  y0 : ℕ
  y1 : ℕ

/-- Maximum-coordinate distance from a box. -/
def rad {L : ℕ} (b : Box) (v : Site L) : ℕ :=
  max ((b.x0 - v.1.val) + (v.1.val - b.x1)) ((b.y0 - v.2.val) + (v.2.val - b.y1))

/-- Edges with an end within distance `h` of the box. -/
def near (L : ℕ) (b : Box) (h : ℕ) : Finset (Site L × Site L) :=
  (edges L).filter fun e => rad b e.1 ≤ h ∨ rad b e.2 ≤ h

/-- Sites of a box. -/
def Box.sites (b : Box) (L : ℕ) : Finset (Site L) :=
  univ.filter fun v => b.x0 ≤ v.1.val ∧ v.1.val ≤ b.x1 ∧ b.y0 ≤ v.2.val ∧ v.2.val ≤ b.y1

end A43.Entropy
