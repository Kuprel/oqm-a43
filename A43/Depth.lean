import A43.Paths
import A43.MovingGrid

/-!
# A depth lower bound for every successful branch on the comb

Take the rectangle of width 2m−1 covering the teeth and include the last
bottom site. Its exterior neighbors belong to the measured region B.
An outcome meeting a fixed positive entropy density therefore requires
depth strictly greater than 1 + c m / 2, even if the depth may grow.
-/

noncomputable section
namespace A43.Comb
open Circuit (Layer Word evolve vacuum)

abbrev Gates (m : ℕ) := List (Layer (L m))

/-- Fix the B bits of x. Its A and C bits are ignored. -/
def M {m : ℕ} (ls : Gates m) (x : Word (Point m)) :=
  Circuit.branch (A m) (C m) (evolve ls vacuum) x

def inner (m : ℕ) : Finset (Point m) :=
  (R m).filter fun u => u.1.val + 1 < 2 * m ∨ u.2.val = 0

def outer (m : ℕ) : Finset (Point m) :=
  Finset.univ.filter fun u =>
    u ∈ R m ∨ (u.2.val = 2 * m ∧ u.1.val + 1 < 2 * m) ∨
      (u.1.val = 2 * m ∧ u.2.val = 0)

variable {m : ℕ}

theorem inner_subset (m : ℕ) : inner m ⊆ outer m :=
  fun _ hu => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl (Finset.mem_filter.mp hu).1⟩

theorem A_inner (m : ℕ) : A m ⊆ inner m := by
  intro u hu
  simp only [inner, Finset.mem_filter, mem_R]
  rw [mem_A] at hu
  omega

theorem C_outer (hm : 3 ≤ m) : Disjoint (C m) (outer m) := by
  apply Finset.disjoint_left.mpr
  intro u hc ho
  have := gap hm
  rw [mem_C] at hc
  simp only [outer, Finset.mem_filter, mem_R] at ho
  omega

theorem inner_neighbors (u : Point m) (hu : u ∈ inner m) (v : Point m)
    (hd : gridDist u v = 1) : v ∈ outer m := by
  simp only [inner, outer, Finset.mem_filter, Finset.mem_univ, true_and, mem_R] at hu ⊢
  unfold gridDist at hd
  omega

theorem separator_measured (hm : 3 ≤ m) : outer m \ inner m ⊆ B m := by
  intro v hv
  obtain ⟨ho,hn⟩ := Finset.mem_sdiff.mp hv
  have hc : v ∉ C m := fun h => Finset.disjoint_left.mp (C_outer hm) h ho
  exact mem_B.mpr ⟨fun h => hn (A_inner m h), lt_of_not_ge (mt mem_C.mpr hc)⟩

/-- Encode the horizontal run by its x coordinate and the remaining
sites by their y coordinates shifted by 2m−1. -/
theorem separator_card (hm : 3 ≤ m) : (outer m \ inner m).card = 4 * m - 1 := by
  have side (u : ↥(outer m \ inner m)) :
      (u.val.2.val = 2 * m ∧ u.val.1.val + 1 < 2 * m) ∨
      (u.val.1.val + 1 = 2 * m ∧ 0 < u.val.2.val ∧ u.val.2.val < 2 * m) ∨
      (u.val.1.val = 2 * m ∧ u.val.2.val = 0 ∧ 0 < m) := by
    obtain ⟨ho, hn⟩ := Finset.mem_sdiff.mp u.property
    simp only [outer, inner, Finset.mem_filter, Finset.mem_univ, true_and, mem_R] at ho hn
    omega
  let f : ↥(outer m \ inner m) → Fin (4 * m - 1) := fun p =>
    ⟨if p.val.2.val = 2 * m then p.val.1.val else 2 * m - 1 + p.val.2.val,
      by have := side p; split <;> omega⟩
  have inj : Function.Injective f := by
    intro p q he
    have hp := side p
    have hq := side q
    apply Subtype.ext
    have hv := congrArg Fin.val he
    simp only [f] at hv
    split_ifs at hv <;> exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have surj : Function.Surjective f := by
    have hl : 2 * m < L m := (gap hm).trans_le (by unfold L; omega)
    intro i
    rcases lt_trichotomy i.val (2 * m - 1) with hi | hi | hi
    · let p : Point m := (⟨i.val, by omega⟩, ⟨2*m, hl⟩)
      have hp : p ∈ outer m \ inner m := by
        simp only [outer, inner, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, mem_R, true_and, p]
        omega
      exact ⟨⟨p,hp⟩, Fin.ext (by simp [f,p])⟩
    · let p : Point m := (⟨2*m, hl⟩, ⟨0, by omega⟩)
      have hp : p ∈ outer m \ inner m := by
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩, fun hi => ?_⟩
        exact (lt_irrefl (2 * m)) (mem_R.mp (Finset.mem_filter.mp hi).1).1
      refine ⟨⟨p,hp⟩, Fin.ext ?_⟩
      simp only [f,p]
      split <;> omega
    · let p : Point m :=
        (⟨2*m-1, by omega⟩, ⟨i.val-(2*m-1), by omega⟩)
      have hp : p ∈ outer m \ inner m := by
        simp only [outer, inner, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, mem_R, true_and, p]
        omega
      refine ⟨⟨p,hp⟩, Fin.ext ?_⟩
      simp only [f,p]
      split <;> omega
  simpa only [Fintype.card_coe, Fintype.card_fin] using
    Fintype.card_congr (Equiv.ofBijective f ⟨inj,surj⟩)

/-- The first layer is free. The natural subtraction includes depth zero. -/
theorem moving_bound (hm : 3 ≤ m) (ls : Gates m) (x : Word (Point m))
    (hw : 0 < weight (M ls x)) :
    minEntropy (background (M ls x)) ≤ ↑((ls.length - 1) * (4 * m - 1)) := by
  rw [← separator_card hm]
  exact Circuit.entropy_grid_separator (inner_subset m) inner_neighbors
    (A_inner m) (C_outer hm) ls x hw

/-- A finite-size estimate normalized by the actual boundary of A. -/
theorem normalized_bound (hm : 3 ≤ m) (ls : Gates m) (x : Word (Point m))
    (hw : 0 < weight (M ls x)) :
    minEntropy (background (M ls x)) / (boundary (A m)).card ≤
      2 * (↑(ls.length - 1) : ℝ) / m := by
  have h := moving_bound hm ls x hw
  rw [boundary_A, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
  rw [Nat.cast_mul] at h
  have hcard : ((4 * m - 1 : ℕ) : ℝ) ≤ 4 * (m : ℝ) := by
    exact_mod_cast Nat.sub_le (4 * m) 1
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply le_trans (mul_le_mul_of_nonneg_right (h.trans
    (mul_le_mul_of_nonneg_left hcard (by positivity))) (Nat.cast_nonneg m))
  exact le_of_eq (by ring)

/-- A successful branch must have depth strictly above the linear
threshold, including when the depth depends on m. -/
theorem depth_lower (hm : 3 ≤ m) {c : ℝ} (hc : 0 < c)
    (ls : Gates m) (x : Word (Point m)) (hw : 0 < weight (M ls x))
    (hs : c * (boundary (A m)).card ≤ minEntropy (background (M ls x))) :
    1 + c * m / 2 < ls.length := by
  have hi := hs.trans (moving_bound hm ls x hw)
  rw [boundary_A, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 4 * m)] at hi
  push_cast at hi
  have hpos : 0 < c * (2 * (m : ℝ) ^ 2) := by positivity
  have hd : 1 < ls.length := by
    by_contra! h
    rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_mul] at hi
    exact hpos.not_ge hi
  rw [Nat.cast_sub hd.le, Nat.cast_one] at hi
  have hd' : (1 : ℝ) < ls.length := by exact_mod_cast hd
  apply lt_of_mul_lt_mul_right _ (by positivity : (0 : ℝ) ≤ m)
  nlinarith

end A43.Comb
