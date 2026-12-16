import A43.Basic

/-! The explicit family of tripartitions. Coordinates start at zero. -/

namespace A43

abbrev Site (L : ℕ) := Fin L × Fin L

/-- Shortest-path length on the nonperiodic square lattice. -/
def gridDist {L} (u v : Site L) : ℕ :=
  (u.1.val - v.1.val) + (v.1.val - u.1.val) +
  (u.2.val - v.2.val) + (v.2.val - u.2.val)

/-- Sites in R with at least one nearest neighbor outside R. -/
def boundary {L} (R : Finset (Site L)) : Finset (Site L) :=
  R.filter fun u => ∃ v : Site L, v ∉ R ∧ gridDist u v = 1

/-- The square with lower left corner (o,o) and side w, intersected with the grid. -/
def square (L o w : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun u =>
    o ≤ u.1.val ∧ u.1.val < o + w ∧ o ≤ u.2.val ∧ u.2.val < o + w

def side (m : ℕ) := 3 * m ^ 3
def nSites (m : ℕ) := Fintype.card (Site (side m))
def A (m : ℕ) := square (side m) (m ^ 3) (m ^ 3)
def C (m : ℕ) := square (side m) 0 m
def B (m : ℕ) := Finset.univ \ (A m ∪ C m)

theorem nSites_eq (m : ℕ) : nSites m = 9 * m ^ 6 := by
  unfold nSites Site
  rw [Fintype.card_prod, Fintype.card_fin, side]
  ring

theorem mem_A {m} {u : Site (side m)} : u ∈ A m ↔
    m ^ 3 ≤ u.1.val ∧ u.1.val < m ^ 3 + m ^ 3 ∧
    m ^ 3 ≤ u.2.val ∧ u.2.val < m ^ 3 + m ^ 3 := by simp [A, square]

theorem mem_C {m} {u : Site (side m)} : u ∈ C m ↔
    u.1.val < m ∧ u.2.val < m := by simp [C, square]

theorem C_card (m : ℕ) : (C m).card = m ^ 2 := by
  have hm : m ≤ side m := by
    unfold side
    have := Nat.le_self_pow (by decide : 3 ≠ 0) m
    omega
  have h : (Finset.univ : Finset (Site m)).card = (C m).card := by
    apply Finset.card_bij (fun u _ => (u.1.castLE hm, u.2.castLE hm))
    · intro u _
      exact mem_C.mpr ⟨u.1.isLt, u.2.isLt⟩
    · intro u _ v _ h
      exact Prod.ext (Fin.ext (congrArg (fun p => p.1.val) h))
        (Fin.ext (congrArg (fun p => p.2.val) h))
    · intro u hu
      obtain ⟨hx, hy⟩ := mem_C.mp hu
      exact ⟨(⟨_, hx⟩, ⟨_, hy⟩), Finset.mem_univ _, rfl⟩
  rw [← h]
  simp [Site, sq]

theorem separated {m : ℕ} (hm : 2 ≤ m) {u v} (hu : u ∈ A m) (hv : v ∈ C m) :
    m ≤ gridDist u v := by
  have hg : 2 * m ≤ m ^ 3 := by
    calc
      _ ≤ m ^ 2 * m := Nat.mul_le_mul_right m (by nlinarith)
      _ = m ^ 3 := by ring
  have hx := (mem_A.mp hu).1
  have hy := (mem_C.mp hv).1
  unfold gridDist
  omega

theorem partition {m : ℕ} (hm : 2 ≤ m) :
    Disjoint (A m) (B m) ∧ Disjoint (B m) (C m) ∧ Disjoint (A m) (C m) ∧
    A m ∪ B m ∪ C m = Finset.univ := by
  have hac : Disjoint (A m) (C m) := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    have h := separated hm hu hv
    simp [gridDist] at h
    omega
  refine ⟨?_, ?_, hac, ?_⟩
  · exact Finset.disjoint_left.mpr fun _ ha hb =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_left _ ha)
  · exact Finset.disjoint_left.mpr fun _ hb hc =>
      (Finset.mem_sdiff.mp hb).2 (Finset.mem_union_right _ hc)
  · ext
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]
    tauto

/-- The side of C capped by the smallest A-to-C Manhattan distance. -/
def scale (m : ℕ) : ℕ :=
  let distances := ((A m) ×ˢ (C m)).image fun p => gridDist p.1 p.2
  (insert m distances).min' (by simp)

theorem scale_eq {m : ℕ} (hm : 2 ≤ m) : scale m = m := by
  unfold scale
  dsimp only
  apply le_antisymm
  · exact Finset.min'_le _ _ (by simp)
  · apply Finset.le_min'
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hi
    · exact le_rfl
    obtain ⟨⟨u,v⟩, huv, rfl⟩ := Finset.mem_image.mp hi
    exact separated hm (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2

/-- Map each row of A to its leftmost site and exhibit its western neighbor. -/
theorem boundary_lower {m : ℕ} (hm : 2 ≤ m) : m ^ 3 ≤ (boundary (A m)).card := by
  have hp : 0 < m ^ 3 := by positivity
  let f : Fin (m ^ 3) → Site (side m) := fun i =>
    (⟨m ^ 3, by unfold side; omega⟩, ⟨m ^ 3 + i.val, by unfold side; omega⟩)
  have h : (Finset.univ : Finset (Fin (m ^ 3))).card ≤ (boundary (A m)).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      apply Finset.mem_filter.mpr
      refine ⟨mem_A.mpr ?_, ?_⟩
      · dsimp [f]
        omega
      · refine ⟨(⟨m ^ 3 - 1, by unfold side; omega⟩, (f i).2), ?_, ?_⟩
        · intro h
          have hx := (mem_A.mp h).1
          dsimp only at hx
          omega
        · dsimp [gridDist, f]
          omega
    · intro i _ j _ hij
      have h := congrArg (fun p => p.2.val) hij
      dsimp [f] at h
      exact Fin.ext (Nat.add_left_cancel h)
  simpa using h

/-- Check that the three named regions really form a tripartition and that
the specified corner square fits without clipping. -/
def admissible (m : ℕ) : Prop :=
  0 < m ∧ m ≤ side m ∧ C m = square (side m) 0 m ∧
  (A m).Nonempty ∧ (B m).Nonempty ∧ (C m).Nonempty ∧
  Disjoint (A m) (B m) ∧ Disjoint (B m) (C m) ∧ Disjoint (A m) (C m) ∧
  A m ∪ B m ∪ C m = Finset.univ

theorem admissible_of_two_le {m : ℕ} (hm : 2 ≤ m) : admissible m := by
  have hp : 0 < m ^ 3 := by positivity
  have hl : m ≤ side m := by
    have := Nat.le_self_pow (by decide : 3 ≠ 0) m
    unfold side
    omega
  let u : Fin (side m) := ⟨m ^ 3, by unfold side; omega⟩
  let v : Fin (side m) := ⟨0, by omega⟩
  refine ⟨by omega, hl, rfl, ⟨(u,u), ?_⟩, ⟨(v,u), ?_⟩, ⟨(v,v), ?_⟩, partition hm⟩
  · apply mem_A.mpr
    dsimp [u]
    omega
  · refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
    rw [Finset.mem_union, mem_A, mem_C]
    dsimp [u, v]
    have := Nat.le_self_pow (by decide : 3 ≠ 0) m
    omega
  · exact mem_C.mpr ⟨by dsimp [v]; omega, by dsimp [v]; omega⟩

end A43
