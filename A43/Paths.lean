import A43.Comb

/-! Connectivity certificates for the three regions. -/
namespace A43.Comb

/-- Every site can walk to the same root by unit grid steps inside P. -/
def Connected {l} (P : Finset (Site l)) : Prop :=
  ∃ z ∈ P, ∀ p ∈ P, Relation.ReflTransGen
    (fun u v => u ∈ P ∧ v ∈ P ∧ gridDist u v = 1) p z

private theorem connected_of_descent {l} {P : Finset (Site l)} (z : Site l) (hz : z ∈ P)
    (hstep : ∀ p ∈ P, p ≠ z → ∃ q ∈ P, gridDist p q = 1 ∧ gridDist q z < gridDist p z) :
    Connected P := by
  refine ⟨z, hz, ?_⟩
  intro p hp
  induction p using WellFounded.induction (measure (fun v => gridDist v z)).wf with
  | h p ih =>
    by_cases he : p = z
    · subst p
      exact Relation.ReflTransGen.refl
    obtain ⟨q, hq, hd, hlt⟩ := hstep p hp he
    exact Relation.ReflTransGen.head ⟨hp, hq, hd⟩ (ih q hlt hq)

variable {m : ℕ}

/-- Descend the teeth, then follow the spine to the origin. -/
theorem connected_A (hm : 3 ≤ m) : Connected (A m) := by
  have hg := gap hm
  let a : Fin (L m) := ⟨0, by unfold L; omega⟩
  apply connected_of_descent (a, a)
  · rw [mem_A]
    dsimp [a]
    omega
  intro p hp hne
  rw [mem_A] at hp
  by_cases hy : p.2.val = 0
  · have hx : 0 < p.1.val := by
      by_contra! hn
      exact hne (Prod.ext (Fin.ext (show p.1.val = 0 by omega)) (Fin.ext hy))
    refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_⟩
    rw [mem_A]
    dsimp [gridDist, a]
    omega
  · refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ?_⟩
    rw [mem_A]
    dsimp [gridDist, a]
    omega

/-- Rise through any gap until the last B row, then move left. -/
theorem connected_B (hm : 3 ≤ m) : Connected (B m) := by
  have hg := gap hm
  let z : Point m := (⟨0, by unfold L; omega⟩, ⟨m ^ 2 - 1, by unfold L; omega⟩)
  apply connected_of_descent z
  · rw [mem_B, mem_A]
    dsimp [z]
    omega
  intro p hp hne
  rw [mem_B, mem_A] at hp
  by_cases hy : p.2.val = m ^ 2 - 1
  · have hx : 0 < p.1.val := by
      by_contra! hn
      exact hne (Prod.ext (Fin.ext (show p.1.val = 0 by omega)) (Fin.ext hy))
    refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_⟩
    rw [mem_B, mem_A]
    dsimp [gridDist, z]
    omega
  · refine ⟨(p.1, ⟨p.2.val + 1, by unfold L; omega⟩), ?_⟩
    rw [mem_B, mem_A]
    dsimp [gridDist, z]
    omega

theorem connected_C (hm : 3 ≤ m) : Connected (C m) := by
  have hg := gap hm
  let z : Point m := (⟨0, by unfold L; omega⟩, ⟨m ^ 2, by unfold L; omega⟩)
  apply connected_of_descent z (mem_C.mpr le_rfl)
  intro p hp hne
  rw [mem_C] at hp
  by_cases hy : p.2.val = m ^ 2
  · have hx : 0 < p.1.val := by
      by_contra! hn
      exact hne (Prod.ext (Fin.ext (show p.1.val = 0 by omega)) (Fin.ext hy))
    refine ⟨(⟨p.1.val - 1, by omega⟩, p.2), ?_⟩
    rw [mem_C]
    dsimp [gridDist, z]
    omega
  · refine ⟨(p.1, ⟨p.2.val - 1, by omega⟩), ?_⟩
    rw [mem_C]
    dsimp [gridDist, z]
    omega

end A43.Comb
