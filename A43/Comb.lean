import A43.Grid

/-!
# A comb and a strip with equal interfaces

Coordinates are zero based. A fills the bottom row and the even columns of
the corner box R. C is the top half of the grid. We count internal boundary
sites, and count the B–C interface separately on each of its two sides.
-/
namespace A43.Comb

def L (m : ℕ) := 2 * m ^ 2
abbrev Point (m : ℕ) := Site (L m)
def R (m : ℕ) := square (L m) 0 (2 * m)
def A (m : ℕ) := (R m).filter fun p => p.2.val = 0 ∨ p.1.val % 2 = 0
def C (m : ℕ) := Finset.univ.filter fun p : Point m => m ^ 2 ≤ p.2.val
def B (m : ℕ) := Finset.univ \ (A m ∪ C m)

/-- Sites on the P side of the P–Q interface. -/
def face {l} (P Q : Finset (Site l)) :=
  P.filter fun p => ∃ q ∈ Q, gridDist p q = 1

variable {m : ℕ}

theorem gap (hm : 3 ≤ m) : 2 * m < m ^ 2 := by nlinarith

theorem mem_R {p : Point m} : p ∈ R m ↔ p.1.val < 2 * m ∧ p.2.val < 2 * m := by
  simp [R, square]

theorem mem_A {p : Point m} : p ∈ A m ↔
    (p.1.val < 2 * m ∧ p.2.val < 2 * m) ∧ (p.2.val = 0 ∨ p.1.val % 2 = 0) := by
  simp only [A, Finset.mem_filter, mem_R]

theorem mem_C {p : Point m} : p ∈ C m ↔ m ^ 2 ≤ p.2.val := by simp [C]

theorem mem_B {p : Point m} : p ∈ B m ↔ p ∉ A m ∧ p.2.val < m ^ 2 := by
  simp [B, mem_C]

theorem A_subset (m : ℕ) : A m ⊆ R m := Finset.filter_subset _ _

theorem C_disjoint (hm : 3 ≤ m) : Disjoint (C m) (R m) := by
  apply Finset.disjoint_left.mpr
  intro p hc hr
  exact (gap hm).not_ge ((mem_C.mp hc).trans (mem_R.mp hr).2.le)

theorem partition (hm : 3 ≤ m) :
    Disjoint (A m) (B m) ∧ Disjoint (B m) (C m) ∧ Disjoint (A m) (C m) ∧
    A m ∪ B m ∪ C m = Finset.univ := by
  refine ⟨?_, ?_, (C_disjoint hm).symm.mono_left (A_subset m), ?_⟩
  · exact Finset.disjoint_left.mpr fun _ ha hb => (mem_B.mp hb).1 ha
  · exact Finset.disjoint_left.mpr fun _ hb hc => (mem_B.mp hb).2.not_ge (mem_C.mp hc)
  · ext
    simp only [B, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ]
    tauto

theorem pred_sq (hp : 0 < m) : (m - 1) ^ 2 + 2 * m = m ^ 2 + 1 := by
  cases m with
  | zero => omega
  | succ k => rw [Nat.succ_sub_one]; ring

theorem separated {u v : Point m} (hu : u ∈ A m) (hv : v ∈ C m) :
    (m - 1) ^ 2 ≤ gridDist u v := by
  have hy := (mem_A.mp hu).1.2
  have hz := mem_C.mp hv
  have he := pred_sq (m := m) (by omega)
  unfold gridDist
  omega

/-- C contains the full upper-right square of side m². -/
theorem square_in_C (m : ℕ) :
    m ^ 2 + m ^ 2 = L m ∧ square (L m) (m ^ 2) (m ^ 2) ⊆ C m := by
  refine ⟨by unfold L; omega, fun p hp => mem_C.mpr ?_⟩
  exact (Finset.mem_filter.mp hp).2.2.2.1

/-- A boundary tooth site has positive height and even x. A boundary
site on the spine has height zero and odd x. -/
theorem boundary_A_iff {p : Point m} :
    p ∈ boundary (A m) ↔
    p.1.val < 2 * m ∧ p.2.val < 2 * m ∧ p.1.val % 2 = (if p.2.val = 0 then 1 else 0) := by
  rw [boundary, Finset.mem_filter, mem_A]
  constructor
  · rintro ⟨⟨⟨hx, hy⟩, ha⟩, v, hv, he⟩
    rw [mem_A] at hv
    unfold gridDist at he
    refine ⟨hx, hy, ?_⟩
    split <;> omega
  · rintro ⟨hx, hy, hpar⟩
    have hl : 2 * m ≤ L m := by unfold L; nlinarith
    split at hpar
    · rename_i hz
      refine ⟨⟨⟨hx, hy⟩, Or.inl hz⟩, (p.1, ⟨1, by omega⟩), ?_, ?_⟩
      · rw [mem_A]
        dsimp
        omega
      · dsimp [gridDist]
        omega
    · rename_i hz
      refine ⟨⟨⟨hx, hy⟩, Or.inr hpar⟩, (⟨p.1.val + 1, by omega⟩, p.2), ?_, ?_⟩
      · rw [mem_A]
        dsimp
        omega
      · dsimp [gridDist]
        omega

theorem boundary_A (m : ℕ) : (boundary (A m)).card = 2 * m ^ 2 := by
  have hl : 2 * m ≤ L m := by unfold L; nlinarith
  let f : Fin m × Fin (2 * m) → Point m := fun p =>
    (⟨2 * p.1.val + (if p.2.val = 0 then 1 else 0), by split <;> omega⟩,
      ⟨p.2.val, by omega⟩)
  have h : (Finset.univ : Finset (Fin m × Fin (2 * m))).card = (boundary (A m)).card := by
    apply Finset.card_bij (fun p _ => f p)
    · intro p _
      rw [boundary_A_iff]
      dsimp [f]
      split <;> omega
    · intro p _ q _ he
      have hx := congrArg (fun v => v.1.val) he
      have hy := congrArg (fun v => v.2.val) he
      dsimp [f] at hx hy
      rw [hy] at hx
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext hy)
    · intro u hu
      obtain ⟨hx, hy, hpar⟩ := boundary_A_iff.mp hu
      refine ⟨(⟨u.1.val / 2, by omega⟩, ⟨u.2.val, hy⟩), Finset.mem_univ _, ?_⟩
      refine Prod.ext ?_ rfl
      apply Fin.ext
      dsimp [f]
      omega
  rw [← h, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  ring

/-- Any full row of the grid has exactly L sites. -/
private theorem full_row_card (s : Finset (Point m)) (y : ℕ) (hy : y < L m)
    (h : ∀ p, p ∈ s ↔ p.2.val = y) : s.card = L m := by
  rw [← Fintype.card_fin (L m), ← Finset.card_univ]
  symm
  apply Finset.card_bij (fun i _ => (i, ⟨y, hy⟩))
  · intro i _
    exact (h _).mpr rfl
  · intro i _ j _ he
    exact congrArg Prod.fst he
  · intro p hp
    exact ⟨p.1, Finset.mem_univ _, Prod.ext rfl (Fin.ext ((h p).mp hp).symm)⟩

theorem face_C (hm : 3 ≤ m) (p : Point m) :
    p ∈ face (C m) (B m) ↔ p.2.val = m ^ 2 := by
  rw [face, Finset.mem_filter, mem_C]
  constructor
  · rintro ⟨hy, v, hv, hd⟩
    have := (mem_B.mp hv).2
    unfold gridDist at hd
    omega
  · intro he
    have hg := gap hm
    refine ⟨he.ge, (p.1, ⟨m ^ 2 - 1, by unfold L; omega⟩), ?_, ?_⟩
    · rw [mem_B, mem_A]
      dsimp
      omega
    · dsimp [gridDist]
      omega

theorem face_B (hm : 3 ≤ m) (p : Point m) :
    p ∈ face (B m) (C m) ↔ p.2.val = m ^ 2 - 1 := by
  have hg := gap hm
  rw [face, Finset.mem_filter, mem_B]
  constructor
  · rintro ⟨⟨_, hy⟩, v, hv, hd⟩
    have := mem_C.mp hv
    unfold gridDist at hd
    omega
  · intro he
    refine ⟨⟨?_, by omega⟩, (p.1, ⟨m ^ 2, by unfold L; omega⟩), mem_C.mpr le_rfl, ?_⟩
    · rw [mem_A]
      omega
    · dsimp [gridDist]
      omega

theorem boundary_C_eq (hm : 3 ≤ m) : boundary (C m) = face (C m) (B m) := by
  ext p
  rw [face_C hm, boundary, Finset.mem_filter, mem_C]
  constructor
  · rintro ⟨hy, v, hv, hd⟩
    rw [mem_C] at hv
    unfold gridDist at hd
    omega
  · intro he
    have hg := gap hm
    refine ⟨he.ge, (p.1, ⟨m ^ 2 - 1, by unfold L; omega⟩), ?_, ?_⟩
    · rw [mem_C]
      dsimp
      omega
    · dsimp [gridDist]
      omega

theorem interfaces (hm : 3 ≤ m) :
    (boundary (A m)).card = L m ∧ (boundary (C m)).card = L m ∧
    (face (C m) (B m)).card = L m ∧ (face (B m) (C m)).card = L m := by
  have hg := gap hm
  have hc := full_row_card _ _ (by unfold L; omega) (face_C hm)
  rw [boundary_C_eq hm]
  exact ⟨boundary_A m, hc, hc, full_row_card _ _ (by unfold L; omega) (face_B hm)⟩

/-- The top and right sides of R cover its internal boundary. -/
theorem boundary_R (m : ℕ) : (boundary (R m)).card ≤ 4 * m := by
  have h : (boundary (R m)).card ≤
      (Finset.univ : Finset (Bool × Fin (2 * m))).card := by
    let f : ↥(boundary (R m)) → Bool × Fin (2 * m) := fun p =>
      if p.val.1.val + 1 = 2 * m then
        (true, ⟨p.val.2.val, (mem_R.mp (Finset.mem_filter.mp p.property).1).2⟩)
      else
        (false, ⟨p.val.1.val, (mem_R.mp (Finset.mem_filter.mp p.property).1).1⟩)
    have hside (p : ↥(boundary (R m))) : p.val.1.val + 1 = 2 * m ∨ p.val.2.val + 1 = 2 * m := by
      obtain ⟨hp, v, hv, hd⟩ := Finset.mem_filter.mp p.property
      rw [mem_R] at hp hv
      unfold gridDist at hd
      omega
    have hinj : Function.Injective f := by
      intro p q he
      have hp := hside p
      have hq := hside q
      apply Subtype.ext
      unfold f at he
      split_ifs at he <;> simp only [Prod.mk.injEq, Fin.mk.injEq, Bool.false_eq_true,
        Bool.true_eq_false, false_and, true_and] at he <;>
        first | contradiction | exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    simpa using Fintype.card_le_of_injective f hinj
  simpa [mul_assoc, ← mul_assoc] using h

/-- The length in (5), computed from all the pairs and the side of the
inscribed square. -/
def scale (m : ℕ) : ℕ :=
  let ds := ((A m) ×ˢ (C m)).image fun p => gridDist p.1 p.2
  (insert (m ^ 2) ds).min' (by simp)

theorem scale_eq (hm : 3 ≤ m) : scale m = (m - 1) ^ 2 := by
  have hg := gap hm
  unfold scale
  dsimp only
  apply le_antisymm
  · apply Finset.min'_le
    apply Finset.mem_insert_of_mem
    let z : Fin (L m) := ⟨0, by unfold L; omega⟩
    let u : Point m := (z, ⟨2 * m - 1, by unfold L; omega⟩)
    let v : Point m := (z, ⟨m ^ 2, by unfold L; omega⟩)
    refine Finset.mem_image.mpr ⟨(u, v), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
    · rw [mem_A]
      dsimp [u, z]
      omega
    · exact mem_C.mpr le_rfl
    · have he := pred_sq (m := m) (by omega)
      dsimp [u, v, gridDist]
      omega
  · apply Finset.le_min'
    intro d hd
    rcases Finset.mem_insert.mp hd with rfl | hi
    · exact Nat.pow_le_pow_left (Nat.sub_le ..) _
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := Finset.mem_image.mp hi
    exact separated (Finset.mem_product.mp huv).1 (Finset.mem_product.mp huv).2

theorem nSites (m : ℕ) : Fintype.card (Point m) = 4 * m ^ 4 := by
  unfold Point Site
  rw [Fintype.card_prod, Fintype.card_fin, L]
  ring

end A43.Comb
