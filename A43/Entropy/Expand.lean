import A43.Entropy.Selected

/-!
# Expanding the filter of one interface

The minus tiles that are not selected are written as one minus the event that the
tile is empty. The bands around each selected tile are sorted by the first empty
one. Every term is a filter of the form treated in `Term`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford Circuit

variable (t : Tiling) (c : Scale)

/-- The number of active bands before the first empty one is determined. -/
theorem exists_first (M : ℕ) (P : ℕ → Prop) :
    ∃ k, k ≤ M ∧ ((∀ i, 1 ≤ i → i ≤ k → P i) ∧ (k < M → ¬ P (k + 1))) ∧
      ∀ k', k' ≤ M → ((∀ i, 1 ≤ i → i ≤ k' → P i) ∧ (k' < M → ¬ P (k' + 1))) → k' = k := by
  classical
  have hex : ∃ k, k ≤ M ∧ (∀ i, 1 ≤ i → i ≤ k → P i) ∧ (k < M → ¬ P (k + 1)) := by
    by_contra hno
    push Not at hno
    have : ∀ k, k ≤ M → ∀ i, 1 ≤ i → i ≤ k → P i := by
      intro k
      induction k with
      | zero => intro _ i h1 h2; omega
      | succ k ih =>
        intro hk i h1 h2
        rcases Nat.lt_or_ge i (k + 1) with h | h
        · exact ih (by omega) i h1 (by omega)
        · obtain rfl : i = k + 1 := by omega
          exact (hno k (by omega) (ih (by omega))).2
    exact absurd (hno M le_rfl (this M le_rfl)).1 (lt_irrefl M)
  obtain ⟨k, h1, h2, h3⟩ := hex
  refine ⟨k, h1, ⟨h2, h3⟩, fun k' h1' ⟨h2', h3'⟩ => ?_⟩
  rcases lt_trichotomy k' k with h | h | h
  · exact absurd (h2 (k' + 1) (by omega) (by omega)) (h3' (by omega))
  · exact h
  · exact absurd (h2' (k + 1) (by omega) (by omega)) (h3 (by omega))

/-- The possible numbers of active bands. -/
def opts (u : Interface.Pt) : Finset ℕ := if u.2 = t.k + 1 then {0} else range (2 ^ c.q + 1)

theorem opts_le {u : Interface.Pt} {κ : ℕ} (h : κ ∈ opts t c u) : κ ≤ 2 ^ c.q := by
  unfold opts at h
  split_ifs at h
  · rw [mem_singleton.mp h]
    exact Nat.zero_le _
  · exact Nat.lt_succ_iff.mp (mem_range.mp h)

variable {J : Type} [Fintype J] [DecidableEq J]

/-- The empty sites of a term. -/
def goneAll (u : J → Interface.Pt) (F : Finset Interface.Pt) (κ : J → ℕ) : Finset (Site t.L) :=
  F.biUnion (tileSet t) ∪ univ.biUnion fun j => gone t c (u j) (κ j)

/-- The filter with the bands summed over. -/
def Base (u : J → Interface.Pt) (F : Finset Interface.Pt) (y : Label (Site t.L)) : Prop :=
  (∀ j, (u j).2 ≠ t.k + 1 → Hit (tileSet t (u j)) y) ∧ ∀ p ∈ F, ¬ Hit (tileSet t p) y

/-- The condition on the bands of one selected tile. -/
def Good' (u : Interface.Pt) (y : Label (Site t.L)) (k : ℕ) : Prop :=
  u.2 ≠ t.k + 1 → (∀ i, 1 ≤ i → i ≤ k → Hit (band t c u i) y) ∧
    (k < 2 ^ c.q → ¬ Hit (band t c u (k + 1)) y)

theorem not_hit {V : Type} [Fintype V] [DecidableEq V] {U : Finset V} {y : Label V} :
    ¬ Hit U y ↔ ∀ v ∈ U, cell y v = idc := by
  unfold Hit
  push Not
  rfl

theorem term_iff (u : J → Interface.Pt) (F : Finset Interface.Pt) (κ : J → ℕ)
    (y : Label (Site t.L)) :
    ((∀ U ∈ univ.biUnion fun j => hits t c (u j) (κ j), Hit U y) ∧
      ∀ v ∈ goneAll t c u F κ, cell y v = idc) ↔
    Base t u F y ∧ ∀ j, Good' t c (u j) y (κ j) := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨⟨fun j hj => ?_, fun p hp => not_hit.mpr fun v hv => ?_⟩,
      fun j hj => ⟨fun i h3 h4 => ?_, fun h3 => not_hit.mpr fun v hv => ?_⟩⟩
    · exact h1 _ (mem_biUnion.mpr ⟨j, mem_univ j, by
        rw [hits, if_neg hj]
        exact mem_insert_self _ _⟩)
    · exact h2 v (mem_union_left _ (mem_biUnion.mpr ⟨p, hp, hv⟩))
    · exact h1 _ (mem_biUnion.mpr ⟨j, mem_univ j, by
        rw [hits, if_neg hj]
        exact mem_insert_of_mem (mem_image.mpr ⟨i, mem_Icc.mpr ⟨h3, h4⟩, rfl⟩)⟩)
    · exact h2 v (mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, by
        rwa [gone, if_neg hj, if_pos h3]⟩))
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨fun U hU => ?_, fun v hv => ?_⟩
    · obtain ⟨j, -, hj⟩ := mem_biUnion.mp hU
      unfold hits at hj
      split_ifs at hj with hu
      · exact absurd hj (notMem_empty _)
      · rcases mem_insert.mp hj with rfl | hj
        · exact h1 j hu
        · obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
          exact (h3 j hu).1 i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    · rcases mem_union.mp hv with hv | hv
      · obtain ⟨p, hp, hv⟩ := mem_biUnion.mp hv
        exact not_hit.mp (h2 p hp) v hv
      · obtain ⟨j, -, hj⟩ := mem_biUnion.mp hv
        unfold gone at hj
        split_ifs at hj with hu hκ
        · exact absurd hj (notMem_empty _)
        · exact not_hit.mp ((h3 j hu).2 hκ) v hj
        · exact absurd hj (notMem_empty _)

open Classical in
/-- Summing over the first empty bands. -/
theorem sum_bands (u : J → Interface.Pt) (F : Finset Interface.Pt) (y : Label (Site t.L)) :
    ∑ κ ∈ Fintype.piFinset fun j => opts t c (u j),
      ind (univ.biUnion fun j => hits t c (u j) (κ j)) (goneAll t c u F κ) y =
        if Base t u F y then 1 else 0 := by
  have hex : ∀ j, ∃ k ∈ opts t c (u j), Good' t c (u j) y k ∧
      ∀ k' ∈ opts t c (u j), Good' t c (u j) y k' → k' = k := by
    intro j
    by_cases hj : (u j).2 = t.k + 1
    · refine ⟨0, by simp [opts, hj], fun h => absurd hj h, fun k' h _ => ?_⟩
      simpa [opts, hj] using h
    · obtain ⟨k, h1, h2, h3⟩ := exists_first (2 ^ c.q) fun i => Hit (band t c (u j) i) y
      have ho : opts t c (u j) = range (2 ^ c.q + 1) := if_neg hj
      refine ⟨k, ?_, fun _ => h2, fun k' h4 h5 => h3 k' (opts_le t c h4) (h5 hj)⟩
      rw [ho, mem_range]
      omega
  choose κ₀ h1 h2 h3 using hex
  have hind : ∀ κ : J → ℕ, ind (univ.biUnion fun j => hits t c (u j) (κ j)) (goneAll t c u F κ) y =
      if Base t u F y ∧ ∀ j, Good' t c (u j) y (κ j) then 1 else 0 := by
    intro κ
    unfold ind
    exact if_congr (term_iff t c u F κ y) rfl rfl
  rw [sum_eq_single κ₀]
  · rw [hind]
    exact if_congr ⟨fun h => h.1, fun h => ⟨h, h2⟩⟩ rfl rfl
  · intro κ hκ hne
    rw [hind, if_neg]
    rintro ⟨-, h4⟩
    exact hne (funext fun j => h3 j _ (Fintype.mem_piFinset.mp hκ j) (h4 j))
  · exact fun h => absurd (Fintype.mem_piFinset.mpr h1) h

open Classical in
/-- Inclusion and exclusion over the minus tiles in `R`. -/
theorem sum_subsets (u : J → Interface.Pt) (F R : Finset Interface.Pt) (y : Label (Site t.L)) :
    ∑ X ∈ R.powerset, (-1 : ℝ) ^ X.card * (if Base t u (F ∪ X) y then 1 else 0) =
      if Base t u F y ∧ ∀ p ∈ R, Hit (tileSet t p) y then 1 else 0 := by
  have h1 : ∀ X : Finset Interface.Pt, (-1 : ℝ) ^ X.card * (if Base t u (F ∪ X) y then 1 else 0) =
      (if Base t u F y then 1 else 0) *
        ((∏ p ∈ X, -(if Hit (tileSet t p) y then 0 else 1 : ℝ)) * ∏ p ∈ R \ X, (1 : ℝ)) := by
    intro X
    have h2 : ∏ p ∈ X, -(if Hit (tileSet t p) y then 0 else 1 : ℝ) =
        (-1) ^ X.card * if ∀ p ∈ X, ¬ Hit (tileSet t p) y then 1 else 0 := by
      have h3 : ∀ p, -(if Hit (tileSet t p) y then 0 else 1 : ℝ) =
          (-1) * if ¬ Hit (tileSet t p) y then 1 else 0 := by
        intro p
        by_cases h : Hit (tileSet t p) y <;> simp [h]
      simp only [h3]
      rw [prod_mul_distrib, prod_const, prod_boole]
    rw [h2, prod_const_one, mul_one]
    have h4 : Base t u (F ∪ X) y ↔ Base t u F y ∧ ∀ p ∈ X, ¬ Hit (tileSet t p) y := by
      unfold Base
      simp only [mem_union, or_imp, forall_and]
      tauto
    by_cases h5 : Base t u F y <;> by_cases h6 : ∀ p ∈ X, ¬ Hit (tileSet t p) y
    · rw [if_pos (h4.mpr ⟨h5, h6⟩), if_pos h5, if_pos h6]; ring
    · rw [if_neg fun h => h6 (h4.mp h).2, if_neg h6]; ring
    · rw [if_neg fun h => h5 (h4.mp h).1, if_neg h5]; ring
    · rw [if_neg fun h => h5 (h4.mp h).1, if_neg h5]; ring
  simp only [h1]
  rw [← mul_sum, ← prod_add]
  have h2 : ∀ p, (-(if Hit (tileSet t p) y then 0 else 1 : ℝ) + 1) =
      if Hit (tileSet t p) y then 1 else 0 := by
    intro p
    by_cases h : Hit (tileSet t p) y <;> simp [h]
  simp only [h2]
  rw [prod_boole]
  by_cases h3 : Base t u F y <;> by_cases h4 : ∀ p ∈ R, Hit (tileSet t p) y
  · rw [if_pos h3, if_pos h4, if_pos ⟨h3, h4⟩, one_mul]
  · rw [if_neg h4, mul_zero, if_neg fun h => h4 h.2]
  · rw [if_neg h3, zero_mul, if_neg fun h => h3 h.1]
  · rw [if_neg h3, zero_mul, if_neg fun h => h3 h.1]

open Classical in
/-- The filter of one interface. -/
def trace (tr : Interface.Trace) (y : Label (Site t.L)) : ℝ :=
  if (∀ p ∈ tr.neg, Hit (tileSet t p) y) ∧ ∀ p ∈ tr.pos, ¬ Hit (tileSet t p) y then 1 else 0

/-- The terms of one interface. -/
theorem N_trace_le (A B : Finset (Site t.L)) (tr : Interface.Trace) (u : J → Interface.Pt)
    (hu : ∀ j, (u j).2 ≠ t.k + 1 → u j ∈ tr.neg) (hrow : ∀ p ∈ tr.neg, p.2 ≠ t.k + 1)
    (ψ : Wave (Site t.L)) :
    N A B (trace t tr) ψ ≤ ∑ X ∈ (tr.neg \ univ.image u).powerset,
      ∑ κ ∈ Fintype.piFinset fun j => opts t c (u j),
        N A B (ind (univ.biUnion fun j => hits t c (u j) (κ j)) (goneAll t c u (tr.pos ∪ X) κ))
          ψ := by
  classical
  have h1 : trace t tr = fun y => ∑ X ∈ (tr.neg \ univ.image u).powerset, (-1 : ℝ) ^ X.card *
      ∑ κ ∈ Fintype.piFinset fun j => opts t c (u j),
        ind (univ.biUnion fun j => hits t c (u j) (κ j)) (goneAll t c u (tr.pos ∪ X) κ) y := by
    funext y
    simp only [sum_bands]
    rw [sum_subsets]
    unfold trace
    refine if_congr ⟨fun ⟨h1, h2⟩ => ⟨⟨fun j hj => h1 _ (hu j hj), h2⟩,
      fun p hp => h1 p (mem_sdiff.mp hp).1⟩, fun ⟨⟨h1, h2⟩, h3⟩ => ⟨fun p hp => ?_, h2⟩⟩ rfl rfl
    by_cases h4 : p ∈ univ.image u
    · obtain ⟨j, -, rfl⟩ := mem_image.mp h4
      by_cases h5 : (u j).2 = t.k + 1
      · exact absurd h5 (hrow _ hp)
      · exact h1 j h5
    · exact h3 p (mem_sdiff.mpr ⟨hp, h4⟩)
  rw [h1]
  refine (N_sum _ A B _ _ ψ).trans (sum_le_sum fun X _ => ?_)
  rw [abs_pow, abs_neg, abs_one, one_pow, one_mul]
  have h2 := N_sum (Fintype.piFinset fun j => opts t c (u j)) A B (fun _ => 1)
    (fun κ => ind (univ.biUnion fun j => hits t c (u j) (κ j)) (goneAll t c u (tr.pos ∪ X) κ)) ψ
  simpa using h2

end A43.Entropy
