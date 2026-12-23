import A43.Entropy.Lattice
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Elementary facts about the grid graph

Degrees, connectedness, numbers of sites and edges near a box, and a lower bound on the
number of disagreeing edges near a box in terms of swapped sites at distinct distances.
-/

noncomputable section
namespace A43.Entropy

open Finset

variable {L : ℕ}

/-- Membership in the edge set, in coordinates. -/
theorem mem_edges {e : Site L × Site L} : e ∈ edges L ↔
    (e.2.1.val = e.1.1.val + 1 ∧ e.2.2.val = e.1.2.val) ∨
    (e.2.1.val = e.1.1.val ∧ e.2.2.val = e.1.2.val + 1) := by
  simp [edges]

/-- The two ends of an edge are different. -/
theorem edges_ne {e : Site L × Site L} (h : e ∈ edges L) : e.1 ≠ e.2 := by
  intro he
  have h' := mem_edges.mp h
  rw [he] at h'
  omega

/-- The grid has at most four edges at each site. -/
theorem deg4_edges : Deg4 (edges L) := by
  intro w
  let t : Finset (ℕ × ℕ) := {(0, 1), (2, 1), (1, 0), (1, 2)}
  have ht : t.card = 4 := rfl
  rw [← ht]
  refine card_le_card_of_injOn (fun e => (e.1.1.val + e.2.1.val + 1 - 2 * w.1.val,
    e.1.2.val + e.2.2.val + 1 - 2 * w.2.val)) ?_ ?_
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ he
    obtain ⟨x, y⟩ := w
    simp only [coe_filter, Set.mem_ofPred_eq, mem_edges, Prod.ext_iff, Fin.ext_iff] at he
    simp only [t, coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.ext_iff]
    omega
  · rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ he ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ he' h
    obtain ⟨x, y⟩ := w
    simp only [coe_filter, Set.mem_ofPred_eq, mem_edges, Prod.ext_iff, Fin.ext_iff] at he he'
    simp only [Prod.ext_iff] at h
    simp only [Prod.ext_iff, Fin.ext_iff]
    omega

/-- The distance from a box changes by at most one along an edge. -/
theorem rad_step (b : Box) {e : Site L × Site L} (h : e ∈ edges L) :
    rad b e.1 ≤ rad b e.2 + 1 ∧ rad b e.2 ≤ rad b e.1 + 1 := by
  have h' := mem_edges.mp h
  unfold rad
  omega

/-- Every site has an edge. -/
theorem exists_edge (hL : 2 ≤ L) (v : Site L) : ∃ e ∈ edges L, v = e.1 ∨ v = e.2 := by
  obtain ⟨⟨x, hx⟩, y⟩ := v
  by_cases h : x + 1 < L
  · exact ⟨((⟨x, hx⟩, y), (⟨x + 1, h⟩, y)), mem_edges.mpr (Or.inl ⟨rfl, rfl⟩), Or.inl rfl⟩
  · refine ⟨((⟨x - 1, by omega⟩, y), (⟨x, hx⟩, y)), mem_edges.mpr (Or.inl ⟨?_, rfl⟩), Or.inr rfl⟩
    change x = x - 1 + 1
    omega

/-! ### Changes along rows and columns -/

/-- A Boolean sequence with different values at two places changes between them. -/
theorem exists_flip (f : ℕ → Bool) {i j : ℕ} (hij : i ≤ j) (h : f i ≠ f j) :
    ∃ k, i ≤ k ∧ k < j ∧ f k ≠ f (k + 1) := by
  induction j, hij using Nat.le_induction with
  | base => exact absurd rfl h
  | succ j hij ih =>
    by_cases hj : f i = f j
    · exact ⟨j, hij, j.lt_succ_self, hj ▸ h⟩
    · obtain ⟨k, h1, h2, h3⟩ := ih hj
      exact ⟨k, h1, by omega, h3⟩

/-- A Boolean function on `Fin L` with different values at two places has a step between them. -/
theorem exists_flip_fin (f : Fin L → Bool) {i j : Fin L} (h : f i ≠ f j) :
    ∃ k k' : Fin L, k'.val = k.val + 1 ∧ min i.val j.val ≤ k.val ∧ k'.val ≤ max i.val j.val ∧
      f k ≠ f k' := by
  wlog hij : i ≤ j generalizing i j
  · obtain ⟨k, k', h1, h2, h3, h4⟩ := this h.symm (le_of_not_ge hij)
    exact ⟨k, k', h1, by omega, by omega, h4⟩
  have hij' : i.val ≤ j.val := hij
  obtain ⟨k, h1, h2, h3⟩ := exists_flip (fun n => if hn : n < L then f ⟨n, hn⟩ else false) hij'
    (by simpa using h)
  have hk : k + 1 < L := by omega
  refine ⟨⟨k, by omega⟩, ⟨k + 1, hk⟩, rfl, ?_, ?_, ?_⟩
  · change min i.val j.val ≤ k
    omega
  · change k + 1 ≤ max i.val j.val
    omega
  · simpa [hk, show k < L by omega] using h3

/-- The grid is connected: a word that is not constant disagrees on some edge. -/
theorem exists_change {S : Spins (Site L)} {v w : Site L} (h : S v ≠ S w) :
    ∃ e ∈ edges L, S e.1 ≠ S e.2 := by
  obtain ⟨x, y⟩ := v
  obtain ⟨x', y'⟩ := w
  by_cases hx : S (x, y) = S (x', y)
  · obtain ⟨k, k', h1, -, -, h4⟩ := exists_flip_fin (fun n => S (x', n)) (hx ▸ h)
    exact ⟨((x', k), (x', k')), mem_edges.mpr (Or.inr ⟨rfl, h1⟩), h4⟩
  · obtain ⟨k, k', h1, -, -, h4⟩ := exists_flip_fin (fun n => S (n, y)) hx
    exact ⟨((k, y), (k', y)), mem_edges.mpr (Or.inl ⟨h1, rfl⟩), h4⟩

/-- A word is determined by its value at one site and the set of disagreeing edges. -/
theorem eq_of_agree {S T : Spins (Site L)} (v : Site L) (h : S v = T v)
    (hd : ∀ e ∈ edges L, S e.1 = S e.2 ↔ T e.1 = T e.2) : S = T := by
  funext w
  by_contra hw
  obtain ⟨e, he, hne⟩ := exists_change (S := fun u => xor (S u) (T u)) (v := v) (w := w) (by
    revert h hw
    cases S v <;> cases T v <;> cases S w <;> cases T w <;> decide)
  have h' := hd e he
  revert h' hne
  change xor (S e.1) (T e.1) ≠ xor (S e.2) (T e.2) → _
  cases S e.1 <;> cases S e.2 <;> cases T e.1 <;> cases T e.2 <;> decide

/-! ### Numbers of sites and edges near a box -/

/-- Edges with an end in a set of sites. -/
theorem card_touch_le (A : Finset (Site L)) (G : Finset (Site L × Site L)) (hG : G ⊆ edges L)
    (h : ∀ e ∈ G, e.1 ∈ A ∨ e.2 ∈ A) : G.card ≤ 4 * A.card := by
  have hsub : G ⊆ A.biUnion fun w => (edges L).filter fun e => e.1 = w ∨ e.2 = w := by
    intro e he
    simp only [mem_biUnion, mem_filter]
    rcases h e he with h1 | h1
    · exact ⟨e.1, h1, hG he, Or.inl rfl⟩
    · exact ⟨e.2, h1, hG he, Or.inr rfl⟩
  rw [mul_comm]
  exact (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ fun w _ => deg4_edges w)

/-- A set of sites is no larger than any set of coordinate pairs containing it. -/
theorem card_sites_le (A : Finset (Site L)) (B : Finset (ℕ × ℕ))
    (h : ∀ v ∈ A, (v.1.val, v.2.val) ∈ B) : A.card ≤ B.card :=
  card_le_card_of_injOn (fun v => (v.1.val, v.2.val)) h fun v _ w _ hvw => by
    simp only [Prod.ext_iff] at hvw
    exact Prod.ext (Fin.ext hvw.1) (Fin.ext hvw.2)

/-- Number of sites within distance `h` of a box. -/
theorem card_ball_le (b : Box) {s : ℕ} (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s)
    (h : ℕ) : (Finset.univ.filter fun v : Site L => rad b v ≤ h).card ≤ (s + 2 * h) ^ 2 := by
  refine (card_sites_le _ (Icc (b.x0 - h) (b.x1 + h) ×ˢ Icc (b.y0 - h) (b.y1 + h)) ?_).trans ?_
  · intro v hv
    have hv := (mem_filter.mp hv).2
    unfold rad at hv
    simp only [mem_product, mem_Icc]
    omega
  · rw [card_product, Nat.card_Icc, Nat.card_Icc, sq]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- Number of edges within distance `h` of a box. -/
theorem card_near_le (b : Box) {s : ℕ} (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s)
    (h : ℕ) : (near L b h).card ≤ 4 * (s + 2 * h) ^ 2 := by
  refine (card_touch_le (univ.filter fun v : Site L => rad b v ≤ h) _ (filter_subset _ _)
    fun e he => ?_).trans (Nat.mul_le_mul_left 4 (card_ball_le b hx hy h))
  simpa using (mem_filter.mp he).2

/-- Number of edges at distance between `h` and `h + 4` from a nonempty box. -/
theorem card_rim_le (b : Box) {s : ℕ} (hbx : b.x0 ≤ b.x1) (hby : b.y0 ≤ b.y1)
    (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s)
    (h : ℕ) : (near L b (h + 4) \ near L b h).card ≤ 64 * (s + 2 * h + 8) := by
  have hA : (univ.filter fun v : Site L => h < rad b v ∧ rad b v ≤ h + 4).card ≤
      16 * (s + 2 * h + 8) := by
    refine (card_sites_le _
      ((Ico (b.x0 - h - 4) (b.x0 - h) ∪ Ioc (b.x1 + h) (b.x1 + h + 4)) ×ˢ
          Icc (b.y0 - (h + 4)) (b.y1 + (h + 4)) ∪
        Icc (b.x0 - (h + 4)) (b.x1 + (h + 4)) ×ˢ
          (Ico (b.y0 - h - 4) (b.y0 - h) ∪ Ioc (b.y1 + h) (b.y1 + h + 4))) ?_).trans ?_
    · intro v hv
      have hv := (mem_filter.mp hv).2
      unfold rad at hv
      simp only [mem_union, mem_product, mem_Icc, mem_Ico, mem_Ioc]
      omega
    · have h8 : ∀ p q : ℕ, (Ico (p - h - 4) (p - h) ∪ Ioc (q + h) (q + h + 4)).card ≤ 8 := by
        intro p q
        refine (card_union_le _ _).trans ?_
        rw [Nat.card_Ico, Nat.card_Ioc]
        omega
      have hI : ∀ p q : ℕ, q + 1 ≤ p + s →
          (Icc (p - (h + 4)) (q + (h + 4))).card ≤ s + 2 * h + 8 := by
        intro p q hpq
        rw [Nat.card_Icc]
        omega
      refine (card_union_le _ _).trans ?_
      rw [card_product, card_product]
      have h1 := Nat.mul_le_mul (h8 b.x0 b.x1) (hI _ _ hy)
      have h2 := Nat.mul_le_mul (hI _ _ hx) (h8 b.y0 b.y1)
      omega
  refine (card_touch_le (univ.filter fun v : Site L => h < rad b v ∧ rad b v ≤ h + 4) _
    (sdiff_subset.trans (filter_subset _ _)) fun e he => ?_).trans
    ((Nat.mul_le_mul_left 4 hA).trans (by omega))
  simp only [near, mem_sdiff, mem_filter, not_and, not_or, not_le] at he
  obtain ⟨⟨h1, h2⟩, h3⟩ := he
  have h4 := h3 h1
  simp only [mem_filter, mem_univ, true_and]
  omega

/-! ### Disagreeing edges near a box -/

/-- Distance of a coordinate from an interval. -/
def gap (p q x : ℕ) : ℕ := (p - x) + (x - q)

/-- `rad` is the larger of the distances of the two coordinates. -/
theorem rad_eq (b : Box) (v : Site L) :
    rad b v = max (gap b.x0 b.x1 v.1.val) (gap b.y0 b.y1 v.2.val) := rfl

/-- The distance from an interval is at most `R` between two places where it is. -/
theorem gap_between {p q R i j k : ℕ} (hi : gap p q i ≤ R) (hj : gap p q j ≤ R)
    (h1 : min i j ≤ k) (h2 : k ≤ max i j) : gap p q k ≤ R := by
  unfold gap at *
  omega

/-- Two different values in a row near a box give a disagreeing edge in that row. -/
theorem exists_row_edge (b : Box) {R : ℕ} {S : Spins (Site L)} {x x' y : Fin L}
    (hx : gap b.x0 b.x1 x.val ≤ R) (hx' : gap b.x0 b.x1 x'.val ≤ R)
    (hy : gap b.y0 b.y1 y.val ≤ R) (h : S (x, y) ≠ S (x', y)) :
    ∃ e ∈ (near L b R).filter fun e => S e.1 ≠ S e.2, e.1.2 = y ∧ e.2.2 = y := by
  obtain ⟨k, k', h1, h2, h3, h4⟩ := exists_flip_fin (fun n => S (n, y)) h
  refine ⟨((k, y), (k', y)), ?_, rfl, rfl⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr (Or.inl ⟨h1, rfl⟩), Or.inl ?_⟩, h4⟩
  exact max_le (gap_between hx hx' h2 (by dsimp only; omega)) hy

/-- Two different values in a column near a box give a disagreeing edge in that column. -/
theorem exists_column_edge (b : Box) {R : ℕ} {S : Spins (Site L)} {x y y' : Fin L}
    (hy : gap b.y0 b.y1 y.val ≤ R) (hy' : gap b.y0 b.y1 y'.val ≤ R)
    (hx : gap b.x0 b.x1 x.val ≤ R) (h : S (x, y) ≠ S (x, y')) :
    ∃ e ∈ (near L b R).filter fun e => S e.1 ≠ S e.2, e.1.1 = x ∧ e.2.1 = x := by
  obtain ⟨k, k', h1, h2, h3, h4⟩ := exists_flip_fin (fun n => S (x, n)) h
  refine ⟨((x, k), (x, k')), ?_, rfl, rfl⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr (Or.inr ⟨rfl, h1⟩), Or.inl ?_⟩, h4⟩
  exact max_le hx (gap_between hy hy' h2 (by dsimp only; omega))

/-- Swapped sites at distinct distances from `b`, together with an unswapped box `Z`, force many
disagreeing edges. -/
theorem many_disagree (b Z : Box) {R m : ℕ} {S : Spins (Site L)} (ws : Finset (Site L))
    (hws : ∀ v ∈ ws, S v = true ∧ rad b v ≤ R) (hinj : Set.InjOn (rad b) (ws : Set (Site L)))
    (hZ : ∀ v ∈ Z.sites L, rad b v ≤ R ∧ S v = false)
    (hZx : Z.x0 + m ≤ Z.x1 + 1) (hZy : Z.y0 + m ≤ Z.y1 + 1) (hZL : Z.x1 < L ∧ Z.y1 < L) :
    min ws.card m ≤ dis (near L b R) S := by
  unfold dis
  have hsite : ∀ i < m, ∀ j < m, ∃ x y : Fin L, x.val = Z.x0 + i ∧ y.val = Z.y0 + j ∧
      gap b.x0 b.x1 x.val ≤ R ∧ gap b.y0 b.y1 y.val ≤ R ∧ S (x, y) = false := by
    intro i hi j hj
    have h := hZ (⟨Z.x0 + i, by omega⟩, ⟨Z.y0 + j, by omega⟩) (by
      simp only [Box.sites, mem_filter, mem_univ, true_and]
      omega)
    rw [rad_eq, max_le_iff] at h
    exact ⟨_, _, rfl, rfl, h.1.1, h.1.2, h.2⟩
  by_cases hrow : ∃ y : Fin L, gap b.y0 b.y1 y.val ≤ R ∧
      ∀ x : Fin L, gap b.x0 b.x1 x.val ≤ R → S (x, y) = true
  · -- a full row of swapped sites: one edge in each column of `Z`
    obtain ⟨y, hy, hfull⟩ := hrow
    refine (min_le_right _ _).trans ?_
    rw [← card_range m]
    refine card_le_card_of_forall_subsingleton (fun i e => e.1.1.val = Z.x0 + i) ?_ ?_
    · intro i hi
      have hi := mem_range.mp hi
      obtain ⟨x, y', h1, -, h3, h4, h5⟩ := hsite i hi i hi
      obtain ⟨e, he, h6, -⟩ := exists_column_edge b (S := S) hy h4 h3 (by
        rw [hfull x h3, h5]
        decide)
      exact ⟨e, he, by rw [h6, h1]⟩
    · rintro e - i ⟨-, hi⟩ j ⟨-, hj⟩
      omega
  by_cases hcol : ∃ x : Fin L, gap b.x0 b.x1 x.val ≤ R ∧
      ∀ y : Fin L, gap b.y0 b.y1 y.val ≤ R → S (x, y) = true
  · -- a full column of swapped sites: one edge in each row of `Z`
    obtain ⟨x, hx, hfull⟩ := hcol
    refine (min_le_right _ _).trans ?_
    rw [← card_range m]
    refine card_le_card_of_forall_subsingleton (fun i e => e.1.2.val = Z.y0 + i) ?_ ?_
    · intro i hi
      have hi := mem_range.mp hi
      obtain ⟨x', y, -, h2, h3, h4, h5⟩ := hsite i hi i hi
      obtain ⟨e, he, h6, -⟩ := exists_row_edge b (S := S) hx h3 h4 (by
        rw [hfull y h4, h5]
        decide)
      exact ⟨e, he, by rw [h6, h2]⟩
    · rintro e - i ⟨-, hi⟩ j ⟨-, hj⟩
      omega
  -- otherwise one edge in the row or the column of each site of `ws`
  push Not at hrow hcol
  refine (min_le_left _ _).trans ?_
  refine card_le_card_of_forall_subsingleton (fun v e =>
    (rad b v = gap b.y0 b.y1 v.2.val ∧ e.1.2 = v.2 ∧ e.2.2 = v.2) ∨
    (rad b v = gap b.x0 b.x1 v.1.val ∧ e.1.1 = v.1 ∧ e.2.1 = v.1)) ?_ ?_
  · intro v hv
    obtain ⟨hS, hR⟩ := hws v hv
    have hR' := hR
    rw [rad_eq, max_le_iff] at hR'
    rcases le_total (gap b.x0 b.x1 v.1.val) (gap b.y0 b.y1 v.2.val) with hle | hle
    · obtain ⟨x, hx, hne⟩ := hrow v.2 hR'.2
      obtain ⟨e, he, h1⟩ := exists_row_edge b (S := S) (x := v.1) hR'.1 hx hR'.2
        (fun h => hne (h ▸ hS))
      exact ⟨e, he, Or.inl ⟨max_eq_right hle, h1⟩⟩
    · obtain ⟨y, hy, hne⟩ := hcol v.1 hR'.1
      obtain ⟨e, he, h1⟩ := exists_column_edge b (S := S) (y := v.2) hR'.2 hy hR'.1
        (fun h => hne (h ▸ hS))
      exact ⟨e, he, Or.inr ⟨max_eq_left hle, h1⟩⟩
  · rintro e he v ⟨hv, hve⟩ w ⟨hw, hwe⟩
    have hne : e.1 ≠ e.2 := edges_ne (mem_filter.mp (mem_filter.mp he).1).1
    rcases hve with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ <;> rcases hwe with ⟨h4, h5, h6⟩ | ⟨h4, h5, h6⟩
    · exact hinj hv hw (by rw [h1, h4, ← h2, ← h5])
    · exact absurd (Prod.ext (h5.trans h6.symm) (h2.trans h3.symm)) hne
    · exact absurd (Prod.ext (h2.trans h3.symm) (h5.trans h6.symm)) hne
    · exact hinj hv hw (by rw [h1, h4, ← h2, ← h5])

end A43.Entropy
