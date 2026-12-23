import A43.Entropy.Lattice
import A43.Entropy.Interface

/-!
# Tiles of a strip

The rows of a square grid are split into a lower region C, a strip B and an upper region A. The
columns, and the rows of B, are cut into intervals of length `b`, the last one taking the
remainder. This gives each site tile coordinates `tc`, and each tile a box. We record how boxes,
tile coordinates and distances fit together.
-/

noncomputable section
namespace A43.Entropy

/-! ### Intervals in one dimension -/

/-- The interval of `x` when `0..N-1` is cut into `N / b` intervals. -/
def idx (b N x : ℕ) : ℕ := min (x / b) (N / b - 1)

/-- First point of interval `i`. -/
def segLo (b i : ℕ) : ℕ := i * b

/-- Last point of interval `i`. -/
def segHi (b N i : ℕ) : ℕ := if i + 1 = N / b then N - 1 else i * b + b - 1

section Seg
variable {b N i x : ℕ}

theorem idx_lt (hb : 0 < b) (hN : b ≤ N) : idx b N x < N / b := by
  have := Nat.div_pos hN hb
  unfold idx
  omega

/-- The points of interval `i`. -/
theorem idx_iff (hb : 0 < b) (hi : i < N / b) :
    (x < N ∧ idx b N x = i) ↔ segLo b i ≤ x ∧ x ≤ segHi b N i := by
  have h1 := Nat.div_mul_le_self N b
  have h2 := Nat.lt_div_mul_add (a := N) hb
  have h3 := Nat.div_mul_le_self x b
  have h4 := Nat.lt_div_mul_add (a := x) hb
  unfold idx segLo segHi
  generalize N / b = n at *
  generalize x / b = q at *
  have key : ∀ c d : ℕ, c < d → c * b + b ≤ d * b := fun c d h => by
    have := Nat.mul_le_mul_right b (Nat.succ_le_of_lt h)
    rwa [Nat.succ_mul] at this
  have h5 := key i n hi
  have hlast : i + 1 = n → n * b = i * b + b := fun h => by rw [← h, Nat.succ_mul]
  have hnext : i + 1 < n → i * b + b + b ≤ n * b := fun h => by
    have := key (i + 1) n h
    rwa [Nat.succ_mul] at this
  rcases lt_trichotomy q i with h | h | h
  · have := key q i h
    split_ifs <;> omega
  · subst h
    split_ifs <;> omega
  · have := key i q h
    split_ifs <;> omega

/-- Lengths are between `b` and `2b`. -/
theorem seg_size (hb : 0 < b) (hi : i < N / b) :
    segLo b i + b ≤ segHi b N i + 1 ∧ segHi b N i + 1 ≤ segLo b i + 2 * b ∧ segHi b N i < N := by
  have h1 := Nat.div_mul_le_self N b
  have h2 := Nat.lt_div_mul_add (a := N) hb
  have h5 := Nat.mul_le_mul_right b (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h5
  unfold segLo segHi
  split_ifs with h
  · rw [← h, Nat.succ_mul] at h1 h2
    omega
  · omega

/-- Consecutive intervals touch. -/
theorem seg_next (hb : 0 < b) (hi : i + 1 < N / b) : segHi b N i + 1 = segLo b (i + 1) := by
  unfold segLo segHi
  rw [if_neg (by omega), Nat.succ_mul]
  omega

/-- Points within distance `< b` of an interval are in a neighbouring one. -/
theorem idx_near (hb : 0 < b) (hi : i < N / b) (h1 : segLo b i < x + b)
    (h2 : x < segHi b N i + b) : idx b N x ≤ i + 1 ∧ i ≤ idx b N x + 1 := by
  unfold segLo at h1
  unfold segHi at h2
  unfold idx
  constructor
  · by_cases h : i + 1 = N / b
    · omega
    · rw [if_neg h] at h2
      have : x / b < i + 2 := by
        rw [Nat.div_lt_iff_lt_mul hb, Nat.add_mul]
        omega
      omega
  · have : i < x / b + 2 := by
      have h4 := Nat.lt_div_mul_add (a := x) hb
      by_contra hc
      have := Nat.mul_le_mul_right b (not_lt.mp hc)
      rw [Nat.add_mul] at this
      omega
    omega

/-- In an interval equal or next to `[p0, p1]` there is room for `m` points near `[p0, p1]`. -/
theorem seg_zone {b p0 p1 q0 q1 T m : ℕ} (hp : p0 + b ≤ p1 + 1) (hq : q0 + b ≤ q1 + 1)
    (h : (q0 = p0 ∧ q1 = p1) ∨ q0 = p1 + 1 ∨ p0 = q1 + 1) (hm : 1 ≤ m)
    (hT : 2 * T + m + 2 ≤ b) :
    ∃ z0 z1, z0 + m = z1 + 1 ∧ q0 + T ≤ z0 ∧ z1 + T ≤ q1 ∧ p0 ≤ z0 + (T + m + 1) ∧
      z1 ≤ p1 + (T + m + 1) := by
  rcases h with h | h | h
  · exact ⟨q0 + T, q0 + T + m - 1, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨q0 + T, q0 + T + m - 1, by omega, by omega, by omega, by omega, by omega⟩
  · exact ⟨q1 + 1 - m - T, q1 - T, by omega, by omega, by omega, by omega, by omega⟩

end Seg

/-! ### The tiling -/

/-- Sizes of a tiled strip. -/
structure Tiling where
  /-- Side of the grid. -/
  L : ℕ
  /-- First row of B. -/
  h : ℕ
  /-- First row of A. -/
  H : ℕ
  /-- Least side of a tile. -/
  b : ℕ
  hb : 32 ≤ b
  hL : 4 * b ≤ L
  hC : b ≤ h
  hB : h + b ≤ H
  hA : H < L

namespace Tiling
variable (t : Tiling)

/-- Number of columns of tiles. -/
def w : ℕ := t.L / t.b

/-- Number of rows of tiles in B. -/
def k : ℕ := (t.H - t.h) / t.b

/-- Tile coordinates of a site: columns `1..w`; row `0` for C, `1..k` for B, `k + 1` for A. -/
def tc (v : Site t.L) : Interface.Pt :=
  ((idx t.b t.L v.1.val : ℤ) + 1,
    if v.2.val < t.h then 0
    else if v.2.val < t.H then (idx t.b (t.H - t.h) (v.2.val - t.h) : ℤ) + 1
    else (t.k : ℤ) + 1)

/-- The box of a tile. For row `0` it is the part of C within `b` rows of B. -/
def box (u : Interface.Pt) : Box where
  x0 := segLo t.b (u.1.toNat - 1)
  x1 := segHi t.b t.L (u.1.toNat - 1)
  y0 := if u.2 = 0 then t.h - t.b else t.h + segLo t.b (u.2.toNat - 1)
  y1 := if u.2 = 0 then t.h - 1 else t.h + segHi t.b (t.H - t.h) (u.2.toNat - 1)

/-- `u` is a tile of B or lies in row `0` with a real column. -/
def Plus (v : Interface.Pt) : Prop :=
  v ∈ Interface.tiles t.w t.k ∨ (1 ≤ v.1 ∧ v.1 ≤ t.w ∧ v.2 = 0)

theorem b_pos : 0 < t.b := by have := t.hb; omega

theorem w_pos : 1 ≤ t.w :=
  Nat.div_pos (by have := t.hL; omega) t.b_pos

theorem k_pos : 1 ≤ t.k :=
  Nat.div_pos (by have := t.hB; omega) t.b_pos

theorem k_le_w : t.k ≤ t.w :=
  Nat.div_le_div_right (by have := t.hA; omega)

/-- Tiles of B, with coordinates counted from `0`. -/
theorem exists_of_tile {u : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) :
    ∃ i j : ℕ, i < t.w ∧ j < t.k ∧ u = ((i : ℤ) + 1, (j : ℤ) + 1) := by
  obtain ⟨x, y⟩ := u
  simp only [Interface.tiles, Finset.mem_product, Finset.mem_Icc] at hu
  refine ⟨(x - 1).toNat, (y - 1).toNat, by omega, by omega, ?_⟩
  ext <;> simp only <;> omega

/-- Tiles of B or of row `0`, with columns counted from `0`. -/
theorem exists_of_plus {u : Interface.Pt} (hu : t.Plus u) :
    ∃ i : ℕ, i < t.w ∧ ((∃ j : ℕ, j < t.k ∧ u = ((i : ℤ) + 1, (j : ℤ) + 1)) ∨
      u = ((i : ℤ) + 1, 0)) := by
  rcases hu with hu | ⟨h1, h2, h3⟩
  · obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hu
    exact ⟨i, hi, Or.inl ⟨j, hj, rfl⟩⟩
  · obtain ⟨x, y⟩ := u
    simp only at h1 h2 h3
    refine ⟨(x - 1).toNat, by omega, Or.inr ?_⟩
    ext <;> simp only <;> omega

/-- The box of a tile of B. -/
theorem box_tile (i j : ℕ) : t.box ((i : ℤ) + 1, (j : ℤ) + 1) =
    ⟨segLo t.b i, segHi t.b t.L i, t.h + segLo t.b j, t.h + segHi t.b (t.H - t.h) j⟩ := by
  have h1 : ((i : ℤ) + 1).toNat - 1 = i := by omega
  have h2 : ((j : ℤ) + 1).toNat - 1 = j := by omega
  have h3 : ¬ (j : ℤ) + 1 = 0 := by omega
  simp only [box, h1, h2, if_neg h3]

/-- The box of a tile in row `0`. -/
theorem box_zero (i : ℕ) : t.box ((i : ℤ) + 1, 0) =
    ⟨segLo t.b i, segHi t.b t.L i, t.h - t.b, t.h - 1⟩ := by
  have h1 : ((i : ℤ) + 1).toNat - 1 = i := by omega
  simp only [box, h1, if_true]

/-- Range of the tile coordinates. -/
theorem tc_range (v : Site t.L) :
    1 ≤ (t.tc v).1 ∧ (t.tc v).1 ≤ t.w ∧ 0 ≤ (t.tc v).2 ∧ (t.tc v).2 ≤ t.k + 1 := by
  have h1 : idx t.b t.L v.1.val < t.w := idx_lt t.b_pos (by have := t.hL; omega)
  have h2 : idx t.b (t.H - t.h) (v.2.val - t.h) < t.k :=
    idx_lt t.b_pos (by have := t.hB; omega)
  simp only [tc]
  refine ⟨by omega, by omega, ?_, ?_⟩ <;> split_ifs <;> omega

/-- The rows of C and of A. -/
theorem tc_row (v : Site t.L) :
    ((t.tc v).2 = 0 ↔ v.2.val < t.h) ∧ ((t.tc v).2 = t.k + 1 ↔ t.H ≤ v.2.val) := by
  have h2 : idx t.b (t.H - t.h) (v.2.val - t.h) < t.k :=
    idx_lt t.b_pos (by have := t.hB; omega)
  have := t.hB
  simp only [tc]
  constructor <;> split_ifs <;> omega

/-- Sites with a given column of tiles. -/
theorem tc_fst_iff {i : ℕ} (hi : i < t.w) (v : Site t.L) :
    (t.tc v).1 = (i : ℤ) + 1 ↔ segLo t.b i ≤ v.1.val ∧ v.1.val ≤ segHi t.b t.L i := by
  rw [← idx_iff t.b_pos hi]
  have := v.1.isLt
  simp only [tc]
  omega

/-- Sites with a given row of tiles in B. -/
theorem tc_snd_iff {j : ℕ} (hj : j < t.k) (v : Site t.L) :
    (t.tc v).2 = (j : ℤ) + 1 ↔
      t.h + segLo t.b j ≤ v.2.val ∧ v.2.val ≤ t.h + segHi t.b (t.H - t.h) j := by
  have h1 := idx_iff (x := v.2.val - t.h) t.b_pos hj
  have h2 := (seg_size t.b_pos hj).2.2
  have := t.hB
  simp only [tc]
  split_ifs <;> omega

/-- The sites of a B tile. -/
theorem mem_box {u : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) (v : Site t.L) :
    v ∈ (t.box u).sites t.L ↔ t.tc v = u := by
  obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hu
  rw [Prod.ext_iff, t.tc_fst_iff hi, t.tc_snd_iff hj, box_tile]
  simp only [Box.sites, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]

/-- The sites in the box of a tile have the coordinates of the tile. -/
theorem tc_of_mem_box {u : Interface.Pt} (hu : t.Plus u) {v : Site t.L}
    (hv : v ∈ (t.box u).sites t.L) : t.tc v = u := by
  obtain ⟨i, hi, ⟨j, hj, rfl⟩ | rfl⟩ := t.exists_of_plus hu
  · refine (t.mem_box ?_ v).1 hv
    simp only [Interface.tiles, Finset.mem_product, Finset.mem_Icc]
    omega
  · rw [box_zero] at hv
    simp only [Box.sites, Finset.mem_filter, Finset.mem_univ, true_and] at hv
    have := t.hC
    have := t.hb
    rw [Prod.ext_iff, t.tc_fst_iff hi, (t.tc_row v).1]
    omega

/-- Sides are between `b` and `2b`, inside the grid. -/
theorem box_size {u : Interface.Pt} (hu : t.Plus u) :
    (t.box u).x0 + t.b ≤ (t.box u).x1 + 1 ∧ (t.box u).x1 + 1 ≤ (t.box u).x0 + 2 * t.b ∧
    (t.box u).y0 + t.b ≤ (t.box u).y1 + 1 ∧ (t.box u).y1 + 1 ≤ (t.box u).y0 + 2 * t.b ∧
    (t.box u).x1 < t.L ∧ (t.box u).y1 < t.L := by
  have := t.hC
  have := t.hb
  have := t.hB
  have := t.hA
  obtain ⟨i, hi, ⟨j, hj, rfl⟩ | rfl⟩ := t.exists_of_plus hu
  · have h1 := seg_size t.b_pos hi
    have h2 := seg_size t.b_pos hj
    rw [box_tile]
    simp only
    omega
  · have h1 := seg_size t.b_pos hi
    rw [box_zero]
    simp only
    omega

/-- Sites within distance `< b` of a tile are in neighbouring tiles. -/
theorem tc_near {u : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) {v : Site t.L}
    (hv : rad (t.box u) v < t.b) : |(t.tc v).1 - u.1| ≤ 1 ∧ |(t.tc v).2 - u.2| ≤ 1 := by
  obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hu
  rw [box_tile] at hv
  simp only [rad, max_lt_iff] at hv
  obtain ⟨hx, hy⟩ := hv
  have := t.hB
  have := t.hb
  have s1 := seg_size t.b_pos hi
  have s2 := seg_size t.b_pos hj
  have n1 := idx_near (x := v.1.val) t.b_pos hi (by omega) (by omega)
  have n2 := idx_near (x := v.2.val - t.h) t.b_pos hj (by omega) (by omega)
  have h0 : segLo t.b j < t.b → j = 0 := fun h => by
    by_contra hc
    have := Nat.mul_le_mul_right t.b (Nat.one_le_iff_ne_zero.mpr hc)
    unfold segLo at h
    omega
  have h1 : t.H - t.h < segHi t.b (t.H - t.h) j + t.b → j + 1 = t.k := fun h => by
    by_contra hc
    have hj' : j + 1 < (t.H - t.h) / t.b := by unfold k at hj hc; omega
    have := seg_next t.b_pos hj'
    have := seg_size t.b_pos hj'
    omega
  simp only [tc, abs_le]
  refine ⟨by omega, ?_⟩
  split_ifs <;> omega

/-- The grid extends beyond distance `b`. -/
theorem exists_far {u : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) :
    ∃ v : Site t.L, t.b ≤ rad (t.box u) v := by
  have h1 := t.box_size (Or.inl hu)
  have := t.hL
  have := t.hb
  by_cases h : t.b ≤ (t.box u).x0
  · refine ⟨(⟨0, by omega⟩, ⟨0, by omega⟩), ?_⟩
    simp only [rad, le_max_iff]
    omega
  · refine ⟨(⟨t.L - 1, by omega⟩, ⟨0, by omega⟩), ?_⟩
    simp only [rad, le_max_iff]
    omega

/-- Intervals with indices at most one apart coincide or touch. -/
theorem seg_touch {N i j : ℕ} (hi : i < N / t.b) (hj : j < N / t.b) (h1 : i ≤ j + 1)
    (h2 : j ≤ i + 1) :
    (segLo t.b j = segLo t.b i ∧ segHi t.b N j = segHi t.b N i) ∨
      segLo t.b j = segHi t.b N i + 1 ∨ segLo t.b i = segHi t.b N j + 1 := by
  rcases (by omega : j = i ∨ j = i + 1 ∨ i = j + 1) with rfl | rfl | rfl
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr (Or.inl (seg_next t.b_pos hj).symm)
  · exact Or.inr (Or.inr (seg_next t.b_pos hi).symm)

/-- The boxes of neighbouring tiles touch or agree in each coordinate. -/
theorem box_touch {u v : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) (hv : t.Plus v)
    (huv : Interface.Adj u v) :
    (((t.box v).x0 = (t.box u).x0 ∧ (t.box v).x1 = (t.box u).x1) ∨
      (t.box v).x0 = (t.box u).x1 + 1 ∨ (t.box u).x0 = (t.box v).x1 + 1) ∧
    (((t.box v).y0 = (t.box u).y0 ∧ (t.box v).y1 = (t.box u).y1) ∨
      (t.box v).y0 = (t.box u).y1 + 1 ∨ (t.box u).y0 = (t.box v).y1 + 1) := by
  rw [Interface.adj_iff] at huv
  obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hu
  obtain ⟨i', hi', ⟨j', hj', rfl⟩ | rfl⟩ := t.exists_of_plus hv
  · simp only at huv
    have h1 := t.seg_touch hi hi' (by omega) (by omega)
    have h2 := t.seg_touch hj hj' (by omega) (by omega)
    rw [box_tile, box_tile]
    simp only
    omega
  · simp only at huv
    have h1 := t.seg_touch hi hi' (by omega) (by omega)
    obtain rfl : j = 0 := by omega
    have := t.hC
    have := t.hb
    rw [box_tile, box_zero]
    simp only [segLo] at h1 ⊢
    omega

/-- A tile next to `u` contains a large box near `u`, with a margin. -/
theorem zone {u v : Interface.Pt} (hu : u ∈ Interface.tiles t.w t.k) (hv : t.Plus v)
    (huv : Interface.Adj u v) {T m : ℕ} (hm : 1 ≤ m) (hT : 2 * T + m + 2 ≤ t.b) :
    ∃ Z : Box, Z.x0 + m = Z.x1 + 1 ∧ Z.y0 + m = Z.y1 + 1 ∧ Z.x1 < t.L ∧ Z.y1 < t.L ∧
      (∀ y : Site t.L, rad Z y ≤ T → t.tc y = v) ∧
      ∀ y ∈ Z.sites t.L, rad (t.box u) y ≤ T + m + 1 := by
  obtain ⟨tx, ty⟩ := t.box_touch hu hv huv
  obtain ⟨s1, -, s2, -, s3, s4⟩ := t.box_size hv
  obtain ⟨r1, -, r2, -, -, -⟩ := t.box_size (Or.inl hu)
  obtain ⟨x0, x1, a1, a2, a3, a4, a5⟩ := seg_zone r1 s1 tx hm hT
  obtain ⟨y0, y1, b1, b2, b3, b4, b5⟩ := seg_zone r2 s2 ty hm hT
  refine ⟨⟨x0, x1, y0, y1⟩, a1, b1, by simp only; omega, by simp only; omega, fun y hy => ?_,
    fun y hy => ?_⟩
  · refine t.tc_of_mem_box hv ?_
    simp only [rad, max_le_iff] at hy
    simp only [Box.sites, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  · simp only [Box.sites, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [rad, max_le_iff]
    omega

/-- The middle part of the top row of a tile in row `k`. -/
def top (v : Interface.Pt) : Box := ⟨(t.box v).x0 + 8, (t.box v).x1 - 8, t.H - 1, t.H - 1⟩

/-- The box of a tile of row `k` ends below A. -/
theorem box_top {v : Interface.Pt} (hv : v ∈ Interface.tiles t.w t.k) (hk : v.2 = t.k) :
    (t.box v).y1 = t.H - 1 := by
  obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hv
  have hj' : j + 1 = (t.H - t.h) / t.b := by
    simp only [k] at hk
    omega
  have := t.hB
  have := t.hb
  rw [box_tile]
  simp only [segHi, if_pos hj']
  omega

/-- Near the top of a tile of row `k` there are only sites of that tile and of A. -/
theorem top_near {v : Interface.Pt} (hv : v ∈ Interface.tiles t.w t.k) (hk : v.2 = t.k)
    {y : Site t.L} (hy : rad (t.top v) y ≤ 4) :
    (t.H ≤ y.2.val ∧ (t.tc y).1 = v.1) ∨ t.tc y = v := by
  have h1 := t.box_size (Or.inl hv)
  have h2 := t.box_top hv hk
  have := t.hb
  have := t.hB
  simp only [rad, top, max_le_iff] at hy
  by_cases h : t.H ≤ y.2.val
  · refine Or.inl ⟨h, ?_⟩
    obtain ⟨i, j, hi, hj, rfl⟩ := t.exists_of_tile hv
    rw [box_tile] at h1 hy
    simp only at h1 hy
    exact (t.tc_fst_iff hi y).2 (by omega)
  · refine Or.inr (t.tc_of_mem_box (Or.inl hv) ?_)
    simp only [Box.sites, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

/-- Size of the middle part of the top row. -/
theorem top_size {v : Interface.Pt} (hv : v ∈ Interface.tiles t.w t.k) (_hk : v.2 = t.k) :
    (t.top v).x0 + (t.b - 16) ≤ (t.top v).x1 + 1 ∧ (t.top v).x1 < t.L := by
  have h1 := t.box_size (Or.inl hv)
  have := t.hb
  simp only [top]
  omega

end Tiling
end A43.Entropy
