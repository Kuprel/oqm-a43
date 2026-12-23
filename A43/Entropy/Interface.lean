import Mathlib.Data.Int.Interval
import Mathlib.Data.Set.Finite.List
import Mathlib.Tactic

/-!
# The interface between minus and plus

A colouring of the triangular lattice that is minus above a box and plus on its other sides has an
interface running from the top left corner to the top right corner. We explore it one site at a
time. The list of answers determines the walk, the walk never repeats a state, and it ends at a
fixed state, so the answer lists split the colourings into disjoint classes. Each class comes with
many adjacent minus-plus pairs (`exists_traces`), a positive fraction of which is far apart
(`exists_sparse`).
-/

noncomputable section
namespace A43.Interface

/-- Sites of the lattice: column and row. -/
abbrev Pt := ℤ × ℤ

/-- `true` is minus. Rows above `h` are minus in the columns `1..w`; everything in other columns
or in rows `≤ 0` is plus. -/
def Bdry (w h : ℕ) (σ : Pt → Bool) : Prop :=
  (∀ p : Pt, 1 ≤ p.1 → p.1 ≤ w → (h : ℤ) + 1 ≤ p.2 → σ p = true) ∧
  (∀ p : Pt, (p.1 ≤ 0 ∨ (w : ℤ) + 1 ≤ p.1 ∨ p.2 ≤ 0) → σ p = false)

/-- The free sites. -/
def tiles (w h : ℕ) : Finset Pt := Finset.Icc 1 (w : ℤ) ×ˢ Finset.Icc 1 (h : ℤ)

/-- Neighbours in the triangular lattice. -/
def Adj (u v : Pt) : Prop :=
  v - u ∈ ({(1,0), (1,1), (0,1), (-1,0), (-1,-1), (0,-1)} : Finset Pt)

/-- What an exploration records: sites seen minus, sites seen plus, and minus-plus pairs. -/
structure Trace where
  /-- Queried tiles that are minus. -/
  neg : Finset Pt
  /-- Queried tiles that are plus. -/
  pos : Finset Pt
  /-- Visited minus-plus pairs. -/
  pairs : Finset (Pt × Pt)

theorem adj_iff (u v : Pt) : Adj u v ↔
    (v.1 - u.1 = 1 ∧ v.2 - u.2 = 0) ∨ (v.1 - u.1 = 1 ∧ v.2 - u.2 = 1) ∨
    (v.1 - u.1 = 0 ∧ v.2 - u.2 = 1) ∨ (v.1 - u.1 = -1 ∧ v.2 - u.2 = 0) ∨
    (v.1 - u.1 = -1 ∧ v.2 - u.2 = -1) ∨ (v.1 - u.1 = 0 ∧ v.2 - u.2 = -1) := by
  simp only [Adj, Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub]

/-! ### The machine -/

/-- Rotation of a direction by a sixth of a turn, counterclockwise. -/
def rot (d : Pt) : Pt := (d.1 - d.2, d.1)

/-- The site to look at next: the common neighbour on the left of the pair. -/
def query (s : Pt × Pt) : Pt := s.1 + rot (s.2 - s.1)

/-- The next state, given the answer. -/
def step (b : Bool) (s : Pt × Pt) : Pt × Pt := if b then (query s, s.2) else (s.1, query s)

/-- The first state, at the top left corner. -/
def start (h : ℕ) : Pt × Pt := ((1, (h : ℤ) + 1), (0, (h : ℤ) + 1))

/-- The last state, at the top right corner. -/
def goal (w h : ℕ) : Pt × Pt := (((w : ℤ), (h : ℤ) + 1), ((w : ℤ) + 1, (h : ℤ) + 1))

/-- The states visited with a given list of answers. -/
def states (h : ℕ) (γ : List Bool) : ℕ → Pt × Pt
  | 0 => start h
  | i + 1 => step (γ.getD i false) (states h γ i)

/-- The record of the run with a given list of answers. -/
def trace (w h : ℕ) (γ : List Bool) : Trace where
  neg := (((Finset.range γ.length).filter fun i => γ.getD i false = true).image
    fun i => query (states h γ i)).filter fun p => p ∈ tiles w h
  pos := (((Finset.range γ.length).filter fun i => ¬ γ.getD i false = true).image
    fun i => query (states h γ i)).filter fun p => p ∈ tiles w h
  pairs := ((Finset.range (γ.length + 1)).image (states h γ)).filter
    fun q => 1 ≤ q.1.1 ∧ q.1.1 ≤ w ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ w

/-- The next state when `σ` answers. -/
def next (σ : Pt → Bool) (s : Pt × Pt) : Pt × Pt := step (σ (query s)) s

/-- The walk when `σ` answers. -/
def walk (σ : Pt → Bool) (h : ℕ) : ℕ → Pt × Pt
  | 0 => start h
  | i + 1 => next σ (walk σ h i)

/-- The first `n` answers of `σ`. -/
def code (σ : Pt → Bool) (h n : ℕ) : List Bool :=
  (List.range n).map fun i => σ (query (walk σ h i))

theorem query_fst (s : Pt × Pt) : (query s).1 = s.2.1 - s.2.2 + s.1.2 := by
  simp only [query, rot, Prod.fst_add, Prod.fst_sub, Prod.snd_sub]; ring

theorem query_snd (s : Pt × Pt) : (query s).2 = s.2.1 - s.1.1 + s.1.2 := by
  simp only [query, rot, Prod.snd_add, Prod.fst_sub]; ring

variable {σ : Pt → Bool} {w h n : ℕ} {s : Pt × Pt}

theorem next_true (ht : σ (query s) = true) : next σ s = (query s, s.2) := by
  simp [next, step, ht]

theorem next_false (ht : σ (query s) = false) : next σ s = (s.1, query s) := by
  simp [next, step, ht]

/-! ### Invariant and reversibility -/

/-- A state is a minus site next to a plus site. -/
structure Good (σ : Pt → Bool) (s : Pt × Pt) : Prop where
  neg : σ s.1 = true
  pos : σ s.2 = false
  adj : Adj s.1 s.2

theorem good_next (g : Good σ s) : Good σ (next σ s) := by
  obtain ⟨a, b, c⟩ := g
  rw [adj_iff] at c
  have e1 := query_fst s
  have e2 := query_snd s
  cases ht : σ (query s)
  · rw [next_false ht]
    refine ⟨a, ht, ?_⟩
    rw [adj_iff]; dsimp only; omega
  · rw [next_true ht]
    refine ⟨ht, b, ?_⟩
    rw [adj_iff]; dsimp only; omega

/-- The site that was exchanged in the last step. -/
def back (s : Pt × Pt) : Pt := (s.1.1 + s.2.2 - s.1.2, s.2.2 - s.2.1 + s.1.1)

/-- The previous state. -/
def prev (σ : Pt → Bool) (s : Pt × Pt) : Pt × Pt :=
  if σ (back s) then (back s, s.2) else (s.1, back s)

theorem prev_next (g : Good σ s) : prev σ (next σ s) = s := by
  have e1 := query_fst s
  have e2 := query_snd s
  cases ht : σ (query s)
  · rw [next_false ht]
    have : back (s.1, query s) = s.2 := by
      ext <;> simp only [back] <;> omega
    simp [prev, this, g.pos]
  · rw [next_true ht]
    have : back (query s, s.2) = s.1 := by
      ext <;> simp only [back] <;> omega
    simp [prev, this, g.neg]

theorem minus_box (hσ : Bdry w h σ) {p : Pt} (hp : σ p = true) :
    1 ≤ p.1 ∧ p.1 ≤ w ∧ 1 ≤ p.2 := by
  by_contra hc
  have := hσ.2 p (by omega)
  simp [hp] at this

theorem plus_box (hσ : Bdry w h σ) {p : Pt} (hp : σ p = false) :
    p.1 ≤ 0 ∨ (w : ℤ) + 1 ≤ p.1 ∨ p.2 ≤ h := by
  by_contra hc
  have := hσ.1 p (by omega) (by omega) (by omega)
  simp [hp] at this

theorem good_walk (hσ : Bdry w h σ) (hw : 1 ≤ w) : ∀ i, Good σ (walk σ h i)
  | 0 => ⟨hσ.1 _ le_rfl (by simpa [walk, start] using hw) le_rfl, hσ.2 _ (Or.inl le_rfl), by
      rw [adj_iff]; simp [walk, start]⟩
  | i + 1 => good_next (good_walk hσ hw i)

/-- A repeated state forces an earlier visit to row `h + 2`. -/
theorem walk_eq (hσ : Bdry w h σ) (hw : 1 ≤ w) : ∀ i j, i < j → walk σ h i = walk σ h j →
    ∃ k < j, (walk σ h k).1.2 = (h : ℤ) + 2
  | _, 0, hij, _ => absurd hij (Nat.not_lt_zero _)
  | 0, j + 1, _, e => ⟨j, by omega, by
      have p : prev σ (walk σ h (j + 1)) = walk σ h j := prev_next (good_walk hσ hw j)
      have b : back (start h) = (1, (h : ℤ) + 2) := by
        ext <;> simp only [back, start] <;> ring
      have m : σ (1, (h : ℤ) + 2) = true :=
        hσ.1 _ le_rfl (by simpa using hw) (by dsimp only; omega)
      rw [← p, ← e]
      simp [walk, prev, b, m]⟩
  | i + 1, j + 1, hij, e => by
      have e' : walk σ h i = walk σ h j := by
        rw [← prev_next (good_walk hσ hw i), ← prev_next (good_walk hσ hw j)]
        exact congrArg (prev σ) e
      obtain ⟨k, hk, hk'⟩ := walk_eq hσ hw i j (by omega) e'
      exact ⟨k, by omega, hk'⟩

/-! ### The walk reaches the goal -/

/-- A finite set containing all states up to row `h + 1`. -/
def box (w h : ℕ) : Finset (Pt × Pt) :=
  (Finset.Icc 1 (w : ℤ) ×ˢ Finset.Icc 1 ((h : ℤ) + 1)) ×ˢ
    (Finset.Icc 0 ((w : ℤ) + 1) ×ˢ Finset.Icc 0 ((h : ℤ) + 2))

theorem mem_box (hσ : Bdry w h σ) (g : Good σ s) (hl : s.1.2 ≤ (h : ℤ) + 1) : s ∈ box w h := by
  have a := minus_box hσ g.neg
  have c := (adj_iff _ _).1 g.adj
  simp only [box, Finset.mem_product, Finset.mem_Icc]
  omega

theorem exists_exit (hσ : Bdry w h σ) (hw : 1 ≤ w) : ∃ m, (h : ℤ) + 2 ≤ (walk σ h m).1.2 := by
  by_contra hc
  push Not at hc
  have key : ∀ i j, i < j → walk σ h i ≠ walk σ h j := by
    intro i j l e
    obtain ⟨k, _, hk⟩ := walk_eq hσ hw i j l e
    have := hc k
    omega
  have inj : Function.Injective (walk σ h) := by
    intro i j e
    by_contra hne
    rcases lt_or_gt_of_ne hne with l | l
    · exact key i j l e
    · exact key j i l e.symm
  have fin : (Set.range (walk σ h)).Finite := (box w h).finite_toSet.subset (by
    rintro _ ⟨i, rfl⟩
    exact mem_box hσ (good_walk hσ hw i) (by have := hc i; omega))
  exact Set.infinite_range_of_injective inj fin

/-- The walk is at the goal for the first time at time `n`, and was never above row `h + 1`. -/
structure Visit (σ : Pt → Bool) (w h n : ℕ) : Prop where
  here : walk σ h n = goal w h
  first : ∀ i < n, walk σ h i ≠ goal w h
  low : ∀ i ≤ n, (walk σ h i).1.2 ≤ (h : ℤ) + 1

theorem exists_visit (hσ : Bdry w h σ) (hw : 1 ≤ w) : ∃ n, Visit σ w h n := by
  classical
  have ex := exists_exit hσ hw
  obtain ⟨m, hm, hlt⟩ : ∃ m, (h : ℤ) + 2 ≤ (walk σ h m).1.2 ∧
      ∀ i < m, (walk σ h i).1.2 ≤ (h : ℤ) + 1 :=
    ⟨Nat.find ex, Nat.find_spec ex, fun i hi => by have := Nat.find_min ex hi; omega⟩
  suffices H : ∃ k < m, walk σ h k = goal w h by
    obtain ⟨k, hk, hg⟩ := H
    have ex' : ∃ k, walk σ h k = goal w h := ⟨k, hg⟩
    have hle : Nat.find ex' ≤ k := Nat.find_min' ex' hg
    exact ⟨Nat.find ex', Nat.find_spec ex', fun i hi => Nat.find_min ex' hi,
      fun i hi => hlt i (by omega)⟩
  rcases m with _ | k
  · simp [walk, start] at hm
  have g := good_walk hσ hw k
  have hk := hlt k (by omega)
  change (h : ℤ) + 2 ≤ (next σ (walk σ h k)).1.2 at hm
  have e2 := query_snd (walk σ h k)
  have a := minus_box hσ g.neg
  have b := plus_box hσ g.pos
  have c := (adj_iff _ _).1 g.adj
  cases ht : σ (query (walk σ h k))
  · rw [next_false ht] at hm
    dsimp only at hm
    omega
  rw [next_true ht] at hm
  dsimp only at hm
  by_cases hd : (walk σ h k).2.2 = (walk σ h k).1.2
  · refine ⟨k, by omega, ?_⟩
    ext <;> simp only [goal] <;> omega
  · rcases k with _ | k
    · simp [walk, start] at hd
    refine ⟨k, by omega, ?_⟩
    have p : prev σ (walk σ h (k + 1)) = walk σ h k := prev_next (good_walk hσ hw k)
    have bk : back (walk σ h (k + 1)) = ((w : ℤ) + 1, (h : ℤ) + 1) := by
      ext <;> simp only [back] <;> omega
    have hf : σ ((w : ℤ) + 1, (h : ℤ) + 1) = false := hσ.2 _ (Or.inr (Or.inl le_rfl))
    rw [← p, prev, bk, hf]
    ext <;> simp only [goal, Bool.false_eq_true, if_false] <;> omega

theorem walk_injOn (hσ : Bdry w h σ) (hw : 1 ≤ w) (hn : Visit σ w h n) :
    Set.InjOn (walk σ h) (Finset.range (n + 1)) := by
  have key : ∀ i j, i < j → j ≤ n → walk σ h i ≠ walk σ h j := by
    intro i j l hj e
    obtain ⟨k, hk, hk'⟩ := walk_eq hσ hw i j l e
    have := hn.low k (by omega)
    omega
  intro i hi j hj e
  simp only [Finset.coe_range, Set.mem_Iio] at hi hj
  by_contra hne
  rcases lt_or_gt_of_ne hne with l | l
  · exact key i j l (by omega) e
  · exact key j i l (by omega) e.symm

theorem visit_le (hσ : Bdry w h σ) (hw : 1 ≤ w) (hn : Visit σ w h n) : n ≤ (box w h).card := by
  have := Finset.card_le_card_of_injOn (s := Finset.range (n + 1)) (t := box w h) (walk σ h)
    (fun i hi => mem_box hσ (good_walk hσ hw i) (hn.low i (by
      simp only [Finset.coe_range, Set.mem_Iio] at hi; omega))) (walk_injOn hσ hw hn)
  rw [Finset.card_range] at this
  omega

/-! ### From colourings to answer lists -/

theorem length_code (σ : Pt → Bool) (h n : ℕ) : (code σ h n).length = n := by simp [code]

theorem getD_code {i : ℕ} (hi : i < n) :
    (code σ h n).getD i false = σ (query (walk σ h i)) := by
  simp [code, List.getD, hi]

theorem states_code : ∀ i ≤ n, states h (code σ h n) i = walk σ h i
  | 0, _ => rfl
  | i + 1, hi => by
      rw [states, states_code i (by omega), getD_code (by omega)]; rfl

theorem mem_neg {p : Pt} : p ∈ (trace w h (code σ h n)).neg ↔
    (∃ i < n, query (walk σ h i) = p) ∧ σ p = true ∧ p ∈ tiles w h := by
  simp only [trace, Finset.mem_filter, Finset.mem_image, Finset.mem_range, length_code]
  constructor
  · rintro ⟨⟨i, ⟨hi, hb⟩, e⟩, ht⟩
    rw [states_code i hi.le] at e
    rw [getD_code hi, e] at hb
    exact ⟨⟨i, hi, e⟩, hb, ht⟩
  · rintro ⟨⟨i, hi, e⟩, hb, ht⟩
    exact ⟨⟨i, ⟨hi, by rw [getD_code hi, e, hb]⟩, by rw [states_code i hi.le, e]⟩, ht⟩

theorem mem_pos {p : Pt} : p ∈ (trace w h (code σ h n)).pos ↔
    (∃ i < n, query (walk σ h i) = p) ∧ σ p = false ∧ p ∈ tiles w h := by
  simp only [trace, Finset.mem_filter, Finset.mem_image, Finset.mem_range, length_code,
    Bool.not_eq_true]
  constructor
  · rintro ⟨⟨i, ⟨hi, hb⟩, e⟩, ht⟩
    rw [states_code i hi.le] at e
    rw [getD_code hi, e] at hb
    exact ⟨⟨i, hi, e⟩, hb, ht⟩
  · rintro ⟨⟨i, hi, e⟩, hb, ht⟩
    exact ⟨⟨i, ⟨hi, by rw [getD_code hi, e, hb]⟩, by rw [states_code i hi.le, e]⟩, ht⟩

theorem mem_pairs {q : Pt × Pt} : q ∈ (trace w h (code σ h n)).pairs ↔
    (∃ i ≤ n, walk σ h i = q) ∧ 1 ≤ q.1.1 ∧ q.1.1 ≤ w ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ w := by
  simp only [trace, Finset.mem_filter, Finset.mem_image, Finset.mem_range, length_code]
  refine and_congr_left fun _ => ⟨?_, ?_⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, by omega, by rw [← states_code i (by omega : i ≤ n), e]⟩
  · rintro ⟨i, hi, e⟩
    exact ⟨i, by omega, by rw [states_code i hi, e]⟩

theorem card_trace (w h : ℕ) (γ : List Bool) :
    (trace w h γ).neg.card + (trace w h γ).pos.card ≤ γ.length := by
  have e := Finset.card_filter_add_card_filter_not (s := Finset.range γ.length)
    (fun i => γ.getD i false = true)
  rw [Finset.card_range] at e
  rw [← e]
  exact Nat.add_le_add ((Finset.card_filter_le _ _).trans Finset.card_image_le)
    ((Finset.card_filter_le _ _).trans Finset.card_image_le)

/-- Every site of a visited state is a starting site or was queried before. -/
theorem queried (σ : Pt → Bool) (h : ℕ) : ∀ i,
    ((walk σ h i).1 = (start h).1 ∨ ∃ j < i, query (walk σ h j) = (walk σ h i).1) ∧
    ((walk σ h i).2 = (start h).2 ∨ ∃ j < i, query (walk σ h j) = (walk σ h i).2)
  | 0 => ⟨Or.inl rfl, Or.inl rfl⟩
  | i + 1 => by
      obtain ⟨a, b⟩ := queried σ h i
      have up : ∀ p, (∃ j < i, query (walk σ h j) = p) → ∃ j < i + 1, query (walk σ h j) = p :=
        fun p ⟨j, hj, e⟩ => ⟨j, by omega, e⟩
      rw [show walk σ h (i + 1) = next σ (walk σ h i) from rfl]
      cases ht : σ (query (walk σ h i))
      · rw [next_false ht]
        exact ⟨a.imp_right (up _), Or.inr ⟨i, by omega, rfl⟩⟩
      · rw [next_true ht]
        exact ⟨Or.inr ⟨i, by omega, rfl⟩, b.imp_right (up _)⟩

/-! ### Counting the pairs -/

/-- An integer sequence with upward steps at most one takes all values in between. -/
theorem exists_hit (f : ℕ → ℤ) {k : ℤ} (h0 : f 0 ≤ k) : ∀ n, (∀ i < n, f (i + 1) ≤ f i + 1) →
    k ≤ f n → ∃ i ≤ n, f i = k
  | 0, _, hn => ⟨0, le_rfl, le_antisymm h0 hn⟩
  | n + 1, hf, hn => by
      by_cases hk : k ≤ f n
      · obtain ⟨i, hi, e⟩ := exists_hit f h0 n (fun i hi => hf i (by omega)) hk
        exact ⟨i, by omega, e⟩
      · have := hf n (by omega)
        exact ⟨n + 1, le_rfl, by omega⟩

theorem next_sum (g : Good σ s) :
    (next σ s).1.1 + (next σ s).2.1 ≤ s.1.1 + s.2.1 + 1 := by
  have e1 := query_fst s
  have c := (adj_iff _ _).1 g.adj
  cases ht : σ (query s)
  · rw [next_false ht]; dsimp only; omega
  · rw [next_true ht]; dsimp only; omega

theorem le_card_pairs (hσ : Bdry w h σ) (hw : 1 ≤ w) (hn : Visit σ w h n) :
    2 * w - 1 ≤ (trace w h (code σ h n)).pairs.card := by
  have sub : Finset.Icc (2 : ℤ) (2 * w) ⊆
      (trace w h (code σ h n)).pairs.image fun q => q.1.1 + q.2.1 := by
    intro k hk
    rw [Finset.mem_Icc] at hk
    obtain ⟨i, hi, e⟩ := exists_hit (fun i => (walk σ h i).1.1 + (walk σ h i).2.1) (k := k)
      (by simp only [walk, start]; omega) n (fun i _ => next_sum (good_walk hσ hw i))
      (by simp only [hn.here, goal]; omega)
    have a := minus_box hσ (good_walk hσ hw i).neg
    have c := (adj_iff _ _).1 (good_walk hσ hw i).adj
    exact Finset.mem_image.2 ⟨walk σ h i, mem_pairs.2 ⟨⟨i, hi, rfl⟩, by omega⟩, e⟩
  have := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Int.card_Icc] at this
  omega

theorem length_le_card_pairs (hσ : Bdry w h σ) (hw : 1 ≤ w) (hn : Visit σ w h n) :
    n + 1 ≤ (trace w h (code σ h n)).pairs.card + 4 * (h + 1) := by
  classical
  let D : Finset (ℤ × Pt) :=
    {(1, (-1, 0)), (1, (-1, -1)), ((w : ℤ), (1, 0)), ((w : ℤ), (1, 1))}
  let B : Finset (Pt × Pt) := (Finset.Icc 1 ((h : ℤ) + 1) ×ˢ D).image
    fun x => ((x.2.1, x.1), (x.2.1, x.1) + x.2.2)
  have hB : B.card ≤ 4 * (h + 1) := by
    refine Finset.card_image_le.trans ?_
    rw [Finset.card_product, Int.card_Icc, mul_comm]
    exact Nat.mul_le_mul Finset.card_le_four (by omega)
  have sub : (Finset.range (n + 1)).image (walk σ h) ⊆
      (trace w h (code σ h n)).pairs ∪ B := by
    intro q hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hq
    rw [Finset.mem_range] at hi
    have a := minus_box hσ (good_walk hσ hw i).neg
    have c := (adj_iff _ _).1 (good_walk hσ hw i).adj
    have l := hn.low i (by omega)
    rw [Finset.mem_union]
    by_cases hc : 1 ≤ (walk σ h i).2.1 ∧ (walk σ h i).2.1 ≤ w
    · exact Or.inl (mem_pairs.2 ⟨⟨i, by omega, rfl⟩, by omega⟩)
    · refine Or.inr (Finset.mem_image.2
        ⟨((walk σ h i).1.2, (walk σ h i).1.1, (walk σ h i).2 - (walk σ h i).1), ?_, ?_⟩)
      · simp only [D, Finset.mem_product, Finset.mem_Icc, Finset.mem_insert,
          Finset.mem_singleton, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub]
        omega
      · simp
  have := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn (walk_injOn hσ hw hn), Finset.card_range] at this
  exact this.trans ((Finset.card_union_le _ _).trans (Nat.add_le_add_left hB _))

/-- Every recorded pair is adjacent, minus-plus, and was queried unless it is on the boundary. -/
theorem pairs_spec (hσ : Bdry w h σ) (hw : 1 ≤ w) (hn : Visit σ w h n) {q : Pt × Pt}
    (hq : q ∈ (trace w h (code σ h n)).pairs) :
    Adj q.1 q.2 ∧ 1 ≤ q.1.1 ∧ q.1.1 ≤ w ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ w ∧
      (q.1 ∈ (trace w h (code σ h n)).neg ∨ q.1.2 = (h : ℤ) + 1) ∧
      (q.2 ∈ (trace w h (code σ h n)).pos ∨ q.2.2 = 0) := by
  obtain ⟨⟨i, hi, rfl⟩, h1, h2, h3, h4⟩ := mem_pairs.1 hq
  have g := good_walk hσ hw i
  have a := minus_box hσ g.neg
  have b := plus_box hσ g.pos
  have c := (adj_iff _ _).1 g.adj
  have l := hn.low i hi
  obtain ⟨qu, qv⟩ := queried σ h i
  refine ⟨g.adj, h1, h2, h3, h4, ?_, ?_⟩
  · by_cases e : (walk σ h i).1.2 = (h : ℤ) + 1
    · exact Or.inr e
    · rcases qu with e' | ⟨j, hj, e'⟩
      · exact absurd (by rw [e']; rfl) e
      · exact Or.inl (mem_neg.2 ⟨⟨j, by omega, e'⟩, g.neg, by
          simp only [tiles, Finset.mem_product, Finset.mem_Icc]; omega⟩)
  · by_cases e : (walk σ h i).2.2 = 0
    · exact Or.inr e
    · rcases qv with e' | ⟨j, hj, e'⟩
      · rw [e'] at h3
        simp [start] at h3
      · exact Or.inl (mem_pos.2 ⟨⟨j, by omega, e'⟩, g.pos, by
          simp only [tiles, Finset.mem_product, Finset.mem_Icc]; omega⟩)

/-! ### Main statements -/

/-- Two colourings with the same boundary agree on a site if they agree on the tiles. -/
theorem agree {τ : Pt → Bool} (hσ : Bdry w h σ) (hτ : Bdry w h τ) {p : Pt}
    (ht : p ∈ tiles w h → σ p = τ p) : σ p = τ p := by
  by_cases hp : p ∈ tiles w h
  · exact ht hp
  · simp only [tiles, Finset.mem_product, Finset.mem_Icc] at hp
    by_cases hc : p.1 ≤ 0 ∨ (w : ℤ) + 1 ≤ p.1 ∨ p.2 ≤ 0
    · rw [hσ.2 p hc, hτ.2 p hc]
    · rw [hσ.1 p (by omega) (by omega) (by omega), hτ.1 p (by omega) (by omega) (by omega)]

/-- The interface: every colouring follows exactly one trace, and every trace has a number of
minus-plus pairs that is at least linear in `w` and comparable with its length. -/
theorem exists_traces (w h : ℕ) (hw : 1 ≤ w) :
    ∃ (Γ : Finset (List Bool)) (tr : List Bool → Trace),
      (∀ σ, Bdry w h σ → ∃! γ, γ ∈ Γ ∧ (∀ p ∈ (tr γ).neg, σ p = true) ∧
        (∀ p ∈ (tr γ).pos, σ p = false)) ∧
      ∀ γ ∈ Γ, (tr γ).neg ⊆ tiles w h ∧ (tr γ).pos ⊆ tiles w h ∧
        (tr γ).neg.card + (tr γ).pos.card ≤ γ.length ∧
        (∀ q ∈ (tr γ).pairs, Adj q.1 q.2 ∧ 1 ≤ q.1.1 ∧ q.1.1 ≤ w ∧ 1 ≤ q.2.1 ∧ q.2.1 ≤ w ∧
          (q.1 ∈ (tr γ).neg ∨ q.1.2 = (h : ℤ) + 1) ∧ (q.2 ∈ (tr γ).pos ∨ q.2.2 = 0)) ∧
        2 * w - 1 ≤ (tr γ).pairs.card ∧
        γ.length ≤ (tr γ).pairs.card + 4 * (h + 2) := by
  have fin : {γ | ∃ σ n, Bdry w h σ ∧ Visit σ w h n ∧ γ = code σ h n}.Finite := by
    refine (List.finite_length_le Bool (box w h).card).subset ?_
    rintro _ ⟨σ, n, hσ, hn, rfl⟩
    rw [Set.mem_ofPred_eq, length_code]
    exact visit_le hσ hw hn
  refine ⟨fin.toFinset, trace w h, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨n, hn⟩ := exists_visit hσ hw
    refine ⟨code σ h n, ⟨fin.mem_toFinset.2 ⟨σ, n, hσ, hn, rfl⟩,
      fun p hp => (mem_neg.1 hp).2.1, fun p hp => (mem_pos.1 hp).2.1⟩, ?_⟩
    rintro γ ⟨hγ, hneg, hpos⟩
    obtain ⟨τ, m, hτ, hm, rfl⟩ := fin.mem_toFinset.1 hγ
    have ans : ∀ i < m, σ (query (walk τ h i)) = τ (query (walk τ h i)) := by
      intro i hi
      refine agree hσ hτ fun ht => ?_
      cases hc : τ (query (walk τ h i))
      · exact hpos _ (mem_pos.2 ⟨⟨i, hi, rfl⟩, hc, ht⟩)
      · exact hneg _ (mem_neg.2 ⟨⟨i, hi, rfl⟩, hc, ht⟩)
    have same : ∀ i ≤ m, walk σ h i = walk τ h i := by
      intro i
      induction i with
      | zero => exact fun _ => rfl
      | succ i ih =>
        intro hi
        rw [walk, walk, ih (by omega), next, next, ans i (by omega)]
    have hmn : m = n := by
      rcases lt_trichotomy m n with l | l | l
      · exact absurd ((same m le_rfl).trans hm.here) (hn.first m l)
      · exact l
      · exact absurd ((same n l.le).symm.trans hn.here) (hm.first n l)
    subst hmn
    refine List.map_congr_left fun i hi => ?_
    rw [List.mem_range] at hi
    rw [same i hi.le, ans i hi]
  · intro γ hγ
    obtain ⟨σ, n, hσ, hn, rfl⟩ := fin.mem_toFinset.1 hγ
    refine ⟨fun p hp => (mem_neg.1 hp).2.2, fun p hp => (mem_pos.1 hp).2.2, card_trace _ _ _,
      fun q hq => pairs_spec hσ hw hn hq, le_card_pairs hσ hw hn, ?_⟩
    have := length_le_card_pairs hσ hw hn
    rw [length_code]
    omega

/-- A positive fraction of the pairs is far apart. -/
theorem exists_sparse (P : Finset (Pt × Pt)) (hP : ∀ q ∈ P, Adj q.1 q.2) (K : ℕ) (hK : 1 ≤ K) :
    ∃ Q ⊆ P, P.card ≤ 6 * K ^ 2 * Q.card ∧
      ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → (K : ℤ) ≤ |q.1.1 - q'.1.1| ∨ (K : ℤ) ≤ |q.1.2 - q'.1.2| := by
  classical
  let D : Finset Pt := {(1,0), (1,1), (0,1), (-1,0), (-1,-1), (0,-1)}
  let T : Finset (Pt × Pt) := (Finset.Ico 0 (K : ℤ) ×ˢ Finset.Ico 0 (K : ℤ)) ×ˢ D
  let f : Pt × Pt → Pt × Pt := fun q => ((q.1.1 % K, q.1.2 % K), q.2 - q.1)
  have K0 : (0 : ℤ) < K := by exact_mod_cast hK
  have hT : T.card = 6 * K ^ 2 := by
    have hD : D.card = 6 := by decide
    simp only [T, Finset.card_product, Int.card_Ico, hD, sub_zero, Int.toNat_natCast]
    ring
  have hf : ∀ q ∈ P, f q ∈ T := fun q hq => by
    simp only [T, f, Finset.mem_product, Finset.mem_Ico]
    exact ⟨⟨⟨Int.emod_nonneg _ K0.ne', Int.emod_lt_of_pos _ K0⟩,
      ⟨Int.emod_nonneg _ K0.ne', Int.emod_lt_of_pos _ K0⟩⟩, hP q hq⟩
  have ne : T.Nonempty := by
    rw [← Finset.card_pos, hT]; positivity
  obtain ⟨c, _, hc⟩ := Finset.exists_max_image T (fun c => (P.filter fun q => f q = c).card) ne
  refine ⟨P.filter fun q => f q = c, Finset.filter_subset _ _, ?_, ?_⟩
  · have := Finset.card_le_mul_card_image_of_maps_to hf _ hc
    rwa [hT, mul_comm] at this
  · intro q hq q' hq' hne
    have e : f q = f q' := (Finset.mem_filter.1 hq).2.trans (Finset.mem_filter.1 hq').2.symm
    simp only [f, Prod.ext_iff, Prod.fst_sub, Prod.snd_sub] at e
    by_contra hcon
    push Not at hcon
    have z1 := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd e.1.1.symm) hcon.1
    have z2 := Int.eq_zero_of_abs_lt_dvd (Int.ModEq.dvd e.1.2.symm) hcon.2
    apply hne
    ext <;> omega

end A43.Interface
