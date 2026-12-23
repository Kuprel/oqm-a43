import A43.Entropy.Words
import A43.Clifford.Pauli

/-!
# Averaged gates on functions of a Pauli string

`twirl e c` replaces `c x` by its mean over the fifteen nonidentity settings of
the two cells of `e` whenever `x` is not the identity there. On a normalized
swap word `sw S` this is the rule of `pull`. So a bound of a function by a
weighted sum of swap words is preserved when the weights are pushed forward.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Cell := Bool × Bool
/-- The identity setting of one cell. -/
abbrev idc : Cell := (false, false)

/-- The Pauli factor of a string at one site. -/
def cell (x : Label V) (v : V) : Cell := (x.1 v, x.2 v)

/-- Overwrite the two cells of an edge. -/
def put2 (x : Label V) (e : V × V) (p : Cell × Cell) : Label V :=
  (fun w => if w = e.1 then p.1.1 else if w = e.2 then p.2.1 else x.1 w,
   fun w => if w = e.1 then p.1.2 else if w = e.2 then p.2.2 else x.2 w)

theorem label_ext {x y : Label V} (h : ∀ v, cell x v = cell y v) : x = y :=
  Prod.ext (funext fun v => congrArg Prod.fst (h v)) (funext fun v => congrArg Prod.snd (h v))

@[simp] theorem cell_put2_fst (x : Label V) (e p) : cell (put2 x e p) e.1 = p.1 := by
  simp [cell, put2]
theorem cell_put2_snd {e : V × V} (he : e.1 ≠ e.2) (x : Label V) (p) :
    cell (put2 x e p) e.2 = p.2 := by
  simp [cell, put2, he.symm]
theorem cell_put2_of_ne {e : V × V} {w : V} (h1 : w ≠ e.1) (h2 : w ≠ e.2) (x : Label V) (p) :
    cell (put2 x e p) w = cell x w := by
  simp [cell, put2, h1, h2]

theorem put2_self {e : V × V} (x : Label V) : put2 x e (cell x e.1, cell x e.2) = x := by
  refine label_ext fun v => ?_
  by_cases h1 : v = e.1
  · subst h1; simp
  · by_cases h2 : v = e.2
    · subst h2
      simp [cell, put2, h1]
    · exact cell_put2_of_ne h1 h2 x _

/-- Average over the nonidentity settings of a pair of cells. -/
def twirl (e : V × V) (c : Label V → ℝ) (x : Label V) : ℝ :=
  if cell x e.1 = idc ∧ cell x e.2 = idc then c x
  else 1 / 15 * ∑ p ∈ univ.erase (idc, idc), c (put2 x e p)

def twirls (l : List (V × V)) (c : Label V → ℝ) : Label V → ℝ :=
  l.foldl (fun c e => twirl e c) c

@[simp] theorem twirls_nil (c : Label V → ℝ) : twirls [] c = c := rfl
@[simp] theorem twirls_cons (e : V × V) (l) (c : Label V → ℝ) :
    twirls (e :: l) c = twirls l (twirl e c) := rfl
theorem twirls_append (l l' : List (V × V)) (c : Label V → ℝ) :
    twirls (l ++ l') c = twirls l' (twirls l c) := by
  simp [twirls, List.foldl_append]

theorem twirl_mono {e : V × V} {c d : Label V → ℝ} (h : ∀ x, c x ≤ d x) (x) :
    twirl e c x ≤ twirl e d x := by
  unfold twirl
  split_ifs
  · exact h x
  · exact mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => h _) (by norm_num)

theorem twirl_nonneg {e : V × V} {c : Label V → ℝ} (h : ∀ x, 0 ≤ c x) (x) : 0 ≤ twirl e c x := by
  unfold twirl
  split_ifs
  · exact h x
  · exact mul_nonneg (by norm_num) (sum_nonneg fun p _ => h _)

theorem twirls_nonneg {l : List (V × V)} {c : Label V → ℝ} (h : ∀ x, 0 ≤ c x) (x) :
    0 ≤ twirls l c x := by
  induction l generalizing c with
  | nil => exact h x
  | cons e l ih => exact ih (twirl_nonneg h)

theorem twirl_sum {ι : Type} (s : Finset ι) (e : V × V) (a : ι → ℝ) (c : ι → Label V → ℝ) (x) :
    twirl e (fun x => ∑ i ∈ s, a i * c i x) x = ∑ i ∈ s, a i * twirl e (c i) x := by
  unfold twirl
  split_ifs
  · rfl
  · rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_sum]
    ring

/-- A factor that does not look at the pair comes out of the average. -/
theorem twirl_mul {e : V × V} {g : Label V → ℝ} (hg : ∀ x p, g (put2 x e p) = g x)
    (c : Label V → ℝ) (x) : twirl e (fun x => g x * c x) x = g x * twirl e c x := by
  unfold twirl
  split_ifs
  · rfl
  · simp only [hg]
    rw [← mul_sum]
    ring

theorem twirls_mul {l : List (V × V)} {g : Label V → ℝ}
    (hg : ∀ e ∈ l, ∀ x p, g (put2 x e p) = g x) (c : Label V → ℝ) (x) :
    twirls l (fun x => g x * c x) x = g x * twirls l c x := by
  induction l generalizing c with
  | nil => rfl
  | cons e l ih =>
    rw [twirls_cons, twirls_cons, ← ih fun f hf => hg f (List.mem_cons_of_mem _ hf)]
    congr 1
    exact funext (twirl_mul (hg e List.mem_cons_self) c)

/-! ### Swap words -/

/-- One site of a normalized swap word. -/
def loc (b : Bool) (c : Cell) : ℝ := if b then 1 / 2 else if c = idc then 1 else 0

/-- The normalized swap word: `2^-|S|` on the strings supported in `S`. -/
def sw (S : Spins V) (x : Label V) : ℝ := ∏ v, loc (S v) (cell x v)

theorem loc_nonneg (b c) : 0 ≤ loc b c := by unfold loc; split_ifs <;> norm_num
theorem sw_nonneg (S : Spins V) (x) : 0 ≤ sw S x := prod_nonneg fun v _ => loc_nonneg _ _

/-- A string in the support of a swap word is the identity off the swapped sites. -/
theorem sw_support {S : Spins V} {x : Label V} (h : sw S x ≠ 0) {v : V} (hv : cell x v ≠ idc) :
    S v = true := by
  by_contra hS
  exact h (prod_eq_zero (mem_univ v) (by simp [loc, hS, hv]))

/-- The averaged gate acts on swap words by the rule of `pull`. -/
theorem twirl_sw {e : V × V} (he : e.1 ≠ e.2) (S : Spins V) (x : Label V) :
    twirl e (sw S) x = pull e (fun S => sw S x) S := by
  have h : ∀ (S : Spins V) (x : Label V), sw S x =
      loc (S e.1) (cell x e.1) * loc (S e.2) (cell x e.2) *
        ∏ w ∈ univ \ {e.1, e.2}, loc (S w) (cell x w) := fun S x => Entropy.prod_pair he _
  have h1 : ∀ b, ∏ w ∈ univ \ {e.1, e.2}, loc (level e b S w) (cell x w) =
      ∏ w ∈ univ \ {e.1, e.2}, loc (S w) (cell x w) := fun b =>
    prod_level S b fun w c => loc c (cell x w)
  have h2 : ∀ p, ∏ w ∈ univ \ {e.1, e.2}, loc (S w) (cell (put2 x e p) w) =
      ∏ w ∈ univ \ {e.1, e.2}, loc (S w) (cell x w) := by
    intro p
    refine prod_congr rfl fun w hw => ?_
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton, not_or] at hw
    rw [cell_put2_of_ne hw.1 hw.2]
  unfold twirl pull
  simp only [h, h1, h2, level_fst, level_snd, cell_put2_fst, cell_put2_snd he]
  generalize ∏ w ∈ univ \ {e.1, e.2}, loc (S w) (cell x w) = r
  rw [← sum_mul]
  have h3 : ∀ f : Cell × Cell → ℝ, ∑ p ∈ univ.erase (idc, idc), f p = (∑ p, f p) - f (idc, idc) :=
    fun f => by rw [← sum_erase_add univ f (mem_univ (idc, idc)), add_sub_cancel_right]
  rw [h3]
  have h4 : ∀ b, ∑ c, loc b c = if b then 2 else 1 := by
    intro b
    cases b
    · simp [loc]
    · simp [loc]
      norm_num
  have h5 : ∑ p : Cell × Cell, loc (S e.1) p.1 * loc (S e.2) p.2 =
      (if S e.1 then 2 else 1) * (if S e.2 then 2 else 1) := by
    rw [Fintype.sum_prod_type, ← h4, ← h4, sum_mul_sum]
  rw [h5]
  by_cases c1 : cell x e.1 = idc <;> by_cases c2 : cell x e.2 = idc <;>
    cases S e.1 <;> cases S e.2 <;> simp [loc, c1, c2] <;> ring

/-! ### Domination by weighted swap words -/

/-- `c` is at most the weighted sum of swap words, string by string. -/
def Dom (c : Label V → ℝ) (a : Spins V → ℝ) : Prop := ∀ x, c x ≤ ∑ S, a S * sw S x

theorem Dom.twirl {e : V × V} (he : e.1 ≠ e.2) {c : Label V → ℝ} {a : Spins V → ℝ}
    (h : Dom c a) : Dom (twirl e c) (push e a) := by
  intro x
  rw [sum_push]
  refine (twirl_mono h x).trans (le_of_eq ?_)
  rw [twirl_sum univ e a sw x]
  exact sum_congr rfl fun S _ => by rw [twirl_sw he]

theorem Dom.twirls {l : List (V × V)} (hl : ∀ e ∈ l, e.1 ≠ e.2) {c : Label V → ℝ}
    {a : Spins V → ℝ} (h : Dom c a) : Dom (twirls l c) (pushes l a) := by
  induction l generalizing a c with
  | nil => exact h
  | cons e l ih =>
    exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) (h.twirl (hl e List.mem_cons_self))

/-- Words that cannot carry a string on which `c` is nonzero may be dropped. -/
theorem Dom.filter {c : Label V → ℝ} {a : Spins V → ℝ} (h : Dom c a) (P : Spins V → Prop)
    [DecidablePred P] (ha : ∀ S, 0 ≤ a S)
    (hP : ∀ x S, c x ≠ 0 → (∀ v, cell x v ≠ idc → S v = true) → P S) :
    Dom c (fun S => if P S then a S else 0) := by
  intro x
  by_cases h0 : c x = 0
  · rw [h0]
    refine sum_nonneg fun S _ => mul_nonneg ?_ (sw_nonneg S x)
    dsimp only
    split_ifs
    exacts [ha S, le_rfl]
  · refine (h x).trans (le_of_eq (sum_congr rfl fun S _ => ?_))
    dsimp only
    by_cases hs : sw S x = 0
    · rw [hs, mul_zero, mul_zero]
    · rw [if_pos (hP x S h0 fun v hv => sw_support hs hv)]

/-! ### Where the support can go -/

/-- The edges of a list do not share sites. -/
def Apart (l : List (V × V)) : Prop :=
  l.Pairwise fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

/-- `v` and `w` are equal or joined by an edge of the list. -/
def Linked (l : List (V × V)) (v w : V) : Prop := v = w ∨ (v, w) ∈ l ∨ (w, v) ∈ l

/-- Nonidentity cells move by at most one edge in a layer and never disappear. -/
theorem twirls_support {l : List (V × V)} (hd : Apart l) (hl : ∀ e ∈ l, e.1 ≠ e.2)
    {c : Label V → ℝ} {x : Label V} (h : twirls l c x ≠ 0) :
    ∃ y, c y ≠ 0 ∧ ∀ v, cell y v ≠ idc → ∃ w, Linked l v w ∧ cell x w ≠ idc := by
  induction l generalizing c with
  | nil => exact ⟨x, h, fun v hv => ⟨v, Or.inl rfl, hv⟩⟩
  | cons e l ih =>
    rw [Apart, List.pairwise_cons] at hd
    obtain ⟨z, hz, hzx⟩ := ih hd.2 (fun f hf => hl f (List.mem_cons_of_mem _ hf)) h
    have hlift : ∀ v, cell z v ≠ idc → ∃ w, Linked (e :: l) v w ∧ cell x w ≠ idc := by
      intro v hv
      obtain ⟨w, hw, hx⟩ := hzx v hv
      exact ⟨w, hw.imp_right (Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _)), hx⟩
    -- cells of `e` are not moved by the later edges
    have hfix : ∀ v, v = e.1 ∨ v = e.2 → cell z v ≠ idc → cell x v ≠ idc := by
      intro v hv hz
      obtain ⟨w, hw, hx⟩ := hzx v hz
      rcases hw with rfl | hw | hw
      · exact hx
      · obtain ⟨h1, h2, h3, h4⟩ := hd.1 _ hw
        rcases hv with rfl | rfl
        · exact absurd rfl h1
        · exact absurd rfl h3
      · obtain ⟨h1, h2, h3, h4⟩ := hd.1 _ hw
        rcases hv with rfl | rfl
        · exact absurd rfl h2
        · exact absurd rfl h4
    replace hz : Entropy.twirl e c z ≠ 0 := hz
    unfold Entropy.twirl at hz
    split_ifs at hz with h0
    · exact ⟨z, hz, hlift⟩
    · obtain ⟨p, -, hp⟩ := exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_mul hz)
      refine ⟨_, hp, fun v hv => ?_⟩
      by_cases hve : v = e.1 ∨ v = e.2
      · by_cases h1 : cell z e.1 = idc
        · have h2 : cell z e.2 ≠ idc := fun h2 => h0 ⟨h1, h2⟩
          refine ⟨e.2, ?_, hfix _ (Or.inr rfl) h2⟩
          rcases hve with rfl | rfl
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inl rfl
        · refine ⟨e.1, ?_, hfix _ (Or.inl rfl) h1⟩
          rcases hve with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr List.mem_cons_self)
      · push Not at hve
        exact hlift v (by rwa [cell_put2_of_ne hve.1 hve.2] at hv)

/-- Swapped and unswapped sites both move by at most one edge in a layer. -/
theorem pushes_support {l : List (V × V)} (hd : Apart l) {a : Spins V → ℝ} {T : Spins V}
    (h : pushes l a T ≠ 0) :
    ∃ S, a S ≠ 0 ∧ ∀ v, ∃ w, Linked l v w ∧ T v = S w := by
  induction l generalizing a with
  | nil => exact ⟨T, h, fun v => ⟨v, Or.inl rfl, rfl⟩⟩
  | cons e l ih =>
    rw [Apart, List.pairwise_cons] at hd
    obtain ⟨R, hR, hTR⟩ := ih hd.2 h
    obtain ⟨S, -, hS⟩ := exists_ne_zero_of_sum_ne_zero hR
    refine ⟨S, left_ne_zero_of_mul hS, fun v => ?_⟩
    obtain ⟨w, hw, hT⟩ := hTR v
    have hw' : Linked (e :: l) v w :=
      hw.imp_right (Or.imp (List.mem_cons_of_mem _) (List.mem_cons_of_mem _))
    have hp := right_ne_zero_of_mul hS
    -- `R` is `S` or one of its two levelled versions
    have hRS : R = S ∨ (S e.1 ≠ S e.2 ∧ ∃ b, R = level e b S) := by
      by_cases h1 : S e.1 = S e.2
      · rw [pull, if_pos h1] at hp
        left
        by_contra h
        exact hp (if_neg (Ne.symm h))
      · rw [pull, if_neg h1] at hp
        right
        refine ⟨h1, ?_⟩
        by_cases h2 : level e false S = R
        · exact ⟨false, h2.symm⟩
        by_cases h3 : level e true S = R
        · exact ⟨true, h3.symm⟩
        simp [h2, h3] at hp
    rcases hRS with rfl | ⟨h1, b, rfl⟩
    · exact ⟨w, hw', hT⟩
    · by_cases hwe : w = e.1 ∨ w = e.2
      · -- then `v = w`, and one end of `e` has the bit `b`
        have hvw : v = w := by
          rcases hw with rfl | hw | hw
          · rfl
          · obtain ⟨g1, g2, g3, g4⟩ := hd.1 _ hw
            rcases hwe with rfl | rfl
            · exact absurd rfl g2
            · exact absurd rfl g4
          · obtain ⟨g1, g2, g3, g4⟩ := hd.1 _ hw
            rcases hwe with rfl | rfl
            · exact absurd rfl g1
            · exact absurd rfl g3
        have hTb : T v = b := by rw [hT, level, if_pos hwe]
        subst hvw
        by_cases hb : S e.1 = b
        · refine ⟨e.1, ?_, hTb.trans hb.symm⟩
          rcases hwe with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inr List.mem_cons_self)
        · have hb2 : S e.2 = b := by
            revert h1 hb
            cases S e.1 <;> cases S e.2 <;> cases b <;> simp
          refine ⟨e.2, ?_, hTb.trans hb2.symm⟩
          rcases hwe with rfl | rfl
          · exact Or.inr (Or.inl List.mem_cons_self)
          · exact Or.inl rfl
      · exact ⟨w, hw', by rw [hT, level, if_neg hwe]⟩

end A43.Entropy
