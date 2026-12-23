import A43.Entropy.Kinds

/-!
# The starting weights

A measured site contributes the strings `I` and `Z`. If a later average acts on
that site, `Z` may first be replaced by the mean of `X`, `Y` and `Z`, which is
`2/3` times the sum of the unswapped and the swapped factor. So the strings
before averaging are bounded by a product of swap factors, whose weights pass
the pairing bound.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Overwrite one cell. -/
def put1 (x : Label V) (i : V) (q : Cell) : Label V :=
  (Function.update x.1 i q.1, Function.update x.2 i q.2)

@[simp] theorem cell_put1_self (x : Label V) (i q) : cell (put1 x i q) i = q := by
  simp [cell, put1]
theorem cell_put1_ne {i v : V} (h : v ≠ i) (x : Label V) (q) :
    cell (put1 x i q) v = cell x v := by
  simp [cell, put1, h]

/-- Average over the nonidentity settings of one cell. -/
def rot (i : V) (c : Label V → ℝ) (x : Label V) : ℝ :=
  if cell x i = idc then c x else 1 / 3 * ∑ q ∈ univ.erase idc, c (put1 x i q)

theorem sum_cells (f : Cell → ℝ) :
    ∑ q ∈ univ.erase idc, f q = f (false, true) + f (true, false) + f (true, true) := by
  have : (univ.erase idc : Finset Cell) = {(false, true), (true, false), (true, true)} := by
    decide
  rw [this, sum_insert (by decide), sum_insert (by decide), sum_singleton]
  ring

theorem sum_duos (f : Duo → ℝ) :
    ∑ p ∈ univ.erase idd, f p = (∑ q ∈ univ.erase idc, f (idc, q)) +
      ∑ p ∈ univ.erase idc, ∑ q, f (p, q) := by
  have h1 : ∑ p ∈ univ.erase idd, f p = (∑ p, f p) - f idd := by
    rw [← sum_erase_add univ f (mem_univ idd), add_sub_cancel_right]
  have h2 : ∑ q ∈ univ.erase idc, f (idc, q) = (∑ q, f (idc, q)) - f idd := by
    rw [← sum_erase_add univ (fun q => f (idc, q)) (mem_univ idc), add_sub_cancel_right]
  have h3 : ∑ p, ∑ q, f (p, q) =
      (∑ p ∈ univ.erase idc, ∑ q, f (p, q)) + ∑ q, f (idc, q) :=
    (sum_erase_add univ (fun p => ∑ q, f (p, q)) (mem_univ idc)).symm
  rw [h1, h2, Fintype.sum_prod_type, h3]
  ring

theorem sum_duos' (f : Duo → ℝ) :
    ∑ p ∈ univ.erase idd, f p = (∑ q ∈ univ.erase idc, f (q, idc)) +
      ∑ p ∈ univ.erase idc, ∑ q, f (q, p) := by
  refine Eq.trans ?_ (sum_duos fun p => f p.swap)
  refine sum_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, b⟩ h
    simp only [mem_erase, mem_univ, and_true, ne_eq, Prod.swap, Prod.mk.injEq] at h ⊢
    tauto
  · rintro ⟨a, b⟩ h
    simp only [mem_erase, mem_univ, and_true, ne_eq, Prod.swap, Prod.mk.injEq] at h ⊢
    tauto
  all_goals simp

/-- A rotation followed by an average on an edge at that site is absorbed. -/
theorem twirl_rot {e : V × V} (he : e.1 ≠ e.2) {i : V} (hi : i = e.1 ∨ i = e.2)
    (c : Label V → ℝ) : twirl e (rot i c) = twirl e c := by
  funext x
  unfold twirl
  split_ifs with h0
  · rw [rot, if_pos]
    rcases hi with rfl | rfl
    exacts [h0.1, h0.2]
  · congr 1
    rcases hi with rfl | rfl
    · have h1 : ∀ p q, put1 (put2 x e p) e.1 q = put2 x e (q, p.2) := by
        intro p q
        refine label_ext fun v => ?_
        by_cases hv : v = e.1
        · subst hv; simp
        · rw [cell_put1_ne hv]
          by_cases hv2 : v = e.2
          · subst hv2; rw [cell_put2_snd he, cell_put2_snd he]
          · rw [cell_put2_of_ne hv hv2, cell_put2_of_ne hv hv2]
      rw [sum_duos, sum_duos]
      congr 1
      · refine sum_congr rfl fun q _ => ?_
        rw [rot, if_pos (by simp)]
      · have h2 : ∀ p ∈ univ.erase idc, ∀ q, rot e.1 c (put2 x e (p, q)) =
            1 / 3 * ∑ q' ∈ univ.erase idc, c (put2 x e (q', q)) := by
          intro p hp q
          rw [rot, if_neg (by simpa using ne_of_mem_erase hp)]
          simp only [h1]
        rw [sum_congr rfl fun p hp => sum_congr rfl fun q _ => h2 p hp q, sum_const,
          sum_comm (s := univ.erase idc)]
        simp only [← mul_sum]
        have h3 : (univ.erase idc : Finset Cell).card = 3 := by decide
        rw [h3, nsmul_eq_mul]
        push_cast
        ring
    · have h1 : ∀ p q, put1 (put2 x e p) e.2 q = put2 x e (p.1, q) := by
        intro p q
        refine label_ext fun v => ?_
        by_cases hv : v = e.2
        · subst hv; rw [cell_put1_self, cell_put2_snd he]
        · rw [cell_put1_ne hv]
          by_cases hv2 : v = e.1
          · subst hv2; simp
          · rw [cell_put2_of_ne hv2 hv, cell_put2_of_ne hv2 hv]
      rw [sum_duos', sum_duos']
      congr 1
      · refine sum_congr rfl fun q _ => ?_
        rw [rot, if_pos (by rw [cell_put2_snd he])]
      · have h2 : ∀ p ∈ univ.erase idc, ∀ q, rot e.2 c (put2 x e (q, p)) =
            1 / 3 * ∑ q' ∈ univ.erase idc, c (put2 x e (q, q')) := by
          intro p hp q
          rw [rot, if_neg (by rw [cell_put2_snd he]; exact ne_of_mem_erase hp)]
          simp only [h1]
        rw [sum_congr rfl fun p hp => sum_congr rfl fun q _ => h2 p hp q, sum_const,
          sum_comm (s := univ.erase idc)]
        simp only [← mul_sum]
        have h3 : (univ.erase idc : Finset Cell).card = 3 := by decide
        rw [h3, nsmul_eq_mul]
        push_cast
        ring

/-- Rotations away from an edge commute with its average. -/
theorem twirl_rot_comm {e : V × V} {i : V} (h1 : i ≠ e.1) (h2 : i ≠ e.2) (c : Label V → ℝ) :
    twirl e (rot i c) = rot i (twirl e c) := by
  have hp : ∀ x p q, put1 (put2 x e p) i q = put2 (put1 x i q) e p := by
    intro x p q
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
    · by_cases hv : v = i
      · subst hv; simp [put1, put2, h1, h2]
      · simp [put1, put2, hv]
  funext x
  have hc1 : ∀ p, cell (put2 x e p) i = cell x i := cell_put2_of_ne h1 h2 x
  have hc2 : ∀ q, cell (put1 x i q) e.1 = cell x e.1 := cell_put1_ne h1.symm x
  have hc3 : ∀ q, cell (put1 x i q) e.2 = cell x e.2 := cell_put1_ne h2.symm x
  unfold twirl rot
  simp only [hc1, hc2, hc3, hp]
  by_cases h3 : cell x e.1 = idc ∧ cell x e.2 = idc <;> by_cases h4 : cell x i = idc
  · simp only [h3, h4, and_self, if_true]
  · simp only [h3, h4, and_self, if_true, if_false]
  · simp only [h3, h4, if_true, if_false]
  · simp only [h3, h4, if_false]
    rw [← mul_sum, ← mul_sum, sum_comm]
    ring

theorem twirls_rot {l : List (V × V)} (hl : ∀ e ∈ l, e.1 ≠ e.2) {i : V}
    (hi : ∃ e ∈ l, i = e.1 ∨ i = e.2) (c : Label V → ℝ) : twirls l (rot i c) = twirls l c := by
  induction l generalizing c with
  | nil => simp at hi
  | cons e l ih =>
    rw [twirls_cons, twirls_cons]
    by_cases h : i = e.1 ∨ i = e.2
    · rw [twirl_rot (hl e List.mem_cons_self) h]
    · rw [not_or] at h
      rw [twirl_rot_comm h.1 h.2]
      refine ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) ?_ _
      obtain ⟨f, hf, hif⟩ := hi
      rcases List.mem_cons.mp hf with rfl | hf
      · exact absurd hif (not_or.mpr h)
      · exact ⟨f, hf, hif⟩

/-- A function of the set of nonidentity cells. -/
def SuppOnly (f : Label V → ℝ) : Prop :=
  ∀ x y, (∀ v, cell x v = idc ↔ cell y v = idc) → f x = f y

/-- Rotating a measured site. -/
theorem rot_base {f : Label V → ℝ} (hf : SuppOnly f) {k : V → Kind} {i : V} (hk : k i = .meas) :
    rot i (fun x => f x * base k x) = fun x => f x * base (Function.update k i .mixed) x := by
  have hb : ∀ (k : V → Kind) x, base k x = fac (k i) (cell x i) *
      ∏ v ∈ univ.erase i, fac (k v) (cell x v) := fun k x =>
    (mul_prod_erase univ _ (mem_univ i)).symm
  have hr : ∀ x, ∏ v ∈ univ.erase i, fac (Function.update k i .mixed v) (cell x v) =
      ∏ v ∈ univ.erase i, fac (k v) (cell x v) := fun x =>
    prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  have hr' : ∀ x q, ∏ v ∈ univ.erase i, fac (k v) (cell (put1 x i q) v) =
      ∏ v ∈ univ.erase i, fac (k v) (cell x v) := fun x q =>
    prod_congr rfl fun v hv => by rw [cell_put1_ne (ne_of_mem_erase hv)]
  funext x
  unfold rot
  split_ifs with h
  · show f x * base k x = f x * base (Function.update k i .mixed) x
    rw [hb k, hb (Function.update k i .mixed), hr, h, hk, Function.update_self]
    simp only [fac, if_true]
  · have hfx : ∀ q ∈ univ.erase idc, f (put1 x i q) = f x := by
      intro q hq
      refine hf _ _ fun v => ?_
      by_cases hv : v = i
      · subst hv
        simp only [cell_put1_self, h, ne_of_mem_erase hq]
      · rw [cell_put1_ne hv]
    have h5 : ∀ q ∈ univ.erase idc, f (put1 x i q) * base k (put1 x i q) =
        fac .meas q * (f x * ∏ v ∈ univ.erase i, fac (k v) (cell x v)) := by
      intro q hq
      rw [hfx q hq, hb k, hr', cell_put1_self, hk]
      ring
    rw [sum_congr rfl h5, ← sum_mul, sum_cells, hb (Function.update k i .mixed), hr,
      Function.update_self]
    generalize ∏ v ∈ univ.erase i, fac (k v) (cell x v) = r
    have h6 : fac .meas (false, true) + fac .meas (true, false) + fac .meas (true, true) = 1 := by
      simp [fac]
    have h7 : fac .mixed (cell x i) = 1 / 3 := by simp [fac, h]
    rw [h6, h7]
    ring

/-- Rotate all measured sites. -/
def mix (k : V → Kind) (v : V) : Kind := if k v = .meas then .mixed else k v

theorem twirls_mix {f : Label V → ℝ} (hf : SuppOnly f) (k : V → Kind) {l : List (V × V)}
    (hl : ∀ e ∈ l, e.1 ≠ e.2) (ht : ∀ v, k v = .meas → ∃ e ∈ l, v = e.1 ∨ v = e.2) :
    twirls l (fun x => f x * base k x) = twirls l fun x => f x * base (mix k) x := by
  have key : ∀ s : Finset V, twirls l (fun x => f x * base k x) =
      twirls l fun x => f x * base (fun v => if v ∈ s then mix k v else k v) x := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [ih]
      by_cases hk : k i = .meas
      · have hs : (fun v => if v ∈ s then mix k v else k v) i = .meas := by simp [hi, hk]
        rw [← twirls_rot hl (ht i hk) (fun x => f x * base (fun v => if v ∈ s then mix k v
          else k v) x), rot_base hf hs]
        congr 1
        funext x
        congr 2
        funext v
        by_cases hv : v = i
        · subst hv; simp [mix, hk]
        · simp [hv]
      · congr 1
        funext x
        congr 2
        funext v
        by_cases hv : v = i
        · subst hv; simp [mix, hk]
        · simp [hv]
  rw [key univ]
  simp

/-! ### Weights of the starting words -/

def wgt : Kind → Bool → ℝ
  | .keep, b => if b then 1 else 0
  | .none, b => if b then 0 else 1
  | _, _ => 2 / 3

theorem wgt_nonneg (k b) : 0 ≤ wgt k b := by
  cases k <;> cases b <;> norm_num [wgt]

/-- Weights of the words in a product of kept, rotated and identity sites. -/
def start (k : V → Kind) (S : Spins V) : ℝ := ∏ v, wgt (k v) (S v)

theorem start_nonneg (k : V → Kind) (S) : 0 ≤ start k S := prod_nonneg fun _ _ => wgt_nonneg _ _

theorem sum_spins (g : V → Bool → ℝ) : ∑ S : Spins V, ∏ v, g v (S v) = ∏ v, ∑ b, g v b := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

theorem base_eq {k : V → Kind} (hk : ∀ v, k v ≠ .meas) (x : Label V) :
    base k x = ∑ S, start k S * sw S x := by
  have h : ∀ S : Spins V, start k S * sw S x = ∏ v, wgt (k v) (S v) * loc (S v) (cell x v) :=
    fun S => prod_mul_distrib.symm
  simp only [h]
  rw [sum_spins fun v b => wgt (k v) b * loc b (cell x v)]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  have := hk v
  cases hkv : k v
  · simp [fac, wgt, loc]
  · exact absurd hkv this
  · by_cases h : cell x v = idc
    · simp only [fac, wgt, loc, h, if_true]; norm_num
    · simp only [fac, wgt, loc, h, if_true, if_false]; norm_num
  · simp [fac, wgt, loc]

theorem dom_start {f : Label V → ℝ} (hf : ∀ x, f x ≤ 1) {k : V → Kind}
    (hk : ∀ v, k v ≠ .meas) : Dom (fun x => f x * base k x) (start k) := by
  intro x
  rw [← base_eq hk]
  exact mul_le_of_le_one_left (base_nonneg k x) (hf x)

theorem paired_start (k : V → Kind) : Paired (start k) := by
  intro S
  have h : ∀ T : Spins V, start k T * kap S T =
      ∏ v, wgt (k v) (T v) * (if S v = T v then 1 else 1 / 2) := fun T => prod_mul_distrib.symm
  simp only [h]
  rw [sum_spins fun v b => wgt (k v) b * (if S v = b then 1 else 1 / 2)]
  refine prod_le_one (fun v _ => sum_nonneg fun b _ => mul_nonneg (wgt_nonneg _ _)
    (by split_ifs <;> norm_num)) fun v _ => ?_
  rw [Fintype.sum_bool]
  cases k v <;> cases S v <;> norm_num [wgt]

theorem sum_start {k : V → Kind} (hk : ∀ v, k v ≠ .meas) :
    ∑ S, start k S = (4 / 3) ^ (univ.filter fun v => k v = .mixed).card := by
  unfold start
  rw [sum_spins fun v b => wgt (k v) b, ← prod_const, prod_filter]
  refine prod_congr rfl fun v _ => ?_
  rw [Fintype.sum_bool]
  have := hk v
  cases hkv : k v
  · simp [wgt]
  · exact absurd hkv this
  · norm_num [wgt]
  · simp [wgt]

/-- A word with positive starting weight is swapped on kept sites and unswapped
on identity sites. -/
theorem start_ne_zero {k : V → Kind} {S : Spins V} (h : start k S ≠ 0) (v : V) :
    (k v = .keep → S v = true) ∧ (k v = .none → S v = false) := by
  have h1 := (prod_ne_zero_iff.mp h) v (mem_univ v)
  constructor <;> intro hk <;> rw [hk] at h1 <;> revert h1 <;> cases S v <;> simp [wgt]

end A43.Entropy
