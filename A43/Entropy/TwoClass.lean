import A43.Entropy.Decay
import A43.Entropy.Start

/-!
# Relaxation of the weight of a patch

`relax` is applied with two classes of edges. All edges near a patch are visited
when it grows by four layers and four sites, at the price of the starting weight
of the new sites. The edges of the full-depth core are visited when only the
depth grows, at no price. An isolated tile needs the second class only. When
nothing is known about the outside, a small exponent on the first class and a
large one on the second bound the total weight by the exponential of the rim
length times the small exponent.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

section words
variable {V : Type} [Fintype V] [DecidableEq V]

/-! ### Starting weight of sites that are not visited -/

theorem pulls_update {l : List (V × V)} {i : V} (hi : ∀ e ∈ l, i ≠ e.1 ∧ i ≠ e.2)
    {g : Spins V → ℝ} (hg : ∀ S b, g (Function.update S i b) = g S) (S : Spins V) (b : Bool) :
    pulls l g (Function.update S i b) = pulls l g S := by
  induction l generalizing S with
  | nil => exact hg S b
  | cons e l ih =>
    have hie := hi e List.mem_cons_self
    have ih := ih fun f hf => hi f (List.mem_cons_of_mem _ hf)
    have hl : ∀ c, level e c (Function.update S i b) = Function.update (level e c S) i b := by
      intro c
      funext w
      by_cases hw : w = i
      · subst hw
        simp [level, hie.1, hie.2]
      · simp [level, hw]
    simp only [pulls_cons, pull, Function.update_of_ne hie.1.symm, Function.update_of_ne hie.2.symm,
      hl, ih]

/-- One unvisited site contributes the sum of its two weights. -/
theorem sum_start_update (k : V → Kind) (i : V) {F : Spins V → ℝ}
    (hF : ∀ S b, F (Function.update S i b) = F S) :
    ∑ S, start k S * F S =
      (wgt (k i) true + wgt (k i) false) * ∑ S, start (Function.update k i .none) S * F S := by
  let fl : Spins V → Spins V := fun S => Function.update S i (!S i)
  have hfl : ∀ S, fl (fl S) = S := fun S => by simp [fl]
  have hsum : ∀ g : Spins V → ℝ, ∑ S, g S = 1 / 2 * ∑ S, (g S + g (fl S)) := by
    intro g
    have : ∑ S, g (fl S) = ∑ S, g S :=
      sum_bij' (fun S _ => fl S) (fun S _ => fl S) (fun _ _ => mem_univ _) (fun _ _ => mem_univ _)
        (fun S _ => hfl S) (fun S _ => hfl S) fun _ _ => rfl
    rw [sum_add_distrib, this]
    ring
  have hst : ∀ (k : V → Kind) S, start k S = wgt (k i) (S i) *
      ∏ v ∈ univ.erase i, wgt (k v) (S v) := fun k S => (mul_prod_erase univ _ (mem_univ i)).symm
  have hr : ∀ (k : V → Kind) S b, ∏ v ∈ univ.erase i, wgt (k v) (Function.update S i b v) =
      ∏ v ∈ univ.erase i, wgt (k v) (S v) := fun k S b =>
    prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  have hr' : ∀ S : Spins V, ∏ v ∈ univ.erase i, wgt (Function.update k i .none v) (S v) =
      ∏ v ∈ univ.erase i, wgt (k v) (S v) := fun S =>
    prod_congr rfl fun v hv => by rw [Function.update_of_ne (ne_of_mem_erase hv)]
  have hpair : ∀ (κ : Kind) (b : Bool), wgt κ b + wgt κ (!b) = wgt κ true + wgt κ false := by
    intro κ b
    cases b <;> simp [add_comm]
  rw [hsum fun S => start k S * F S, hsum fun S => start (Function.update k i .none) S * F S]
  rw [mul_left_comm, mul_sum (s := univ) (a := wgt (k i) true + wgt (k i) false)]
  congr 1
  refine sum_congr rfl fun S _ => ?_
  have h1 : start k S * F S + start k (fl S) * F (fl S) =
      (wgt (k i) (S i) + wgt (k i) (!S i)) * ((∏ v ∈ univ.erase i, wgt (k v) (S v)) * F S) := by
    simp only [fl, hst k, hr, hF, Function.update_self]
    ring
  have h2 : start (Function.update k i .none) S * F S +
      start (Function.update k i .none) (fl S) * F (fl S) =
        (∏ v ∈ univ.erase i, wgt (k v) (S v)) * F S := by
    simp only [fl, hst (Function.update k i .none), hr, hr', hF, Function.update_self]
    cases S i <;> simp [wgt]
  rw [h1, h2, hpair]

/-- Unvisited sites may be reset to the identity at a cost of `4/3` each. -/
theorem sum_start_reset (k : V → Kind) {l : List (V × V)} (s : Finset V)
    (hs : ∀ i ∈ s, ∀ e ∈ l, i ≠ e.1 ∧ i ≠ e.2) (hk : ∀ v, k v ≠ .meas) :
    ∑ S, pushes l (start k) S ≤ (4 / 3) ^ s.card *
      ∑ S, pushes l (start fun v => if v ∈ s then .none else k v) S := by
  have hp : ∀ k : V → Kind,
      ∑ S, pushes l (start k) S = ∑ S, start k S * pulls l (fun _ => 1) S := by
    intro k
    have := sum_pushes l (start k) fun _ => 1
    simpa only [mul_one] using this
  simp only [hp]
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    refine (ih fun j hj => hs j (mem_insert_of_mem hj)).trans ?_
    rw [card_insert_of_notMem hi, pow_succ, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [sum_start_update _ i fun S b => pulls_update (hs i (mem_insert_self i s))
      (fun _ _ => rfl) S b]
    have h1 : Function.update (fun v => if v ∈ s then Kind.none else k v) i .none =
        fun v => if v ∈ insert i s then Kind.none else k v := by
      funext v
      by_cases hv : v = i
      · subst hv; simp
      · simp [hv]
    rw [h1]
    refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun S _ => mul_nonneg (start_nonneg _ S)
      (?_ : 0 ≤ pulls l (fun _ => 1) S))
    · rw [if_neg hi]
      have := hk i
      cases hki : k i
      · norm_num [wgt]
      · exact absurd hki this
      · norm_num [wgt]
      · norm_num [wgt]
    · clear hp ih hs
      induction l generalizing S with
      | nil => simp
      | cons e l ih' => exact pull_nonneg (fun S => ih' S (mem_univ S)) S

end words

/-! ### Weight of a patch -/

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-- The kinds within distance `N` of the box, and the identity beyond. -/
def upto (b : Box) (N : ℕ) (k : Site L → Kind) (v : Site L) : Kind :=
  if rad b v ≤ N then k v else .none

theorem upto_ne {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas) (N : ℕ) (v) :
    upto b N k v ≠ .meas := by
  unfold upto
  split_ifs
  exacts [hk v, by simp]

theorem Sched.cone_rad (h : Sched layer T) {N t : ℕ} {e : Site L × Site L}
    (he : e ∈ cone b layer N t) : rad b e.1 ≤ N ∧ rad b e.2 ≤ N := by
  obtain ⟨s, -, hs, hin⟩ := Entropy.mem_cone.mp he
  have := rad_step b (h.mem s e hs)
  have hin : rad b e.1 + s + 1 ≤ N ∨ rad b e.2 + s + 1 ≤ N := hin
  omega

/-- Total weight of the patch of size `N` after `t` layers. -/
def Zt (b : Box) (layer : ℕ → List (Site L × Site L)) (k : Site L → Kind) (N t : ℕ) : ℝ :=
  ∑ S, pushes (cone b layer N t) (start (upto b N k)) S

theorem Zt_pos {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas) (N t : ℕ) : 0 < Zt b layer k N t :=
  sum_pushes_pos _ (start_nonneg _) (by rw [sum_start (upto_ne hk N)]; positivity)

/-- The weight before any layer. -/
theorem log_Zt_zero {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas) {s : ℕ}
    (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s) (N : ℕ) :
    Real.log (Zt b layer k N 0) - Real.log 2 ≤ ((s + 2 * N : ℕ) : ℝ) ^ 2 := by
  rw [Zt, cone_zero, pushes_nil, sum_start (upto_ne hk N), Real.log_pow]
  have h1 : (univ.filter fun v : Site L => upto b N k v = .mixed).card ≤ (s + 2 * N) ^ 2 := by
    refine (card_le_card fun v hv => ?_).trans (card_ball_le (L := L) b hx hy N)
    have := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ v, ?_⟩
    by_contra h
    rw [upto, if_neg h] at this
    cases this
  have h2 : Real.log (4 / 3) ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
    linarith
  have h3 : ((univ.filter fun v : Site L => upto b N k v = .mixed).card : ℝ) ≤
      ((s + 2 * N : ℕ) : ℝ) ^ 2 := by exact_mod_cast h1
  have h4 := Real.log_pos (one_lt_two (α := ℝ))
  nlinarith [(Nat.cast_nonneg _ :
    (0 : ℝ) ≤ (univ.filter fun v : Site L => upto b N k v = .mixed).card)]

/-- Words of the patch vanish beyond distance `N`. -/
theorem Sched.words_upto (h : Sched layer T) {k : Site L → Kind} {N : ℕ} (t : ℕ) :
    ∀ S, pushes (cone b layer N t) (start (upto b N k)) S ≠ 0 → ∀ v, N < rad b v →
      S v = false := by
  induction t with
  | zero =>
    intro S hS v hv
    rw [cone_zero, pushes_nil] at hS
    exact (start_ne_zero hS v).2 (by rw [upto, if_neg (by omega)])
  | succ t ih =>
    intro S hS v hv
    rw [cone_succ, pushes_append] at hS
    obtain ⟨S', hS', hl⟩ := pushes_support (slice_apart h N t) hS
    obtain ⟨w, hw, hvw⟩ := hl v
    have hin : ∀ e ∈ slice b layer N t, rad b e.1 ≤ N ∧ rad b e.2 ≤ N := fun e he => by
      refine h.cone_rad (b := b) (N := N) (t := t + 1) ?_
      rw [cone_succ]
      exact List.mem_append_right _ he
    have : v = w := by
      rcases hw with h1 | h1 | h1
      · exact h1
      · exact absurd (hin _ h1).1 (not_le.mpr hv)
      · exact absurd (hin _ h1).2 (not_le.mpr hv)
    rw [hvw, ← this]
    exact ih S' hS' v hv

/-- One step of relaxation in a patch. The words are unswapped beyond distance `R`. Going four
layers deeper pays for the edges near the core, and going also four sites wider pays for all
edges near the smaller patch, up to the starting weight of the new sites. -/
theorem Sched.two_step (h : Sched layer T) (v0 : Site L) {k : Site L → Kind}
    (hk : ∀ v, k v ≠ .meas) {M t R δ : ℕ} (ht : t + 4 ≤ T) (hM : t ≤ M)
    (hR : ∀ S, pushes (cone b layer (M + 4) (t + 4)) (start (upto b (M + 4) k)) S ≠ 0 →
      ∀ v, R < rad b v → S v = false)
    (hδ : (univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4).card ≤ δ)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (1 + (v₁ / Real.log θ + v₂ / Real.log θ)) *
        (Real.log (Zt b layer k (M + 4) (t + 4)) - Real.log 2) ≤
      (near L b R \ near L b M).card + (near L b R \ near L b (M - t)).card * Real.exp (-v₁) +
        (near L b R).card * Real.exp (-v₂) +
        v₁ / Real.log θ * (δ + (Real.log (Zt b layer k M t) - Real.log 2)) +
        v₂ / Real.log θ * (Real.log (Zt b layer k (M + 4) t) - Real.log 2) := by
  classical
  have hk' := upto_ne (b := b) hk (M + 4)
  set a0 := start (upto b (M + 4) k) with ha0
  have hn0 : ∀ S, 0 ≤ a0 S := start_nonneg _
  have hn' := pushes_nonneg (l := cone b layer (M + 4) (t + 4)) hn0
  have hzM := Zt_pos (b := b) (layer := layer) hk M t
  -- all edges but the rim
  have hg1 : ∑ S, pushes (cone b layer (M + 4) (t + 4)) a0 S * θ ^ dis (near L b M) S ≤
      (4 / 3) ^ δ * Zt b layer k M t := by
    have h2 := sum_gain (H := near L b M) deg4_edges (filter_subset _ _)
      (l := added b layer M t) (fun e he => h.mem_added he) (fun e he => h.near_added ht he)
      (a := pushes (cone b layer M t) a0) (pushes_nonneg hn0)
    rw [← h.pushes_deeper] at h2
    refine h2.trans ?_
    set s := univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4 with hs
    have h3 := sum_start_reset (upto b (M + 4) k) (l := cone b layer M t) s (fun i hi e he => by
      have h4 := h.cone_rad he
      have h5 := (mem_filter.mp hi).2
      exact ⟨fun h6 => by rw [← h6] at h4; omega, fun h6 => by rw [← h6] at h4; omega⟩) hk'
    have h4 : (fun v => if v ∈ s then Kind.none else upto b (M + 4) k v) = upto b M k := by
      funext v
      simp only [hs, mem_filter, mem_univ, true_and, upto]
      split_ifs <;> first | rfl | omega
    rw [h4] at h3
    exact h3.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hδ) hzM.le)
  -- edges of the core
  have hg2 : ∑ S, pushes (cone b layer (M + 4) (t + 4)) a0 S * θ ^ dis (near L b (M - t)) S ≤
      Zt b layer k (M + 4) t := by
    rw [cone_block, pushes_append]
    exact sum_gain deg4_edges (filter_subset _ _) (fun e he => block_mem h he)
      (fun e he => near_block h ht (by omega) (by rwa [show M + 4 - t - 4 = M - t by omega]))
      (pushes_nonneg hn0)
  have hrel := relax (E := near L b R) hn'
    (((paired_start _).pushes fun e he => edges_ne (h.mem_cone he)).le_one hn')
    (Zt_pos hk (M + 4) (t + 4)) (fun S => ∀ v, R < rad b v → S v = false) hR v0
    (by
      intro S S' hS hS' hr hd
      refine eq_of_agree v0 hr fun e he => ?_
      by_cases hen : e ∈ near L b R
      · exact hd e hen
      · have h1 : ¬ (rad b e.1 ≤ R ∨ rad b e.2 ≤ R) := fun h' => hen (mem_filter.mpr ⟨he, h'⟩)
        push Not at h1
        rw [hS _ h1.1, hS _ h1.2, hS' _ h1.1, hS' _ h1.2])
    (by positivity) hg1 (Zt_pos hk (M + 4) t) hg2 hv₁ hv₂
  refine hrel.trans ?_
  have h43 : Real.log ((4 / 3) ^ δ * Zt b layer k M t) ≤ δ + Real.log (Zt b layer k M t) := by
    rw [Real.log_mul (by positivity) hzM.ne', Real.log_pow]
    have : Real.log (4 / 3) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      linarith
    nlinarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have h5 : 0 ≤ v₁ / Real.log θ := div_nonneg hv₁ log_θ_pos.le
  have h6 := mul_le_mul_of_nonneg_left (sub_le_sub_right h43 (Real.log 2)) h5
  linarith

/-- Iterating a relaxation step. -/
theorem contract {A F τ y : ℝ} (hτ : 0 ≤ τ) {j : ℕ}
    (h : (1 + τ) * y ≤ A + τ * (A + (τ / (1 + τ)) ^ j * F)) :
    y ≤ A + (τ / (1 + τ)) ^ (j + 1) * F := by
  have h1 : y ≤ (A + τ * (A + (τ / (1 + τ)) ^ j * F)) / (1 + τ) := by
    rw [le_div_iff₀ (by positivity)]
    linarith
  refine h1.trans (le_of_eq ?_)
  rw [pow_succ]
  field_simp
  ring

end A43.Entropy
