import A43.Entropy.Order
import A43.Entropy.LatticeLemmas

/-!
# Operations in a tapered patch

Layers are numbered backwards from the output. `cone b layer N t` lists the
operations of the first `t` layers that have an end within distance `N - (s + 1)`
of the box `b`, where `s` is the layer. Going four layers deeper at a fixed
final radius adds operations that visit every edge near the box. The relaxation
step of `Words` therefore applies along a tapered patch.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

variable {L : ℕ}

/-- Backward layers. Each is a matching of the grid and every edge occurs in any
four consecutive ones among the first `T`. -/
structure Sched (layer : ℕ → List (Site L × Site L)) (T : ℕ) : Prop where
  mem : ∀ s, ∀ e ∈ layer s, e ∈ edges L
  apart : ∀ s, Apart (layer s)
  cover : ∀ t, t + 4 ≤ T → ∀ e ∈ edges L, ∃ s, t ≤ s ∧ s < t + 4 ∧ e ∈ layer s

variable {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-- Operations with the number of their layer. -/
def tagged (layer : ℕ → List (Site L × Site L)) (t : ℕ) : List (ℕ × (Site L × Site L)) :=
  (List.range t).flatMap fun s => (layer s).map fun e => (s, e)

/-- The operation belongs to the patch of size `N`. -/
def Inside (b : Box) (N : ℕ) (x : ℕ × (Site L × Site L)) : Prop :=
  rad b x.2.1 + x.1 + 1 ≤ N ∨ rad b x.2.2 + x.1 + 1 ≤ N

instance (b : Box) (N : ℕ) : DecidablePred (Inside (L := L) b N) := fun _ =>
  inferInstanceAs (Decidable (_ ∨ _))

def cone (b : Box) (layer : ℕ → List (Site L × Site L)) (N t : ℕ) : List (Site L × Site L) :=
  ((tagged layer t).filter fun x => decide (Inside b N x)).map Prod.snd

/-- One layer of the patch. -/
def slice (b : Box) (layer : ℕ → List (Site L × Site L)) (N s : ℕ) : List (Site L × Site L) :=
  (layer s).filter fun e => decide (Inside b N (s, e))

theorem tagged_succ (t : ℕ) :
    tagged layer (t + 1) = tagged layer t ++ (layer t).map fun e => (t, e) := by
  simp [tagged, List.range_succ, List.flatMap_append]

theorem mem_tagged {t : ℕ} {x : ℕ × (Site L × Site L)} :
    x ∈ tagged layer t ↔ x.1 < t ∧ x.2 ∈ layer x.1 := by
  simp only [tagged, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨s, hs, e, he, rfl⟩
    exact ⟨hs, he⟩
  · rintro ⟨h1, h2⟩
    exact ⟨x.1, h1, x.2, h2, rfl⟩

theorem cone_zero (N : ℕ) : cone b layer N 0 = [] := by simp [cone, tagged]

theorem cone_succ (N t : ℕ) : cone b layer N (t + 1) = cone b layer N t ++ slice b layer N t := by
  simp only [cone, tagged_succ, List.filter_append, List.map_append, List.filter_map, List.map_map]
  congr 1
  simp [slice, Function.comp_def]

theorem mem_cone {N t : ℕ} {e : Site L × Site L} :
    e ∈ cone b layer N t ↔ ∃ s < t, e ∈ layer s ∧ Inside b N (s, e) := by
  simp only [cone, List.mem_map, List.mem_filter, mem_tagged, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨s, e'⟩, ⟨⟨h1, h2⟩, h3⟩, rfl⟩
    exact ⟨s, h1, h2, h3⟩
  · rintro ⟨s, h1, h2, h3⟩
    exact ⟨(s, e), ⟨⟨h1, h2⟩, h3⟩, rfl⟩

theorem Sched.mem_cone (h : Sched layer T) {N t : ℕ} {e : Site L × Site L}
    (he : e ∈ cone b layer N t) : e ∈ edges L := by
  obtain ⟨s, -, h1, -⟩ := Entropy.mem_cone.mp he
  exact h.mem s e h1

theorem Sched.tagged_pairwise (h : Sched layer T) (t : ℕ) :
    (tagged layer t).Pairwise fun x y => x.1 < y.1 ∨ (x.1 = y.1 ∧ Free x.2 y.2) := by
  induction t with
  | zero => simp [tagged]
  | succ t ih =>
    rw [tagged_succ, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (h.apart t).imp fun hef => Or.inr ⟨rfl, hef⟩
    · intro x hx y hy
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp hy
      exact Or.inl (mem_tagged.mp hx).1

/-- Sites joined by an operation are at nearly equal distances. -/
theorem share_rad (b : Box) {e f : Site L × Site L} (he : e ∈ edges L) (hf : f ∈ edges L)
    (h : ¬ Free e f) {m : ℕ} (hm : rad b f.1 ≤ m ∨ rad b f.2 ≤ m) :
    rad b e.1 ≤ m + 1 ∨ rad b e.2 ≤ m + 1 := by
  have h1 := rad_step b he
  have h2 := rad_step b hf
  unfold Free at h
  have h3 : e.1 = f.1 ∨ e.1 = f.2 ∨ e.2 = f.1 ∨ e.2 = f.2 := by tauto
  rcases h3 with h3 | h3 | h3 | h3 <;> rw [h3] at h1 ⊢ <;> omega

/-- The operations of a smaller patch may be carried out first. -/
theorem Sched.front (h : Sched layer T) (N t t' N' : ℕ) :
    Front Free (fun x : ℕ × (Site L × Site L) => Inside b N x ∧ x.1 < t)
      ((tagged layer t').filter fun x => decide (Inside b N' x)) := by
  refine ((h.tagged_pairwise t').filter _).imp_of_mem ?_
  intro x y hx hy hxy hk hnf
  have hx := (mem_tagged.mp (List.mem_filter.mp hx).1)
  have hy := (mem_tagged.mp (List.mem_filter.mp hy).1)
  rcases hxy with hlt | ⟨-, hf⟩
  · refine ⟨?_, hlt.trans hk.2⟩
    have hin := hk.1
    unfold Inside at hin ⊢
    have := share_rad b (h.mem _ _ hx.2) (h.mem _ _ hy.2) hnf (m := N - (y.1 + 1)) (by omega)
    omega
  · exact absurd hf hnf

theorem pushes_eq_go (xs : List (ℕ × (Site L × Site L))) (a : Spins (Site L) → ℝ) :
    pushes (xs.map Prod.snd) a = go push xs a := by
  simp [pushes, go, List.foldl_map]

/-- The operations added when a patch goes four layers deeper. -/
def added (b : Box) (layer : ℕ → List (Site L × Site L)) (N t : ℕ) : List (Site L × Site L) :=
  (((tagged layer (t + 4)).filter fun x => decide (Inside b (N + 4) x)).filter
    fun x => !decide (Inside b N x ∧ x.1 < t)).map Prod.snd

theorem Sched.pushes_deeper (h : Sched layer T) (N t : ℕ) (a : Spins (Site L) → ℝ) :
    pushes (cone b layer (N + 4) (t + 4)) a =
      pushes (added b layer N t) (pushes (cone b layer N t) a) := by
  rw [cone, pushes_eq_go, go_front (op := push) (fun e f hef a => push_comm hef.symm a)
    (fun x => Inside b N x ∧ x.1 < t) (h.front N t (t + 4) (N + 4)), added, pushes_eq_go]
  congr 1
  rw [cone, pushes_eq_go]
  congr 1
  rw [List.filter_filter]
  have h1 : tagged layer (t + 4) = tagged layer t ++
      ((layer t).map (fun e => (t, e)) ++ ((layer (t + 1)).map (fun e => (t + 1, e)) ++
        ((layer (t + 2)).map (fun e => (t + 2, e)) ++
          (layer (t + 3)).map (fun e => (t + 3, e))))) := by
    rw [show t + 4 = t + 1 + 1 + 1 + 1 from rfl]
    simp only [tagged_succ, List.append_assoc]
  have h2 : ∀ s, t ≤ s → ((layer s).map fun e => (s, e)).filter
      (fun x => decide (Inside b N x ∧ x.1 < t) && decide (Inside b (N + 4) x)) = [] := by
    intro s hs
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [h1]
  simp only [List.filter_append]
  rw [h2 t le_rfl, h2 (t + 1) (by omega), h2 (t + 2) (by omega), h2 (t + 3) (by omega)]
  simp only [List.append_nil]
  refine List.filter_congr fun x hx => ?_
  have hx := (mem_tagged.mp hx).1
  have : Inside b N x → Inside b (N + 4) x := by unfold Inside; omega
  by_cases hi : Inside b N x
  · simp [hi, hx, this hi]
  · simp [hi]

theorem Sched.mem_added (h : Sched layer T) {N t : ℕ} {e : Site L × Site L}
    (he : e ∈ added b layer N t) : e ∈ edges L := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
  have := (List.mem_filter.mp (List.mem_filter.mp hx).1).1
  exact h.mem _ _ (mem_tagged.mp this).2

/-- Going four layers deeper visits every edge near the box. -/
theorem Sched.near_added (h : Sched layer T) {ρ t : ℕ} (ht : t + 4 ≤ T) {e : Site L × Site L}
    (he : e ∈ near L b (ρ + t)) : e ∈ added b layer (ρ + t) t := by
  obtain ⟨he1, he2⟩ := mem_filter.mp he
  set m := min (rad b e.1) (rad b e.2) with hm
  have hm' : m ≤ ρ + t := by omega
  obtain ⟨s, hs1, hs2, hs⟩ := h.cover (min t (ρ + t - m)) (by omega) e he1
  refine List.mem_map.mpr ⟨(s, e), List.mem_filter.mpr ⟨List.mem_filter.mpr
    ⟨mem_tagged.mpr ⟨by show s < t + 4; omega, hs⟩, ?_⟩, ?_⟩, rfl⟩
  · refine decide_eq_true ?_
    show rad b e.1 + s + 1 ≤ ρ + t + 4 ∨ rad b e.2 + s + 1 ≤ ρ + t + 4
    omega
  · rw [Bool.not_eq_true', decide_eq_false_iff_not]
    show ¬ ((rad b e.1 + s + 1 ≤ ρ + t ∨ rad b e.2 + s + 1 ≤ ρ + t) ∧ s < t)
    omega

/-- Total weight along the patch. -/
theorem sum_pushes_pos {V : Type} [Fintype V] [DecidableEq V] (l : List (V × V))
    {a : Spins V → ℝ} (ha : ∀ S, 0 ≤ a S) (h0 : 0 < ∑ S, a S) : 0 < ∑ S, pushes l a S := by
  have h := sum_pushes l a fun _ => 1
  simp only [mul_one] at h
  rw [h]
  have hp : ∀ S, 0 < pulls l (fun _ => 1) S := by
    intro S
    induction l generalizing S with
    | nil => simp
    | cons e l ih =>
      have := ih (by simpa using sum_pushes l a fun _ => 1)
      rw [pulls_cons, pull]
      split_ifs
      · exact this S
      · linarith [this (level e false S), this (level e true S)]
  obtain ⟨S, -, hS⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := a)
    (by simpa using h0)
  exact sum_pos' (fun S _ => mul_nonneg (ha S) (hp S).le) ⟨S, mem_univ S, mul_pos hS (hp S)⟩

/-- One relaxation step along the taper. -/
theorem Sched.relax_step (h : Sched layer T) (v0 : Site L) {ρ t hE : ℕ} (ht : t + 4 ≤ T)
    {a : Spins (Site L) → ℝ} (ha : ∀ S, 0 ≤ a S) (hp : Paired a) (h0 : 0 < ∑ S, a S)
    (hE' : ∀ S, pushes (cone b layer (ρ + t + 4) (t + 4)) a S ≠ 0 → ∀ v, hE < rad b v → S v = false)
    {v : ℝ} (hv : 0 < v) :
    (1 + v / Real.log θ) *
        (Real.log (∑ S, pushes (cone b layer (ρ + t + 4) (t + 4)) a S) - Real.log 2) ≤
      ((near L b hE \ near L b (ρ + t)).card + (near L b hE).card * Real.exp (-v)) +
        v / Real.log θ * (Real.log (∑ S, pushes (cone b layer (ρ + t) t) a S) - Real.log 2) := by
  have hl1 : ∀ e ∈ cone b layer (ρ + t) t, e.1 ≠ e.2 := fun e he => edges_ne (h.mem_cone he)
  rw [h.pushes_deeper] at hE' ⊢
  refine relax (P := fun S => ∀ v, hE < rad b v → S v = false) deg4_edges (filter_subset _ _)
    (fun e he => ⟨h.mem_added he, edges_ne (h.mem_added he)⟩) (fun e he => h.near_added ht he)
    (pushes_nonneg ha) (hp.pushes hl1) hE' v0 ?_ hv (sum_pushes_pos _ (pushes_nonneg ha)
      (sum_pushes_pos _ ha h0))
  intro S S' hS hS' hr hd
  refine eq_of_agree v0 hr fun e he => ?_
  by_cases hen : e ∈ near L b hE
  · exact hd e hen
  · have h1 : ¬ (rad b e.1 ≤ hE ∨ rad b e.2 ≤ hE) := fun h' => hen (mem_filter.mpr ⟨he, h'⟩)
    push Not at h1
    rw [hS _ h1.1, hS _ h1.2, hS' _ h1.1, hS' _ h1.2]

/-- Relaxation over `j` rounds of four layers. -/
theorem Sched.relax_chain (h : Sched layer T) (v0 : Site L) {ρ : ℕ} {hE : ℕ → ℕ} {j : ℕ}
    (hj : 4 * j ≤ T) {a : Spins (Site L) → ℝ} (ha : ∀ S, 0 ≤ a S) (hp : Paired a)
    (h0 : 0 < ∑ S, a S)
    (hE' : ∀ i < j, ∀ S, pushes (cone b layer (ρ + 4 * (i + 1)) (4 * (i + 1))) a S ≠ 0 →
      ∀ v, hE i < rad b v → S v = false)
    {v A : ℝ} (hv : 0 < v) (hA0 : 0 ≤ A)
    (hA : ∀ i < j, ((near L b (hE i) \ near L b (ρ + 4 * i)).card : ℝ) +
      (near L b (hE i)).card * Real.exp (-v) ≤ A) :
    Real.log (∑ S, pushes (cone b layer (ρ + 4 * j) (4 * j)) a S) - Real.log 2 ≤
      A + (v / Real.log θ / (1 + v / Real.log θ)) ^ j * max 0 (Real.log (∑ S, a S)) := by
  set τ := v / Real.log θ with hτ
  have hτ0 : 0 < τ := div_pos hv log_θ_pos
  induction j with
  | zero =>
    simp only [mul_zero, add_zero, cone_zero, pushes_nil, pow_zero, one_mul]
    have := Real.log_pos (one_lt_two (α := ℝ))
    linarith [le_max_right 0 (Real.log (∑ S, a S))]
  | succ i ih =>
    have h1 := ih (by omega) (fun k hk => hE' k (by omega)) fun k hk => hA k (by omega)
    have h2 := h.relax_step v0 (ρ := ρ) (t := 4 * i) (hE := hE i) (by omega) ha hp h0
      (by simpa only [mul_add, mul_one, add_assoc] using hE' i (by omega)) hv
    have h3 := hA i (by omega)
    rw [← hτ] at h2
    rw [show ρ + 4 * (i + 1) = ρ + 4 * i + 4 by ring, show 4 * (i + 1) = 4 * i + 4 by ring]
    set x := Real.log (∑ S, pushes (cone b layer (ρ + 4 * i) (4 * i)) a S) - Real.log 2
    set y := Real.log (∑ S, pushes (cone b layer (ρ + 4 * i + 4) (4 * i + 4)) a S) - Real.log 2
    set M := max 0 (Real.log (∑ S, a S))
    have h4 : (1 + τ) * y ≤ A + τ * (A + (τ / (1 + τ)) ^ i * M) := by
      nlinarith
    have h5 : y ≤ (A + τ * (A + (τ / (1 + τ)) ^ i * M)) / (1 + τ) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine h5.trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp
    ring

end A43.Entropy
