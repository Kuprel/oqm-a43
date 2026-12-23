import A43.Entropy.Cone

/-!
# Loss of weight under support restrictions

The strings that remain after `s` layers have a nonidentity site near each
required set, within distance `s`. A word that cannot carry such a string is
dropped. If every remaining word disagrees on `m` edges that are visited in the
next four layers, the total weight drops by `θ^m`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-- `φ` changes by at most one along an edge. -/
def Lip (φ : Site L → ℕ) : Prop := ∀ e ∈ edges L, φ e.1 ≤ φ e.2 + 1 ∧ φ e.2 ≤ φ e.1 + 1

theorem lip_rad (b : Box) : Lip (L := L) (rad b) := fun _ he => rad_step b he

/-- The word is unswapped where `φ` exceeds `s`. -/
def Off (φ : Site L → ℕ) (s : ℕ) (S : Spins (Site L)) : Prop := ∀ v, s < φ v → S v = false

/-- A swapped site at distance between `B.1 - s` and `B.2 + s` from the box. -/
def Meets (b : Box) (B : ℕ × ℕ) (s : ℕ) (S : Spins (Site L)) : Prop :=
  ∃ v, S v = true ∧ B.1 ≤ rad b v + s ∧ rad b v ≤ B.2 + s

theorem slice_apart (h : Sched layer T) (N s : ℕ) : Apart (slice b layer N s) :=
  (h.apart s).filter _

theorem slice_mem (h : Sched layer T) {N s : ℕ} {e : Site L × Site L}
    (he : e ∈ slice b layer N s) : e ∈ edges L := h.mem s e (List.mem_filter.mp he).1

theorem Lip.linked {φ : Site L → ℕ} (hφ : Lip φ) (h : Sched layer T) {N s : ℕ} {v w : Site L}
    (hl : Linked (slice b layer N s) v w) : φ v ≤ φ w + 1 ∧ φ w ≤ φ v + 1 := by
  rcases hl with rfl | hl | hl
  · omega
  · exact hφ _ (slice_mem h hl)
  · exact (hφ _ (slice_mem h hl)).symm

/-- Unswapped regions shrink by at most one per layer. -/
theorem Sched.off_slice (h : Sched layer T) {φ : Site L → ℕ} (hφ : Lip φ) {N s : ℕ}
    {a : Spins (Site L) → ℝ} (ha : ∀ S, a S ≠ 0 → Off φ s S) {S : Spins (Site L)}
    (hS : pushes (slice b layer N s) a S ≠ 0) : Off φ (s + 1) S := by
  obtain ⟨S', hS', hl⟩ := pushes_support (slice_apart h N s) hS
  intro v hv
  obtain ⟨w, hw, hvw⟩ := hl v
  rw [hvw]
  have := hφ.linked h hw
  exact ha S' hS' w (by omega)

theorem Sched.off_cone (h : Sched layer T) {φ : Site L → ℕ} (hφ : Lip φ) {N : ℕ}
    {a : Spins (Site L) → ℝ} (ha : ∀ S, a S ≠ 0 → Off φ 0 S) (t : ℕ) :
    ∀ S, pushes (cone b layer N t) a S ≠ 0 → Off φ t S := by
  induction t with
  | zero => simpa [cone_zero] using ha
  | succ t ih =>
    intro S hS
    rw [cone_succ, pushes_append] at hS
    exact h.off_slice hφ ih hS

/-- Every remaining string has a nonidentity site near each required set. -/
def Hits (b : Box) (B : ℕ × ℕ) (s : ℕ) (x : Label (Site L)) : Prop :=
  ∃ v, cell x v ≠ idc ∧ B.1 ≤ rad b v + s ∧ rad b v ≤ B.2 + s

theorem Sched.hits_cone (h : Sched layer T) {N : ℕ} {B : ℕ × ℕ} {c : Label (Site L) → ℝ}
    (hc : ∀ x, c x ≠ 0 → Hits b B 0 x) (t : ℕ) :
    ∀ x, twirls (cone b layer N t) c x ≠ 0 → Hits b B t x := by
  induction t with
  | zero => simpa [cone_zero] using hc
  | succ t ih =>
    intro x hx
    rw [cone_succ, twirls_append] at hx
    obtain ⟨y, hy, hl⟩ := twirls_support (slice_apart h N t)
      (fun e he => edges_ne (slice_mem h he)) hx
    obtain ⟨v, hv, h1, h2⟩ := ih y hy
    obtain ⟨w, hw, hxw⟩ := hl v hv
    have := (lip_rad b).linked h hw
    exact ⟨w, hxw, by omega, by omega⟩

/-- Four layers of the patch. -/
def block (b : Box) (layer : ℕ → List (Site L × Site L)) (N s : ℕ) : List (Site L × Site L) :=
  slice b layer N s ++ slice b layer N (s + 1) ++ slice b layer N (s + 2) ++
    slice b layer N (s + 3)

theorem cone_block (N s : ℕ) :
    cone b layer N (s + 4) = cone b layer N s ++ block b layer N s := by
  rw [show s + 4 = s + 1 + 1 + 1 + 1 from rfl]
  simp only [cone_succ, block, List.append_assoc]

theorem block_mem (h : Sched layer T) {N s : ℕ} {e : Site L × Site L}
    (he : e ∈ block b layer N s) : e ∈ edges L := by
  simp only [block, List.mem_append] at he
  rcases he with ((he | he) | he) | he <;> exact slice_mem h he

theorem near_block (h : Sched layer T) {N s : ℕ} (hs : s + 4 ≤ T) (hN : s + 4 ≤ N)
    {e : Site L × Site L} (he : e ∈ near L b (N - s - 4)) : e ∈ block b layer N s := by
  obtain ⟨he1, he2⟩ := mem_filter.mp he
  obtain ⟨u, hu1, hu2, hu⟩ := h.cover s hs e he1
  have hin : Inside b N (u, e) := by
    show rad b e.1 + u + 1 ≤ N ∨ rad b e.2 + u + 1 ≤ N
    omega
  have hmem : e ∈ slice b layer N u := List.mem_filter.mpr ⟨hu, decide_eq_true hin⟩
  simp only [block, List.mem_append]
  have : u = s ∨ u = s + 1 ∨ u = s + 2 ∨ u = s + 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  exacts [Or.inl (Or.inl (Or.inl hmem)), Or.inl (Or.inl (Or.inr hmem)), Or.inl (Or.inr hmem),
    Or.inr hmem]

theorem off_block (h : Sched layer T) {φ : Site L → ℕ} (hφ : Lip φ) {N s : ℕ}
    {a : Spins (Site L) → ℝ} (ha : ∀ S, a S ≠ 0 → Off φ s S) :
    ∀ S, pushes (block b layer N s) a S ≠ 0 → Off φ (s + 4) S := by
  intro S hS
  simp only [block, pushes_append] at hS
  exact h.off_slice hφ (fun S hS => h.off_slice hφ (fun S hS => h.off_slice hφ
    (fun S hS => h.off_slice hφ ha hS) hS) hS) hS

/-- Loss over `J` rounds of four layers, starting after `s0` layers with total
weight at most `K`. -/
theorem Sched.decay (h : Sched layer T) {N : ℕ} {Bs : Finset (ℕ × ℕ)}
    {c : Label (Site L) → ℝ} (hc : ∀ B ∈ Bs, ∀ x, c x ≠ 0 → Hits b B 0 x)
    {φ : Site L → ℕ} (hφ : Lip φ) {s0 : ℕ} {a : Spins (Site L) → ℝ} (ha : ∀ S, 0 ≤ a S)
    (hd : Dom (twirls (cone b layer N s0) c) a) (hoff : ∀ S, a S ≠ 0 → Off φ s0 S) {K : ℝ}
    (hK : ∑ S, a S ≤ K) (m : ℕ → ℕ) {J : ℕ} (hJ : s0 + 4 * J ≤ T) (hN : s0 + 4 * J ≤ N)
    (hm : ∀ i < J, ∀ S, (∀ B ∈ Bs, Meets b B (s0 + 4 * i) S) → Off φ (s0 + 4 * i) S →
      m i ≤ dis (near L b (N - (s0 + 4 * i) - 4)) S) :
    ∃ a' : Spins (Site L) → ℝ, (∀ S, 0 ≤ a' S) ∧
      Dom (twirls (cone b layer N (s0 + 4 * J)) c) a' ∧
      (∀ S, a' S ≠ 0 → Off φ (s0 + 4 * J) S) ∧
      ∑ S, a' S ≤ (θ ^ (∑ i ∈ range J, m i))⁻¹ * K := by
  classical
  induction J with
  | zero => exact ⟨a, ha, by simpa using hd, by simpa using hoff, by simpa using hK⟩
  | succ J ih =>
    obtain ⟨a1, h1, h2, h3, h4⟩ := ih (by omega) (by omega) fun i hi => hm i (by omega)
    set s := s0 + 4 * J with hs
    let P : Spins (Site L) → Prop := fun S => ∀ B ∈ Bs, Meets b B s S
    set a2 : Spins (Site L) → ℝ := fun S => if P S then a1 S else 0 with ha2
    have h5 : ∀ S, 0 ≤ a2 S := fun S => by
      simp only [ha2]
      split_ifs
      exacts [h1 S, le_rfl]
    have h6 : ∀ S, a2 S ≠ 0 → P S ∧ a1 S ≠ 0 := by
      intro S hS
      simp only [ha2] at hS
      split_ifs at hS with hP
      · exact ⟨hP, hS⟩
      · exact absurd rfl hS
    have h7 : Dom (twirls (cone b layer N s) c) a2 := by
      refine h2.filter P h1 fun x S hx hS B hB => ?_
      obtain ⟨v, hv, h8, h9⟩ := h.hits_cone (hc B hB) s x hx
      exact ⟨v, hS v hv, h8, h9⟩
    refine ⟨pushes (block b layer N s) a2, pushes_nonneg h5, ?_, ?_, ?_⟩
    · rw [show s0 + 4 * (J + 1) = s + 4 by omega, cone_block, twirls_append]
      exact h7.twirls fun e he => edges_ne (block_mem h he)
    · rw [show s0 + 4 * (J + 1) = s + 4 by omega]
      exact off_block h hφ fun S hS => h3 S (h6 S hS).2
    · have h10 := sum_loss (H := near L b (N - s - 4)) deg4_edges (fun e he => block_mem h he)
        (filter_subset _ _) (fun e he => near_block h (by omega) (by omega) he) h5
        (m := m J) fun S hS => hm J (by omega) S (h6 S hS).1 (h3 S (h6 S hS).2)
      have h11 : ∑ S, a2 S ≤ ∑ S, a1 S := sum_le_sum fun S _ => by
        simp only [ha2]
        split_ifs
        exacts [le_rfl, h1 S]
      rw [sum_range_succ, pow_add, mul_inv]
      calc _ ≤ (θ ^ m J)⁻¹ * ∑ S, a2 S := h10
        _ ≤ (θ ^ m J)⁻¹ * ((θ ^ ∑ i ∈ range J, m i)⁻¹ * K) :=
          mul_le_mul_of_nonneg_left (h11.trans h4) (inv_nonneg.mpr (pow_nonneg θ_pos.le _))
        _ = _ := by ring

end A43.Entropy
