import A43.Entropy.TwoClass

/-!
# Two kinds of patches

`contact` treats a plus tile below `A`: every vertical edge between the two rows
starts with one swapped and one unswapped site. `isolated` treats a tile whose
nonidentity support is surrounded by a band of identity sites. The weight first
relaxes to a constant, and afterwards each word has a disagreeing edge until the
end, because its support cannot vanish or fill the band.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-- Sites within distance `N` of the box. -/
def ball (L : ℕ) (b : Box) (N : ℕ) : Finset (Site L) := univ.filter fun v => rad b v ≤ N

/-- The bound for one patch in swap words. -/
def Small (b : Box) (layer : ℕ → List (Site L × Site L)) (N t : ℕ) (k : Site L → Kind)
    (f : Label (Site L) → ℝ) (K : ℝ) : Prop :=
  ∃ a : Spins (Site L) → ℝ, (∀ S, 0 ≤ a S) ∧
    Dom (twirls (cone b layer N t) fun y => f y * base (upto b N k) y) a ∧ ∑ S, a S ≤ K

/-! ### Contact with the kept region -/

theorem contact (h : Sched layer T) (hT : 4 ≤ T) {k : Site L → Kind} {f : Label (Site L) → ℝ}
    (hf : ∀ y, f y ≤ 1) {r m : ℕ} (hr : 1 ≤ r) (hrL : r < L) (hy0 : b.y0 = r - 1)
    (hy1 : b.y1 = r - 1) (hx : b.x0 + m ≤ b.x1 + 1) (hxL : b.x1 < L)
    (hkA : ∀ v : Site L, rad b v ≤ 4 → r ≤ v.2.val → k v = .keep)
    (hkB : ∀ v : Site L, rad b v ≤ 4 → v.2.val < r → k v = .none) :
    Small b layer 4 4 k f ((θ ^ m)⁻¹) := by
  have hkm : ∀ v, upto b 4 k v = .keep ∨ upto b 4 k v = .none := by
    intro v
    unfold upto
    split_ifs with h1
    · rcases le_or_gt r v.2.val with h2 | h2
      exacts [Or.inl (hkA v h1 h2), Or.inr (hkB v h1 h2)]
    · exact Or.inr rfl
  have hk' : ∀ v, upto b 4 k v ≠ .meas := fun v => by rcases hkm v with h | h <;> simp [h]
  have hcone : cone b layer 4 4 = block b layer 4 0 := by
    have := cone_block (b := b) (layer := layer) 4 0
    simpa [cone_zero] using this
  refine ⟨pushes (cone b layer 4 4) (start (upto b 4 k)), pushes_nonneg (start_nonneg _),
    (dom_start hf hk').twirls fun e he => edges_ne (h.mem_cone he), ?_⟩
  have hs1 : ∑ S, start (upto b 4 k) S = 1 := by
    rw [sum_start hk', card_eq_zero.mpr, pow_zero]
    refine filter_eq_empty_iff.mpr fun v _ hv => ?_
    rcases hkm v with h | h <;> rw [h] at hv <;> cases hv
  have h1 := sum_loss (H := near L b 0) deg4_edges (l := cone b layer 4 4)
    (fun e he => h.mem_cone he) (filter_subset _ _)
    (fun e he => hcone ▸ near_block h (N := 4) (s := 0) (by omega) (by omega) he)
    (start_nonneg (upto b 4 k)) (m := m) fun S hS => ?_
  · rwa [hs1, mul_one] at h1
  -- the vertical edges between the two rows
  have hlt : ∀ i : Fin m, b.x0 + i.val < L := fun i => by have := i.isLt; omega
  let g : Fin m → Site L × Site L := fun i =>
    ((⟨b.x0 + i.val, hlt i⟩, ⟨r - 1, by omega⟩), (⟨b.x0 + i.val, hlt i⟩, ⟨r, hrL⟩))
  have hinj : Function.Injective g := by
    intro i j hij
    have := congrArg (fun e : Site L × Site L => e.1.1.val) hij
    simp only [g] at this
    exact Fin.ext (by omega)
  have hrad0 : ∀ i, rad b (g i).1 = 0 := fun i => by
    have := i.isLt
    simp only [rad, g, hy0, hy1]
    omega
  have hrad1 : ∀ i, rad b (g i).2 ≤ 4 := fun i => by
    have := i.isLt
    simp only [rad, g, hy0, hy1]
    omega
  have hsub : (univ.image g) ⊆ (near L b 0).filter fun e => S e.1 ≠ S e.2 := by
    intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.mp he
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges.mpr (Or.inr ⟨rfl, ?_⟩),
      Or.inl (hrad0 i).le⟩, ?_⟩
    · show r = r - 1 + 1
      omega
    · have h2 := (start_ne_zero hS (g i).1).2 (by
        rw [upto, if_pos (by rw [hrad0 i]; omega)]
        exact hkB _ (by rw [hrad0 i]; omega) (show r - 1 < r by omega))
      have h3 := (start_ne_zero hS (g i).2).1 (by
        rw [upto, if_pos (hrad1 i)]
        exact hkA _ (hrad1 i) (show r ≤ r from le_rfl))
      rw [h2, h3]
      decide
  calc m = (univ.image g).card := by
        rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    _ ≤ _ := card_le_card hsub

/-! ### An isolated tile -/

theorem isolated (h : Sched layer T) {n r : ℕ} (hn : 1 ≤ n) (hT : 8 * n ≤ T)
    {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas)
    (hk0 : ∀ v : Site L, r < rad b v → rad b v ≤ r + 16 * n → k v = .none)
    {f : Label (Site L) → ℝ} (hf : ∀ y, f y ≤ 1)
    (hf0 : ∀ y, f y ≠ 0 → ∃ v, cell y v ≠ idc ∧ rad b v = 0)
    {far : Site L} (hfar : r + 8 * n < rad b far)
    {s : ℕ} (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s) {v : ℝ} (hv : 0 < v)
    (h1 : 4 * ((s + 2 * (r + 16 * n) : ℕ) : ℝ) ^ 2 * Real.exp (-v) ≤ 1)
    (h2 : (v / Real.log θ / (1 + v / Real.log θ)) ^ n * ((s + 2 * (r + 16 * n) : ℕ) : ℝ) ^ 2 ≤ 1) :
    Small b layer (r + 16 * n) (8 * n) k f (2 * Real.exp 2 * (θ ^ n)⁻¹) := by
  classical
  set N := r + 16 * n with hN
  set a0 := start (upto b N k) with ha0
  have hk' := upto_ne (b := b) hk N
  let φ : Site L → ℕ := fun v => rad b v - r
  have hφ : Lip φ := fun e he => by
    have := rad_step b he
    simp only [φ]
    omega
  have hoff0 : ∀ S, a0 S ≠ 0 → Off φ 0 S := by
    intro S hS w hw
    simp only [φ] at hw
    refine (start_ne_zero hS w).2 ?_
    unfold upto
    split_ifs with h3
    exacts [hk0 w (by omega) h3, rfl]
  have hlog := log_θ_pos
  have hrel : ∀ j ≤ n, Real.log (Zt b layer k N (4 * j)) - Real.log 2 ≤
      1 + (v / Real.log θ / (1 + v / Real.log θ)) ^ j * ((s + 2 * N : ℕ) : ℝ) ^ 2 := by
    intro j
    induction j with
    | zero =>
      intro _
      have := log_Zt_zero (layer := layer) hk hx hy N
      rw [mul_zero, pow_zero, one_mul]
      linarith
    | succ j ih =>
      intro hj
      have h3 := h.two_step far hk (b := b) (M := N - 4) (t := 4 * j) (R := r + 4 * (j + 1))
        (by omega) (by omega) (by
          rw [Nat.sub_add_cancel (by omega)]
          exact fun S hS w hw => h.off_cone hφ hoff0 _ S hS w (by simp only [φ]; omega))
        le_rfl le_rfl hv.le
      rw [Nat.sub_add_cancel (by omega)] at h3
      have h4 : ∀ m, r + 4 * (j + 1) ≤ m →
          (near L b (r + 4 * (j + 1)) \ near L b m).card = 0 := by
        intro m hm
        refine card_eq_zero.mpr (sdiff_eq_empty_iff_subset.mpr fun e he => ?_)
        obtain ⟨h5, h6⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨h5, by omega⟩
      rw [h4 _ (by omega), h4 _ (by omega)] at h3
      simp only [zero_div, zero_mul, Nat.cast_zero, zero_add, add_zero] at h3
      have h5 : ((near L b (r + 4 * (j + 1))).card : ℝ) * Real.exp (-v) ≤ 1 := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le) h1
        have h6 := card_near_le (L := L) b hx hy (r + 4 * (j + 1))
        have h7 : 4 * (s + 2 * (r + 4 * (j + 1))) ^ 2 ≤ 4 * (s + 2 * N) ^ 2 :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
        exact_mod_cast h6.trans h7
      have h6 : 0 ≤ v / Real.log θ := div_nonneg hv.le hlog.le
      exact contract h6 (h3.trans (add_le_add h5 (mul_le_mul_of_nonneg_left (ih (by omega)) h6)))
  set a1 := pushes (cone b layer N (4 * n)) a0 with ha1
  have hK : ∑ S, a1 S ≤ 2 * Real.exp 2 := by
    have h3 : Real.log (∑ S, a1 S) - Real.log 2 ≤ 2 := (hrel n le_rfl).trans (by linarith)
    calc ∑ S, a1 S = Real.exp (Real.log (∑ S, a1 S)) :=
          (Real.exp_log (Zt_pos (b := b) (layer := layer) hk N (4 * n))).symm
      _ ≤ Real.exp (Real.log 2 + 2) := Real.exp_le_exp.mpr (by linarith)
      _ = _ := by rw [Real.exp_add, Real.exp_log (by norm_num)]
  obtain ⟨a', h3, h4, -, h6⟩ := h.decay (N := N) (Bs := {((0 : ℕ), (0 : ℕ))})
    (c := fun y => f y * base (upto b N k) y) (s0 := 4 * n) (J := n) (fun B hB x hx => by
      rw [mem_singleton.mp hB]
      obtain ⟨w, hw, hw0⟩ := hf0 x (left_ne_zero_of_mul hx)
      exact ⟨w, hw, Nat.zero_le _, by rw [hw0]⟩) hφ (pushes_nonneg (start_nonneg (upto b N k)))
    ((dom_start hf hk').twirls fun e he => edges_ne (h.mem_cone he))
    (h.off_cone hφ hoff0 _) hK (fun _ => 1) (by omega) (by omega) fun i hi S hS hoff => by
      obtain ⟨w, hw, -, hwr⟩ := hS _ (mem_singleton_self _)
      have hfar' : S far = false := hoff far (by simp only [φ]; omega)
      obtain ⟨e, he, hne⟩ := exists_change (S := S) (v := w) (w := far) (by rw [hw, hfar']; decide)
      refine card_pos.mpr ⟨e, mem_filter.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, hne⟩⟩
      have h7 : ∀ u, S u = true → rad b u ≤ N - (4 * n + 4 * i) - 4 := by
        intro u hu
        have : ¬ 4 * n + 4 * i < φ u := fun h' => by rw [hoff u h'] at hu; cases hu
        simp only [φ] at this
        omega
      cases h8 : S e.1
      · refine Or.inr (h7 _ ?_)
        cases h9 : S e.2
        · exact absurd (h8.trans h9.symm) hne
        · rfl
      · exact Or.inl (h7 _ h8)
  refine ⟨a', h3, ?_, ?_⟩
  · rwa [show 4 * n + 4 * n = 8 * n by ring] at h4
  · rw [sum_const, card_range, smul_eq_mul, mul_one] at h6
    exact h6.trans (le_of_eq (mul_comm _ _))

end A43.Entropy
