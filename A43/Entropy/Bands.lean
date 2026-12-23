import A43.Entropy.TwoClass

/-!
# A tile whose surrounding bands are all active

The rim of the patch costs a factor `exp (O(b log n))`. Afterwards the support
must meet `n₀` concentric bands, and an identity box stays in place next to the
tile. Between the depths `D 2^j` and `D 2^(j+1)` this forces `n₀ / 2^(j+3)`
disagreeing edges at every checkpoint, so each doubling of the depth gains the
same factor `θ^(-n n₀)`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-! ### The cost of the rim -/

/-- Edges near a circle of thickness `4 j`. -/
theorem card_ring_le (hbx : b.x0 ≤ b.x1) (hby : b.y0 ≤ b.y1) {s : ℕ}
    (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s) {N : ℕ} (h j : ℕ) (hN : h + 4 * j ≤ N) :
    (near L b (h + 4 * j) \ near L b h).card ≤ j * (64 * (s + 2 * N + 8)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h1 : near L b (h + 4 * (j + 1)) \ near L b h ⊆
        (near L b (h + 4 * j) \ near L b h) ∪
          (near L b (h + 4 * j + 4) \ near L b (h + 4 * j)) := by
      intro e he
      rw [show h + 4 * (j + 1) = h + 4 * j + 4 by ring, mem_sdiff] at he
      by_cases h2 : e ∈ near L b (h + 4 * j)
      · exact mem_union_left _ (mem_sdiff.mpr ⟨h2, he.2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨he.1, h2⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have h3 : 64 * (s + 2 * (h + 4 * j) + 8) ≤ 64 * (s + 2 * N + 8) :=
      Nat.mul_le_mul_left _ (by omega)
    refine (add_le_add (ih (by omega)) ((card_rim_le b hbx hby hx hy _).trans h3)).trans ?_
    exact le_of_eq (by ring)

/-- Sites near a circle of thickness four. -/
theorem card_circle_le (hL : 2 ≤ L) (hbx : b.x0 ≤ b.x1) (hby : b.y0 ≤ b.y1) {s : ℕ}
    (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s) {N M : ℕ} (hM : 4 ≤ M) (hN : M + 4 ≤ N) :
    (univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4).card ≤
      4 * (64 * (s + 2 * N + 8)) := by
  classical
  set G := near L b (M - 4 + 4 * 2) \ near L b (M - 4) with hG
  have hsub : (univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4) ⊆
      G.image Prod.fst ∪ G.image Prod.snd := by
    intro v hv
    obtain ⟨-, h1, h2⟩ := mem_filter.mp hv
    obtain ⟨e, he, hev⟩ := exists_edge hL v
    have hr := rad_step b he
    have heG : e ∈ G := by
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨he, ?_⟩, fun h' => ?_⟩
      · rcases hev with rfl | rfl <;> omega
      · have := (mem_filter.mp h').2
        rcases hev with rfl | rfl <;> omega
    rcases hev with h | h
    · exact mem_union_left _ (mem_image.mpr ⟨e, heG, h.symm⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨e, heG, h.symm⟩)
  have h1 := card_ring_le (L := L) (b := b) hbx hby hx hy (N := N) (M - 4) 2 (by omega)
  rw [← hG] at h1
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h2 := card_image_le (s := G) (f := Prod.fst)
  have h3 := card_image_le (s := G) (f := Prod.snd)
  omega

/-- The cost per step. -/
def rimCost (s N j : ℕ) (v₁ v₂ : ℝ) : ℝ :=
  (64 * (s + 2 * N + 8) : ℕ) * (1 + j * Real.exp (-v₁) + 4 * (v₁ / Real.log θ)) +
    4 * ((s + 2 * N : ℕ) : ℝ) ^ 2 * Real.exp (-v₂)

/-- Weight at the full patch size after `4 j` layers. -/
theorem Sched.rim_chain (h : Sched layer T) (hL : 2 ≤ L) (v0 : Site L)
    (hbx : b.x0 ≤ b.x1) (hby : b.y0 ≤ b.y1) {s : ℕ}
    (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s)
    {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas) {N : ℕ} {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 < v₂) (m j : ℕ) (hjm : j ≤ m) (hj : 4 * j ≤ T) :
    ∀ M, 4 * j + 4 ≤ M → M ≤ N →
      Real.log (Zt b layer k M (4 * j)) - Real.log 2 ≤ rimCost s N m v₁ v₂ +
        ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ j *
          ((s + 2 * N : ℕ) : ℝ) ^ 2 := by
  have hlog := log_θ_pos
  set τ₁ := v₁ / Real.log θ with hτ₁
  set τ₂ := v₂ / Real.log θ with hτ₂
  have h1 : 0 ≤ τ₁ := div_nonneg hv₁ hlog.le
  have h2 : 0 < τ₂ := div_pos hv₂ hlog
  have hsum : (v₁ + v₂) / Real.log θ = τ₁ + τ₂ := add_div _ _ _
  rw [hsum]
  set Q : ℝ := ((64 * (s + 2 * N + 8) : ℕ) : ℝ) with hQ
  have hQ0 : 0 ≤ Q := Nat.cast_nonneg _
  set F : ℝ := ((s + 2 * N : ℕ) : ℝ) ^ 2 with hF
  have hF0 : 0 ≤ F := sq_nonneg _
  have hA : rimCost s N m v₁ v₂ = Q * (1 + m * Real.exp (-v₁) + 4 * τ₁) +
    4 * F * Real.exp (-v₂) := rfl
  have hA0 : 0 ≤ rimCost s N m v₁ v₂ := by rw [hA]; positivity
  induction j with
  | zero =>
    intro M _ hM
    have h3 := (sum_start_le (b := b) hk hx hy M).2
    have h4 : ((s + 2 * M : ℕ) : ℝ) ^ 2 ≤ F :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr (by omega)) 2
    have h5 := Real.log_pos (one_lt_two (α := ℝ))
    simp only [Zt, mul_zero, cone_zero, pushes_nil, pow_zero, one_mul]
    linarith
  | succ j ih =>
    intro M' hM1 hM2
    obtain ⟨M, rfl⟩ : ∃ M, M' = M + 4 := ⟨M' - 4, by omega⟩
    have ih := ih (by omega) (by omega)
    have h3 := ih M (by omega) (by omega)
    have h4 := ih (M + 4) (by omega) hM2
    have h5 := h.two_step v0 hk (b := b) (M := M) (t := 4 * j) (by omega) (by omega) hv₁ hv₂.le
      (card_circle_le hL hbx hby hx hy (by omega) hM2)
    rw [hsum, ← hτ₁, ← hτ₂] at h5
    have e1 : ((near L b (M + 4) \ near L b M).card : ℝ) ≤ Q := by
      have := card_ring_le (L := L) (b := b) hbx hby hx hy (N := N) M 1 (by omega)
      rw [mul_one, one_mul] at this
      exact Nat.cast_le.mpr this
    have e2 : ((near L b M \ near L b (M - 4 * j)).card : ℝ) ≤ m * Q := by
      have := card_ring_le (L := L) (b := b) hbx hby hx hy (N := N) (M - 4 * j) j (by omega)
      rw [Nat.sub_add_cancel (by omega)] at this
      have h6 := this.trans (Nat.mul_le_mul_right _ (show j ≤ m by omega))
      rw [hQ]
      exact_mod_cast h6
    have e3 : ((near L b M).card : ℝ) ≤ 4 * F := by
      have := (card_near_le (L := L) b hx hy M).trans
        (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (show s + 2 * M ≤ s + 2 * N by omega) 2))
      rw [hF]
      exact_mod_cast this
    have e4 : (((4 * (64 * (s + 2 * N + 8)) : ℕ)) : ℝ) = 4 * Q := by rw [hQ]; push_cast; ring
    rw [e4] at h5
    have x1 := Real.exp_pos (-v₁)
    have x2 := Real.exp_pos (-v₂)
    have h7 : ((near L b (M + 4) \ near L b M).card : ℝ) +
        (near L b M \ near L b (M - 4 * j)).card * Real.exp (-v₁) +
        (near L b M).card * Real.exp (-v₂) + τ₁ * (4 * Q) ≤ rimCost s N m v₁ v₂ := by
      rw [hA]
      have := mul_le_mul_of_nonneg_right e2 x1.le
      have := mul_le_mul_of_nonneg_right e3 x2.le
      linarith
    rw [show 4 * (j + 1) = 4 * j + 4 by ring]
    set A := rimCost s N m v₁ v₂
    set y := Real.log (Zt b layer k (M + 4) (4 * j + 4)) - Real.log 2
    set z := ((τ₁ + τ₂) / (1 + (τ₁ + τ₂))) ^ j * F with hz
    have h8 : (1 + (τ₁ + τ₂)) * y ≤ A + (τ₁ + τ₂) * (A + z) := by
      have := mul_le_mul_of_nonneg_left h3 h1
      have := mul_le_mul_of_nonneg_left h4 h2.le
      nlinarith
    have h9 : y ≤ (A + (τ₁ + τ₂) * (A + z)) / (1 + (τ₁ + τ₂)) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    refine h9.trans (le_of_eq ?_)
    rw [pow_succ, hz]
    field_simp
    ring

/-! ### Disagreements forced by the bands -/

/-- One hit in each of `m` well separated bands forces `m` disagreeing edges. -/
theorem bands_disagree {D n₀ g m s R : ℕ} {Z : Box} {S : Spins (Site L)} (hg : 8 ≤ g)
    (hs : 4 * s < D * g) (hm : g * m ≤ n₀) (hR : D * n₀ + s ≤ R)
    (hS : ∀ i, 1 ≤ i → i ≤ n₀ → Meets b (D * (i - 1) + 1, D * i) s S)
    (hZ : ∀ v ∈ Z.sites L, rad b v ≤ R ∧ S v = false)
    (hZx : Z.x0 + m ≤ Z.x1 + 1) (hZy : Z.y0 + m ≤ Z.y1 + 1) (hZL : Z.x1 < L ∧ Z.y1 < L) :
    m ≤ dis (near L b R) S := by
  classical
  have hex : ∀ l : Fin m, ∃ v : Site L, S v = true ∧ D * (g * (l.val + 1) - 1) + 1 ≤ rad b v + s ∧
      rad b v ≤ D * (g * (l.val + 1)) + s := by
    intro l
    have h1 : g * (l.val + 1) ≤ g * m := Nat.mul_le_mul_left _ l.isLt
    have h2 : g * 1 ≤ g * (l.val + 1) := Nat.mul_le_mul_left _ (by omega)
    exact hS (g * (l.val + 1)) (by omega) (by omega)
  choose w hw1 hw2 hw3 using hex
  have hDg : D * 8 ≤ D * g := Nat.mul_le_mul_left _ hg
  have hmono : ∀ i j : Fin m, i < j → rad b (w i) < rad b (w j) := by
    intro i j hij
    have h1 := hw3 i
    have h2 := hw2 j
    have h3 : D * (g * (i.val + 1)) + D * g ≤ D * (g * (j.val + 1)) := by
      rw [← Nat.mul_add]
      refine Nat.mul_le_mul_left _ ?_
      calc g * (i.val + 1) + g = g * (i.val + 1 + 1) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (by have : i.val < j.val := hij; omega)
    rw [Nat.mul_sub, mul_one] at h2
    omega
  have hinj : Function.Injective fun i => rad b (w i) := by
    intro i j hij
    rcases lt_trichotomy i j with h | h | h
    · exact absurd hij (hmono i j h).ne
    · exact h
    · exact absurd hij.symm (hmono j i h).ne
  have hcard : (univ.image w).card = m := by
    rw [card_image_of_injective _ fun i j h => hinj (congrArg (rad b) h), card_univ,
      Fintype.card_fin]
  have h1 := many_disagree b Z (R := R) (m := m) (S := S) (univ.image w) (fun v hv => by
      obtain ⟨i, -, rfl⟩ := mem_image.mp hv
      refine ⟨hw1 i, (hw3 i).trans (le_trans (Nat.add_le_add_right ?_ _) hR)⟩
      exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul_left _ i.isLt).trans hm)) (by
      intro v hv v' hv' h
      obtain ⟨i, -, rfl⟩ := mem_image.mp (mem_coe.mp hv)
      obtain ⟨j, -, rfl⟩ := mem_image.mp (mem_coe.mp hv')
      rw [hinj h]) hZ hZx hZy hZL
  rwa [hcard, min_self] at h1

/-! ### All bands active -/

theorem surrounded (h : Sched layer T) (hL : 2 ≤ L) {n q J : ℕ} (hn : 1 ≤ n) (hq : J + 3 ≤ q)
    (hT : 32 * n * 2 ^ J ≤ T) (hbx : b.x0 ≤ b.x1) (hby : b.y0 ≤ b.y1)
    {s : ℕ} (hx : b.x1 + 1 ≤ b.x0 + s) (hy : b.y1 + 1 ≤ b.y0 + s)
    {k : Site L → Kind} (hk : ∀ v, k v ≠ .meas) {Z : Box}
    (hZk : ∀ v : Site L, rad Z v ≤ 32 * n * 2 ^ J → k v = .none)
    (hZr : ∀ v ∈ Z.sites L, rad b v ≤ 32 * n * 2 ^ q + 32 * n * 2 ^ J)
    (hZx : Z.x0 + 2 ^ q ≤ Z.x1 + 1) (hZy : Z.y0 + 2 ^ q ≤ Z.y1 + 1) (hZL : Z.x1 < L ∧ Z.y1 < L)
    {f : Label (Site L) → ℝ} (hf : ∀ y, f y ≤ 1)
    (hf0 : ∀ y, f y ≠ 0 → ∀ i, 1 ≤ i → i ≤ 2 ^ q →
      ∃ v, cell y v ≠ idc ∧ 32 * n * (i - 1) + 1 ≤ rad b v ∧ rad b v ≤ 32 * n * i)
    {N : ℕ} (hN : N = 32 * n * 2 ^ q + 2 * (32 * n * 2 ^ J))
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 < v₂) :
    Small b layer N (32 * n * 2 ^ J) k f ((θ ^ (J * (n * 2 ^ q)))⁻¹ *
      (2 * Real.exp (rimCost s N (8 * n) v₁ v₂ +
        ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ (8 * n) *
          ((s + 2 * N : ℕ) : ℝ) ^ 2))) := by
  classical
  set D := 32 * n with hD
  set K0 := 2 * Real.exp (rimCost s N (8 * n) v₁ v₂ +
        ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ (8 * n) *
          ((s + 2 * N : ℕ) : ℝ) ^ 2) with hK0
  have hk' := upto_ne (b := b) hk N
  have hpowJ : 1 ≤ 2 ^ J := Nat.one_le_two_pow
  have hDJ : D ≤ D * 2 ^ J := Nat.le_mul_of_pos_right _ (by omega)
  have hDq : D ≤ D * 2 ^ q := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos q)
  -- a site to start the encoding
  have v0 : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
  -- the identity box
  let φ : Site L → ℕ := fun v => D * 2 ^ J + 1 - rad Z v
  have hφ : Lip φ := fun e he => by
    have := rad_step Z he
    simp only [φ]
    omega
  have hoff0 : ∀ S, start (upto b N k) S ≠ 0 → Off φ 0 S := by
    intro S hS w hw
    simp only [φ] at hw
    refine (start_ne_zero hS w).2 ?_
    unfold upto
    split_ifs
    exacts [hZk w (by omega), rfl]
  have hZoff : ∀ {S : Spins (Site L)} {u : ℕ}, u ≤ D * 2 ^ J → Off φ u S →
      ∀ v ∈ Z.sites L, S v = false := by
    intro S u hu hS v hv
    have h1 := (mem_filter.mp hv).2
    have h2 : rad Z v = 0 := by unfold rad; omega
    exact hS v (by simp only [φ, h2]; omega)
  let Bs : Finset (ℕ × ℕ) := (Icc 1 (2 ^ q)).image fun i => (D * (i - 1) + 1, D * i)
  have hBs : ∀ B ∈ Bs, ∀ x, f x * base (upto b N k) x ≠ 0 → Hits b B 0 x := by
    intro B hB x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hB
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    obtain ⟨v, hv, h3, h4⟩ := hf0 x (left_ne_zero_of_mul hx) i h1 h2
    exact ⟨v, hv, h3, h4⟩
  -- one doubling of the depth at a time
  have key : ∀ j, j ≤ J → ∃ a : Spins (Site L) → ℝ, (∀ S, 0 ≤ a S) ∧
      Dom (twirls (cone b layer N (D * 2 ^ j)) fun y => f y * base (upto b N k) y) a ∧
      (∀ S, a S ≠ 0 → Off φ (D * 2 ^ j) S) ∧
      ∑ S, a S ≤ (θ ^ (j * (n * 2 ^ q)))⁻¹ * K0 := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨pushes (cone b layer N (D * 2 ^ 0)) (start (upto b N k)),
        pushes_nonneg (start_nonneg _),
        (dom_start hf hk').twirls fun e he => edges_ne (h.mem_cone he), h.off_cone hφ hoff0 _, ?_⟩
      have h1 := h.rim_chain hL v0 hbx hby hx hy hk (N := N) hv₁ hv₂ (8 * n) (8 * n) le_rfl
        (by omega) N (by omega) le_rfl
      have h2 : 4 * (8 * n) = D * 2 ^ 0 := by omega
      rw [h2] at h1
      have hpos : 0 < Zt b layer k N (D * 2 ^ 0) :=
        sum_pushes_pos _ (start_nonneg _) (sum_start_le (b := b) hk hx hy N).1
      have h3 : (θ ^ (0 * (n * 2 ^ q)))⁻¹ * K0 = K0 := by simp
      rw [h3]
      calc Zt b layer k N (D * 2 ^ 0) = Real.exp (Real.log (Zt b layer k N (D * 2 ^ 0))) :=
            (Real.exp_log hpos).symm
        _ ≤ Real.exp (Real.log 2 + (rimCost s N (8 * n) v₁ v₂ +
              ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ (8 * n) *
                ((s + 2 * N : ℕ) : ℝ) ^ 2)) := Real.exp_le_exp.mpr (by linarith)
        _ = K0 := by rw [Real.exp_add, Real.exp_log (by norm_num)]
    | succ j ih =>
      intro hj
      obtain ⟨a, h1, h2, h3, h4⟩ := ih (by omega)
      have hpow : 2 ^ (j + 1) ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) hj
      have hDpow : D * 2 ^ (j + 1) ≤ D * 2 ^ J := Nat.mul_le_mul_left _ hpow
      have hround : D * 2 ^ j + 4 * (8 * n * 2 ^ j) = D * 2 ^ (j + 1) := by rw [hD]; ring
      have hq2 : 2 ^ (j + 3) * 2 ^ (q - (j + 3)) = 2 ^ q := by
        rw [← pow_add]
        congr 1
        omega
      obtain ⟨a', h5, h6, h7, h8⟩ := h.decay hBs hφ h1 h2 h3 h4 (fun _ => 2 ^ (q - (j + 3)))
        (J := 8 * n * 2 ^ j) (by omega) (by omega) fun i hi S hS hoff => by
          have hs' : D * 2 ^ j + 4 * i + 4 ≤ D * 2 ^ (j + 1) := by omega
          have hle : 2 ^ (q - (j + 3)) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
          refine bands_disagree (Z := Z) (D := D) (n₀ := 2 ^ q) (g := 2 ^ (j + 3))
            (s := D * 2 ^ j + 4 * i) ?_ ?_ hq2.le ?_ ?_ ?_ (by omega) (by omega) hZL
          · calc 8 = 2 ^ 3 := by norm_num
              _ ≤ _ := Nat.pow_le_pow_right (by norm_num) (by omega)
          · have : D * 2 ^ (j + 3) = 4 * (D * 2 ^ (j + 1)) := by ring
            omega
          · omega
          · intro i' h9 h10
            exact hS _ (mem_image.mpr ⟨i', mem_Icc.mpr ⟨h9, h10⟩, rfl⟩)
          · intro v hv
            exact ⟨(hZr v hv).trans (by omega), hZoff (by omega) hoff v hv⟩
      rw [hround] at h6 h7
      refine ⟨a', h5, h6, h7, h8.trans (le_of_eq ?_)⟩
      rw [sum_const, card_range, smul_eq_mul]
      have h9 : 8 * n * 2 ^ j * 2 ^ (q - (j + 3)) = n * 2 ^ q := by
        rw [← hq2]
        ring
      rw [h9, ← mul_assoc, ← mul_inv, ← pow_add]
      congr 3
      ring
  obtain ⟨a, h1, h2, -, h4⟩ := key J le_rfl
  exact ⟨a, h1, h2, h4⟩

end A43.Entropy
