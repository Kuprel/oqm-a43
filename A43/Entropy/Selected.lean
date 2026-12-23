import A43.Entropy.Bands
import A43.Entropy.Kept
import A43.Entropy.Filters
import A43.Entropy.Tiles

/-!
# The patch of a selected pair of tiles

A selected pair `(u, v)` has a minus tile `u` and a plus tile `v` next to it. If `u`
belongs to `A`, the patch is a thin one at the top of `v`. Otherwise it surrounds
`u`, and its size depends on the number `κ` of active bands before the first empty
one.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

/-- Scales of the patches: `n`, the binary logarithms `q` of the number of bands and `J`
of the depth ratio. -/
structure Scale where
  n : ℕ
  q : ℕ
  J : ℕ
  hn : 1 ≤ n
  hq : J + 3 ≤ q

/-- The tile size. -/
def Scale.b (c : Scale) : ℕ := 128 * c.n * 2 ^ c.q
/-- The depth of the longest patch. -/
def Scale.T (c : Scale) : ℕ := 32 * c.n * 2 ^ c.J
/-- Its size. -/
def Scale.N (c : Scale) : ℕ := 32 * c.n * 2 ^ c.q + 2 * c.T

theorem Scale.T_le (c : Scale) : 32 * c.T ≤ c.b := by
  obtain ⟨n, q, J, hn, hq⟩ := c
  simp only [Scale.T, Scale.b]
  have h : 2 ^ (J + 3) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) hq
  calc 32 * (32 * n * 2 ^ J) = 128 * n * 2 ^ (J + 3) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h

theorem Scale.T_ge (c : Scale) : 32 * c.n ≤ c.T := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)

theorem Scale.b_eq (c : Scale) : c.b = 4 * (32 * c.n * 2 ^ c.q) := by unfold Scale.b; ring

variable (t : Tiling) (c : Scale)

/-- Sites of a tile. -/
def tileSet (u : Interface.Pt) : Finset (Site t.L) := univ.filter fun x => t.tc x = u

/-- The band number `i` around a tile. -/
def band (u : Interface.Pt) (i : ℕ) : Finset (Site t.L) :=
  univ.filter fun x => 32 * c.n * (i - 1) + 1 ≤ rad (t.box u) x ∧ rad (t.box u) x ≤ 32 * c.n * i

/-- The patch. -/
def region (u v : Interface.Pt) (κ : ℕ) : Region :=
  if u.2 = t.k + 1 then ⟨t.top v, 4, 4⟩
  else if κ < 2 ^ c.q then ⟨t.box u, 32 * c.n * κ + 16 * c.n, 8 * c.n⟩ else ⟨t.box u, c.N, c.T⟩

/-- The sets the support must meet. -/
def hits (u : Interface.Pt) (κ : ℕ) : Finset (Finset (Site t.L)) :=
  if u.2 = t.k + 1 then ∅ else insert (tileSet t u) ((Icc 1 κ).image (band t c u))

/-- The first empty band. -/
def gone (u : Interface.Pt) (κ : ℕ) : Finset (Site t.L) :=
  if u.2 = t.k + 1 then ∅ else if κ < 2 ^ c.q then band t c u (κ + 1) else ∅

/-- The bound for the patch. -/
def cost (v₁ v₂ : ℝ) (u : Interface.Pt) (κ : ℕ) : ℝ :=
  if u.2 = t.k + 1 then (θ ^ (c.b - 16))⁻¹
  else if κ < 2 ^ c.q then 2 * Real.exp 2 * (θ ^ c.n)⁻¹
  else (θ ^ (c.J * (c.n * 2 ^ c.q)))⁻¹ * (2 * Real.exp (rimCost (2 * c.b) c.N (8 * c.n) v₁ v₂ +
    ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ (8 * c.n) *
      ((2 * c.b + 2 * c.N : ℕ) : ℝ) ^ 2))

/-- The kept region. -/
def keptA : Finset (Site t.L) := univ.filter fun x => t.H ≤ x.2.val
/-- The measured region. -/
def measB : Finset (Site t.L) := univ.filter fun x => t.h ≤ x.2.val ∧ x.2.val < t.H

theorem cost_nonneg (v₁ v₂ : ℝ) (u κ) : 0 ≤ cost t c v₁ v₂ u κ := by
  have := θ_pos
  unfold cost
  split_ifs <;> positivity

theorem adj_bounds {u v : Interface.Pt} (h : Interface.Adj u v) :
    |v.1 - u.1| ≤ 1 ∧ |v.2 - u.2| ≤ 1 := by
  simp only [Interface.Adj, mem_insert, mem_singleton, Prod.ext_iff, Prod.fst_sub,
    Prod.snd_sub] at h
  simp only [abs_le]
  omega

variable {t c}

/-- A selected pair. -/
structure Pair' (t : Tiling) (u v : Interface.Pt) : Prop where
  adj : Interface.Adj u v
  minus : u ∈ Interface.tiles t.w t.k ∨ u.2 = t.k + 1
  plus : t.Plus v

theorem Pair'.tile {u v : Interface.Pt} (h : Pair' t u v) (hu : u.2 ≠ t.k + 1) :
    u ∈ Interface.tiles t.w t.k := h.minus.resolve_right hu

theorem Pair'.row {u v : Interface.Pt} (h : Pair' t u v) (hu : u.2 = t.k + 1) :
    v ∈ Interface.tiles t.w t.k ∧ v.2 = t.k := by
  have h1 := (adj_bounds h.adj).2
  have h2 := t.k_pos
  rw [abs_le] at h1
  rcases h.plus with h3 | h3
  · refine ⟨h3, ?_⟩
    have := (mem_Icc.mp (mem_product.mp h3).2)
    omega
  · omega

theorem rad_zero {b : Box} {L : ℕ} {x : Site L} (h : x ∈ b.sites L) : rad b x = 0 := by
  have h1 := (mem_filter.mp h).2
  unfold rad
  omega

theorem region_size (hb : t.b = c.b) (u v : Interface.Pt) (κ : ℕ) :
    4 ≤ (region t c u v κ).t ∧ (region t c u v κ).t ≤ c.T ∧
      (u.2 ≠ t.k + 1 → (region t c u v κ).N < t.b) := by
  have h1 := c.hn
  have h2 := c.T_ge
  have h3 := c.T_le
  have h4 := c.b_eq
  unfold region
  split_ifs with h5 h6
  · exact ⟨le_rfl, by show 4 ≤ c.T; omega, fun h => absurd h5 h⟩
  · refine ⟨by show 4 ≤ 8 * c.n; omega, by show 8 * c.n ≤ c.T; omega, fun _ => ?_⟩
    have : 32 * c.n * (κ + 1) ≤ 32 * c.n * 2 ^ c.q := Nat.mul_le_mul_left _ h6
    show 32 * c.n * κ + 16 * c.n < t.b
    rw [Nat.mul_succ] at this
    omega
  · refine ⟨by show 4 ≤ c.T; omega, le_rfl, fun _ => ?_⟩
    show c.N < t.b
    unfold Scale.N
    omega

/-- The patch stays near its minus tile. -/
theorem region_near (hb : t.b = c.b) {u v : Interface.Pt} (h : Pair' t u v) {κ : ℕ}
    {x : Site t.L} (hx : rad (region t c u v κ).b x ≤ (region t c u v κ).N) :
    |(t.tc x).1 - u.1| ≤ 2 ∧ |(t.tc x).2 - u.2| ≤ 2 := by
  by_cases hu : u.2 = t.k + 1
  · obtain ⟨h1, h2⟩ := h.row hu
    have h3 := adj_bounds h.adj
    have hx' : rad (t.top v) x ≤ 4 := by simpa only [region, hu, if_true] using hx
    simp only [abs_le] at h3 ⊢
    rcases t.top_near h1 h2 hx' with ⟨h4, h5⟩ | h4
    · have := (t.tc_row x).2.mpr h4
      omega
    · rw [h4]
      omega
  · have h1 := (region_size hb u v κ).2.2 hu
    have h2 : (region t c u v κ).b = t.box u := by
      unfold region
      rw [if_neg hu]
      split_ifs <;> rfl
    rw [h2] at hx
    have := t.tc_near (h.tile hu) (hx.trans_lt h1)
    simp only [abs_le] at this ⊢
    omega

theorem band_near (hb : t.b = c.b) {u : Interface.Pt} (h : u ∈ Interface.tiles t.w t.k) {κ : ℕ}
    (hκ : κ < 2 ^ c.q) {x : Site t.L} (hx : x ∈ band t c u (κ + 1)) :
    |(t.tc x).1 - u.1| ≤ 1 ∧ |(t.tc x).2 - u.2| ≤ 1 := by
  refine t.tc_near h ((mem_filter.mp hx).2.2.trans_lt ?_)
  have h1 : 32 * c.n * (κ + 1) ≤ 32 * c.n * 2 ^ c.q := Nat.mul_le_mul_left _ hκ
  have h2 := c.b_eq
  have h3 := t.hb
  omega

theorem hits_near {u v : Interface.Pt} (h : Pair' t u v) {κ : ℕ} (hκ : κ ≤ 2 ^ c.q)
    {U : Finset (Site t.L)} (hU : U ∈ hits t c u κ) {x : Site t.L} (hx : x ∈ U) :
    rad (region t c u v κ).b x + 4 ≤ (region t c u v κ).N := by
  have hn := c.hn
  have hT := c.T_ge
  unfold hits at hU
  split_ifs at hU with hu
  · exact absurd hU (notMem_empty _)
  · have h1 : rad (t.box u) x ≤ 32 * c.n * κ := by
      rcases mem_insert.mp hU with rfl | hU
      · rw [rad_zero ((t.mem_box (h.tile hu) x).mpr (mem_filter.mp hx).2)]
        exact Nat.zero_le _
      · obtain ⟨i, hi, rfl⟩ := mem_image.mp hU
        exact (mem_filter.mp hx).2.2.trans (Nat.mul_le_mul_left _ (mem_Icc.mp hi).2)
    unfold region
    rw [if_neg hu]
    split_ifs with h2
    · show rad (t.box u) x + 4 ≤ 32 * c.n * κ + 16 * c.n
      omega
    · obtain rfl : κ = 2 ^ c.q := by omega
      show rad (t.box u) x + 4 ≤ c.N
      unfold Scale.N
      omega

variable {layer : ℕ → List (Site t.L × Site t.L)} {T : ℕ}

/-- The bound for one patch, for any kinds compatible with the filters. -/
theorem region_small (h : Sched layer T) (hT : c.T ≤ T) (hb : t.b = c.b) {v₀ v₁ v₂ : ℝ}
    (hv₀ : 0 < v₀) (hv₁ : 0 ≤ v₁) (hv₂ : 0 < v₂)
    (hs1 : 4 * (4 * (c.b : ℝ)) ^ 2 * Real.exp (-v₀) ≤ 1)
    (hs2 : (v₀ / Real.log θ / (1 + v₀ / Real.log θ)) ^ c.n * (4 * (c.b : ℝ)) ^ 2 ≤ 1)
    {u v : Interface.Pt} (hp : Pair' t u v) {κ : ℕ} (hκ : κ ≤ 2 ^ c.q)
    {Ms : Finset (Site t.L)} (hMv : v.2 ≠ 0 → tileSet t v ⊆ Ms) (hMg : gone t c u κ ⊆ Ms)
    (hMA : u.2 = t.k + 1 → ∀ x : Site t.L, rad (t.top v) x ≤ 4 → t.H ≤ x.2.val → x ∉ Ms)
    {k : Site t.L → Kind} (hk : ∀ x, k x ≠ .meas) (hk1 : ∀ x ∈ Ms, k x = .none)
    (hk2 : ∀ x, x ∉ keptA t → x ∉ measB t → k x = .none)
    (hk3 : ∀ x ∈ keptA t, x ∉ Ms → k x = .keep) :
    Small (region t c u v κ).b layer (region t c u v κ).N (region t c u v κ).t k
      (ind (hits t c u κ) ∅) (cost t c v₁ v₂ u κ) := by
  have hn := c.hn
  have hTg := c.T_ge
  have hTl := c.T_le
  have hbe := c.b_eq
  have htb := t.hb
  have hLb := t.hL
  have hkv : ∀ x : Site t.L, t.tc x = v → k x = .none := by
    intro x hx
    by_cases hv : v.2 = 0
    · have h1 := (t.tc_row x).1.mp (by rw [hx, hv])
      have h2 := t.hB
      refine hk2 x (fun h3 => ?_) fun h3 => ?_
      · have := (mem_filter.mp h3).2
        omega
      · have := (mem_filter.mp h3).2.1
        omega
    · exact hk1 x (hMv hv (mem_filter.mpr ⟨mem_univ x, hx⟩))
  by_cases hu : u.2 = t.k + 1
  · -- contact
    obtain ⟨h1, h2⟩ := hp.row hu
    have h3 := t.top_size h1 h2
    have h4 := t.hB
    simp only [region, cost, hu, if_true]
    refine contact h (by omega) (ind_le_one _ _) (r := t.H) (by omega) t.hA rfl rfl
      (by rw [← hb]; exact h3.1) h3.2 (fun x hx hr => ?_) fun x hx hr => ?_
    · exact hk3 x (mem_filter.mpr ⟨mem_univ x, hr⟩) (hMA hu x hx hr)
    · rcases t.top_near h1 h2 hx with h5 | h5
      · omega
      · exact hkv x h5
  · have hut := hp.tile hu
    have hsz := t.box_size (Or.inl hut)
    have hgone : κ < 2 ^ c.q → band t c u (κ + 1) ⊆ Ms := by
      intro h1
      simpa only [gone, hu, if_false, h1, if_true] using hMg
    have hhit : ∀ y, ind (hits t c u κ) ∅ y ≠ 0 → Hit (tileSet t u) y ∧
        ∀ i, 1 ≤ i → i ≤ κ → Hit (band t c u i) y := by
      intro y hy
      have h1 := (ind_ne_zero hy).1
      simp only [hits, hu, if_false] at h1
      exact ⟨h1 _ (mem_insert_self _ _), fun i h2 h3 =>
        h1 _ (mem_insert_of_mem (mem_image.mpr ⟨i, mem_Icc.mpr ⟨h2, h3⟩, rfl⟩))⟩
    by_cases h1 : κ < 2 ^ c.q
    · -- an empty band
      have h2 : 32 * c.n * (κ + 1) ≤ 32 * c.n * 2 ^ c.q := Nat.mul_le_mul_left _ h1
      have h2' : 32 * c.n * (κ + 1) = 32 * c.n * κ + 32 * c.n := by ring
      obtain ⟨far, hfar⟩ := t.exists_far hut
      have h3 : ((2 * c.b + 2 * (32 * c.n * κ + 16 * c.n) : ℕ) : ℝ) ^ 2 ≤ (4 * (c.b : ℝ)) ^ 2 := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
        exact_mod_cast (show 2 * c.b + 2 * (32 * c.n * κ + 16 * c.n) ≤ 4 * c.b by omega)
      simp only [region, cost, hu, h1, if_true, if_false]
      refine isolated h hn (by omega) hk (fun x h4 h5 => ?_) (ind_le_one _ _) (fun y hy => ?_)
        (far := far) (by omega) (s := 2 * c.b) (by omega) (by omega) hv₀ ?_ ?_
      · refine hk1 x (hgone h1 (mem_filter.mpr ⟨mem_univ x, ?_, ?_⟩))
        · rw [Nat.add_sub_cancel]
          exact h4
        · omega
      · obtain ⟨x, hx, hxy⟩ := (hhit y hy).1
        exact ⟨x, hxy, rad_zero ((t.mem_box hut x).mpr (mem_filter.mp hx).2)⟩
      · refine le_trans ?_ hs1
        gcongr
      · refine le_trans (mul_le_mul_of_nonneg_left h3 ?_) hs2
        have := div_pos hv₀ log_θ_pos
        positivity
    · -- all bands active
      obtain rfl : κ = 2 ^ c.q := by omega
      have hq1 : 1 ≤ 2 ^ c.q := Nat.one_le_two_pow
      have hq2 : 2 ^ c.q ≤ c.n * 2 ^ c.q := Nat.le_mul_of_pos_left _ hn
      have hq3 : 32 * c.n * 2 ^ c.q = 32 * (c.n * 2 ^ c.q) := by ring
      obtain ⟨Z, h2, h3, h4, h5, h6, h7⟩ := t.zone hut hp.plus hp.adj (T := c.T) (m := 2 ^ c.q)
        hq1 (by omega)
      simp only [region, cost, hu, lt_irrefl, if_false]
      refine surrounded h (by omega) hn c.hq hT (by omega) (by omega) (s := 2 * c.b) (by omega)
        (by omega) hk (Z := Z) (fun x hx => hkv x (h6 x hx)) (fun x hx => ?_) h2.le h3.le ⟨h4, h5⟩
        (ind_le_one _ _) (fun y hy i h8 h9 => ?_) rfl hv₁ hv₂
      · have := h7 x hx
        have h8 : 32 * c.n * 2 ^ c.J = c.T := rfl
        omega
      · obtain ⟨x, hx, hxy⟩ := (hhit y hy).2 i h8 h9
        exact ⟨x, hxy, (mem_filter.mp hx).2.1, (mem_filter.mp hx).2.2⟩

end A43.Entropy
