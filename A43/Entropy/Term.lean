import A43.Entropy.Kept
import A43.Entropy.Filters

/-!
# The norm of one filtered term

The filter asks for support in some sets near the patches and for none in `Ms`.
If each patch obeys its local bound, the average over the patch gates of the
norm is at most the product of the square roots.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ}
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

theorem Cap.mono {V : Type} [Fintype V] [DecidableEq V] {c c' : Label V → ℝ} {K : ℝ}
    (h : ∀ y, c y ≤ c' y) (hc : Cap c' K) : Cap c K := fun ψ =>
  (sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (h y) (sq_nonneg' ψ y)).trans (hc ψ)

theorem twirls_mono {V : Type} [Fintype V] [DecidableEq V] {l : List (V × V)}
    {c d : Label V → ℝ} (h : ∀ x, c x ≤ d x) (x) : twirls l c x ≤ twirls l d x := by
  induction l generalizing c d with
  | nil => exact h x
  | cons e l ih => exact ih (twirl_mono h)

theorem mix_upto (b : Box) (N : ℕ) (k : Site L → Kind) : mix (upto b N k) = upto b N (mix k) := by
  funext v
  unfold mix upto
  split_ifs <;> simp_all

theorem mix_ne {V : Type} (k : V → Kind) (v) : mix k v ≠ .meas := by
  unfold mix
  split_ifs with h
  exacts [by simp, h]

/-! ### Kinds with a filter -/

section filt
variable {V : Type} [Fintype V] [DecidableEq V]

/-- The kinds of the sites once the set `Ms` is known to be empty. -/
def filt (A M Ms : Finset V) (v : V) : Kind :=
  if v ∈ Ms then .none else if v ∈ A then .keep else if v ∈ M then .meas else .none

variable {A M Ms : Finset V} {v : V}

theorem filt_meas (h : filt A M Ms v = .meas) : v ∈ M := by
  unfold filt at h
  split_ifs at h with h1 h2 h3
  exact h3

theorem filt_or (h : filt A M Ms v ≠ .meas) : filt A M Ms v = .keep ∨ filt A M Ms v = .none := by
  unfold filt at h ⊢
  split_ifs at h ⊢
  exacts [Or.inr rfl, Or.inl rfl, absurd rfl h, Or.inr rfl]

theorem mix_filt_gone (h : v ∈ Ms) : mix (filt A M Ms) v = .none := by simp [mix, filt, h]
theorem mix_filt_out (h1 : v ∉ A) (h2 : v ∉ M) : mix (filt A M Ms) v = .none := by
  simp [mix, filt, h1, h2]
theorem mix_filt_keep (h1 : v ∈ A) (h2 : v ∉ Ms) : mix (filt A M Ms) v = .keep := by
  simp [mix, filt, h1, h2]

theorem base_filt (Hs : Finset (Finset V)) (y : Label V) :
    base (kinds A M) y * ind Hs Ms y ^ 2 ≤ base (filt A M Ms) y := by
  by_cases hy : ind Hs Ms y = 0
  · rw [hy]
    simpa using base_nonneg (filt A M Ms) y
  · obtain ⟨-, h2⟩ := ind_ne_zero hy
    have h4 : ind Hs Ms y ^ 2 ≤ 1 := pow_le_one₀ (ind_nonneg _ _ _) (ind_le_one _ _ _)
    refine (mul_le_of_le_one_right (base_nonneg _ _) h4).trans ?_
    refine prod_le_prod (fun v _ => fac_nonneg _ _) fun v _ => ?_
    by_cases hv : v ∈ Ms
    · simp only [filt, hv, if_true, h2 v hv, kinds]
      split_ifs <;> norm_num [fac]
    · simp only [filt, hv, if_false, kinds]
      exact le_rfl

theorem ind_factor {J : Type} [Fintype J] [DecidableEq J] {H : J → Finset (Finset V)}
    {y : Label V} (hy : ind (univ.biUnion H) Ms y ≠ 0) :
    ((univ : Finset J).toList.map fun j => ind (H j) ∅ y).prod = 1 := by
  refine List.prod_eq_one fun x hx => ?_
  obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
  exact if_pos ⟨fun U hU => (ind_ne_zero hy).1 U (mem_biUnion.mpr ⟨j, mem_univ j, hU⟩), by simp⟩

theorem split_sets (B Q Ms : Finset V) : B = B \ (Q ∪ Ms) ∪ (B ∩ Q) \ Ms ∪ B ∩ Ms ∧
    Disjoint (B \ (Q ∪ Ms)) ((B ∩ Q) \ Ms) ∧ Disjoint (B \ (Q ∪ Ms)) (B ∩ Ms) ∧
    Disjoint ((B ∩ Q) \ Ms) (B ∩ Ms) := by
  refine ⟨?_, disjoint_left.mpr fun v h1 h2 => ?_, disjoint_left.mpr fun v h1 h2 => ?_,
    disjoint_left.mpr fun v h1 h2 => ?_⟩
  · ext v
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  all_goals
    simp only [mem_sdiff, mem_union, mem_inter] at h1 h2
    tauto

theorem cell_add_zl {E : Finset V} (y : Label V) {z : Word V} (hz : z ∈ words E) (hv : v ∉ E) :
    cell (y + zl z) v = cell y v := by
  have h1 := mem_words.mp hz v hv
  refine Prod.ext ?_ ?_
  · show xor (y.1 v) false = y.1 v
    simp
  · show xor (y.2 v) (z v) = y.2 v
    simp [h1]

end filt

/-- The bound for one filtered term. An operation is given by its layer and its edge. -/
theorem term_bound {J : Type} [Fintype J] [DecidableEq J] (hU : Uniform mat)
    {F : ℕ × (Site L × Site L) → Matrix Pair Pair ℂ} (hF : ∀ x, (F x)ᴴ * F x = 1)
    (h : Sched layer T)
    (hL : 2 ≤ L) {A B : Finset (Site L)} (hAB : Disjoint A B) {R : J → Region}
    (hW : ∀ i j, i ≠ j → Disjoint (ball L (R i).b (R i).N) (ball L (R j).b (R j).N))
    (ht4 : ∀ j, 4 ≤ (R j).t) (htT : ∀ j, (R j).t ≤ T)
    {H : J → Finset (Finset (Site L))} {Ms : Finset (Site L)}
    (hH : ∀ j, ∀ U ∈ H j, ∀ v ∈ U, rad (R j).b v + 4 ≤ (R j).N) {K : J → ℝ}
    (hK0 : ∀ j, 0 ≤ K j)
    (hS : ∀ j, ∀ k : Site L → Kind, (∀ v, k v ≠ .meas) → (∀ v ∈ Ms, k v = .none) →
      (∀ v, v ∉ A → v ∉ B → k v = .none) → (∀ v ∈ A, v ∉ Ms → k v = .keep) →
      Small (R j).b layer (R j).N (R j).t k (ind (H j) ∅) (K j))
    (ψ : Wave (Site L)) :
    avg (act mat Prod.snd F) (kept layer T R univ.toList).reverse
      (N A B (ind (univ.biUnion H) Ms)) ψ ≤ √(∏ j, K j) * (norm2 ψ).re := by
  classical
  set l := (kept layer T R univ.toList).map Prod.snd with hl
  have hmem : ∀ {e}, e ∈ l ↔ ∃ j, e ∈ cone (R j).b layer (R j).N (R j).t := by
    intro e
    rw [hl, mem_kept fun j _ => htT j]
    simp
  set Q : Finset (Site L) := univ.filter fun v => ∃ e ∈ l, v = e.1 ∨ v = e.2 with hQ
  have hQmem : ∀ {v}, v ∈ Q ↔ ∃ e ∈ l, v = e.1 ∨ v = e.2 := by simp [hQ]
  set M := (B ∩ Q) \ Ms with hM
  set E := B \ (Q ∪ Ms) with hE
  obtain ⟨hBeq, hEM, hED, hMD⟩ := split_sets B Q Ms
  rw [← hE, ← hM] at hBeq hEM
  rw [← hE] at hED
  rw [← hM] at hMD
  have htouch : ∀ j v, rad (R j).b v + 4 ≤ (R j).N → v ∈ Q := by
    intro j v hv
    obtain ⟨e, he, hev⟩ := exists_edge hL v
    obtain ⟨s, -, hs, hes⟩ := h.cover 0 ((Nat.zero_add 4).le.trans ((ht4 j).trans (htT j))) e he
    refine hQmem.mpr ⟨e, hmem.mpr ⟨j, mem_cone.mpr ⟨s, ?_, hes, ?_⟩⟩, hev⟩
    · have := ht4 j
      omega
    · show rad (R j).b e.1 + s + 1 ≤ _ ∨ rad (R j).b e.2 + s + 1 ≤ _
      rcases hev with rfl | rfl <;> omega
  have hball : ∀ {j v}, v ∈ ball L (R j).b (R j).N ↔ rad (R j).b v ≤ (R j).N := by simp [ball]
  have hQball : ∀ {e} {v} {j}, e ∈ cone (R j).b layer (R j).N (R j).t → (v = e.1 ∨ v = e.2) →
      v ∈ ball L (R j).b (R j).N := by
    intro e v j he hv
    have := h.cone_rad he
    rcases hv with rfl | rfl
    exacts [hball.mpr this.1, hball.mpr this.2]
  refine avg_norm_le hU hF hAB hBeq hEM hED hMD ?_ ?_ (fun e he => ?_) (fun e he => ?_) ?_
    (prod_nonneg fun j _ => hK0 j) ψ
  · intro y hy v hv
    exact congrArg Prod.snd ((ind_ne_zero hy).2 v (mem_inter.mp hv).2)
  · intro y z hz
    refine ind_congr (fun U hU v hv => cell_add_zl y hz fun hvE => ?_)
      fun v hv => cell_add_zl y hz fun hvE => ?_
    · obtain ⟨j, -, hj⟩ := mem_biUnion.mp hU
      exact (mem_sdiff.mp hvE).2 (mem_union_left _ (htouch j v (hH j U hj v hv)))
    · exact (mem_sdiff.mp hvE).2 (mem_union_right _ hv)
  · obtain ⟨j, hj⟩ := hmem.mp (List.mem_map.mpr ⟨e, he, rfl⟩)
    exact edges_ne (h.mem_cone hj)
  · have he' : e.2 ∈ l := List.mem_map.mpr ⟨e, he, rfl⟩
    exact ⟨fun hv => (mem_sdiff.mp hv).2 (mem_union_left _ (hQmem.mpr ⟨_, he', Or.inl rfl⟩)),
      fun hv => (mem_sdiff.mp hv).2 (mem_union_left _ (hQmem.mpr ⟨_, he', Or.inr rfl⟩))⟩
  -- the bound for the averaged weights
  obtain ⟨k, hk⟩ : ∃ k, k = filt A M Ms := ⟨_, rfl⟩
  have hpt : ∀ y, base (kinds A M) y * ind (univ.biUnion H) Ms y ^ 2 ≤
      ((univ : Finset J).toList.map fun j => ind (H j) ∅ y).prod * base k y := by
    intro y
    rw [hk]
    by_cases hy : ind (univ.biUnion H) Ms y = 0
    · rw [hy, zero_pow two_ne_zero, mul_zero]
      exact mul_nonneg (List.prod_nonneg fun x hx => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hx
        exact ind_nonneg _ _ _) (base_nonneg _ _)
    · rw [ind_factor hy, one_mul]
      exact base_filt _ y
  have hkm : ∀ {v}, k v = .meas → v ∈ M := fun h => filt_meas (hk ▸ h)
  refine Cap.mono (twirls_mono hpt) ?_
  rw [h.twirls_kept hW (nodup_toList _) fun j _ => htT j, ← prod_map_toList]
  have hls : ∀ j, ∀ e ∈ cone (R j).b layer (R j).N (R j).t,
      e.1 ∈ ball L (R j).b (R j).N ∧ e.2 ∈ ball L (R j).b (R j).N :=
    fun j e he => ⟨hQball he (Or.inl rfl), hQball he (Or.inr rfl)⟩
  have hloc : ∀ j, Local (ball L (R j).b (R j).N) (ind (H j) ∅) := by
    intro j x y hxy
    refine ind_congr (fun U hU v hv => hxy v (hball.mpr ?_)) fun v hv => absurd hv (notMem_empty v)
    have := hH j U hU v hv
    omega
  have hout : ∀ v, (∀ j ∈ (univ : Finset J).toList, v ∉ ball L (R j).b (R j).N) →
      k v = .keep ∨ k v = .none := by
    intro v hv
    by_cases h1 : k v = .meas
    · obtain ⟨e, he, hev⟩ := hQmem.mp (mem_inter.mp (mem_sdiff.mp (hkm h1)).1).2
      obtain ⟨j, hj⟩ := hmem.mp he
      exact absurd (hQball hj hev) (hv j (mem_toList.mpr (mem_univ j)))
    · rw [hk] at h1 ⊢
      exact filt_or h1
  have hpatch : ∀ j ∈ (univ : Finset J).toList, Patch (ball L (R j).b (R j).N)
      (cone (R j).b layer (R j).N (R j).t) k (ind (H j) ∅) (K j) := by
    intro j _
    obtain ⟨a, ha, hdom, hsum⟩ := hS j (mix k) (mix_ne k)
      (fun v hv => hk ▸ mix_filt_gone hv)
      (fun v h1 h2 => hk ▸ mix_filt_out h1 fun h => h2 (mem_inter.mp (mem_sdiff.mp h).1).1)
      (fun v h1 h2 => hk ▸ mix_filt_keep h1 h2)
    refine patch_of_dom (hls j) (hloc j) ha hsum ?_
    have h1 : (fun v => if v ∈ ball L (R j).b (R j).N then k v else Kind.none) =
        upto (R j).b (R j).N k := by
      funext v
      simp only [hball, upto]
    have h4 : ∀ v, upto (R j).b (R j).N k v = .meas →
        ∃ e ∈ cone (R j).b layer (R j).N (R j).t, v = e.1 ∨ v = e.2 := by
      intro v hv
      have h2 : rad (R j).b v ≤ (R j).N ∧ k v = .meas := by
        unfold upto at hv
        split_ifs at hv with h3
        exact ⟨h3, hv⟩
      obtain ⟨e, he, hev⟩ := hQmem.mp (mem_inter.mp (mem_sdiff.mp (hkm h2.2)).1).2
      obtain ⟨i, hi⟩ := hmem.mp he
      by_cases hij : i = j
      · subst hij
        exact ⟨e, hi, hev⟩
      · exact absurd (hball.mpr h2.1) (disjoint_left.mp (hW i j hij) (hQball hi hev))
    rw [h1, twirls_mix (suppOnly_ind _) _ (fun e he => edges_ne (h.mem_cone he)) h4, mix_upto]
    exact hdom
  exact cap_prod (W := fun j => ball L (R j).b (R j).N)
    (ls := fun j => cone (R j).b layer (R j).N (R j).t) (f := fun j => ind (H j) ∅) (K := K)
    (k := k) hW hls hloc (fun j x => ind_nonneg _ _ _) (nodup_toList _) hout hpatch

end A43.Entropy
