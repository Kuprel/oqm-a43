import A43.Entropy.Kinds
import A43.Entropy.Signs

/-!
# Independent patches

The averages in disjoint patches act on separate factors. If each factor is
bounded by a weighted sum of swap words of its patch, the product pairs with the
squared Pauli means of any wave to at most the product of the total weights.
The wave need not factor.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford Circuit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A function of the cells in `W`. -/
def Local (W : Finset V) (c : Label V → ℝ) : Prop :=
  ∀ x y, (∀ v ∈ W, cell x v = cell y v) → c x = c y

theorem Local.put2 {W : Finset V} {c : Label V → ℝ} (h : Local W c) {e : V × V}
    (h1 : e.1 ∉ W) (h2 : e.2 ∉ W) (x p) : c (put2 x e p) = c x :=
  h _ _ fun v hv => cell_put2_of_ne (fun h => h1 (h ▸ hv)) (fun h => h2 (h ▸ hv)) x p

theorem Local.twirl {W : Finset V} {c : Label V → ℝ} (h : Local W c) {e : V × V}
    (h1 : e.1 ∈ W) (h2 : e.2 ∈ W) : Local W (twirl e c) := by
  intro x y hxy
  unfold Entropy.twirl
  rw [hxy _ h1, hxy _ h2, h x y hxy]
  congr 2
  refine sum_congr rfl fun p _ => h _ _ fun v hv => ?_
  have := hxy v hv
  simp only [cell, Entropy.put2, Prod.mk.injEq] at this ⊢
  constructor
  · split_ifs
    exacts [rfl, rfl, this.1]
  · split_ifs
    exacts [rfl, rfl, this.2]

theorem Local.twirls {W : Finset V} {c : Label V → ℝ} (h : Local W c) {l : List (V × V)}
    (hl : ∀ e ∈ l, e.1 ∈ W ∧ e.2 ∈ W) : Local W (twirls l c) := by
  induction l generalizing c with
  | nil => exact h
  | cons e l ih =>
    exact ih (h.twirl (hl e List.mem_cons_self).1 (hl e List.mem_cons_self).2)
      fun f hf => hl f (List.mem_cons_of_mem _ hf)

variable {J : Type} [DecidableEq J]

/-- The averages of disjoint patches factor. -/
theorem twirls_prod {W : J → Finset V} (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {ls : J → List (V × V)} (hls : ∀ j, ∀ e ∈ ls j, e.1 ∈ W j ∧ e.2 ∈ W j)
    {c : J → Label V → ℝ} (hc : ∀ j, Local (W j) (c j)) {js : List J} (hn : js.Nodup)
    {G : Label V → ℝ} (hG : ∀ j ∈ js, ∀ e ∈ ls j, ∀ x p, G (put2 x e p) = G x) (x : Label V) :
    twirls (js.flatMap ls) (fun x => G x * (js.map fun j => c j x).prod) x =
      G x * (js.map fun j => twirls (ls j) (c j) x).prod := by
  induction js generalizing G with
  | nil => simp
  | cons j js ih =>
    rw [List.nodup_cons] at hn
    have hother : ∀ i ∈ js, ∀ e ∈ ls j, ∀ x p, c i (put2 x e p) = c i x := by
      intro i hi e he x p
      have hij : j ≠ i := fun h => hn.1 (h ▸ hi)
      have hd := hW j i hij
      exact (hc i).put2 (disjoint_left.mp hd (hls j e he).1) (disjoint_left.mp hd (hls j e he).2)
        x p
    have hinv : ∀ e ∈ ls j, ∀ x p,
        G (put2 x e p) * (js.map fun i => c i (put2 x e p)).prod =
          G x * (js.map fun i => c i x).prod := by
      intro e he x p
      rw [hG j List.mem_cons_self e he]
      congr 2
      exact List.map_congr_left fun i hi => hother i hi e he x p
    simp only [List.flatMap_cons, twirls_append, List.map_cons, List.prod_cons]
    have h1 : twirls (ls j) (fun x => G x * (c j x * (js.map fun j => c j x).prod)) =
        fun x => (G x * twirls (ls j) (c j) x) * (js.map fun j => c j x).prod := by
      funext y
      have := twirls_mul (g := fun x => G x * (js.map fun i => c i x).prod) hinv (c j) y
      calc _ = twirls (ls j) (fun x => (G x * (js.map fun i => c i x).prod) * c j x) y := by
            congr 1; funext z; ring
        _ = _ := by rw [this]; ring
    rw [h1, ih hn.2]
    · ring
    · intro i hi e he x p
      have hij : i ≠ j := fun h => hn.1 (h ▸ hi)
      have hd := hW i j hij
      rw [hG i (List.mem_cons_of_mem _ hi) e he, ((hc j).twirls (hls j)).put2
        (disjoint_left.mp hd (hls i e he).1) (disjoint_left.mp hd (hls i e he).2)]

/-- A patch: the averages in `W` started from `f` times the site factors are
bounded by weighted swap words of total weight at most `K`. -/
def Patch (W : Finset V) (l : List (V × V)) (k : V → Kind) (f : Label V → ℝ) (K : ℝ) : Prop :=
  ∃ a : Spins V → ℝ, (∀ S, 0 ≤ a S) ∧ ∑ S, a S ≤ K ∧
    ∀ x, twirls l (fun y => f y * ∏ v ∈ W, fac (k v) (cell y v)) x ≤
      ∑ S, a S * ∏ v ∈ W, loc (S v) (cell x v)

/-- Only the cells of the patch matter, so the outside may be set to the identity. -/
theorem patch_of_dom {W : Finset V} {l : List (V × V)} (hl : ∀ e ∈ l, e.1 ∈ W ∧ e.2 ∈ W)
    {k : V → Kind} {f : Label V → ℝ} (hf : Local W f) {a : Spins V → ℝ} (ha : ∀ S, 0 ≤ a S)
    {K : ℝ} (hK : ∑ S, a S ≤ K)
    (h : Dom (twirls l fun y => f y * base (fun v => if v ∈ W then k v else .none) y) a) :
    Patch W l k f K := by
  refine ⟨a, ha, hK, fun x => ?_⟩
  set c : Label V → ℝ := fun y => f y * ∏ v ∈ W, fac (k v) (cell y v) with hc
  have hcl : Local W c := fun x y hxy => by
    simp only [hc]
    rw [hf x y hxy, prod_congr rfl fun v hv => by rw [hxy v hv]]
  set g : Label V → ℝ := fun y => ∏ v ∈ univ \ W, fac .none (cell y v) with hg
  have hsplit : (fun y => f y * base (fun v => if v ∈ W then k v else .none) y) =
      fun y => g y * c y := by
    funext y
    have : base (fun v => if v ∈ W then k v else .none) y =
        g y * ∏ v ∈ W, fac (k v) (cell y v) := by
      rw [base, ← prod_sdiff (subset_univ W)]
      congr 1
      · exact prod_congr rfl fun v hv => by rw [if_neg (mem_sdiff.mp hv).2]
      · exact prod_congr rfl fun v hv => by rw [if_pos hv]
    rw [this, hc]
    ring
  let y : Label V := (cut W x.1, cut W x.2)
  have hyW : ∀ v ∈ W, cell x v = cell y v := fun v hv => by simp [cell, y, cut, hv]
  have hyO : ∀ v, v ∉ W → cell y v = idc := fun v hv => by simp [cell, y, cut, hv]
  have h1 := h y
  rw [hsplit, twirls_mul] at h1
  · have hg1 : g y = 1 := prod_eq_one fun v hv => by
      simp [fac, hyO v (mem_sdiff.mp hv).2]
    rw [hg1, one_mul, ← (hcl.twirls hl) x y hyW] at h1
    refine h1.trans (sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_ (ha S))
    rw [sw, ← prod_sdiff (subset_univ W)]
    have h2 : ∏ v ∈ W, loc (S v) (cell y v) = ∏ v ∈ W, loc (S v) (cell x v) :=
      prod_congr rfl fun v hv => by rw [hyW v hv]
    rw [h2]
    refine mul_le_of_le_one_left (prod_nonneg fun v _ => loc_nonneg _ _) ?_
    refine prod_le_one (fun v _ => loc_nonneg _ _) fun v hv => ?_
    rw [hyO v (mem_sdiff.mp hv).2]
    unfold loc
    split_ifs <;> norm_num
  · intro e he x p
    refine prod_congr rfl fun v hv => ?_
    have hvW := (mem_sdiff.mp hv).2
    rw [cell_put2_of_ne (fun h => hvW (by rw [h]; exact (hl e he).1))
      (fun h => hvW (by rw [h]; exact (hl e he).2))]

/-- Many patches at once. -/
theorem cap_prod {W : J → Finset V} (hW : ∀ i j, i ≠ j → Disjoint (W i) (W j))
    {ls : J → List (V × V)} (hls : ∀ j, ∀ e ∈ ls j, e.1 ∈ W j ∧ e.2 ∈ W j)
    {k : V → Kind} {f : J → Label V → ℝ} (hf : ∀ j, Local (W j) (f j))
    (hf0 : ∀ j x, 0 ≤ f j x) {js : List J} (hn : js.Nodup)
    (hk : ∀ v, (∀ j ∈ js, v ∉ W j) → k v = .keep ∨ k v = .none) {K : J → ℝ}
    (h : ∀ j ∈ js, Patch (W j) (ls j) k (f j) (K j)) :
    Cap (twirls (js.flatMap ls) fun y => (js.map fun j => f j y).prod * base k y)
      (js.map K).prod := by
  classical
  choose! a ha haK hdom using h
  set s := js.toFinset with hs
  have hmem : ∀ {j}, j ∈ s ↔ j ∈ js := List.mem_toFinset
  set c : J → Label V → ℝ := fun j y => f j y * ∏ v ∈ W j, fac (k v) (cell y v) with hc
  have hcl : ∀ j, Local (W j) (c j) := fun j x y hxy => by
    simp only [hc]
    rw [hf j x y hxy, prod_congr rfl fun v hv => by rw [hxy v hv]]
  set U := s.biUnion W with hU
  have hpd : (s : Set J).PairwiseDisjoint W := fun i _ j _ hij => hW i j hij
  set G : Label V → ℝ := fun y => ∏ v ∈ univ \ U, fac (k v) (cell y v) with hG
  -- split the product over the sites
  have hfun : (fun y => (js.map fun j => f j y).prod * base k y) =
      fun y => G y * (js.map fun j => c j y).prod := by
    funext y
    rw [← List.prod_toFinset _ hn, ← List.prod_toFinset _ hn, ← hs, prod_mul_distrib, base,
      ← prod_sdiff (subset_univ U), hU, prod_biUnion hpd]
    ring
  have hG' : ∀ j ∈ js, ∀ e ∈ ls j, ∀ x p, G (put2 x e p) = G x := by
    intro j hj e he x p
    refine prod_congr rfl fun v hv => ?_
    have hvW : v ∉ W j := fun h =>
      (mem_sdiff.mp hv).2 (mem_biUnion.mpr ⟨j, hmem.mpr hj, h⟩)
    rw [cell_put2_of_ne (fun h => hvW (by rw [h]; exact (hls j e he).1))
      (fun h => hvW (by rw [h]; exact (hls j e he).2))]
  -- the global word of a choice of words in the patches
  let word : (↥s → Spins V) → Spins V := fun p v =>
    if h : ∃ j : ↥s, v ∈ W j then p h.choose v else decide (k v = .keep)
  have hword : ∀ p (j : ↥s), ∀ v ∈ W j, word p v = p j v := by
    intro p j v hv
    have h : ∃ j : ↥s, v ∈ W j := ⟨j, hv⟩
    simp only [word, dif_pos h]
    congr 1
    apply Subtype.ext
    by_contra hne
    exact disjoint_left.mp (hW _ _ hne) h.choose_spec hv
  have hsw : ∀ p x, G x * ∏ j : ↥s, ∏ v ∈ W j, loc (p j v) (cell x v) = sw (word p) x := by
    intro p x
    have h1 : ∏ j : ↥s, ∏ v ∈ W j, loc (p j v) (cell x v) =
        ∏ j ∈ s, ∏ v ∈ W j, loc (word p v) (cell x v) := by
      rw [← prod_coe_sort s]
      exact prod_congr rfl fun j _ => prod_congr rfl fun v hv => by rw [hword p j v hv]
    rw [h1, ← prod_biUnion hpd, sw, ← prod_sdiff (subset_univ U)]
    congr 1
    refine prod_congr rfl fun v hv => ?_
    have hvU := (mem_sdiff.mp hv).2
    have h2 : ¬ ∃ j : ↥s, v ∈ W j := fun ⟨j, hj⟩ => hvU (mem_biUnion.mpr ⟨j, j.2, hj⟩)
    simp only [word, dif_neg h2]
    rcases hk v fun j hj hvj => hvU (mem_biUnion.mpr ⟨j, hmem.mpr hj, hvj⟩) with h3 | h3 <;>
      simp [h3, fac, loc]
  have hG0 : ∀ x, 0 ≤ G x := fun x => prod_nonneg fun _ _ => fac_nonneg _ _
  intro ψ
  have hT0 : ∀ j ∈ s, ∀ x, twirls (ls j) (c j) x ≤
      ∑ S, a j S * ∏ v ∈ W j, loc (S v) (cell x v) := fun j hj x => hdom j (hmem.mp hj) x
  have hTn : ∀ j x, 0 ≤ twirls (ls j) (c j) x := fun j => twirls_nonneg fun y =>
    mul_nonneg (hf0 j y) (prod_nonneg fun _ _ => fac_nonneg _ _)
  -- string by string
  have hpt : ∀ x, twirls (js.flatMap ls) (fun y => (js.map fun j => f j y).prod * base k y) x ≤
      ∑ p : ↥s → Spins V, (∏ j : ↥s, a j (p j)) * sw (word p) x := by
    intro x
    rw [hfun, twirls_prod hW hls hcl hn hG', ← List.prod_toFinset _ hn, ← hs]
    calc G x * ∏ j ∈ s, twirls (ls j) (c j) x
        ≤ G x * ∏ j ∈ s, ∑ S, a j S * ∏ v ∈ W j, loc (S v) (cell x v) :=
          mul_le_mul_of_nonneg_left (prod_le_prod (fun j _ => hTn j x) fun j hj => hT0 j hj x)
            (hG0 x)
      _ = _ := by
          rw [← prod_coe_sort s, prod_univ_sum, Fintype.piFinset_univ, mul_sum]
          refine sum_congr rfl fun p _ => ?_
          rw [prod_mul_distrib, mul_left_comm, hsw]
  have ha' : ∀ p : ↥s → Spins V, 0 ≤ ∏ j : ↥s, a j (p j) := fun p =>
    prod_nonneg fun j _ => ha j (hmem.mp j.2) _
  calc _ ≤ ∑ y, (∑ p : ↥s → Spins V, (∏ j : ↥s, a j (p j)) * sw (word p) y) * sq ψ y :=
        sum_le_sum fun y _ => mul_le_mul_of_nonneg_right (hpt y) (sq_nonneg' ψ y)
    _ = ∑ p : ↥s → Spins V, (∏ j : ↥s, a j (p j)) * ∑ y, sw (word p) y * sq ψ y := by
        simp only [sum_mul, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun p _ => sum_congr rfl fun y _ => by ring
    _ ≤ ∑ p : ↥s → Spins V, (∏ j : ↥s, a j (p j)) * (norm2 ψ).re ^ 2 :=
        sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (sum_sw_le ψ _) (ha' p)
    _ = (∏ j ∈ s, ∑ S, a j S) * (norm2 ψ).re ^ 2 := by
        rw [← sum_mul, ← prod_coe_sort s, prod_univ_sum, Fintype.piFinset_univ]
    _ ≤ _ := by
        rw [← List.prod_toFinset _ hn, ← hs]
        exact mul_le_mul_of_nonneg_right (prod_le_prod
          (fun j hj => sum_nonneg fun S _ => ha j (hmem.mp hj) S)
          fun j hj => haK j (hmem.mp hj)) (_root_.sq_nonneg _)

end A43.Entropy
