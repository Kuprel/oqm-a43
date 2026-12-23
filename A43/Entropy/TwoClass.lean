import A43.Entropy.Contact

/-!
# Relaxation with a rim

When nothing is known about the outside of a patch, the weight near its rim does
not relax. Edges are put in two classes. All edges but a rim are visited when the
patch grows by four layers and four sites, at the price of the starting weight
of the new sites. The edges of the full-depth core are visited when only the
depth grows, at no price. A small exponent on the first class and a large one on
the second bound the total weight by the exponential of the rim length times the
small exponent.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

section words
variable {V : Type} [Fintype V] [DecidableEq V]

/-- Mean number of disagreements against lost weight. -/
theorem mean_dis {a' : Spins V → ℝ} (ha' : ∀ S, 0 ≤ a' S) (hz : 0 < ∑ S, a' S) {H : Finset (V × V)}
    {Z : ℝ} (hZ : 0 < Z) (h : ∑ S, a' S * θ ^ dis H S ≤ Z) :
    Real.log θ * (∑ S, a' S * dis H S) ≤
      (∑ S, a' S) * (Real.log Z - Real.log (∑ S, a' S)) := by
  have := Frontier.mean_energy a' (fun S => Real.log θ * dis H S)
    (Real.log Z - Real.log (∑ S, a' S)) ha' (by
      rw [Real.exp_sub, Real.exp_log hZ, Real.exp_log hz, mul_div_cancel₀ _ hz.ne']
      refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h
      rw [mul_comm (Real.log θ), Real.exp_nat_mul, Real.exp_log θ_pos])
  refine le_trans (le_of_eq ?_) this
  rw [mul_sum]
  exact sum_congr rfl fun S _ => by ring

/-- Entropy bound with two classes of edges. -/
theorem entropy_two {E H₁ H₂ : Finset (V × V)} (h21 : H₂ ⊆ H₁) {a' : Spins V → ℝ}
    (ha' : ∀ S, 0 ≤ a' S) (h1 : ∀ S, a' S ≤ 1) (hz : 0 < ∑ S, a' S) (P : Spins V → Prop)
    (hP : ∀ S, a' S ≠ 0 → P S) (root : V)
    (hcode : ∀ S T, P S → P T → S root = T root →
      (∀ e ∈ E, S e.1 = S e.2 ↔ T e.1 = T e.2) → S = T)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    Real.log (∑ S, a' S) - Real.log 2 ≤ (E \ H₁).card + (H₁ \ H₂).card * Real.exp (-v₁) +
      H₂.card * Real.exp (-v₂) +
        (v₁ * (∑ S, a' S * dis H₁ S) + v₂ * ∑ S, a' S * dis H₂ S) / ∑ S, a' S := by
  classical
  let X := {S : Spins V // P S}
  let code : X → Bool × Finset ↥E := fun S =>
    (S.1 root, univ.filter fun e => S.1 e.1.1 ≠ S.1 e.1.2)
  have hinj : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    refine hcode S.1 T.1 S.2 T.2 (congrArg Prod.fst h) fun e he => ?_
    have h2 := congrArg (fun z => (⟨e, he⟩ : ↥E) ∈ z.2) h
    simp only [code, mem_filter, mem_univ, true_and, eq_iff_iff] at h2
    exact not_iff_not.mp h2
  let u : V × V → ℝ := fun e => if e ∈ H₂ then v₂ else if e ∈ H₁ then v₁ else 0
  let w : ↥E → ℝ := fun e => u e.1
  have hsumX : ∀ f : Spins V → ℝ, ∑ S : X, a' S.1 * f S.1 = ∑ S, a' S * f S := by
    intro f
    rw [← sum_subtype (univ.filter P) (by simp) (fun S => a' S * f S)]
    refine sum_subset (filter_subset _ _) fun S _ hS => ?_
    have : a' S = 0 := by
      by_contra h0
      exact hS (mem_filter.mpr ⟨mem_univ S, hP S h0⟩)
    rw [this, zero_mul]
  have hZX : ∑ S : X, a' S.1 = ∑ S, a' S := by simpa using hsumX fun _ => 1
  have hent := Frontier.log_weight (fun S : X => a' S.1) (fun S => ∑ e ∈ (code S).2, w e)
    (Real.log 2 + ∑ e, Real.exp (-w e)) (fun S => ha' _) (fun S => h1 _) (hZX ▸ hz)
    (Frontier.code_weight code w hinj)
  have hwE : ∑ e, Real.exp (-w e) ≤ (E \ H₁).card + (H₁ \ H₂).card * Real.exp (-v₁) +
      H₂.card * Real.exp (-v₂) := by
    have h2 : ∑ e, Real.exp (-w e) = ∑ e ∈ E, Real.exp (-u e) :=
      sum_coe_sort E fun e => Real.exp (-u e)
    have h3 : ∀ e ∈ E, Real.exp (-u e) ≤ (if e ∈ E \ H₁ then 1 else 0) +
        (if e ∈ H₁ \ H₂ then Real.exp (-v₁) else 0) + (if e ∈ H₂ then Real.exp (-v₂) else 0) := by
      intro e he
      by_cases c2 : e ∈ H₂
      · simp [u, c2, h21 c2]
      · by_cases c1 : e ∈ H₁
        · simp [u, c2, c1]
        · simp [u, c2, c1, he]
    rw [h2]
    refine (sum_le_sum h3).trans ?_
    rw [sum_add_distrib, sum_add_distrib]
    have h4 : ∀ (F : Finset (V × V)) (c : ℝ), 0 ≤ c →
        ∑ e ∈ E, (if e ∈ F then c else 0) ≤ F.card * c := by
      intro F c hc
      rw [← sum_filter, sum_const, nsmul_eq_mul]
      refine mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card fun e he => ?_)) hc
      exact (mem_filter.mp he).2
    have := h4 (E \ H₁) 1 zero_le_one
    have := h4 (H₁ \ H₂) _ (Real.exp_pos (-v₁)).le
    have := h4 H₂ _ (Real.exp_pos (-v₂)).le
    linarith
  have hwdis : ∀ S : X, ∑ e ∈ (code S).2, w e ≤ v₁ * dis H₁ S.1 + v₂ * dis H₂ S.1 := by
    intro S
    have h2 : ∑ e ∈ (code S).2, w e = ∑ e ∈ E.filter (fun e => S.1 e.1 ≠ S.1 e.2), u e := by
      show ∑ e ∈ univ.filter (fun e : ↥E => S.1 e.1.1 ≠ S.1 e.1.2), u e.1 = _
      rw [sum_filter, sum_filter]
      exact sum_coe_sort E fun e => if S.1 e.1 ≠ S.1 e.2 then u e else 0
    have h3 : ∀ e, u e ≤ (if e ∈ H₁ then v₁ else 0) + (if e ∈ H₂ then v₂ else 0) := by
      intro e
      by_cases c2 : e ∈ H₂
      · simp [u, c2, h21 c2, hv₁]
      · by_cases c1 : e ∈ H₁ <;> simp [u, c2, c1]
    have h4 : ∀ (F : Finset (V × V)) (c : ℝ), 0 ≤ c →
        ∑ e ∈ E.filter (fun e => S.1 e.1 ≠ S.1 e.2), (if e ∈ F then c else 0) ≤ c * dis F S.1 := by
      intro F c hc
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun e he => ?_)) hc
      obtain ⟨h5, h6⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h6, (mem_filter.mp h5).2⟩
    rw [h2]
    refine (sum_le_sum fun e _ => h3 e).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (h4 H₁ v₁ hv₁) (h4 H₂ v₂ hv₂)
  have hE : (∑ S : X, a' S.1 * ∑ e ∈ (code S).2, w e) / ∑ S : X, a' S.1 ≤
      (v₁ * (∑ S, a' S * dis H₁ S) + v₂ * ∑ S, a' S * dis H₂ S) / ∑ S, a' S := by
    rw [hZX]
    refine div_le_div_of_nonneg_right ?_ hz.le
    calc _ ≤ ∑ S : X, a' S.1 * (v₁ * dis H₁ S.1 + v₂ * dis H₂ S.1) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hwdis S) (ha' _)
      _ = ∑ S, a' S * (v₁ * dis H₁ S + v₂ * dis H₂ S) :=
          hsumX fun S => v₁ * dis H₁ S + v₂ * dis H₂ S
      _ = _ := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun S _ => by ring
  rw [hZX] at hent hE
  linarith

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

/-! ### Patches with a rim -/

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ} {b : Box}

/-- Total weight of the patch of size `N` after `t` layers. -/
def Zt (b : Box) (layer : ℕ → List (Site L × Site L)) (k : Site L → Kind) (N t : ℕ) : ℝ :=
  ∑ S, pushes (cone b layer N t) (start (upto b N k)) S

/-- Words of the patch vanish beyond distance `N`. -/
theorem Sched.words_upto (h : Sched layer T) {k : Site L → Kind} {N t : ℕ} {S : Spins (Site L)}
    (hS : pushes (cone b layer N t) (start (upto b N k)) S ≠ 0) {v : Site L} (hv : N < rad b v) :
    S v = false := by
  have key : ∀ (l : List (Site L × Site L)), (∀ e ∈ l, v ≠ e.1 ∧ v ≠ e.2) →
      ∀ a : Spins (Site L) → ℝ, (∀ S, a S ≠ 0 → S v = false) → ∀ S, pushes l a S ≠ 0 →
        S v = false := by
    intro l
    induction l with
    | nil => intro _ a ha S hS; exact ha S hS
    | cons e l ih =>
      intro hl a ha S hS
      refine ih (fun f hf => hl f (List.mem_cons_of_mem _ hf)) (push e a) ?_ S hS
      intro R hR
      obtain ⟨S', -, hS'⟩ := exists_ne_zero_of_sum_ne_zero hR
      have h1 := ha S' (left_ne_zero_of_mul hS')
      have h2 := right_ne_zero_of_mul hS'
      have hev := hl e List.mem_cons_self
      have h3 : ∀ c, level e c S' v = S' v := fun c => by simp [level, hev.1, hev.2]
      unfold pull at h2
      split_ifs at h2 with h4
      · by_cases h5 : S' = R
        · exact h5 ▸ h1
        · simp [h5] at h2
      · by_cases h5 : level e false S' = R
        · rw [← h5, h3, h1]
        · by_cases h6 : level e true S' = R
          · rw [← h6, h3, h1]
          · simp [h5, h6] at h2
  refine key _ (fun e he => ?_) _ (fun S hS => ?_) S hS
  · have := h.cone_rad he
    exact ⟨fun h => by rw [← h] at this; omega, fun h => by rw [← h] at this; omega⟩
  · exact (start_ne_zero hS v).2 (by rw [upto, if_neg (by omega)])

/-- One step of relaxation with two classes. -/
theorem Sched.two_step (h : Sched layer T) (v0 : Site L) {k : Site L → Kind}
    (hk : ∀ v, k v ≠ .meas) {M t : ℕ} (ht : t + 4 ≤ T) (hM : t ≤ M) {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁)
    (hv₂ : 0 ≤ v₂) {δ : ℕ}
    (hδ : (univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4).card ≤ δ) :
    (1 + (v₁ + v₂) / Real.log θ) * (Real.log (Zt b layer k (M + 4) (t + 4)) - Real.log 2) ≤
      ((near L b (M + 4) \ near L b M).card + (near L b M \ near L b (M - t)).card * Real.exp (-v₁)
        + (near L b M).card * Real.exp (-v₂)) + v₁ / Real.log θ * δ +
      v₁ / Real.log θ * (Real.log (Zt b layer k M t) - Real.log 2) +
      v₂ / Real.log θ * (Real.log (Zt b layer k (M + 4) t) - Real.log 2) := by
  classical
  have hk' : ∀ N v, upto b N k v ≠ .meas := by
    intro N v
    unfold upto
    split_ifs
    exacts [hk v, by simp]
  set a0 := start (upto b (M + 4) k) with ha0
  have hpos0 : ∀ N, 0 < ∑ S, start (upto b N k) S := fun N => by
    rw [sum_start (hk' N)]
    positivity
  have hn0 : ∀ S, 0 ≤ a0 S := start_nonneg _
  set a' := pushes (cone b layer (M + 4) (t + 4)) a0 with ha'
  have hZ' : Zt b layer k (M + 4) (t + 4) = ∑ S, a' S := rfl
  have hn' : ∀ S, 0 ≤ a' S := pushes_nonneg hn0
  have h1' : ∀ S, a' S ≤ 1 := ((paired_start _).pushes fun e he => edges_ne (h.mem_cone he)).le_one
    hn'
  have hz' : 0 < ∑ S, a' S := sum_pushes_pos _ hn0 (hpos0 _)
  have hzt : ∀ N s, 0 < Zt b layer k N s := fun N s =>
    sum_pushes_pos _ (start_nonneg _) (hpos0 _)
  have hlog := log_θ_pos
  -- all edges but the rim
  have hg1 : ∑ S, a' S * θ ^ dis (near L b M) S ≤ (4 / 3) ^ δ * Zt b layer k M t := by
    have h2 := sum_gain (H := near L b M) deg4_edges (filter_subset _ _)
      (l := added b layer M t) (fun e he => h.mem_added he)
      (fun e he => by
        have h' := h.near_added (b := b) (ρ := M - t) (t := t) (e := e) ht
          (by rwa [Nat.sub_add_cancel hM])
        rwa [Nat.sub_add_cancel hM] at h')
      (a := pushes (cone b layer M t) a0) (pushes_nonneg hn0)
    rw [← h.pushes_deeper] at h2
    refine h2.trans ?_
    set s := univ.filter fun v : Site L => M < rad b v ∧ rad b v ≤ M + 4 with hs
    have h3 := sum_start_reset (upto b (M + 4) k) (l := cone b layer M t) s (fun i hi e he => by
      have h4 := h.cone_rad he
      have h5 := (mem_filter.mp hi).2
      exact ⟨fun h6 => by rw [← h6] at h4; omega, fun h6 => by rw [← h6] at h4; omega⟩) (hk' _)
    have h4 : (fun v => if v ∈ s then Kind.none else upto b (M + 4) k v) = upto b M k := by
      funext v
      simp only [hs, mem_filter, mem_univ, true_and, upto]
      split_ifs <;> first | rfl | omega
    rw [h4] at h3
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (hzt M t).le)
    exact pow_le_pow_right₀ (by norm_num) hδ
  -- edges of the core
  have hg2 : ∑ S, a' S * θ ^ dis (near L b (M - t)) S ≤ Zt b layer k (M + 4) t := by
    have h2 := sum_gain (H := near L b (M - t)) deg4_edges (filter_subset _ _)
      (l := slice b layer (M + 4) t ++ slice b layer (M + 4) (t + 1) ++
        slice b layer (M + 4) (t + 2) ++ slice b layer (M + 4) (t + 3)) ?_ ?_
      (a := pushes (cone b layer (M + 4) t) a0) (pushes_nonneg hn0)
    · rw [← pushes_append] at h2
      have h3 : cone b layer (M + 4) (t + 4) = cone b layer (M + 4) t ++
          (slice b layer (M + 4) t ++ slice b layer (M + 4) (t + 1) ++
            slice b layer (M + 4) (t + 2) ++ slice b layer (M + 4) (t + 3)) := by
        rw [show t + 4 = t + 1 + 1 + 1 + 1 from rfl]
        simp only [cone_succ, List.append_assoc]
      rw [← h3] at h2
      exact h2
    · intro e he
      simp only [List.mem_append, slice, List.mem_filter] at he
      rcases he with ((he | he) | he) | he <;> exact h.mem _ e he.1
    · intro e he
      obtain ⟨he1, he2⟩ := mem_filter.mp he
      obtain ⟨u, hu1, hu2, hu⟩ := h.cover t ht e he1
      have hin : Inside b (M + 4) (u, e) := by
        show rad b e.1 + u + 1 ≤ M + 4 ∨ rad b e.2 + u + 1 ≤ M + 4
        omega
      have hmem : e ∈ slice b layer (M + 4) u := List.mem_filter.mpr ⟨hu, decide_eq_true hin⟩
      simp only [List.mem_append]
      have : u = t ∨ u = t + 1 ∨ u = t + 2 ∨ u = t + 3 := by omega
      rcases this with rfl | rfl | rfl | rfl
      exacts [Or.inl (Or.inl (Or.inl hmem)), Or.inl (Or.inl (Or.inr hmem)),
        Or.inl (Or.inr hmem), Or.inr hmem]
  have hm1 := mean_dis hn' hz' (by have := hzt M t; positivity) hg1
  have hm2 := mean_dis hn' hz' (hzt _ _) hg2
  have hsub : near L b (M - t) ⊆ near L b M := by
    intro e he
    obtain ⟨he1, he2⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨he1, by omega⟩
  have hent := entropy_two (E := near L b (M + 4)) hsub hn' h1' hz'
    (fun S => ∀ v, M + 4 < rad b v → S v = false) (fun S hS v hv => h.words_upto hS hv) v0
    (by
      intro S S' hS hS' hr hd
      refine eq_of_agree v0 hr fun e he => ?_
      by_cases hen : e ∈ near L b (M + 4)
      · exact hd e hen
      · have h1 : ¬ (rad b e.1 ≤ M + 4 ∨ rad b e.2 ≤ M + 4) := fun h' =>
          hen (mem_filter.mpr ⟨he, h'⟩)
        push Not at h1
        rw [hS _ h1.1, hS _ h1.2, hS' _ h1.1, hS' _ h1.2]) hv₁ hv₂
  rw [hZ']
  set Z' := ∑ S, a' S
  set d1 := ∑ S, a' S * dis (near L b M) S
  set d2 := ∑ S, a' S * dis (near L b (M - t)) S
  have h43 : Real.log ((4 / 3) ^ δ * Zt b layer k M t) ≤ δ + Real.log (Zt b layer k M t) := by
    rw [Real.log_mul (by positivity) (hzt M t).ne', Real.log_pow]
    have : Real.log (4 / 3) ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 4 / 3 by norm_num)
      linarith
    nlinarith [(Nat.cast_nonneg δ : (0 : ℝ) ≤ δ)]
  have e1 : v₁ * (d1 / Z') ≤ v₁ / Real.log θ * (δ + Real.log (Zt b layer k M t) - Real.log Z') := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hv₁
    rw [div_le_div_iff₀ hz' hlog]
    nlinarith
  have e2 : v₂ * (d2 / Z') ≤
      v₂ / Real.log θ * (Real.log (Zt b layer k (M + 4) t) - Real.log Z') := by
    rw [div_mul_eq_mul_div, mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hv₂
    rw [div_le_div_iff₀ hz' hlog]
    nlinarith
  have e3 : (v₁ * d1 + v₂ * d2) / Z' = v₁ * (d1 / Z') + v₂ * (d2 / Z') := by ring
  have e4 : ((near L b (M - t)).card : ℝ) * Real.exp (-v₂) ≤ (near L b M).card * Real.exp (-v₂) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (card_le_card hsub)) (Real.exp_pos _).le
  rw [e3] at hent
  rw [add_div]
  generalize v₁ / Real.log θ = τ₁ at *
  generalize v₂ / Real.log θ = τ₂ at *
  nlinarith

end A43.Entropy
