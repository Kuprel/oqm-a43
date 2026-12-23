import A43.Typical.Typical

/-!
# Typical tests for a random pair of ensembles

The data `w` select two ensembles with the same mean state. For most rotations, chosen
before the data, the two ensembles give nearly the same scores with high probability
over the data. One statement is for a single test, the other for all tests on the
tensor powers of a subspace.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n]
  {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {W : Type} [MeasurableSpace W]

/-- The scores of two ensembles agree within relative error `r`. -/
def Agree (E : Ensemble n Ω) (F : Ensemble n Ω') {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) (r : ℝ) (V : UG n) : Prop :=
  |E.score O V - F.score O V| ≤ r * F.score O V

/-- The scores depend measurably on the rotation and the data. -/
def JointlyMeasurable (E : W → Ensemble n Ω) : Prop :=
  ∀ {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ),
    Measurable fun p : UG n × W => (E p.2).score O p.1

theorem measurableSet_near {E : W → Ensemble n Ω} (hE : JointlyMeasurable E) {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) (δ : ℝ) :
    MeasurableSet {p : UG n × W | ¬ Near (E p.2) O δ p.1} :=
  (measurableSet_le (continuous_abs.measurable.comp ((hE O).sub_const _))
    measurable_const).compl

variable {P : Measure W} [IsProbabilityMeasure P] {E : W → Ensemble n Ω} {F : W → Ensemble n Ω'}

/-- For most rotations, with high probability over the data all scores of finitely many
tests are near the benchmark, for both ensembles. -/
theorem most_near (hD : 2 ≤ Fintype.card n) (hs : ∀ w, (F w).state = (E w).state)
    (hE : JointlyMeasurable E) (hF : JointlyMeasurable F)
    (hi : Integrable (fun w => (E w).pur) P) {κ : ℝ} (hκ : ∫ w, (E w).pur ∂P ≤ κ) {k : ℕ}
    {T : Finset (Matrix (Fin k → n) (Fin k → n) ℂ)} (hT : ∀ O ∈ T, O.PosSemidef) {δ ε : ℝ}
    (hδ : 0 < δ) (hε : 0 < ε) :
    (haarU n).real {V | ε < P.real {w | ∃ O ∈ T, ¬ Near (E w) O δ V ∨ ¬ Near (F w) O δ V}} ≤
      T.card * (2 * varConst k / δ ^ 2) * κ / ε := by
  classical
  have hp : ∀ w, (F w).pur = (E w).pur := fun w => by rw [Ensemble.pur, Ensemble.pur, hs w]
  have hc : 0 ≤ varConst k := by unfold varConst pairConst; positivity
  set bad : Set (UG n × W) := ⋃ O ∈ T,
    ({p | ¬ Near (E p.2) O δ p.1} ∪ {p | ¬ Near (F p.2) O δ p.1}) with hbad
  have hm : MeasurableSet bad := Finset.measurableSet_biUnion _ fun O _ =>
    (measurableSet_near hE O δ).union (measurableSet_near hF O δ)
  have hmem : ∀ V w, (V, w) ∈ bad ↔ ∃ O ∈ T, ¬ Near (E w) O δ V ∨ ¬ Near (F w) O δ V := by
    intro V w
    simp [hbad]
  have h := markov_swap (haarU n) P hm
    (hi.const_mul (T.card * (2 * varConst k / δ ^ 2))) (fun w => ?_) hε
  · simp only [hmem] at h
    refine h.trans (div_le_div_of_nonneg_right ?_ hε.le)
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hκ (by positivity)
  · have h1 : {V | (V, w) ∈ bad} = ⋃ O ∈ T,
        ({V | ¬ Near (E w) O δ V} ∪ {V | ¬ Near (F w) O δ V}) := by
      ext V
      simp [hbad]
    rw [h1]
    refine (measureReal_biUnion_finset_le _ _).trans ?_
    have h2 : ∀ O ∈ T, (haarU n).real ({V | ¬ Near (E w) O δ V} ∪ {V | ¬ Near (F w) O δ V}) ≤
        2 * varConst k / δ ^ 2 * (E w).pur := by
      intro O hO
      refine (measureReal_union_le _ _).trans ?_
      have h3 := chebyshev hD (E w) (hT O hO) hδ
      have h4 := chebyshev hD (F w) (hT O hO) hδ
      rw [hp w] at h4
      calc _ ≤ varConst k / δ ^ 2 * (E w).pur + varConst k / δ ^ 2 * (E w).pur := add_le_add h3 h4
        _ = _ := by ring
    refine (sum_le_sum h2).trans (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul]
    ring

/-- One test: for most rotations the two scores agree with high probability. -/
theorem most_agree (hD : 2 ≤ Fintype.card n) (hs : ∀ w, (F w).state = (E w).state)
    (hE : JointlyMeasurable E) (hF : JointlyMeasurable F)
    (hi : Integrable (fun w => (E w).pur) P) {κ : ℝ} (hκ : ∫ w, (E w).pur ∂P ≤ κ) {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {δ ε : ℝ} (hδ : 0 < δ)
    (hδ1 : δ < 1) (hε : 0 < ε) :
    (haarU n).real {V | ε < P.real {w | ¬ Agree (E w) (F w) O (2 * δ / (1 - δ)) V}} ≤
      2 * varConst k / δ ^ 2 * κ / ε := by
  classical
  have h := most_near hD hs hE hF hi hκ (T := {O}) (fun O' h => by
    rw [mem_singleton.mp h]; exact hO) hδ hε
  rw [card_singleton, Nat.cast_one, one_mul] at h
  refine (measureReal_mono fun V hV => ?_).trans h
  refine lt_of_lt_of_le hV (measureReal_mono fun w hw => ?_)
  refine ⟨O, mem_singleton_self O, ?_⟩
  by_contra h1
  rw [not_or, not_not, not_not] at h1
  exact hw (compare_of_near hO hδ hδ1 h1.1 h1.2)

/-- All tests on a subspace: for most rotations all scores agree at once with high
probability. -/
theorem most_agree_subspace (hD : 2 ≤ Fintype.card n) (hs : ∀ w, (F w).state = (E w).state)
    (hE : JointlyMeasurable E) (hF : JointlyMeasurable F)
    (hi : Integrable (fun w => (E w).pur) P) {κ : ℝ} (hκ0 : 0 ≤ κ)
    (hκ : ∫ w, (E w).pur ∂P ≤ κ) {q k : ℕ} (hq : 0 < q) {S : Matrix n (Fin q) ℂ}
    (hS : Sᴴ * S = 1) {t ε : ℝ} (ht : 0 < t) (ht1 : t < 1) (hε : 0 < ε) :
    (haarU n).real {V | ε < P.real {w | ∃ O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ,
        O.PosSemidef ∧ ¬ Agree (E w) (F w) (lift S O) (2 * t / (1 - t)) V}} ≤
      32 * ((q : ℝ) ^ k) ^ 4 * varConst k / t ^ 2 * κ / ε := by
  have hq' : (0 : ℝ) < (q : ℝ) ^ k := by positivity
  have hc : 0 ≤ varConst k := by unfold varConst pairConst; positivity
  have h := most_near hD hs hE hF hi hκ (T := netTests (k := k) S)
    (fun O h => netTests_posSemidef S h) (δ := t / (4 * q ^ k)) (by positivity) hε
  refine (measureReal_mono fun V hV => ?_).trans (h.trans ?_)
  · refine lt_of_lt_of_le hV (measureReal_mono fun w hw => ?_)
    obtain ⟨O, hO, hw⟩ := hw
    by_contra h1
    simp only [Set.mem_ofPred_eq, not_exists, not_and, not_or, not_not] at h1
    exact hw (subspace_of_near hS ht ht1 (fun O hO => (h1 O hO).1) (fun O hO => (h1 O hO).2) hO)
  · refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hκ0) hε.le
    have hcard : ((netTests (k := k) S).card : ℝ) ≤ ((q : ℝ) ^ k) ^ 2 := by
      exact_mod_cast card_netTests S
    calc _ ≤ ((q : ℝ) ^ k) ^ 2 * (2 * varConst k / (t / (4 * q ^ k)) ^ 2) :=
          mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = _ := by
          field_simp
          ring

/-! ### Exponentially small purity -/

theorem Agree.mono {n Ω Ω' : Type} [Fintype n] [DecidableEq n] [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {E : Ensemble n Ω} {F : Ensemble n Ω'} {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {r r' : ℝ} (hr : r ≤ r') {V : UG n}
    (h : Agree E F O r V) : Agree E F O r' V :=
  h.trans (mul_le_mul_of_nonneg_right hr (integral_nonneg fun _ => score_nonneg hO _))

theorem error_le {a : ℝ} (h : 4 ≤ a) :
    (2 : ℝ) ^ (-(a / 4)) < 1 ∧
      2 * (2 : ℝ) ^ (-(a / 4)) / (1 - 2 ^ (-(a / 4))) ≤ 4 * 2 ^ (-(a / 4)) := by
  have h1 : (2 : ℝ) ^ (-(a / 4)) ≤ 1 / 2 := by
    calc (2 : ℝ) ^ (-(a / 4)) ≤ 2 ^ (-1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  have h2 : (0 : ℝ) < 2 ^ (-(a / 4)) := by positivity
  refine ⟨by linarith, ?_⟩
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- `most_agree` when the mean purity is at most `2^(-2a)`. -/
theorem most_agree_decay (hD : 2 ≤ Fintype.card n) (hs : ∀ w, (F w).state = (E w).state)
    (hE : JointlyMeasurable E) (hF : JointlyMeasurable F)
    (hi : Integrable (fun w => (F w).pur) P) {a : ℝ} (ha : 4 ≤ a)
    (hκ : ∫ w, (F w).pur ∂P ≤ 2 ^ (-(2 * a))) {k : ℕ}
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    (haarU n).real {V | 2 ^ (-(a / 2)) <
        P.real {w | ¬ Agree (E w) (F w) O (4 * 2 ^ (-(a / 4))) V}} ≤
      2 * varConst k * 2 ^ (-a) := by
  obtain ⟨hδ1, hδ⟩ := error_le ha
  have hp : ∀ w, (E w).pur = (F w).pur := fun w => by rw [Ensemble.pur, Ensemble.pur, hs w]
  have h1 := most_agree hD hs hE hF (by simpa only [hp] using hi) (by simpa only [hp] using hκ)
    hO (δ := 2 ^ (-(a / 4))) (ε := 2 ^ (-(a / 2))) (by positivity) hδ1 (by positivity)
  refine (measureReal_mono fun V hV => ?_).trans (h1.trans (le_of_eq ?_))
  · exact lt_of_lt_of_le hV (measureReal_mono fun w hw h2 => hw (Agree.mono hO hδ h2))
  · have h2 : ((2 : ℝ) ^ (-(a / 4))) ^ 2 = 2 ^ (-(a / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h2, div_mul_eq_mul_div, div_div, ← Real.rpow_add (by norm_num), mul_div_assoc,
      ← Real.rpow_sub (by norm_num)]
    congr 2
    ring

/-- `most_agree_subspace` when the mean purity is at most `2^(-2a)` and `q^k ≤ 2^(a/8)`. -/
theorem most_agree_subspace_decay (hD : 2 ≤ Fintype.card n)
    (hs : ∀ w, (F w).state = (E w).state) (hE : JointlyMeasurable E) (hF : JointlyMeasurable F)
    (hi : Integrable (fun w => (F w).pur) P) {a : ℝ} (ha : 4 ≤ a)
    (hκ : ∫ w, (F w).pur ∂P ≤ 2 ^ (-(2 * a))) {q k : ℕ} (hq : 0 < q)
    (hqk : (q : ℝ) ^ k ≤ 2 ^ (a / 8)) {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) :
    (haarU n).real {V | 2 ^ (-(a / 2)) <
        P.real {w | ∃ O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ, O.PosSemidef ∧
          ¬ Agree (E w) (F w) (lift S O) (4 * 2 ^ (-(a / 4))) V}} ≤
      32 * varConst k * 2 ^ (-(a / 2)) := by
  obtain ⟨hδ1, hδ⟩ := error_le ha
  have hc : 0 ≤ varConst k := by unfold varConst pairConst; positivity
  have hp : ∀ w, (E w).pur = (F w).pur := fun w => by rw [Ensemble.pur, Ensemble.pur, hs w]
  have h1 := most_agree_subspace (k := k) hD hs hE hF (by simpa only [hp] using hi)
    (κ := 2 ^ (-(2 * a))) (by positivity) (by simpa only [hp] using hκ) hq hS
    (t := 2 ^ (-(a / 4))) (ε := 2 ^ (-(a / 2))) (by positivity) hδ1 (by positivity)
  refine (measureReal_mono fun V hV => ?_).trans (h1.trans ?_)
  · refine lt_of_lt_of_le hV (measureReal_mono fun w hw => ?_)
    obtain ⟨O, hO, h2⟩ := hw
    exact ⟨O, hO, fun h3 => h2 (Agree.mono (lift_posSemidef S hO) hδ h3)⟩
  · have h2 : ((2 : ℝ) ^ (-(a / 4))) ^ 2 = 2 ^ (-(a / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    have h3 : ((q : ℝ) ^ k) ^ 4 ≤ 2 ^ (a / 2) := by
      refine (pow_le_pow_left₀ (by positivity) hqk 4).trans (le_of_eq ?_)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      congr 1
      push_cast
      ring
    rw [h2]
    calc 32 * ((q : ℝ) ^ k) ^ 4 * varConst k / 2 ^ (-(a / 2)) * 2 ^ (-(2 * a)) / 2 ^ (-(a / 2))
        ≤ 32 * 2 ^ (a / 2) * varConst k / 2 ^ (-(a / 2)) * 2 ^ (-(2 * a)) / 2 ^ (-(a / 2)) := by
          gcongr
      _ = 32 * varConst k * (2 ^ (a / 2) * 2 ^ (-(2 * a)) / 2 ^ (-(a / 2)) / 2 ^ (-(a / 2))) := by
          ring
      _ = 32 * varConst k * 2 ^ (-(a / 2)) := by
          rw [← Real.rpow_add (by norm_num), ← Real.rpow_sub (by norm_num),
            ← Real.rpow_sub (by norm_num)]
          congr 2
          ring

end A43.Typical
