import A43.Depth

/-!
# Equal-interface counterexample to the entropy condition in A43

The two faces of the B–C interface each have as many sites as the boundary
of A. Nevertheless every fixed-depth circuit on the comb has zero probability
of meeting any positive linear entropy bound for all sufficiently large m.
-/
noncomputable section
namespace A43.Comb

open Filter MeasureTheory
open scoped Topology
open Circuit (Word)

/-- The geometric facts, including the extra interface condition from
the review of issue 143. All three regions are nonempty and connected. -/
def admissible (m : ℕ) : Prop :=
  Connected (A m) ∧ Connected (B m) ∧ Connected (C m) ∧
  Disjoint (A m) (B m) ∧ Disjoint (B m) (C m) ∧ Disjoint (A m) (C m) ∧
  A m ∪ B m ∪ C m = Finset.univ ∧
  m ^ 2 + m ^ 2 = L m ∧ square (L m) (m ^ 2) (m ^ 2) ⊆ C m ∧
  (boundary (A m)).card = L m ∧ (boundary (C m)).card = L m ∧
  (face (C m) (B m)).card = L m ∧ (face (B m) (C m)).card = L m

theorem admissible_of_three_le {m : ℕ} (hm : 3 ≤ m) : admissible m := by
  obtain ⟨hab, hbc, hac, hcov⟩ := partition hm
  exact ⟨connected_A hm, connected_B hm, connected_C hm, hab, hbc, hac, hcov,
    (square_in_C m).1, (square_in_C m).2, interfaces hm⟩

/-- The finite statement of Section 1. The geometry follows from m ≥ 3.
For each circuit, positivity of the selected weight is the only condition
for either entropy estimate. The depth conclusion applies at any c > 0. -/
theorem equal_interfaces {m : ℕ} (hm : 3 ≤ m) :
    admissible m ∧ Fintype.card (Point m) = 4 * m ^ 4 ∧ scale m = (m - 1) ^ 2 ∧
    A m ⊆ inner m ∧ inner m ⊆ outer m ∧ Disjoint (C m) (outer m) ∧
    (∀ u ∈ inner m, ∀ v, gridDist u v = 1 → v ∈ outer m) ∧
    outer m \ inner m ⊆ B m ∧ (outer m \ inner m).card = 4 * m - 1 ∧
    ∀ (ls : Gates m) (x : Word (Point m)), 0 < weight (M ls x) →
      minEntropy (background (M ls x)) ≤ ↑((ls.length - 1) * (4 * m - 1)) ∧
      minEntropy (background (M ls x)) / (boundary (A m)).card ≤
        2 * (↑(ls.length - 1) : ℝ) / m ∧
      ∀ c : ℝ, 0 < c → c * (boundary (A m)).card ≤ minEntropy (background (M ls x)) →
        1 + c * m / 2 < ls.length := by
  refine ⟨admissible_of_three_le hm, nSites m, scale_eq hm, A_inner m, inner_subset m,
    C_outer hm, inner_neighbors, separator_measured hm, separator_card hm, ?_⟩
  intro ls x hw
  exact ⟨moving_bound hm ls x hw, normalized_bound hm ls x hw,
    fun _ hc => depth_lower hm hc ls x hw⟩

theorem entropy_bound {m : ℕ} (hm : 3 ≤ m) (ls : Gates m) (x : Word (Point m))
    (hw : 0 < weight (M ls x)) :
    minEntropy (background (M ls x)) ≤ (8 : ℝ) * ls.length * m := by
  apply (moving_bound hm ls x hw).trans
  have h := Nat.mul_le_mul (Nat.sub_le ls.length 1)
    (show 4 * m - 1 ≤ 8 * m by omega)
  calc
    _ ≤ ((ls.length * (8 * m) : ℕ) : ℝ) := by exact_mod_cast h
    _ = _ := by push_cast; ring

/-- An envelope for (5) with polynomial degree r and positive decay rate a. -/
def errorBound (K a : ℝ) (r m : ℕ) : ℝ :=
  K * (Fintype.card (Point m) : ℝ) ^ r * Real.exp (-a * scale m)

theorem error_tends_to_zero {K a : ℝ} (hK : 0 ≤ K) (ha : 0 < a) (r : ℕ) :
    Tendsto (errorBound K a r) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (4 * r)
    (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have h' := h.const_mul (K * 4 ^ r)
  rw [mul_zero] at h'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h' ?_ ?_
  · exact Eventually.of_forall fun m => by simp only [errorBound]; positivity
  filter_upwards [eventually_ge_atTop 3] with m hm
  have hs : (m : ℝ) ≤ scale m := by
    rw [scale_eq hm]
    have ht : m ≤ (m - 1) ^ 2 := by
      have he := pred_sq (m := m) (by omega)
      nlinarith
    exact_mod_cast ht
  unfold errorBound
  rw [nSites]
  calc
    _ ≤ K * ((↑(4 * m ^ 4 : ℕ) : ℝ) ^ r) * Real.exp (-a * m) :=
      mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hs (by linarith))) (by positivity)
    _ = _ := by
      rw [mul_comm (-a), Real.exp_nat_mul]
      push_cast
      rw [mul_pow, ← pow_mul]
      ring

/-- Success in clause (ii) at depth at most d on an outcome of positive weight. -/
def success {Ω : Type} {m : ℕ} (d : ℕ) (c : ℝ) (ls : Ω → Gates m)
    (x : Ω → Word (Point m)) : Set Ω :=
  {ω | (ls ω).length ≤ d ∧ 0 < weight (M (ls ω) (x ω)) ∧
    c * (boundary (A m)).card ≤ minEntropy (background (M (ls ω) (x ω)))}

theorem success_empty_linear {d m : ℕ} {c : ℝ} (hc : 0 < c) (hm : 3 ≤ m)
    (hd : d ≤ 1 + c * (m : ℝ) / 2) {Ω : Type} (ls : Ω → Gates m)
    (x : Ω → Word (Point m)) : success d c ls x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ω ⟨hl, hw, hs⟩
  exact (depth_lower hm hc (ls ω) (x ω) hw hs).not_ge
    ((show ((ls ω).length : ℝ) ≤ d by exact_mod_cast hl).trans hd)

/-- The distributions, event and sample spaces may change with the size.
This is a deterministic obstruction, independent of any probability model. -/
theorem growing_depth (d : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hd : ∀ᶠ n in atTop, (d n : ℝ) ≤ 1 + c * n / 2) :
    ∀ᶠ n : ℕ in atTop, admissible n ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ls : Ω → Gates n)
        (x : Ω → Word (Point n)) (E : Set Ω), μ (E ∩ success (d n) c ls x) = 0 := by
  filter_upwards [eventually_ge_atTop 3, hd] with n hn h
  refine ⟨admissible_of_three_le hn, ?_⟩
  intro Ω _ μ ls x E
  rw [success_empty_linear hc hn h ls x, Set.inter_empty, measure_empty]

/-- In particular, every schedule of depth o(m) fails eventually at
any fixed positive target density. -/
theorem sublinear_depth (d : ℕ → ℕ) {c : ℝ} (hc : 0 < c)
    (hd : Tendsto (fun n : ℕ => (d n : ℝ) / n) atTop (𝓝 0)) :
    ∀ᶠ n : ℕ in atTop, admissible n ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ls : Ω → Gates n)
        (x : Ω → Word (Point n)) (E : Set Ω), μ (E ∩ success (d n) c ls x) = 0 := by
  apply growing_depth d hc
  filter_upwards [eventually_ge_atTop 1, hd.eventually_lt_const (half_pos hc)] with n hn ht
  have h := (div_lt_iff₀ (show 0 < (n : ℝ) by positivity)).mp ht
  linarith

theorem success_empty {d m : ℕ} {c : ℝ} (hc : 0 < c) (hm : 3 ≤ m)
    (ht : 4 * (d : ℝ) / c < m) {Ω : Type} (ls : Ω → Gates m)
    (x : Ω → Word (Point m)) : success d c ls x = ∅ := by
  apply success_empty_linear hc hm _ ls x
  have := (div_lt_iff₀ hc).mp ht
  linarith

/-- Even after intersecting with an arbitrary further condition E (e.g. clause
(i)), the probability of success is zero. The claimed lower bound tends to one. -/
theorem counterexample (d : ℕ) {c a K : ℝ} (hc : 0 < c) (ha : 0 < a) (hK : 0 ≤ K) (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, admissible m ∧ Fintype.card (Point m) = 4 * m ^ 4 ∧
      scale m = (m - 1) ^ 2 ∧ (boundary (A m)).card = 2 * m ^ 2 ∧
      (face (C m) (B m)).card = (boundary (A m)).card ∧
      (face (B m) (C m)).card = (boundary (A m)).card ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ls : Ω → Gates m)
        (x : Ω → Word (Point m)) (E : Set Ω),
        μ.real (E ∩ success d c ls x) = 0 ∧
        μ.real (E ∩ success d c ls x) < 1 - errorBound K a r m := by
  filter_upwards [eventually_ge_atTop 3,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * (d : ℝ) / c),
    (error_tends_to_zero hK ha r).eventually_lt_const zero_lt_one] with m hm ht he
  obtain ⟨hA, _, hC, hB⟩ := interfaces hm
  refine ⟨admissible_of_three_le hm, nSites m, scale_eq hm, boundary_A m,
    hC.trans hA.symm, hB.trans hA.symm, ?_⟩
  intro Ω _ μ ls x E
  have hd : (d : ℝ) ≤ 1 + c * m / 2 := by linarith [(div_lt_iff₀ hc).mp ht]
  rw [success_empty_linear hc hm hd ls x, Set.inter_empty, measureReal_empty]
  exact ⟨rfl, sub_pos.mpr he⟩

/-- A necessary consequence of a uniform entropy guarantee on the revised
class. Even the depth bound, the constants, and the distribution are free:
one fixed depth bound and fixed constants, but a new law at each size. -/
def relaxedClaim : Prop :=
  ∃ (d : ℕ) (c a K : ℝ) (r : ℕ), 0 < c ∧ 0 < a ∧ 0 ≤ K ∧
    ∀ᶠ m : ℕ in atTop, admissible m → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ls : Ω → Gates m) (x : Ω → Word (Point m)),
      IsProbabilityMeasure μ ∧ 1 - errorBound K a r m ≤ μ.real (success d c ls x)

theorem refutation : ¬ relaxedClaim := by
  rintro ⟨d, c, a, K, r, hc, ha, hK, h⟩
  obtain ⟨m, hclaim, hvalid, _, _, _, _, _, hbad⟩ :=
    (h.and (counterexample d hc ha hK r)).exists
  obtain ⟨Ω, inst, μ, ls, x, _, hs⟩ := hclaim hvalid
  have hi := (hbad μ ls x Set.univ).2
  rw [Set.univ_inter] at hi
  exact hi.not_ge hs

end A43.Comb
