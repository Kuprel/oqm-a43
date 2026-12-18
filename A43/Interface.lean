import A43.Cut
import A43.Paths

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
open Circuit (Layer Word evolve vacuum)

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

abbrev Gates (m : ℕ) := List (Layer (L m))

/-- Fix the B bits of x. Its A and C bits are ignored. -/
def M {m : ℕ} (ls : Gates m) (x : Word (Point m)) :=
  Circuit.branch (A m) (C m) (evolve ls vacuum) x

theorem entropy_bound {m : ℕ} (hm : 3 ≤ m) (ls : Gates m) (x : Word (Point m))
    (hw : 0 < weight (M ls x)) :
    minEntropy (background (M ls x)) ≤ (8 : ℝ) * ls.length * m := by
  apply (Circuit.entropy_cut (A_subset m) (C_disjoint hm) ls x hw).trans
  have h := Nat.mul_le_mul_left (2 * ls.length) (boundary_R m)
  calc
    _ ≤ ((2 * ls.length * (4 * m) : ℕ) : ℝ) := by exact_mod_cast h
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

theorem success_empty {d m : ℕ} {c : ℝ} (hc : 0 < c) (hm : 3 ≤ m)
    (ht : 4 * (d : ℝ) / c < m) {Ω : Type} (ls : Ω → Gates m)
    (x : Ω → Word (Point m)) : success d c ls x = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro ω ⟨hd, hw, hs⟩
  have hi := hs.trans (entropy_bound hm (ls ω) (x ω) hw)
  rw [boundary_A] at hi
  push_cast at hi
  have hlt := (div_lt_iff₀ hc).mp ht
  have hpos : (0 : ℝ) < m := by positivity
  have hd' : ((ls ω).length : ℝ) ≤ d := by exact_mod_cast hd
  nlinarith [mul_lt_mul_of_pos_right hlt hpos, mul_le_mul_of_nonneg_right hd' hpos.le]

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
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * (d : ℝ) / c),
    (error_tends_to_zero hK ha r).eventually_lt_const zero_lt_one] with m hm ht he
  obtain ⟨hA, _, hC, hB⟩ := interfaces hm
  refine ⟨admissible_of_three_le hm, nSites m, scale_eq hm, boundary_A m,
    hC.trans hA.symm, hB.trans hA.symm, ?_⟩
  intro Ω _ μ ls x E
  rw [success_empty hc hm ht ls x, Set.inter_empty, measureReal_empty]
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
