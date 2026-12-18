import A43.Catalogue
import A43.Touched
import A43.Rate
import A43.Strips
import A43.Sweep

/-!
The revised equal-interface refutation is A43.Catalogue.equation_five.
The following earlier result is the original size counterexample to part (ii) of the Scrooge Hypothesis
(Liu, McGinley, Schuster and Gosset, arXiv:2608.12255v1, p. 3).

The state and outcome functions are completely arbitrary. In particular neither
independence nor an assumption on which states can be prepared is needed.
-/
noncomputable section
namespace A43

open Filter MeasureTheory
open scoped Topology

/-- Bit strings on a region index its computational basis. -/
abbrev Bits {L} (R : Finset (Site L)) := ↥R → Bool

/-- Computational-basis amplitudes on the three regions, before measuring B. -/
abbrev State (m : ℕ) := Bits (A m) → Bits (B m) → Bits (C m) → ℂ

/-- Fix the observed string x on B. Rows label A and columns label C. -/
def branch {m} (ψ : State m) (x : Bits (B m)) : Matrix (Bits (A m)) (Bits (C m)) ℂ :=
  Matrix.of fun i j => ψ i x j

theorem entropy_bound {m} (ψ : State m) (x : Bits (B m))
    (hx : 0 < weight (branch ψ x)) :
    minEntropy (background (branch ψ x)) ≤ (m : ℝ) ^ 2 := by
  have hd : Fintype.card (Bits (C m)) = 2 ^ (m ^ 2) := by
    simp [Bits, C_card]
  simpa using entropy_le_qubits (branch ψ x) hx _ hd

/-- An envelope for the allowed polynomial times exponential error. -/
def errorBound (K a : ℝ) (r m : ℕ) : ℝ :=
  K * (nSites m : ℝ) ^ r * Real.exp (-a * scale m)

theorem error_tends_to_zero (K : ℝ) {a : ℝ} (ha : 0 < a) (r : ℕ) :
    Tendsto (errorBound K a r) atTop (𝓝 0) := by
  have h := tendsto_pow_const_mul_const_pow_of_lt_one (6*r)
    (Real.exp_pos (-a)).le (Real.exp_lt_one_iff.mpr (by linarith))
  have h' := h.const_mul (K * 9 ^ r)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards [eventually_ge_atTop 2] with m hm
  unfold errorBound
  rw [scale_eq hm, nSites_eq, mul_comm (-a), Real.exp_nat_mul]
  push_cast
  rw [mul_pow, ← pow_mul]
  ring

/-- The success event for part (ii) alone, restricted to possible B outcomes. -/
def success {Ω : Type} {m : ℕ} (c : ℝ) (ψ : Ω → State m) (x : Ω → Bits (B m)) : Set Ω :=
  {ω | 0 < weight (branch (ψ ω) (x ω)) ∧
    c * (boundary (A m)).card ≤ minEntropy (background (branch (ψ ω) (x ω)))}

theorem success_empty {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 2 ≤ m) (hm' : 1 / c < m)
    {Ω : Type} (ψ : Ω → State m) (x : Ω → Bits (B m)) : success c ψ x = ∅ := by
  have h1 : 1 < c * (m : ℝ) := by
    rw [mul_comm]
    exact (div_lt_iff₀ hc).mp hm'
  have h2 : (m : ℝ) ^ 3 ≤ (boundary (A m)).card := by exact_mod_cast boundary_lower hm
  have ht : (m : ℝ) ^ 2 < c * (boundary (A m)).card := by
    calc
      _ = 1 * (m : ℝ) ^ 2 := (one_mul _).symm
      _ < c * (m : ℝ) * m ^ 2 := mul_lt_mul_of_pos_right h1 (by positivity)
      _ = c * (m : ℝ) ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 hc.le
  apply Set.eq_empty_of_forall_notMem
  rintro ω ⟨hw, hs⟩
  exact ht.not_ge (hs.trans (entropy_bound _ _ hw))

/-- E can be any additional event, including the moment comparison in part (i).
No hypothesis on the distribution, gate set or circuit depth is used. -/
theorem counterexample {c a : ℝ} (hc : 0 < c) (ha : 0 < a) (K : ℝ) (r : ℕ) :
    ∀ᶠ m : ℕ in atTop, admissible m ∧ nSites m = 9 * m ^ 6 ∧
      scale m = m ∧ (C m).card = m ^ 2 ∧
      m ^ 3 ≤ (boundary (A m)).card ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (ψ : Ω → State m)
        (x : Ω → Bits (B m)) (E : Set Ω),
        μ.real (E ∩ success c ψ x) = 0 ∧
        μ.real (E ∩ success c ψ x) < 1 - errorBound K a r m := by
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / c),
    (error_tends_to_zero K ha r).eventually_lt_const zero_lt_one] with m hm hm' he
  refine ⟨admissible_of_two_le hm, nSites_eq m, scale_eq hm, C_card m, boundary_lower hm, ?_⟩
  intro Ω _ μ ψ x E
  rw [success_empty hc hm hm' ψ x, Set.inter_empty, measureReal_empty]
  exact ⟨rfl, sub_pos.mpr he⟩

/-- Even this weakening would follow from the conjecture. It allows a different
probability space, state generator, and measurement rule at every size, requires
only part (ii), and only on the chosen family of square grids. -/
def relaxedClaim : Prop :=
  ∃ (c a K : ℝ) (r : ℕ), 0 < c ∧ 0 < a ∧ 0 ≤ K ∧
    ∀ᶠ m : ℕ in atTop, admissible m → ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
      (ψ : Ω → State m) (x : Ω → Bits (B m)),
      IsProbabilityMeasure μ ∧ 1 - errorBound K a r m ≤ μ.real (success c ψ x)

theorem refutation : ¬ relaxedClaim := by
  rintro ⟨c, a, K, r, hc, ha, _, h⟩
  obtain ⟨m, hclaim, hvalid, _, _, _, _, hbad⟩ :=
    (h.and (counterexample hc ha K r)).exists
  obtain ⟨Ω, inst, μ, ψ, x, _, hs⟩ := hclaim hvalid
  have hi := (hbad μ ψ x Set.univ).2
  rw [Set.univ_inter] at hi
  exact hi.not_ge hs

#print axioms counterexample
#print axioms refutation

end A43
