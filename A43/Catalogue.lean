import A43.CircuitMass
import A43.Interface
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The depth quantifier, Born probabilities and the two-clause claim

Even at one fixed depth there is no positive limiting success guarantee
on this family. The gate distribution may vary with the grid size. An
arbitrary additional event can express the moment test, or simply be
the whole space. Neither the distribution nor the event has to be
computed to refute their conjunction with the entropy test.
-/

noncomputable section
namespace A43.Catalogue
open Filter MeasureTheory Comb
open scoped Topology

variable {m : ℕ}

abbrev Outcome (m : ℕ) := ↥(Comb.B m) → Bool

def branch (ls : Gates m) (b : Outcome m) := M ls (Circuit.extend (Comb.B m) b)

theorem normalized (hm : 3 ≤ m) (ls : Gates m) (h : Circuit.unitaryLayers ls) :
    ∑ b, weight (branch ls b) = 1 := by
  obtain ⟨hp,hq,hpq,hcov⟩ := Comb.partition hm
  exact Circuit.born_normalization hp hq.symm hpq hcov ls h

open Classical in
/-- Score an outcome using the actual Born average of the column states.
E is any further test on this circuit and its measured outcome. -/
def successMass (ls : Gates m) (E : Set (Outcome m)) (c : ℝ) (target : ℕ) : ℝ :=
  ∑ b, if b ∈ E ∧ c * target ≤ minEntropy (Born.average (branch ls b))
    then weight (branch ls b) else 0

def sizeA (m : ℕ) := (boundary (Comb.A m)).card

def smaller (m : ℕ) := min (sizeA m) (boundary (Comb.C m)).card

theorem same_size (hm : 3 ≤ m) : smaller m = sizeA m := by
  obtain ⟨ha,hc,_⟩ := interfaces hm
  simp [smaller, sizeA, ha, hc]

/-- The unconditioned sum includes zero-weight outcomes. No assumption
about support or rejection sampling is needed. -/
theorem zero_mass (hm : 3 ≤ m) (ls : Gates m) (E : Set (Outcome m)) {c : ℝ} (hc : 0 < c)
    (hd : (ls.length : ℝ) ≤ 1 + c * m / 2) :
    successMass ls E c (sizeA m) = 0 := by
  refine Finset.sum_eq_zero fun b _ => ?_
  split
  · next h =>
    rcases (Born.weight_nonneg (branch ls b)).eq_or_lt with hw | hw
    · exact hw.symm
    · have he := h.2
      rw [Born.average_eq] at he
      exact False.elim ((depth_lower hm hc ls (Circuit.extend (Comb.B m) b) hw he).not_ge hd)
  · rfl

theorem zero_probability (hm : 3 ≤ m) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) (ls : Ω → Gates m) (E : Ω → Set (Outcome m)) {c : ℝ} (hc : 0 < c)
    (hd : ∀ ω, ((ls ω).length : ℝ) ≤ 1 + c * m / 2) :
    (∫ ω, successMass (ls ω) (E ω) c (sizeA m) ∂μ) = 0 := by
  have h : (fun ω => successMass (ls ω) (E ω) c (sizeA m)) = fun _ => 0 :=
    funext fun ω => zero_mass hm _ _ hc (hd ω)
  rw [h, integral_zero]

theorem failure_one (hm : 3 ≤ m) {Ω : Type} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ls : Ω → Gates m)
    (hu : ∀ ω, Circuit.unitaryLayers (ls ω)) (E : Ω → Set (Outcome m)) {c : ℝ} (hc : 0 < c)
    (hd : ∀ ω, ((ls ω).length : ℝ) ≤ 1 + c * m / 2) :
    (∫ ω, ((∑ b, weight (branch (ls ω) b)) - successMass (ls ω) (E ω) c (sizeA m)) ∂μ) = 1 := by
  have h (ω : Ω) : (∑ b, weight (branch (ls ω) b)) - successMass (ls ω) (E ω) c (sizeA m) = 1 := by
    rw [normalized hm _ (hu ω), zero_mass hm _ _ hc (hd ω), sub_zero]
  simp_rw [h]
  simp

/-- A necessary consequence of the proposed guarantee on the explicit
family. For each fixed depth the constants are free and even an arbitrary
error tending to zero is allowed. At every size, both the law and the
extra condition can be freely chosen. -/
def thresholdWith (target : ℕ → ℕ) (allowed : (ℕ → ℝ) → Prop) : Prop :=
  ∃ d₀ : ℕ, ∀ d > d₀, ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ allowed ε ∧
    ∀ᶠ n : ℕ in atTop, Comb.admissible n →
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω)
        (ls : Ω → Gates n) (E : Ω → Set (Outcome n)), IsProbabilityMeasure μ ∧
        (∀ ω, (ls ω).length = d ∧ Circuit.unitaryLayers (ls ω)) ∧
        1 - ε n ≤ ∫ ω, successMass (ls ω) (E ω) c (target n) ∂μ

def thresholdClaim (target : ℕ → ℕ) : Prop :=
  thresholdWith target (fun ε => Tendsto ε atTop (𝓝 0))

/-- On this family the error allowed by Eq. (5) is eventually bounded
above by K n^r exp(-a ℓ) with fixed K,a,r. -/
def eqFive (ε : ℕ → ℝ) : Prop :=
  ∃ (K a : ℝ) (r : ℕ), 0 ≤ K ∧ 0 < a ∧
    ∀ᶠ m in atTop, 0 ≤ ε m ∧ ε m ≤ Comb.errorBound K a r m

theorem eqFive.limit {ε : ℕ → ℝ} (h : eqFive ε) : Tendsto ε atTop (𝓝 0) := by
  obtain ⟨_,_,r,hK,ha,hε⟩ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (Comb.error_tends_to_zero hK ha r) (hε.mono fun _ h => h.1) (hε.mono fun _ h => h.2)

/-- Any target agreeing with the boundary size on the equal-interface
family fails, for every possible choice of the depth threshold. -/
theorem no_threshold (target : ℕ → ℕ) (ht : ∀ n, 3 ≤ n → target n = sizeA n) :
    ¬ thresholdClaim target := by
  rintro ⟨d₀, h⟩
  let d := d₀ + 1
  obtain ⟨c,ε,hc,he,hg⟩ := h d (Nat.lt_succ_self _)
  obtain ⟨n,hn,hen,hlarge,hclaim⟩ := ((eventually_ge_atTop 3).and
    ((he.eventually_lt_const zero_lt_one).and
      ((tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 * (d : ℝ) / c)).and hg))).exists
  obtain ⟨Ω, inst, μ, ls, E, _, hdepth, hlo⟩ := hclaim (admissible_of_three_le hn)
  have hd (ω : Ω) : ((ls ω).length : ℝ) ≤ 1 + c * n / 2 := by
    rw [(hdepth ω).1]
    linarith [(div_lt_iff₀ hc).mp hlarge]
  rw [ht n hn, zero_probability hn μ ls E hc hd] at hlo
  exact (sub_pos.mpr hen).not_ge hlo

/-- The revised target and the suggested minimum of the two boundaries. -/
theorem refutation : ¬ thresholdClaim sizeA ∧ ¬ thresholdClaim smaller :=
  ⟨no_threshold _ (fun _ _ => rfl), no_threshold _ (fun _ hn => same_size hn)⟩

/-- Both targets fail with the error envelope in the source. This is
a closed statement with no postulate about the gate distribution. -/
theorem equation_five : ¬ thresholdWith sizeA eqFive ∧ ¬ thresholdWith smaller eqFive := by
  have reduce {t : ℕ → ℕ} (h : thresholdWith t eqFive) : thresholdClaim t := by
    obtain ⟨d₀,h⟩ := h
    refine ⟨d₀, fun d hd => ?_⟩
    obtain ⟨c,ε,hc,he,hs⟩ := h d hd
    exact ⟨c,ε,hc,he.limit,hs⟩
  exact ⟨fun h => refutation.1 (reduce h), fun h => refutation.2 (reduce h)⟩

end A43.Catalogue
