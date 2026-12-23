import A43.Entropy.Circuits
import A43.Entropy.Exists
import A43.Typical.Group
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic

/-!
# Haar gates

A Haar gate has the same law as a uniform Clifford gate times an independent Haar
gate. So a bound for the mean over the Clifford parts that holds for all fixed
unitary parts gives the same bound for independent Haar gates.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford MeasureTheory
open A43.Typical (UG haarU)

variable {L d : ℕ}

/-- Independent Haar gates, one for every layer and pair of sites. -/
def haarGates (L d : ℕ) : Measure (Op L d → UG Pair) := Measure.pi fun _ => haarU Pair

instance : IsProbabilityMeasure (haarGates L d) := by unfold haarGates; infer_instance
instance : (haarGates L d).IsMulLeftInvariant := by unfold haarGates; infer_instance

/-- The matrices of a choice of unitary gates. -/
def mats (G : Op L d → UG Pair) (o : Op L d) : Matrix Pair Pair ℂ := (G o : Matrix Pair Pair ℂ)

theorem mats_unitary (G : Op L d → UG Pair) (o : Op L d) : (mats G o)ᴴ * mats G o = 1 :=
  (Matrix.mem_unitaryGroup_iff'.mp (G o).2)

/-- Splitting off uniform Clifford gates. -/
theorem integral_le_of_mean {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}
    (hU : Uniform mat) {F : (Op L d → Matrix Pair Pair ℂ) → ℝ} {K : ℝ}
    (hF : Integrable (fun G => F (mats G)) (haarGates L d))
    (h : ∀ U : Op L d → Matrix Pair Pair ℂ, (∀ o, (U o)ᴴ * U o = 1) →
      mean (fun ω : Op L d → ι => F fun o => mat (ω o) * U o) ≤ K) :
    ∫ G, F (mats G) ∂haarGates L d ≤ K := by
  classical
  have := hU.nonempty
  let C : (Op L d → ι) → Op L d → UG Pair := fun ω o =>
    ⟨mat (ω o), Matrix.mem_unitaryGroup_iff'.mpr (hU.clifford _).1⟩
  have hC : ∀ ω G, mats (C ω * G) = fun o => mat (ω o) * mats G o := fun ω G => rfl
  have h1 : ∀ ω, ∫ G, F (mats (C ω * G)) ∂haarGates L d = ∫ G, F (mats G) ∂haarGates L d :=
    fun ω => integral_mul_left_eq_self (fun G => F (mats G)) (C ω)
  have h2 : ∀ ω, Integrable (fun G => F (mats (C ω * G))) (haarGates L d) :=
    fun ω => hF.comp_mul_left (C ω)
  calc ∫ G, F (mats G) ∂haarGates L d
      = mean fun ω => ∫ G, F (mats (C ω * G)) ∂haarGates L d := by
        simp only [h1]
        rw [mean_const]
    _ = ∫ G, mean (fun ω => F (mats (C ω * G))) ∂haarGates L d := by
        unfold mean
        rw [integral_const_mul, integral_finsetSum _ fun ω _ => h2 ω]
    _ ≤ ∫ _G, K ∂haarGates L d := by
        refine integral_mono ?_ (integrable_const K) fun G => ?_
        · unfold mean
          exact (integrable_finsetSum _ fun ω _ => h2 ω).const_mul _
        · simp only [hC]
          exact h (mats G) (mats_unitary G)
    _ = K := by simp

/-! ### Continuity -/

theorem continuous_foldl {X P S : Type} [TopologicalSpace P] [TopologicalSpace S]
    {step : X → P → S → S} (h : ∀ x, Continuous fun q : P × S => step x q.1 q.2) (xs : List X) :
    Continuous fun q : P × S => xs.foldl (fun s x => step x q.1 s) q.2 := by
  induction xs with
  | nil => exact continuous_snd
  | cons x xs ih => exact ih.comp (continuous_fst.prodMk (h x))

theorem continuous_circuit (P : Pattern L d) (φ : Wave (Site L)) :
    Continuous fun G : Op L d → Matrix Pair Pair ℂ => evolve (P.circuit G) φ := by
  have h1 : ∀ G, evolve (P.circuit G) φ = (List.finRange d).foldl (fun ψ (s : Fin d) =>
      (P.layer s).foldl (fun ψ e => (fixed e (G (s, e))).act ψ) ψ) φ := by
    intro G
    rw [evolve, Pattern.circuit, List.ofFn_eq_map, List.foldl_map]
    refine List.foldl_ext _ _ _ fun ψ s _ => ?_
    rw [run, gates, List.foldl_map]
  simp only [h1]
  have h2 : ∀ s : Fin d, Continuous fun q : (Op L d → Matrix Pair Pair ℂ) × Wave (Site L) =>
      (P.layer s).foldl (fun ψ e => (fixed e (q.1 (s, e))).act ψ) q.2 := by
    intro s
    refine continuous_foldl (step := fun e (G : Op L d → Matrix Pair Pair ℂ) ψ =>
      (fixed e (G (s, e))).act ψ) (fun e => ?_) _
    refine continuous_pi fun w => ?_
    show Continuous fun q : (Op L d → Matrix Pair Pair ℂ) × Wave (Site L) =>
      ∑ z : Pair, q.1 (s, e) (w e.1, w e.2) z * q.2 (put (put w e.1 z.1) e.2 z.2)
    fun_prop
  exact (continuous_foldl (step := fun (s : Fin d) (G : Op L d → Matrix Pair Pair ℂ) ψ =>
    (P.layer s).foldl (fun ψ e => (fixed e (G (s, e))).act ψ) ψ) h2 (List.finRange d)).comp
      (continuous_id.prodMk continuous_const)

theorem continuous_mats : Continuous (mats : (Op L d → UG Pair) → _) :=
  continuous_pi fun o => continuous_subtype_val.comp (continuous_apply o)

variable {m : Thick.Shape}

/-- The amplitudes depend continuously on the gates. -/
theorem continuous_branch (P : Pattern m.L d) (x : ↥(Thick.B m) → Bool) :
    Continuous fun G : Op m.L d → UG Pair => Thick.branchOf (P.circuit (mats G)) x := by
  have h := (continuous_circuit P vacuum).comp continuous_mats
  exact continuous_matrix fun i j => (continuous_apply
    (pin (Thick.A m) i (pin (Thick.C m) j (Circuit.extend (Thick.B m) x)))).comp h

theorem integrable_continuous {f : (Op L d → UG Pair) → ℝ} (hf : Continuous f) :
    Integrable f (haarGates L d) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

theorem integrable_normSum (P : Pattern m.L d) :
    Integrable (fun G : Op m.L d → UG Pair => normSum (P.circuit (mats G))) (haarGates m.L d) := by
  refine integrable_continuous (continuous_finsetSum _ fun x _ => Real.continuous_sqrt.comp ?_)
  have h := continuous_branch P x
  exact Complex.continuous_re.comp
    ((h.matrix_mul h.matrix_conjTranspose).matrix_mul
      (h.matrix_mul h.matrix_conjTranspose).matrix_conjTranspose).matrix_trace

section measurable
open scoped Matrix.Norms.L2Operator

theorem continuous_weight (P : Pattern m.L d) (x : ↥(Thick.B m) → Bool) :
    Continuous fun G : Op m.L d → UG Pair => weight (Thick.branchOf (P.circuit (mats G)) x) := by
  have h := continuous_branch P x
  exact Complex.continuous_re.comp (h.matrix_mul h.matrix_conjTranspose).matrix_trace

/-- The min-entropy of the state on `A` depends measurably on the gates. -/
theorem measurable_minEntropy (P : Pattern m.L d) (x : ↥(Thick.B m) → Bool) :
    Measurable fun G : Op m.L d → UG Pair =>
      minEntropy (background (Thick.branchOf (P.circuit (mats G)) x)) := by
  have h := continuous_branch P x
  have h1 : ∀ G : Op m.L d → UG Pair, ‖background (Thick.branchOf (P.circuit (mats G)) x)‖ =
      |(weight (Thick.branchOf (P.circuit (mats G)) x))⁻¹| *
        ‖Thick.branchOf (P.circuit (mats G)) x * (Thick.branchOf (P.circuit (mats G)) x)ᴴ‖ := by
    intro G
    rw [background, norm_smul, Real.norm_eq_abs]
  unfold minEntropy
  simp only [Real.logb, h1]
  have h2 : Continuous fun G : Op m.L d → UG Pair =>
      ‖Thick.branchOf (P.circuit (mats G)) x * (Thick.branchOf (P.circuit (mats G)) x)ᴴ‖ :=
    continuous_norm.comp (h.matrix_mul h.matrix_conjTranspose)
  have h3 : Measurable fun G : Op m.L d → UG Pair =>
      |(weight (Thick.branchOf (P.circuit (mats G)) x))⁻¹| :=
    continuous_abs.measurable.comp (continuous_weight P x).measurable.inv
  exact ((Real.measurable_log.comp (h3.mul h2.measurable)).div_const _).neg

end measurable

open Classical in
theorem integrable_lowMass (P : Pattern m.L d) (s : ℝ) :
    Integrable (fun G : Op m.L d → UG Pair => lowMass s (P.circuit (mats G)))
      (haarGates m.L d) := by
  refine integrable_finsetSum _ fun x _ => ?_
  have h1 := integrable_continuous (continuous_weight P x)
  have h2 : MeasurableSet {G : Op m.L d → UG Pair |
      minEntropy (background (Thick.branchOf (P.circuit (mats G)) x)) < s} :=
    measurableSet_lt (measurable_minEntropy P x) measurable_const
  exact (h1.indicator h2).congr (Filter.Eventually.of_forall fun G => by
    simp only [Set.indicator, Set.mem_ofPred_eq])

/-! ### The theorem for both gate laws -/

/-- **Min-entropy of the projected states.** There are constants `b₀`, `d₀`, `L₀` and
`γ > 0` such that for every depth `d ≥ d₀`, all strips `B` and `C` with at least `b₀`
rows on a grid of side `L ≥ L₀` and every arrangement of the gates, the following holds
for independent uniform Clifford gates and for independent Haar gates. The mean of the
sum over outcomes of the Hilbert-Schmidt norms is at most `2^(-2γL)`. The state on `A`
has min-entropy below `γL` bits with probability at most `2^(-γL)`, over the gates and
the outcome on `B`. -/
theorem entropy_tail : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ P : Pattern m.L d,
      (∀ {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}, Uniform mat →
        mean (fun ω : Op m.L d → ι => normSum (P.circuit fun o => mat (ω o))) ≤
          2 ^ (-(2 * γ * m.L)) ∧
        mean (fun ω : Op m.L d → ι => lowMass (γ * m.L) (P.circuit fun o => mat (ω o))) ≤
          2 ^ (-(γ * m.L))) ∧
      ∫ G, normSum (P.circuit (mats G)) ∂haarGates m.L d ≤ 2 ^ (-(2 * γ * m.L)) ∧
      ∫ G, lowMass (γ * m.L) (P.circuit (mats G)) ∂haarGates m.L d ≤ 2 ^ (-(γ * m.L)) := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, h⟩ := norm_decay
  refine ⟨b₀, d₀, L₀, γ, hγ, fun d hd m hL hh hB hA P => ?_⟩
  have hpow : (2 : ℝ) ^ (γ * m.L) * 2 ^ (-(2 * γ * m.L)) = 2 ^ (-(γ * m.L)) := by
    rw [← Real.rpow_add (by norm_num)]
    congr 1
    ring
  refine ⟨fun {ι} _ {mat} hU => ?_, ?_⟩
  · have h1 : mean (fun ω : Op m.L d → ι => normSum (P.circuit fun o => mat (ω o))) ≤
        2 ^ (-(2 * γ * m.L)) := by
      have := h d hd m hL hh hB hA P hU (U := fun _ => 1) (by simp)
      simpa only [mul_one] using this
    refine ⟨h1, (mean_mono fun ω => lowMass_le _ _).trans ?_⟩
    rw [mean_mul_left, ← hpow]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  · obtain ⟨n, mat, hU⟩ := exists_uniform
    have h1 : ∫ G, normSum (P.circuit (mats G)) ∂haarGates m.L d ≤ 2 ^ (-(2 * γ * m.L)) :=
      integral_le_of_mean hU (F := fun G => normSum (P.circuit G)) (integrable_normSum P)
        fun U hF => h d hd m hL hh hB hA P hU hF
    refine ⟨h1, (integral_mono (integrable_lowMass P _) ((integrable_normSum P).const_mul _)
      fun G => lowMass_le _ _).trans ?_⟩
    rw [integral_const_mul, ← hpow]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)

end A43.Entropy
