import A43.Entropy.Haar
import A43.Thick.Main

/-!
# The moment clause fails for uniform Clifford gates

By `entropy_tail` the entropy clause holds with high probability above a fixed
depth. By `A43.Thick.uniform_failure` the two clauses cannot both hold with
probability near one. So the moment clause fails.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford Filter Topology
open scoped ComplexOrder
open A43.Thick (Shape Obs Good freshMass fixedMass branchOf Ecut uniform_failure)

/-- The two four-copy moments agree within relative error `ε`. -/
def Close (ε : ℝ) (χE χD : ℂ) : Prop := ‖χE - χD‖ ≤ ε * ‖χD‖

open Classical in
/-- The probability over the outcome on `B` that the moment clause holds for the
projected ensemble of a fixed circuit. -/
def fixedMoment {m : Shape} (ε : ℝ) (ls : List (Layer m.L)) (O : Obs m) : ℝ :=
  ∑ x : ↥(Thick.B m) → Bool,
    if Close ε (ensembleMoment 4 O (branchOf ls x)) (scrooge 4 O (background (branchOf ls x)))
    then weight (branchOf ls x) else 0

open Classical in
/-- The same, with the gates outside the light cone of `A ∪ B` redrawn from `ν`
inside the ensemble. -/
def freshMoment {m : Shape} (ε : ℝ) (ls : List (Layer m.L)) {Ω' : Type} [Fintype Ω']
    (ν : Ω' → ℝ) (ls' : Ω' → List (Layer m.L)) (O : Obs m) : ℝ :=
  ∑ x : ↥(Thick.B m) → Bool,
    if Close ε (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 O (branchOf (ls' ω') x))
      (scrooge 4 O (background (branchOf ls x)))
    then weight (branchOf ls x) else 0

theorem fixed_eq_fresh {m : Shape} (ε : ℝ) (ls : List (Layer m.L)) (O : Obs m) :
    freshMoment ε ls (fun _ : Unit => (1 : ℝ)) (fun _ => ls) O = fixedMoment ε ls O := by
  unfold freshMoment fixedMoment
  refine sum_congr rfl fun x _ => ?_
  have hx : (∑ _ω' : Unit, ((1 : ℝ) : ℂ) * ensembleMoment 4 O (branchOf ls x)) =
      ensembleMoment 4 O (branchOf ls x) := by simp
  rw [hx]

/-- The moment clause holds only where both clauses hold or the entropy is low. -/
theorem moment_le {m : Shape} (h0 : 0 < m.H) (hl : m.H < m.L) (c ε : ℝ) (ls : List (Layer m.L))
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (ls' : Ω' → List (Layer m.L)) (O : Obs m) :
    freshMoment ε ls ν ls' O ≤ freshMass c ε ls ν ls' O + lowMass (c * m.L) ls := by
  classical
  have hb : (boundary (Thick.A m)).card = m.L := (Thick.strips h0 hl).2.2.2.2.2.2
  unfold freshMoment freshMass lowMass
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hw : 0 ≤ weight (branchOf ls x) := Born.weight_nonneg _
  by_cases h1 : Close ε (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 O (branchOf (ls' ω') x))
      (scrooge 4 O (background (branchOf ls x)))
  · rw [if_pos h1]
    by_cases h2 : minEntropy (background (branchOf ls x)) < c * m.L
    · rw [if_pos h2]
      split_ifs <;> linarith
    · have h3 : Good m c ε (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 O (branchOf (ls' ω') x))
          (scrooge 4 O (background (branchOf ls x))) (background (branchOf ls x)) :=
        ⟨h1, by rw [hb]; exact not_lt.mp h2⟩
      rw [if_pos h3, if_neg h2, add_zero]
  · rw [if_neg h1]
    split_ifs <;> linarith

/-- **The moment clause fails for uniform Clifford gates.** Above a fixed depth `d₀`,
for every depth `d` there are `η, δ > 0` and an integer `R` such that on every large
enough grid, for all strips `B` and `C` with at least `b₀` rows and `H ≤ η L`, every
arrangement of the gates, every relative error `ε < 1` and every law of resampled
gates outside the light cone of `A ∪ B`, one of `R - 1` fixed positive tests on four
copies fails with probability at least `δ`. -/
theorem moment_failure : ∃ b₀ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ (η δ : ℝ) (R : ℕ), 0 < η ∧ 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∀ m : Shape, m.L = L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
      (m.H : ℝ) ≤ η * m.L → ∀ (P : Pattern m.L d) {ι : Type} [Fintype ι]
      {mat : ι → Matrix Pair Pair ℂ}, Uniform mat → ∀ ε : ℝ, ε < 1 →
      ∀ {Ω' : Type} [Fintype Ω'] (ν : (Op m.L d → ι) → Ω' → ℝ)
        (ls' : (Op m.L d → ι) → Ω' → List (Layer m.L)),
        (∀ ω ω', 0 ≤ ν ω ω') → (∀ ω, ∑ ω', ν ω ω' = 1) →
        (∀ ω ω', Strip.Valid d (ls' ω ω') ∧
          Strip.Resample (P.circuit fun o => mat (ω o)) (ls' ω ω') (Thick.A m ∪ Thick.B m)) →
        ∃ j, 1 ≤ j ∧ j < R ∧ (test (Ecut m R j)).PosSemidef ∧
          mean (fun ω : Op m.L d → ι => freshMoment ε (P.circuit fun o => mat (ω o)) (ν ω)
            (ls' ω) (test (Ecut m R j))) ≤ 1 - δ := by
  obtain ⟨b₀, d₀, L₀, γ, hγ, htail⟩ := entropy_tail
  refine ⟨max b₀ 1, d₀, fun d hd => ?_⟩
  have hd0 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  obtain ⟨η, hη⟩ : ∃ η, η = γ / (8 * (d + 1)) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : 4 * d * η < γ := by
    have h1 : 4 * d * η = γ / 2 * (d / (d + 1)) := by
      rw [hη]
      field_simp
      ring
    have h2 : (d : ℝ) / (d + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    rw [h1]
    nlinarith
  obtain ⟨R, hR⟩ : ∃ R : ℕ, R = ⌊(d : ℝ) / (γ - 4 * d * η)⌋₊ + 2 := ⟨_, rfl⟩
  have hR2 : 2 ≤ R := by omega
  have hRd : (d : ℝ) / (γ - 4 * d * η) < R := by
    have := Nat.lt_floor_add_one ((d : ℝ) / (γ - 4 * d * η))
    rw [hR]
    push_cast
    linarith
  have hR1 : (0 : ℝ) < (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have hδ : (0 : ℝ) < 1 / ((R : ℝ) - 1) / 2 := by positivity
  have hlim : Tendsto (fun L : ℕ => (2 : ℝ) ^ (-(γ * L))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun L : ℕ => ((2 : ℝ) ^ (-γ)) ^ L) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))
    refine h1.congr fun L => ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), neg_mul]
  refine ⟨η, 1 / ((R : ℝ) - 1) / 2, R, hη0, hδ, ?_⟩
  filter_upwards [uniform_failure d hη1 hR2 hRd, eventually_ge_atTop L₀,
    hlim.eventually (gt_mem_nhds hδ)] with L h1 h2 h3 m hm hh hB hA hH P ι _ mat hU ε hε Ω' _ ν ls'
      hν hν1 hls'
  have := hU.nonempty
  have hcard : (0 : ℝ) < Fintype.card (Op m.L d → ι) := by exact_mod_cast Fintype.card_pos
  have h0 : 0 < m.H := by have := le_max_right b₀ 1; omega
  obtain ⟨j, hj1, hjR, hj⟩ := h1 m hm h0 hA hH ε hε
    (fun _ : Op m.L d → ι => (Fintype.card (Op m.L d → ι) : ℝ)⁻¹)
    (fun ω : Op m.L d → ι => P.circuit fun o => mat (ω o)) ν ls'
    (fun _ => by positivity)
    (by rw [sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne'])
    (fun ω => P.valid fun _ => hU.clifford _) hν hν1 hls'
  refine ⟨j, hj1, hjR, test_posSemidef _, ?_⟩
  have h4 := ((htail d hd m (by omega) ((le_max_left _ _).trans hh)
    ((Nat.add_le_add_left (le_max_left _ _) _).trans hB) hA P).1 hU).2
  rw [← mul_sum] at hj
  have h5 : mean (fun ω : Op m.L d → ι => freshMass γ ε (P.circuit fun o => mat (ω o)) (ν ω)
      (ls' ω) (test (Ecut m R j))) ≤ 1 - 1 / ((R : ℝ) - 1) := hj
  have h6 := mean_mono fun ω : Op m.L d → ι => moment_le h0 hA γ ε
    (P.circuit fun o => mat (ω o)) (ν ω) (ls' ω) (test (Ecut m R j))
  rw [mean_add] at h6
  subst hm
  linarith

/-- The same for the projected ensemble of a fixed circuit. -/
theorem moment_failure_fixed : ∃ b₀ d₀ : ℕ, ∀ d : ℕ, d₀ ≤ d → ∃ (η δ : ℝ) (R : ℕ),
    0 < η ∧ 0 < δ ∧
    ∀ᶠ L : ℕ in atTop, ∀ m : Shape, m.L = L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
      (m.H : ℝ) ≤ η * m.L → ∀ (P : Pattern m.L d) {ι : Type} [Fintype ι]
      {mat : ι → Matrix Pair Pair ℂ}, Uniform mat → ∀ ε : ℝ, ε < 1 →
        ∃ j, 1 ≤ j ∧ j < R ∧ (test (Ecut m R j)).PosSemidef ∧
          mean (fun ω : Op m.L d → ι => fixedMoment ε (P.circuit fun o => mat (ω o))
            (test (Ecut m R j))) ≤ 1 - δ := by
  obtain ⟨b₀, d₀, h⟩ := moment_failure
  refine ⟨b₀, d₀, fun d hd => ?_⟩
  obtain ⟨η, δ, R, h1, h2, h3⟩ := h d hd
  refine ⟨η, δ, R, h1, h2, h3.mono fun L h4 m hm hh hB hA hH P ι _ mat hU ε hε => ?_⟩
  obtain ⟨j, h5, h6, h7, h8⟩ := h4 m hm hh hB hA hH P hU ε hε (Ω' := Unit) (fun _ _ => 1)
    (fun ω _ => P.circuit fun o => mat (ω o)) (fun _ _ => zero_le_one) (fun _ => by simp)
    fun ω _ => ⟨P.valid fun _ => hU.clifford _, Strip.resample_refl _ _⟩
  simp only [fixed_eq_fresh] at h8
  exact ⟨j, h5, h6, h7, h8⟩

/-- The hypotheses can be met: strips of the required heights exist on every large
grid, with the usual arrangement of gates and a uniform family of Clifford gates. -/
theorem hypotheses_met (b₀ d : ℕ) {η : ℝ} (hη : 0 < η) :
    (∃ (n : ℕ) (mat : Fin n → Matrix Pair Pair ℂ), Uniform mat) ∧
    ∀ᶠ L : ℕ in atTop, ∃ m : Shape, m.L = L ∧ b₀ ≤ m.h ∧ m.h + b₀ ≤ m.H ∧ m.H < m.L ∧
      (m.H : ℝ) ≤ η * m.L ∧ Nonempty (Pattern m.L d) := by
  refine ⟨exists_uniform, ?_⟩
  filter_upwards [eventually_gt_atTop (2 * b₀),
    eventually_ge_atTop ⌈(2 * b₀ : ℝ) / η⌉₊] with L h1 h2
  refine ⟨⟨L, b₀, 2 * b₀, by omega⟩, rfl, le_rfl, (two_mul b₀).ge, h1, ?_, ⟨brick L d⟩⟩
  have h3 := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr h2)
  rw [div_le_iff₀ hη] at h3
  push_cast
  linarith

end A43.Entropy
