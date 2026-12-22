import A43.Thick.Comparison
import A43.Clifford.Main

/-!
# The Clifford Scrooge conjecture fails on thicker strips

`A43.Clifford.Main` refutes the conjecture on strips of height `m` in a grid
of side `2m^2`. Here the grid side `L` and the heights are free. `C` is the
lowest `h` rows, `B ∪ C` the lowest `H` rows and `A` the rest.

* `per_outcome`: the failure for every circuit and outcome under an explicit
  size condition.
* `uniform_failure`: for `4dη < c` the size condition holds on every large
  grid, for all strips with `H ≤ η L`, with a number of tests that depends
  only on `d`, `c` and `η`.
* `refutation_family`: both sampling conventions fail along every family of
  strips with `L → ∞` and `H ≤ η L`.
* `refutation_proportional`: `B` and `C` may both have `⌊η L⌋` rows when
  `8dη < c`. So the heights can be proportional to the side of the grid.
* `refutation`: no entropy constant works for all fixed proportions, at any
  depth.
* `thin_per_outcome`, `thin_refutation_every_depth`: the published theorems,
  as special cases.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Thick

open Matrix Circuit Clifford Filter
open A43.Strip (Resample resample_refl Valid fail_of_gap unitaryLayers_of_valid)
open scoped Topology ComplexOrder

/-- Observables on four copies of `A`. -/
abbrev Obs (m : Shape) := Matrix (Fin 4 → Word ↥(A m)) (Fin 4 → Word ↥(A m)) ℂ

/-- Both clauses for one outcome: the moment is within relative error `ε`
of the Scrooge moment, and the min-entropy is at least `c |∂A|`. -/
def Good (m : Shape) (c ε : ℝ) (χE χD : ℂ) (ρ : Matrix (↥(A m) → Bool) (↥(A m) → Bool) ℂ) :
    Prop :=
  ‖χE - χD‖ ≤ ε * ‖χD‖ ∧ c * (boundary (A m)).card ≤ minEntropy ρ

open Classical in
/-- The probability over the outcome on `B` that both clauses hold, for the
projected ensemble of a fixed circuit. -/
def fixedMass {m : Shape} (c ε : ℝ) (ls : List (Layer m.L)) (O : Obs m) : ℝ :=
  ∑ x : ↥(B m) → Bool,
    if Good m c ε (ensembleMoment 4 O (branchOf ls x))
        (scrooge 4 O (background (branchOf ls x))) (background (branchOf ls x))
    then weight (branchOf ls x) else 0

open Classical in
/-- The same, with the gates outside the light cone of `A ∪ B` redrawn from `ν`
inside the ensemble. -/
def freshMass {m : Shape} (c ε : ℝ) (ls : List (Layer m.L)) {Ω' : Type} [Fintype Ω']
    (ν : Ω' → ℝ) (ls' : Ω' → List (Layer m.L)) (O : Obs m) : ℝ :=
  ∑ x : ↥(B m) → Bool,
    if Good m c ε (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 O (branchOf (ls' ω') x))
        (scrooge 4 O (background (branchOf ls x))) (background (branchOf ls x))
    then weight (branchOf ls x) else 0

/-- The conjecture along a family of strips, for one entropy constant `c` and
depth `d`, catalogue convention. The error may be any sequence tending to zero. -/
def fixedAt (s : ℕ → Shape) (c : ℝ) (d : ℕ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ)
      (ls : Ω → List (Layer (s i).L)),
      (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 ∧ (∀ ω, Valid d (ls ω)) ∧
      ∀ O : Obs (s i), O.PosSemidef → 1 - ε i ≤ ∑ ω, μ ω * fixedMass c (ε i) (ls ω) O

/-- The same with the gates outside the backward light cone of `A ∪ B` redrawn
inside the ensemble (Liu et al., Eq. (1)). -/
def freshAt (s : ℕ → Shape) (c : ℝ) (d : ℕ) : Prop :=
  ∃ ε : ℕ → ℝ, Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ i in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ)
      (ls : Ω → List (Layer (s i).L))
      (Ω' : Type) (_ : Fintype Ω') (ν : Ω → Ω' → ℝ) (ls' : Ω → Ω' → List (Layer (s i).L)),
      (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 ∧ (∀ ω, Valid d (ls ω)) ∧
      (∀ ω ω', 0 ≤ ν ω ω') ∧ (∀ ω, ∑ ω', ν ω ω' = 1) ∧
      (∀ ω ω', Valid d (ls' ω ω') ∧ Resample (ls ω) (ls' ω ω') (A (s i) ∪ B (s i))) ∧
      ∀ O : Obs (s i), O.PosSemidef →
        1 - ε i ≤ ∑ ω, μ ω * freshMass c (ε i) (ls ω) (ν ω) (ls' ω) O

/-! ### One outcome -/

/-- One circuit and one outcome. If the strips satisfy the size condition
`hbig`, which reads `4dH + 12d^2 + 4 + d (⌊L/R⌋ + 1) ≤ c L`, then one of the
`R - 1` fixed tests violates one of the two clauses. The height `h` of `C` is
arbitrary. -/
theorem per_outcome {m : Shape} {d R : ℕ} (h0 : 0 < m.H) (hl : m.H < m.L) (hR : 2 ≤ R)
    {ls : List (Layer m.L)}
    (hls : Valid d ls) (x : ↥(B m) → Bool) (hw : 0 < weight (branchOf ls x)) {c ε : ℝ}
    (hε : ε < 1) (hbig : ((2 * P m d + d * (m.L / R + 1) : ℕ) : ℝ) ≤ c * m.L)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (hν : ∀ ω', 0 ≤ ν ω') (hν1 : ∑ ω', ν ω' = 1)
    (ls' : Ω' → List (Layer m.L))
    (hls' : ∀ ω', Valid d (ls' ω') ∧ Resample ls (ls' ω') (A m ∪ B m)) :
    ∃ j, 1 ≤ j ∧ j < R ∧ ¬ Good m c ε
      (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 (test (Ecut m R j)) (branchOf (ls' ω') x))
      (scrooge 4 (test (Ecut m R j)) (background (branchOf ls x)))
      (background (branchOf ls x)) := by
  by_cases hent : c * (boundary (A m)).card ≤ minEntropy (background (branchOf ls x))
  · have hb : (boundary (A m)).card = m.L := (strips h0 hl).2.2.2.2.2.2
    rw [hb] at hent
    obtain ⟨j, hj1, hjR, hE, hF⟩ := sweep (by omega) hls hw hent hbig
    obtain ⟨κ, hκ, hDim, hDnn, hDκ, hcomp⟩ := gap hls hw hE hF
    refine ⟨j, hj1, hjR, fun hgood => ?_⟩
    have him : (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 (test (Ecut m R j))
        (branchOf (ls' ω') x)).im = 0 := by
      rw [Complex.im_sum]
      apply Finset.sum_eq_zero
      intro ω' _
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        (hcomp _ (hls' ω').1 (hls' ω').2).1]
      ring
    have hre : κ ≤ (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 (test (Ecut m R j))
        (branchOf (ls' ω') x)).re := by
      rw [Complex.re_sum]
      calc κ = ∑ ω', ν ω' * κ := by rw [← Finset.sum_mul, hν1, one_mul]
        _ ≤ _ := by
          apply Finset.sum_le_sum
          intro ω' _
          rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left (hcomp _ (hls' ω').1 (hls' ω').2).2 (hν ω')
    exact fail_of_gap him hDim hDnn hDκ hκ hre hε hgood.1
  · exact ⟨1, le_rfl, by omega, fun hgood => hent hgood.2⟩

/-! ### Asymptotics -/

/-- The size condition holds on every large grid, for all heights `H ≤ η L`
at once. -/
theorem big_eventually (d : ℕ) {R : ℕ} {c η : ℝ} (hη : 4 * d * η < c)
    (hR : (d : ℝ) / (c - 4 * d * η) < R) :
    ∀ᶠ L : ℕ in atTop, ∀ m : Shape, m.L = L → (m.H : ℝ) ≤ η * m.L →
      ((2 * P m d + d * (m.L / R + 1) : ℕ) : ℝ) ≤ c * m.L := by
  have hg : 0 < c - 4 * d * η := by linarith
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hdR : (d : ℝ) / R < c - 4 * d * η := by
    rw [div_lt_iff₀ hg] at hR
    rw [div_lt_iff₀ hRpos]
    linarith
  set δ : ℝ := c - 4 * d * η - d / R with hδ
  have hδ0 : 0 < δ := by linarith
  filter_upwards [eventually_ge_atTop ⌈(12 * (d : ℝ) ^ 2 + d + 4) / δ⌉₊] with L hL m hmL hH
  subst hmL
  have h1 : 12 * (d : ℝ) ^ 2 + d + 4 ≤ δ * m.L := by
    have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hL)
    rw [div_le_iff₀ hδ0] at this
    linarith
  have h2 : (d : ℝ) * ((m.L / R : ℕ) : ℝ) ≤ d / R * m.L := by
    calc (d : ℝ) * ((m.L / R : ℕ) : ℝ) ≤ d * ((m.L : ℝ) / R) :=
          mul_le_mul_of_nonneg_left Nat.cast_div_le (by positivity)
      _ = _ := by ring
  have h3 : 4 * (d : ℝ) * m.H ≤ 4 * d * (η * m.L) :=
    mul_le_mul_of_nonneg_left hH (by positivity)
  have h4 : δ * m.L = c * m.L - 4 * d * (η * m.L) - d / R * m.L := by
    rw [hδ]
    ring
  push_cast [P, Q]
  nlinarith

/-! ### The refutation -/

theorem fixedAt_freshAt {s : ℕ → Shape} {c : ℝ} {d : ℕ} (h : fixedAt s c d) :
    freshAt s c d := by
  obtain ⟨ε, hε, hev⟩ := h
  refine ⟨ε, hε, hev.mono fun i hi => ?_⟩
  obtain ⟨Ω, hΩ, μ, ls, hμ, hμ1, hls, hclaim⟩ := hi
  refine ⟨Ω, hΩ, μ, ls, Unit, inferInstance, fun _ _ => 1, fun ω _ => ls ω, hμ, hμ1, hls,
    fun _ _ => zero_le_one, fun _ => by simp, fun ω _ => ⟨hls ω, resample_refl _ _⟩,
    fun O hO => ?_⟩
  have h := hclaim O hO
  have heq : ∀ ω, freshMass c (ε i) (ls ω) (fun _ : Unit => (1 : ℝ)) (fun _ => ls ω) O =
      fixedMass c (ε i) (ls ω) O := by
    intro ω
    unfold freshMass fixedMass
    apply Finset.sum_congr rfl
    intro x _
    have hx : (∑ _ω' : Unit, ((1 : ℝ) : ℂ) * ensembleMoment 4 O (branchOf (ls ω) x)) =
        ensembleMoment 4 O (branchOf (ls ω) x) := by simp
    rw [hx]
  simp only [heq]
  exact h

/-- On one circuit and one law of resampled gates, the `R - 1` internal tests
pass with total Born mass at most `R - 2`: on each outcome at least one fails. -/
theorem count_bound {m : Shape} {d R : ℕ} (h0 : 0 < m.H) (hl : m.H < m.L) (hR : 2 ≤ R)
    {c ε : ℝ} (hε : ε < 1)
    (hbig : ((2 * P m d + d * (m.L / R + 1) : ℕ) : ℝ) ≤ c * m.L)
    {ls : List (Layer m.L)} (hls : Valid d ls)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (hν : ∀ ω', 0 ≤ ν ω') (hν1 : ∑ ω', ν ω' = 1)
    (ls' : Ω' → List (Layer m.L))
    (hls' : ∀ ω', Valid d (ls' ω') ∧ Resample ls (ls' ω') (A m ∪ B m)) :
    ∑ j ∈ Finset.Ico 1 R, freshMass c ε ls ν ls' (test (Ecut m R j)) ≤ (R : ℝ) - 2 := by
  set S := Finset.Ico 1 R with hS
  have hcard : (S.card : ℝ) = (R : ℝ) - 1 := by
    rw [hS, Nat.card_Ico, Nat.cast_sub (by omega)]
    simp
  have hnorm : ∑ x : ↥(B m) → Bool, weight (branchOf ls x) = 1 :=
    born_normalization (disjoint_AB m) (disjoint_BC m).symm (disjoint_AC m) (cover m) ls
      (unitaryLayers_of_valid hls)
  unfold freshMass
  rw [Finset.sum_comm]
  calc _ ≤ ∑ x : ↥(B m) → Bool, ((R : ℝ) - 2) * weight (branchOf ls x) := by
        apply Finset.sum_le_sum
        intro x _
        rcases (Born.weight_nonneg (branchOf ls x)).eq_or_lt with hx0 | hx0
        · rw [← hx0]
          simp
        · classical
          obtain ⟨j₀, hj1, hjR, hbad⟩ := per_outcome h0 hl hR hls x hx0 hε hbig ν hν hν1 ls' hls'
          have hj₀ : j₀ ∈ S := by
            rw [hS, Finset.mem_Ico]
            exact ⟨hj1, hjR⟩
          rw [← Finset.add_sum_erase S _ hj₀, if_neg hbad, zero_add]
          calc _ ≤ ∑ j ∈ S.erase j₀, weight (branchOf ls x) := by
                apply Finset.sum_le_sum
                intro j _
                split
                · exact le_rfl
                · exact hx0.le
            _ = ((S.erase j₀).card : ℝ) * weight (branchOf ls x) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((R : ℝ) - 2) * weight (branchOf ls x) := by
                rw [Finset.card_erase_of_mem hj₀, Nat.cast_sub (by
                  rw [hS, Nat.card_Ico]; omega), hcard]
                ring
    _ = (R : ℝ) - 2 := by rw [← Finset.mul_sum, hnorm, mul_one]

/-- The quantitative refutation. Fix the depth `d`, the entropy constant `c`, a
ratio `η` with `4dη < c` and an integer `R ≥ 2` above `d / (c - 4dη)`. On every
sufficiently large grid, for all strips with `H ≤ η L`, every relative error
`ε < 1`, every finite law of valid circuits and every law of resampled gates
outside the light cone of `A ∪ B`, one of the `R - 1` fixed tests passes both
clauses with probability at most `1 - 1/(R - 1)`. The threshold on `L` depends
only on `d`, `c`, `η` and `R`. -/
theorem uniform_failure (d : ℕ) {R : ℕ} {c η : ℝ} (hη : 4 * d * η < c) (hR2 : 2 ≤ R)
    (hR : (d : ℝ) / (c - 4 * d * η) < R) :
    ∀ᶠ L : ℕ in atTop, ∀ m : Shape, m.L = L → 0 < m.H → m.H < m.L → (m.H : ℝ) ≤ η * m.L →
      ∀ ε : ℝ, ε < 1 →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (ls : Ω → List (Layer m.L))
        {Ω' : Type} [Fintype Ω'] (ν : Ω → Ω' → ℝ) (ls' : Ω → Ω' → List (Layer m.L)),
        (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → (∀ ω, Valid d (ls ω)) →
        (∀ ω ω', 0 ≤ ν ω ω') → (∀ ω, ∑ ω', ν ω ω' = 1) →
        (∀ ω ω', Valid d (ls' ω ω') ∧ Resample (ls ω) (ls' ω ω') (A m ∪ B m)) →
        ∃ j, 1 ≤ j ∧ j < R ∧
          ∑ ω, μ ω * freshMass c ε (ls ω) (ν ω) (ls' ω) (test (Ecut m R j)) ≤
            1 - 1 / ((R : ℝ) - 1) := by
  filter_upwards [big_eventually d hη hR] with L hL m hmL h0 hl hH
  have hbig := hL m hmL hH
  intro ε hε Ω _ μ ls Ω' _ ν ls' hμ hμ1 hls hν hν1 hls'
  set S := Finset.Ico 1 R with hS
  have hR1 : (1 : ℝ) ≤ (R : ℝ) - 1 := by
    have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
    linarith
  have hcard : (S.card : ℝ) = (R : ℝ) - 1 := by
    rw [hS, Nat.card_Ico, Nat.cast_sub (by omega)]
    simp
  have hne : S.Nonempty := ⟨1, by rw [hS, Finset.mem_Ico]; omega⟩
  have htotal : ∑ j ∈ S, ∑ ω, μ ω * freshMass c ε (ls ω) (ν ω) (ls' ω) (test (Ecut m R j)) ≤
      ∑ _j ∈ S, (1 - 1 / ((R : ℝ) - 1)) := by
    rw [Finset.sum_comm, Finset.sum_const, nsmul_eq_mul, hcard]
    calc _ = ∑ ω, μ ω * ∑ j ∈ S, freshMass c ε (ls ω) (ν ω) (ls' ω) (test (Ecut m R j)) := by
          simp only [Finset.mul_sum]
      _ ≤ ∑ ω, μ ω * ((R : ℝ) - 2) :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left
            (count_bound h0 hl hR2 hε hbig (hls ω) (ν ω) (hν ω) (hν1 ω) (ls' ω) (hls' ω)) (hμ ω)
      _ = (R : ℝ) - 2 := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ = ((R : ℝ) - 1) * (1 - 1 / ((R : ℝ) - 1)) := by
          rw [mul_sub, mul_one, mul_one_div_cancel (by linarith : (R : ℝ) - 1 ≠ 0)]
          ring
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne htotal
  rw [hS, Finset.mem_Ico] at hj
  exact ⟨j, hj.1, hj.2, hle⟩

/-- Both conventions fail along every family of strips whose grid side tends to
infinity and whose height `H` stays below `η L`, for every `c > 4dη`. -/
theorem refutation_family (s : ℕ → Shape) (d : ℕ) {c η : ℝ} (hη : 4 * d * η < c)
    (hL : Tendsto (fun i => (s i).L) atTop atTop)
    (hs : ∀ᶠ i in atTop, 0 < (s i).H ∧ (s i).H < (s i).L ∧ ((s i).H : ℝ) ≤ η * (s i).L) :
    ¬ fixedAt s c d ∧ ¬ freshAt s c d := by
  have key : ¬ freshAt s c d := by
    rintro ⟨ε, hε, hev⟩
    set R : ℕ := ⌊(d : ℝ) / (c - 4 * d * η)⌋₊ + 2 with hRdef
    have hR2 : 2 ≤ R := by omega
    have hR : (d : ℝ) / (c - 4 * d * η) < R := by
      have := Nat.lt_floor_add_one ((d : ℝ) / (c - 4 * d * η))
      rw [hRdef]
      push_cast
      linarith
    have hR1 : (1 : ℝ) ≤ (R : ℝ) - 1 := by
      have : (2 : ℝ) ≤ R := by exact_mod_cast hR2
      linarith
    have hsmall : (0 : ℝ) < 1 / ((R : ℝ) - 1) := div_pos one_pos (by linarith)
    have hle1 : 1 / ((R : ℝ) - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      exact hR1
    obtain ⟨i, hεi, hfail, ⟨h0, hl, hH⟩, hw⟩ := ((hε.eventually (gt_mem_nhds hsmall)).and
      ((hL.eventually (uniform_failure d hη hR2 hR)).and (hs.and hev))).exists
    obtain ⟨Ω, hΩ, μ, ls, Ω', hΩ', ν, ls', hμ, hμ1, hls, hν, hν1, hls', hclaim⟩ := hw
    obtain ⟨j, -, -, hj⟩ := hfail (s i) rfl h0 hl hH (ε i) (by linarith) μ ls ν ls'
      hμ hμ1 hls hν hν1 hls'
    have h := hclaim _ (test_posSemidef (Ecut (s i) R j))
    linarith
  exact ⟨fun h => key (fixedAt_freshAt h), key⟩

/-! ### Heights proportional to the side of the grid -/

/-- `B` and `C` both have `⌊η L⌋` rows. -/
def proportional (η : ℝ) (L : ℕ) : Shape := ⟨L, ⌊η * L⌋₊, 2 * ⌊η * L⌋₊, by omega⟩

/-- On large grids these are strips with `⌊η L⌋ × ⌊η L⌋` squares in `C`,
distance at least `⌊η L⌋ + 1` from `A` to `C`, and `|∂A| = L`. -/
theorem proportional_strips {η : ℝ} (h0 : 0 < η) (h1 : 2 * η < 1) :
    ∀ᶠ L : ℕ in atTop, 0 < ⌊η * L⌋₊ ∧ (proportional η L).H < L ∧
      ((proportional η L).H : ℝ) ≤ 2 * η * L ∧
      square L 0 ⌊η * L⌋₊ ⊆ C (proportional η L) ∧
      (∀ u ∈ A (proportional η L), ∀ v ∈ C (proportional η L), ⌊η * L⌋₊ + 1 ≤ gridDist u v) ∧
      (boundary (A (proportional η L))).card = L := by
  filter_upwards [eventually_ge_atTop (⌈1 / η⌉₊ + 1)] with L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast (Nat.le_add_left 1 _).trans hL
  have hηL : 1 ≤ η * L := by
    have := (Nat.le_ceil (1 / η)).trans (Nat.cast_le (α := ℝ).mpr ((Nat.le_succ _).trans hL))
    rw [div_le_iff₀ h0] at this
    linarith
  have hpos : 0 < ⌊η * L⌋₊ := Nat.floor_pos.mpr hηL
  have hfl : ((⌊η * L⌋₊ : ℕ) : ℝ) ≤ η * L := Nat.floor_le (by positivity)
  have hH : ((2 * ⌊η * L⌋₊ : ℕ) : ℝ) ≤ 2 * η * L := by
    push_cast
    linarith
  have hlt : 2 * ⌊η * L⌋₊ < L := by
    have : ((2 * ⌊η * L⌋₊ : ℕ) : ℝ) < L := by nlinarith
    exact_mod_cast this
  obtain ⟨-, -, -, -, h5, h6, h7⟩ := strips (m := proportional η L)
    (show 0 < 2 * ⌊η * L⌋₊ by omega) hlt
  refine ⟨hpos, hlt, hH, h5, fun u hu v hv => ?_, h7⟩
  exact (show ⌊η * L⌋₊ + 1 ≤ 2 * ⌊η * L⌋₊ - ⌊η * L⌋₊ + 1 by omega).trans (h6 u hu v hv)

/-- Both conventions fail when `B` and `C` have `⌊η L⌋` rows each, for every
fixed `η < 1/2` and every entropy constant `c > 8dη`. -/
theorem refutation_proportional (d : ℕ) {c η : ℝ} (h0 : 0 < η) (h1 : 2 * η < 1)
    (hη : 8 * d * η < c) :
    ¬ fixedAt (proportional η) c d ∧ ¬ freshAt (proportional η) c d := by
  refine refutation_family (proportional η) d (η := 2 * η) (by linarith) tendsto_id ?_
  filter_upwards [proportional_strips h0 h1] with L hL
  exact ⟨show 0 < 2 * ⌊η * L⌋₊ by omega, hL.2.1, hL.2.2.1⟩

/-- For example, `⌊cL/(16d)⌋` rows each. -/
theorem refutation_sixteenth {d : ℕ} (hd : 1 ≤ d) {c : ℝ} (hc : 0 < c) (hcd : c < 8 * d) :
    ¬ fixedAt (proportional (c / (16 * d))) c d ∧
      ¬ freshAt (proportional (c / (16 * d))) c d := by
  have hd0 : (0 : ℝ) < d := by exact_mod_cast hd
  have he : 8 * (d : ℝ) * (c / (16 * d)) = c / 2 := by
    field_simp
    ring
  apply refutation_proportional d (by positivity)
  · rw [← mul_div_assoc, div_lt_one (by positivity)]
    linarith
  · rw [he]
    linarith

/-- The conjecture for all strips with heights proportional to the side of the
grid: above some depth, one entropy constant serves every fixed proportion.
The error may depend on the proportion. -/
def fixedClaim : Prop :=
  ∃ d₀ : ℕ, ∀ d > d₀, ∃ c > 0, ∀ η : ℝ, 0 < η → 2 * η < 1 → fixedAt (proportional η) c d

def freshClaim : Prop :=
  ∃ d₀ : ℕ, ∀ d > d₀, ∃ c > 0, ∀ η : ℝ, 0 < η → 2 * η < 1 → freshAt (proportional η) c d

/-- At every depth, every entropy constant fails for some fixed proportion. -/
theorem refutation_every_depth (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∃ η : ℝ, 0 < η ∧ 2 * η < 1 ∧
      ¬ fixedAt (proportional η) c d ∧ ¬ freshAt (proportional η) c d := by
  have hd0 : (0 : ℝ) ≤ d := by positivity
  have h0 : 0 < min (1 / 4) (c / (16 * (d + 1))) := by positivity
  have h1 : 2 * min (1 / 4) (c / (16 * (d + 1))) < 1 := by
    have := min_le_left (1 / 4) (c / (16 * ((d : ℝ) + 1)))
    linarith
  refine ⟨_, h0, h1, refutation_proportional d h0 h1 ?_⟩
  calc 8 * (d : ℝ) * min (1 / 4) (c / (16 * (d + 1))) ≤ 8 * d * (c / (16 * (d + 1))) :=
        mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    _ = c / 2 * (d / (d + 1)) := by
        field_simp
        ring
    _ ≤ c / 2 * 1 := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [div_le_one (by positivity)]
        linarith
    _ < c := by linarith

/-- Neither convention holds on the strips with heights proportional to the
side of the grid. -/
theorem refutation : ¬ fixedClaim ∧ ¬ freshClaim := by
  constructor
  · rintro ⟨d₀, h⟩
    obtain ⟨c, hc, hη⟩ := h (d₀ + 1) (Nat.lt_succ_self _)
    obtain ⟨η, h0, h1, hf, -⟩ := refutation_every_depth (d₀ + 1) hc
    exact hf (hη η h0 h1)
  · rintro ⟨d₀, h⟩
    obtain ⟨c, hc, hη⟩ := h (d₀ + 1) (Nat.lt_succ_self _)
    obtain ⟨η, h0, h1, -, hf⟩ := refutation_every_depth (d₀ + 1) hc
    exact hf (hη η h0 h1)

/-! ### The published theorems as special cases -/

/-- The strips of `A43.Clifford.Main`: side `2m^2`, heights `m` and `m`. -/
def thin (m : ℕ) : Shape := ⟨Comb.L m, m, 2 * m, by omega⟩

theorem thin_fits {m : ℕ} (hm : 3 ≤ m) : 2 * m < Comb.L m :=
  (Comb.gap hm).trans_le (by unfold Comb.L; omega)

/-- `A43.Strip.per_outcome`, from the general theorem. -/
theorem thin_per_outcome {m d R : ℕ} (hm : 3 ≤ m) (hR : 2 ≤ R) {ls : List (Layer (Comb.L m))}
    (hls : Valid d ls) (x : ↥(Strip.B m) → Bool) (hw : 0 < weight (Strip.branchOf ls x))
    {c ε : ℝ} (hε : ε < 1)
    (hbig : ((2 * Strip.P m d + d * (Comb.L m / R + 1) : ℕ) : ℝ) ≤ c * Comb.L m)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (hν : ∀ ω', 0 ≤ ν ω') (hν1 : ∑ ω', ν ω' = 1)
    (ls' : Ω' → List (Layer (Comb.L m)))
    (hls' : ∀ ω', Valid d (ls' ω') ∧ Resample ls (ls' ω') (Strip.A m ∪ Strip.B m)) :
    ∃ j, 1 ≤ j ∧ j < R ∧ ¬ Strip.Good m c ε
      (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 (test (Strip.Ecut m R j)) (Strip.branchOf (ls' ω') x))
      (scrooge 4 (test (Strip.Ecut m R j)) (background (Strip.branchOf ls x)))
      (background (Strip.branchOf ls x)) :=
  per_outcome (m := thin m) (show 0 < 2 * m by omega)
    (thin_fits hm) hR hls x hw hε hbig ν hν hν1 ls' hls'

/-- `A43.Strip.refutation_every_depth`, from the general theorem. -/
theorem thin_refutation_every_depth (d : ℕ) : ¬ Strip.fixedAt d ∧ ¬ Strip.freshAt d := by
  have key : ∀ c : ℝ, 0 < c → ¬ fixedAt thin c d ∧ ¬ freshAt thin c d := by
    intro c hc
    have hd0 : (0 : ℝ) ≤ d := by positivity
    have hη0 : 0 < c / (8 * ((d : ℝ) + 1)) := by positivity
    refine refutation_family thin d (η := c / (8 * ((d : ℝ) + 1))) ?_ ?_ ?_
    · calc 4 * (d : ℝ) * (c / (8 * (d + 1))) = c / 2 * (d / (d + 1)) := by
            field_simp
            ring
        _ ≤ c / 2 * 1 := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            rw [div_le_one (by positivity)]
            linarith
        _ < c := by linarith
    · refine tendsto_atTop_mono (fun m => ?_) tendsto_id
      change m ≤ 2 * m ^ 2
      nlinarith [Nat.zero_le m, Nat.le_self_pow (two_ne_zero) m]
    · filter_upwards [eventually_ge_atTop 3,
        eventually_ge_atTop ⌈1 / (c / (8 * ((d : ℝ) + 1)))⌉₊] with m hm hmη
      refine ⟨show 0 < 2 * m by omega, thin_fits hm, ?_⟩
      have h1 : 1 ≤ c / (8 * ((d : ℝ) + 1)) * m := by
        have := (Nat.le_ceil _).trans (Nat.cast_le (α := ℝ).mpr hmη)
        rw [div_le_iff₀ hη0] at this
        linarith
      change ((2 * m : ℕ) : ℝ) ≤ c / (8 * ((d : ℝ) + 1)) * ((2 * m ^ 2 : ℕ) : ℝ)
      push_cast
      have hm0 : (0 : ℝ) ≤ m := by positivity
      nlinarith
  exact ⟨fun ⟨c, ε, hc, h⟩ => (key c hc).1 ⟨ε, h⟩, fun ⟨c, ε, hc, h⟩ => (key c hc).2 ⟨ε, h⟩⟩

end A43.Thick
