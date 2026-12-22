import A43.Clifford.Comparison
import A43.Clifford.Gates

/-!
# The Clifford Scrooge conjecture fails on strip tripartitions

The catalogue statement of A43, restricted as in the review of issue 155 to
tripartitions into consecutive full rows with `B` between `A` and `C`, and
stated for random Clifford gates with the stabilizer Scrooge ensemble.

We keep only a necessary consequence of the conjecture. At each grid size
the gates may follow any finite law of depth-`d` circuits whose layers are
matchings of nearest-neighbour pairs and whose gates are two-qubit Clifford
gates; the uniform Clifford brickwork is one such law. Only the observables
on four copies of `A` are tested. The error may be any sequence tending to
zero, much weaker than `poly(n) exp(-Ω(min(l_C, dist(A,C))))` on this
family. The entropy constant `c` is free.

The grid is the open square grid of side `L = 2m^2`, with `C` the lowest `m`
rows, `B` the next `m` rows and `A` the rest. So `l_C = m`,
`dist(A, C) = m + 1` and `|∂A| = L`.

Two conventions for the ensemble are covered.

* `fixedAt`: the catalogue convention. The ensemble is the Born-weighted
  family of pure states on `A` obtained by also measuring `C`.
* `freshAt`: Liu et al., Eq. (1). The gates outside the backward light cone
  of `A ∪ B` are redrawn inside the ensemble, from an arbitrary law, and the
  outcome on `C` is averaged with its conditional Born weight. Eq. (1) fixes
  one outcome on `C` and notes that the ensemble does not depend on it. If
  every outcome gave relative error at most `ε`, so would this average, by
  the triangle inequality.

What fails is the conjunction of the two clauses, as the catalogue states
them: on each outcome either the min-entropy is below `c |∂A|` or one of
finitely many fixed four-copy tests fails. `uniform_failure` gives the
explicit failure probability, `refutation_every_depth` the failure at every
depth.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Strip

open Matrix Circuit Clifford Filter
open scoped Topology ComplexOrder

/-- Observables on four copies of `A`. -/
abbrev Obs (m : ℕ) := Matrix (Fin 4 → Word ↥(A m)) (Fin 4 → Word ↥(A m)) ℂ

/-- Both clauses for one outcome: the moment is within relative error `ε`
of the Scrooge moment, and the min-entropy is at least `c |∂A|`. -/
def Good (m : ℕ) (c ε : ℝ) (χE χD : ℂ) (ρ : Matrix (↥(A m) → Bool) (↥(A m) → Bool) ℂ) :
    Prop :=
  ‖χE - χD‖ ≤ ε * ‖χD‖ ∧ c * (boundary (A m)).card ≤ minEntropy ρ

open Classical in
/-- The probability over the outcome on `B` that both clauses hold, for the
projected ensemble of a fixed circuit. -/
def fixedMass {m : ℕ} (c ε : ℝ) (ls : List (Layer (Comb.L m))) (O : Obs m) : ℝ :=
  ∑ x : ↥(B m) → Bool,
    if Good m c ε (ensembleMoment 4 O (branchOf ls x))
        (scrooge 4 O (background (branchOf ls x))) (background (branchOf ls x))
    then weight (branchOf ls x) else 0

open Classical in
/-- The same, with the gates outside the light cone of `A ∪ B` redrawn from `ν`
inside the ensemble. -/
def freshMass {m : ℕ} (c ε : ℝ) (ls : List (Layer (Comb.L m))) {Ω' : Type} [Fintype Ω']
    (ν : Ω' → ℝ) (ls' : Ω' → List (Layer (Comb.L m))) (O : Obs m) : ℝ :=
  ∑ x : ↥(B m) → Bool,
    if Good m c ε (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 O (branchOf (ls' ω') x))
        (scrooge 4 O (background (branchOf ls x))) (background (branchOf ls x))
    then weight (branchOf ls x) else 0

/-- The conjecture at depth `d`, catalogue convention. -/
def fixedAt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ)
      (ls : Ω → List (Layer (Comb.L m))),
      (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 ∧ (∀ ω, Valid d (ls ω)) ∧
      ∀ O : Obs m, O.PosSemidef → 1 - ε m ≤ ∑ ω, μ ω * fixedMass c (ε m) (ls ω) O

/-- The conjecture at depth `d`, with the gates outside the backward light
cone of `A ∪ B` redrawn inside the ensemble (Liu et al., Eq. (1)). -/
def freshAt (d : ℕ) : Prop :=
  ∃ (c : ℝ) (ε : ℕ → ℝ), 0 < c ∧ Tendsto ε atTop (𝓝 0) ∧
    ∀ᶠ m in atTop, ∃ (Ω : Type) (_ : Fintype Ω) (μ : Ω → ℝ)
      (ls : Ω → List (Layer (Comb.L m)))
      (Ω' : Type) (_ : Fintype Ω') (ν : Ω → Ω' → ℝ) (ls' : Ω → Ω' → List (Layer (Comb.L m))),
      (∀ ω, 0 ≤ μ ω) ∧ ∑ ω, μ ω = 1 ∧ (∀ ω, Valid d (ls ω)) ∧
      (∀ ω ω', 0 ≤ ν ω ω') ∧ (∀ ω, ∑ ω', ν ω ω' = 1) ∧
      (∀ ω ω', Valid d (ls' ω ω') ∧ Resample (ls ω) (ls' ω ω') (A m ∪ B m)) ∧
      ∀ O : Obs m, O.PosSemidef →
        1 - ε m ≤ ∑ ω, μ ω * freshMass c (ε m) (ls ω) (ν ω) (ls' ω) O

/-- The conjecture: there is a depth above which it holds. -/
def fixedClaim : Prop := ∃ d₀ : ℕ, ∀ d > d₀, fixedAt d

def freshClaim : Prop := ∃ d₀ : ℕ, ∀ d > d₀, freshAt d

/-! ### One outcome -/

theorem fail_of_gap {a b : ℂ} {κ ε : ℝ} (ha : a.im = 0) (hb : b.im = 0) (hb0 : 0 ≤ b.re)
    (hab : 2 * b.re ≤ κ) (hκ : 0 < κ) (haκ : κ ≤ a.re) (hε : ε < 1) :
    ¬ ‖a - b‖ ≤ ε * ‖b‖ := by
  intro h
  have hra : a = (a.re : ℂ) := Complex.ext rfl (by simp [ha])
  have hrb : b = (b.re : ℂ) := Complex.ext rfl (by simp [hb])
  rw [hra, hrb, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hb0,
    abs_of_nonneg (by linarith)] at h
  rcases hb0.eq_or_lt with h0 | h0
  · rw [← h0] at h
    linarith
  · nlinarith

theorem per_outcome {m d R : ℕ} (hm : 3 ≤ m) (hR : 2 ≤ R) {ls : List (Layer (Comb.L m))}
    (hls : Valid d ls) (x : ↥(B m) → Bool) (hw : 0 < weight (branchOf ls x)) {c ε : ℝ}
    (hε : ε < 1) (hbig : ((2 * P m d + d * (Comb.L m / R + 1) : ℕ) : ℝ) ≤ c * Comb.L m)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (hν : ∀ ω', 0 ≤ ν ω') (hν1 : ∑ ω', ν ω' = 1)
    (ls' : Ω' → List (Layer (Comb.L m)))
    (hls' : ∀ ω', Valid d (ls' ω') ∧ Resample ls (ls' ω') (A m ∪ B m)) :
    ∃ j, 1 ≤ j ∧ j < R ∧ ¬ Good m c ε
      (∑ ω', (ν ω' : ℂ) * ensembleMoment 4 (test (Ecut m R j)) (branchOf (ls' ω') x))
      (scrooge 4 (test (Ecut m R j)) (background (branchOf ls x)))
      (background (branchOf ls x)) := by
  by_cases hent : c * (boundary (A m)).card ≤ minEntropy (background (branchOf ls x))
  · have hb : (boundary (A m)).card = Comb.L m := (strips hm).2.2.2.2.2.2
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

theorem big_eventually (d R : ℕ) {c : ℝ} (hc : 0 < c) (hR : (2 * d : ℝ) / c < R) :
    ∀ᶠ m : ℕ in atTop, ((2 * P m d + d * (Comb.L m / R + 1) : ℕ) : ℝ) ≤ c * Comb.L m := by
  have hRpos : (0 : ℝ) < R := lt_of_le_of_lt (by positivity) hR
  have hdR : (d : ℝ) / R ≤ c / 2 := by
    rw [div_lt_iff₀ hc] at hR
    rw [div_le_iff₀ hRpos]; nlinarith
  set K : ℝ := 8 * d + 12 * d ^ 2 + d + 4 with hK
  filter_upwards [eventually_ge_atTop (⌈K / c⌉₊ + 1)] with m hm
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast le_trans (Nat.le_add_left 1 _) hm
  have hKm : K / c ≤ m := le_trans (Nat.le_ceil _) (by exact_mod_cast le_trans (Nat.le_succ _) hm)
  have hKm' : K ≤ c * m := by rw [div_le_iff₀ hc] at hKm; linarith
  have hdiv : ((Comb.L m / R : ℕ) : ℝ) ≤ (Comb.L m : ℝ) / R := Nat.cast_div_le
  have hL : (Comb.L m : ℝ) = 2 * (m : ℝ) ^ 2 := by simp [Comb.L]
  have h1 : (d : ℝ) * ((Comb.L m : ℝ) / R) ≤ c / 2 * Comb.L m := by
    have := mul_le_mul_of_nonneg_left hdR (show (0:ℝ) ≤ Comb.L m by positivity)
    calc (d : ℝ) * ((Comb.L m : ℝ) / R) = Comb.L m * (d / R) := by ring
      _ ≤ _ := this
      _ = _ := by ring
  push_cast [P, Q]
  have h2 : (d : ℝ) * ((Comb.L m / R : ℕ) : ℝ) ≤ c / 2 * Comb.L m :=
    (mul_le_mul_of_nonneg_left hdiv (by positivity)).trans h1
  rw [hL] at h2 ⊢
  have hd0 : (0 : ℝ) ≤ d := by positivity
  nlinarith

/-! ### Real Clifford circuits are valid -/

/-- The hypothesis admits real Clifford circuits. A list of `d` layers is `Valid`
when every gate acts on two distinct sites with a matrix equal to a unit phase
times a product of `H` and `S` on either site, `CNOT` and `SWAP`. These gates
generate the two-qubit Clifford group up to phase, so the uniform Clifford
brickwork law is a law on `Valid` circuits. -/
theorem valid_of_generators {L d : ℕ} (ls : List (Layer L)) (hlen : ls.length = d)
    (hg : ∀ l ∈ ls, ∀ g ∈ l.gates, g.u ≠ g.v ∧ ∃ c : ℂ, star c * c = 1 ∧
      ∃ G ∈ Submonoid.closure generators, g.mat = c • G) :
    Valid d ls :=
  ⟨hlen, fun l hl g hgl => by
    obtain ⟨huv, c, hc, G, hG, hmat⟩ := hg l hl g hgl
    exact g.clifford_of_closure huv hc hG hmat⟩

/-! ### The refutation -/

theorem fixedAt_freshAt {d : ℕ} (h : fixedAt d) : freshAt d := by
  obtain ⟨c, ε, hc, hε, hev⟩ := h
  refine ⟨c, ε, hc, hε, hev.mono fun m hm => ?_⟩
  obtain ⟨Ω, hΩ, μ, ls, hμ, hμ1, hls, hclaim⟩ := hm
  refine ⟨Ω, hΩ, μ, ls, Unit, inferInstance, fun _ _ => 1, fun ω _ => ls ω, hμ, hμ1, hls,
    fun _ _ => zero_le_one, fun _ => by simp, fun ω _ => ⟨hls ω, resample_refl _ _⟩,
    fun O hO => ?_⟩
  have h := hclaim O hO
  have heq : ∀ ω, freshMass c (ε m) (ls ω) (fun _ : Unit => (1 : ℝ)) (fun _ => ls ω) O =
      fixedMass c (ε m) (ls ω) O := by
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
theorem count_bound {m d R : ℕ} (hm : 3 ≤ m) (hR : 2 ≤ R) {c ε : ℝ} (hε : ε < 1)
    (hbig : ((2 * P m d + d * (Comb.L m / R + 1) : ℕ) : ℝ) ≤ c * Comb.L m)
    {ls : List (Layer (Comb.L m))} (hls : Valid d ls)
    {Ω' : Type} [Fintype Ω'] (ν : Ω' → ℝ) (hν : ∀ ω', 0 ≤ ν ω') (hν1 : ∑ ω', ν ω' = 1)
    (ls' : Ω' → List (Layer (Comb.L m)))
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
        rcases (Born.weight_nonneg (branchOf ls x)).eq_or_lt with h0 | h0
        · rw [← h0]
          simp
        · classical
          obtain ⟨j₀, hj1, hjR, hbad⟩ := per_outcome hm hR hls x h0 hε hbig ν hν hν1 ls' hls'
          have hj₀ : j₀ ∈ S := by
            rw [hS, Finset.mem_Ico]
            exact ⟨hj1, hjR⟩
          rw [← Finset.add_sum_erase S _ hj₀, if_neg hbad, zero_add]
          calc _ ≤ ∑ j ∈ S.erase j₀, weight (branchOf ls x) := by
                apply Finset.sum_le_sum
                intro j _
                split
                · exact le_rfl
                · exact h0.le
            _ = ((S.erase j₀).card : ℝ) * weight (branchOf ls x) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((R : ℝ) - 2) * weight (branchOf ls x) := by
                rw [Finset.card_erase_of_mem hj₀, Nat.cast_sub (by
                  rw [hS, Nat.card_Ico]; omega), hcard]
                ring
    _ = (R : ℝ) - 2 := by rw [← Finset.mul_sum, hnorm, mul_one]

/-- The number of cuts used at depth `d` with entropy constant `c`. -/
def tests (d : ℕ) (c : ℝ) : ℕ := ⌊2 * d / c⌋₊ + 2

/-- The quantitative form of the refutation. Fix the depth `d` and the entropy
constant `c > 0`, and put `R = tests d c`. For every sufficiently large `m`, every
relative error `ε < 1`, every finite law of valid circuits and every law of
resampled gates outside the light cone of `A ∪ B`, one of the `R - 1` fixed tests
`test (Ecut m R j)` passes both clauses with probability at most `1 - 1/(R - 1)`.
The threshold on `m` depends only on `d` and `c`. -/
theorem uniform_failure (d : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m in atTop, ∀ ε : ℝ, ε < 1 →
      ∀ {Ω : Type} [Fintype Ω] (μ : Ω → ℝ) (ls : Ω → List (Layer (Comb.L m)))
        {Ω' : Type} [Fintype Ω'] (ν : Ω → Ω' → ℝ) (ls' : Ω → Ω' → List (Layer (Comb.L m))),
        (∀ ω, 0 ≤ μ ω) → ∑ ω, μ ω = 1 → (∀ ω, Valid d (ls ω)) →
        (∀ ω ω', 0 ≤ ν ω ω') → (∀ ω, ∑ ω', ν ω ω' = 1) →
        (∀ ω ω', Valid d (ls' ω ω') ∧ Resample (ls ω) (ls' ω ω') (A m ∪ B m)) →
        ∃ j, 1 ≤ j ∧ j < tests d c ∧
          ∑ ω, μ ω * freshMass c ε (ls ω) (ν ω) (ls' ω) (test (Ecut m (tests d c) j)) ≤
            1 - 1 / ((tests d c : ℝ) - 1) := by
  have hR2 : 2 ≤ tests d c := by unfold tests; omega
  have hRc : (2 * d : ℝ) / c < tests d c := by
    have := Nat.lt_floor_add_one (2 * (d : ℝ) / c)
    unfold tests
    push_cast
    linarith
  filter_upwards [eventually_ge_atTop 3, big_eventually d (tests d c) hc hRc] with m hm3 hbig
  intro ε hε Ω _ μ ls Ω' _ ν ls' hμ hμ1 hls hν hν1 hls'
  set R := tests d c with hR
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
            (count_bound hm3 hR2 hε hbig (hls ω) (ν ω) (hν ω) (hν1 ω) (ls' ω) (hls' ω)) (hμ ω)
      _ = (R : ℝ) - 2 := by rw [← Finset.sum_mul, hμ1, one_mul]
      _ = ((R : ℝ) - 1) * (1 - 1 / ((R : ℝ) - 1)) := by
          rw [mul_sub, mul_one, mul_one_div_cancel (by linarith : (R : ℝ) - 1 ≠ 0)]
          ring
  obtain ⟨j, hj, hle⟩ := Finset.exists_le_of_sum_le hne htotal
  rw [hS, Finset.mem_Ico] at hj
  exact ⟨j, hj.1, hj.2, hle⟩

theorem not_freshAt (d : ℕ) : ¬ freshAt d := by
  rintro ⟨c, ε, hc, hε, hev⟩
  have hR2 : 2 ≤ tests d c := by unfold tests; omega
  have hR1 : (1 : ℝ) ≤ (tests d c : ℝ) - 1 := by
    have : (2 : ℝ) ≤ tests d c := by exact_mod_cast hR2
    linarith
  have hsmall : (0 : ℝ) < 1 / ((tests d c : ℝ) - 1) := div_pos one_pos (by linarith)
  have hle1 : 1 / ((tests d c : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    exact hR1
  obtain ⟨m, hεm, hfail, hw⟩ := ((hε.eventually (gt_mem_nhds hsmall)).and
    ((uniform_failure d hc).and hev)).exists
  obtain ⟨Ω, hΩ, μ, ls, Ω', hΩ', ν, ls', hμ, hμ1, hls, hν, hν1, hls', hclaim⟩ := hw
  obtain ⟨j, -, -, hj⟩ := hfail (ε m) (by linarith) μ ls ν ls' hμ hμ1 hls hν hν1 hls'
  have h := hclaim _ (test_posSemidef (Ecut m (tests d c) j))
  linarith

theorem not_fixedAt (d : ℕ) : ¬ fixedAt d := fun h => not_freshAt d (fixedAt_freshAt h)

/-- At every depth both conventions fail. This refutes `∃ d* = O(1)` whatever
number of matching layers a unit of brickwork depth counts. -/
theorem refutation_every_depth (d : ℕ) : ¬ fixedAt d ∧ ¬ freshAt d :=
  ⟨not_fixedAt d, not_freshAt d⟩

/-- Neither convention of the Clifford strip conjecture holds at any depth. -/
theorem refutation : ¬ fixedClaim ∧ ¬ freshClaim :=
  ⟨fun ⟨d₀, h⟩ => not_fixedAt (d₀ + 1) (h _ (Nat.lt_succ_self _)),
   fun ⟨d₀, h⟩ => not_freshAt (d₀ + 1) (h _ (Nat.lt_succ_self _))⟩

end A43.Strip
