import A43.Clifford.Moment
import A43.Clifford.Symplectic

/-!
# The stabilizer Scrooge ensemble

Liu et al. (arXiv:2608.12255), Appendix C, Definition 3: draw a uniformly
random pure stabilizer state `φ`; if `ρ φ = 0` draw again; output
`ρ φ / ‖ρ φ‖`. Their Lemma 3 shows that this samples the stabilizer Scrooge
distribution of Definition 2. As density matrices the accepted states are
the stabilizer projectors `ϕ` with `tr (ρ ϕ ρ) ≠ 0`, each output is
`ρ ϕ ρ / tr (ρ ϕ ρ)`, and the moment of the ensemble is the average over
the accepted states.

A pure stabilizer state is a rank-one orthogonal projector all of whose
Pauli means are 0 or ±1.

For a mixed stabilizer state `ρ` with stabilizing labels `S`, the expected
four-copy score of a region `E` is at most `purM E ρ + purM Eᶜ ρ`. Labels in
`S` always score one, labels anticommuting with `S` never score, and the
transvections `(1 + i P_w)/√2` with `w` commuting with `S` fix `ρ`, permute
the accepted states, and act transitively on the remaining labels modulo
`S`. So each remaining label has the same expected score, which a count of
the total weight fixes at `|S| / (2^n + |S|)`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit
open scoped ComplexOrder

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A pure stabilizer state, as a density matrix. -/
def IsStab (ϕ : Matrix (Word W) (Word W) ℂ) : Prop :=
  ϕ.IsHermitian ∧ ϕ * ϕ = ϕ ∧ ϕ.trace = 1 ∧ DiscreteM ϕ

theorem stab_finite : {ϕ : Matrix (Word W) (Word W) ℂ | IsStab ϕ}.Finite := by
  have hinj : Set.InjOn
      (fun ϕ : Matrix (Word W) (Word W) ℂ => fun a : Label W => (pauli a * ϕ).trace)
      {ϕ | IsStab ϕ} := by
    intro ϕ _ ψ _ h
    have h' : ∀ a, (pauli a * ϕ).trace = (pauli a * ψ).trace := fun a => congrFun h a
    rw [expand ϕ, expand ψ]
    simp only [h']
  have hmaps : Set.MapsTo
      (fun ϕ : Matrix (Word W) (Word W) ℂ => fun a : Label W => (pauli a * ϕ).trace)
      {ϕ | IsStab ϕ} {f : Label W → ℂ | ∀ a, f a ∈ ({0, 1, -1} : Set ℂ)} := by
    intro ϕ hϕ
    simp only [Set.mem_ofPred_eq] at hϕ ⊢
    intro a
    obtain ⟨-, -, htr, hd⟩ := hϕ
    rcases hd a with h | h | h <;> simp [h, htr]
  exact Set.Finite.of_injOn hmaps hinj (Set.Finite.pi' fun _ => Set.toFinite _)

/-- All pure stabilizer states. -/
def stabStates : Finset (Matrix (Word W) (Word W) ℂ) := (stab_finite (W := W)).toFinset

theorem mem_stabStates {ϕ : Matrix (Word W) (Word W) ℂ} : ϕ ∈ stabStates ↔ IsStab ϕ := by
  simp [stabStates]

/-- The stabilizer states not annihilated by `ρ`. -/
def accepted (ρ : Matrix (Word W) (Word W) ℂ) : Finset (Matrix (Word W) (Word W) ℂ) :=
  stabStates.filter fun ϕ => (ρ * ϕ * ρ).trace ≠ 0

/-- The normalized output `ρ φ / ‖ρ φ‖`, as a density matrix. -/
def output (ρ ϕ : Matrix (Word W) (Word W) ℂ) : Matrix (Word W) (Word W) ℂ :=
  ((ρ * ϕ * ρ).trace)⁻¹ • (ρ * ϕ * ρ)

/-- The `k`-th moment of the stabilizer Scrooge ensemble of `ρ`. -/
def scrooge (k : ℕ) (O : Matrix (Fin k → Word W) (Fin k → Word W) ℂ)
    (ρ : Matrix (Word W) (Word W) ℂ) : ℂ :=
  ((accepted ρ).card : ℂ)⁻¹ * ∑ ϕ ∈ accepted ρ, moment k O (output ρ ϕ)

/-! ## Transvections -/

/-- The Clifford unitary `(1 + i P_w)/√2`. -/
def tv (w : Label W) : Matrix (Word W) (Word W) ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 + Complex.I • pauli w)

private lemma sqrt2_inv_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma tv_conjTranspose (w : Label W) :
    (tv w)ᴴ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (1 - Complex.I • pauli w) := by
  unfold tv
  rw [conjTranspose_smul, conjTranspose_add, conjTranspose_one, conjTranspose_smul,
    pauli_conjTranspose]
  simp [sub_eq_add_neg]

private lemma one_add_mul_one_sub (s : ℂ) (hs : s * s = -1) (P : Matrix (Word W) (Word W) ℂ)
    (hP : P * P = 1) :
    (1 + s • P) * (1 - s • P) = (2 : ℂ) • (1 : Matrix (Word W) (Word W) ℂ) := by
  rw [add_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
    smul_mul_smul_comm, hs, hP, two_smul]
  rw [neg_smul, one_smul]
  abel

theorem tv_unitary (w : Label W) : (tv w)ᴴ * tv w = 1 ∧ tv w * (tv w)ᴴ = 1 := by
  have h1 := one_add_mul_one_sub (-Complex.I) (by simp) (pauli w) (pauli_mul_self w)
  have h2 := one_add_mul_one_sub Complex.I (by simp) (pauli w) (pauli_mul_self w)
  rw [neg_smul, sub_neg_eq_add, ← sub_eq_add_neg] at h1
  rw [tv_conjTranspose]
  unfold tv
  constructor
  · rw [smul_mul_smul_comm, sqrt2_inv_mul_self, h1, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]
  · rw [smul_mul_smul_comm, sqrt2_inv_mul_self, h2, smul_smul, inv_mul_cancel₀ two_ne_zero,
      one_smul]

private lemma sgn_mul_self' (e : Bool) : sgn e * sgn e = 1 := by
  cases e <;> simp [sgn]

private lemma star_sgn' (e : Bool) : star (sgn e) = sgn e := by
  cases e <;> simp [sgn]

private lemma sgn_pow_four (e : Bool) : sgn e ^ 4 = 1 := by
  cases e <;> norm_num [sgn]

private lemma label_add_self' (x : Label W) : x + x = 0 := by
  ext w <;> exact BooleanRing.add_self _

/-- The core conjugation computation, for `s = ± i`. -/
private lemma conj_aux (w a : Label W) (s : ℂ) (hs : s * s = -1) :
    ∃ e : Bool, (2 : ℂ)⁻¹ • ((1 + s • pauli w) * pauli a * (1 - s • pauli w)) =
      sgn e • pauli (a + if omega a w then w else 0) := by
  have hww := pauli_mul_self w
  have haa := pauli_mul_self a
  have hcomm := pauli_comm a w
  cases h : omega a w
  · refine ⟨false, ?_⟩
    rw [h] at hcomm
    simp only [sgn, Bool.false_eq_true, if_false, one_smul] at hcomm
    simp only [Bool.false_eq_true, if_false, add_zero, sgn, one_smul]
    have : (1 + s • pauli w) * pauli a * (1 - s • pauli w) = (2 : ℂ) • pauli a := by
      have e1 : pauli a * (1 - s • pauli w) = (1 - s • pauli w) * pauli a := by
        rw [mul_sub, sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
          hcomm]
      rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, one_add_mul_one_sub s hs _ hww,
        Matrix.smul_mul, Matrix.one_mul]
    rw [this, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
  · rw [h] at hcomm
    simp only [sgn, if_true, neg_smul, one_smul] at hcomm
    simp only [if_true]
    have e1 : pauli a * (1 - s • pauli w) = (1 + s • pauli w) * pauli a := by
      rw [mul_sub, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul,
        hcomm, smul_neg, sub_neg_eq_add]
    have e2 : (1 + s • pauli w) * (1 + s • pauli w) = (2 * s) • pauli w := by
      rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        smul_mul_smul_comm, hs, hww, neg_smul, one_smul, two_mul, add_smul]
      abel
    have e3 : (2 : ℂ)⁻¹ • ((1 + s • pauli w) * pauli a * (1 - s • pauli w)) =
        s • (pauli w * pauli a) := by
      rw [Matrix.mul_assoc, e1, ← Matrix.mul_assoc, e2, Matrix.smul_mul, smul_smul, ← mul_assoc,
        inv_mul_cancel₀ two_ne_zero, one_mul]
    rw [e3]
    obtain ⟨c, -, hc⟩ := pauli_mul w a
    rw [hc, smul_smul, add_comm w a]
    have hsq : (s • (pauli w * pauli a)) * (s • (pauli w * pauli a)) = 1 := by
      rw [smul_mul_smul_comm, hs]
      have : pauli w * pauli a * (pauli w * pauli a) = -1 := by
        calc pauli w * pauli a * (pauli w * pauli a)
            = pauli w * (pauli a * pauli w) * pauli a := by simp only [Matrix.mul_assoc]
          _ = pauli w * (-(pauli w * pauli a)) * pauli a := by rw [hcomm]
          _ = -((pauli w * pauli w) * (pauli a * pauli a)) := by
              simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
          _ = -1 := by rw [hww, haa, Matrix.one_mul]
      rw [this, smul_neg, neg_smul, one_smul, neg_neg]
    rw [hc, smul_smul, smul_mul_smul_comm, pauli_mul_self] at hsq
    have hd : (s * c) * (s * c) = 1 := by
      have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
      simpa using this
    rcases mul_self_eq_one_iff.mp hd with h1 | h1
    · exact ⟨false, by rw [h1]; simp [sgn]⟩
    · exact ⟨true, by rw [h1]; simp [sgn]⟩

/-- Conjugation by a transvection maps `P_a` to `± P_{a + ω(a,w) w}`. -/
theorem tv_conj (w a : Label W) :
    ∃ e : Bool, (tv w)ᴴ * pauli a * tv w = sgn e • pauli (a + if omega a w then w else 0) := by
  obtain ⟨e, he⟩ := conj_aux w a (-Complex.I) (by simp)
  refine ⟨e, ?_⟩
  rw [← he, tv_conjTranspose]
  unfold tv
  rw [Matrix.smul_mul, smul_mul_smul_comm, sqrt2_inv_mul_self, neg_smul, sub_neg_eq_add,
    ← sub_eq_add_neg]

theorem tv_conj' (w a : Label W) :
    ∃ e : Bool, tv w * pauli a * (tv w)ᴴ = sgn e • pauli (a + if omega a w then w else 0) := by
  obtain ⟨e, he⟩ := conj_aux w a Complex.I (by simp)
  refine ⟨e, ?_⟩
  rw [← he, tv_conjTranspose]
  unfold tv
  rw [Matrix.smul_mul, smul_mul_smul_comm, sqrt2_inv_mul_self]

/-! ## The mixed state -/

variable {ρ : Matrix (Word W) (Word W) ℂ}

private lemma eq_zero_of_eq_neg' {M : Matrix (Word W) (Word W) ℂ} (h : M = -M) : M = 0 := by
  have h2 : (2 : ℂ) • M = 0 := by
    rw [two_smul]
    nth_rewrite 1 [h]
    exact neg_add_cancel M
  rcases smul_eq_zero.mp h2 with h | h
  · norm_num at h
  · exact h

theorem stabM_eigen (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1) {a : Label W}
    (ha : a ∈ stabM ρ) : ∃ e : Bool, pauli a * ρ = sgn e • ρ := by
  simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and] at ha
  rcases hd a with h | h | h
  · exact absurd h ha
  · exact ⟨false, eigenM hρ (by simp [sgn, h])⟩
  · exact ⟨true, eigenM hρ (by simp [sgn, h])⟩

theorem stabM_sub_perp (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1) :
    stabM ρ ⊆ perp (stabM ρ) := by
  intro a ha
  rw [mem_perp]
  intro b hb
  obtain ⟨ea, hea⟩ := stabM_eigen hρ hd ht ha
  obtain ⟨eb, heb⟩ := stabM_eigen hρ hd ht hb
  by_contra hab
  have hab' : omega a b = true := by simpa using hab
  have hc := pauli_comm a b
  rw [hab'] at hc
  have h1 : pauli a * pauli b * ρ = (sgn ea * sgn eb) • ρ := by
    rw [Matrix.mul_assoc, heb, Matrix.mul_smul, hea, smul_smul, mul_comm]
  have h2 : pauli a * pauli b * ρ = -((sgn ea * sgn eb) • ρ) := by
    have hst : sgn true = -1 := by simp [sgn]
    rw [hc, Matrix.smul_mul, Matrix.mul_assoc, hea, Matrix.mul_smul, heb, smul_smul, smul_smul,
      hst, neg_one_mul, neg_mul, neg_smul]
  have h3 := congrArg trace (h1.symm.trans h2)
  rw [trace_neg, trace_smul, ht, smul_eq_mul, mul_one] at h3
  cases ea <;> cases eb <;> norm_num [sgn] at h3

theorem commute_of_perp (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) : pauli w * ρ = ρ * pauli w := by
  have key : ∀ b, (pauli b * ρ).trace • (pauli w * pauli b) =
      (pauli b * ρ).trace • (pauli b * pauli w) := by
    intro b
    by_cases hb : (pauli b * ρ).trace = 0
    · rw [hb, zero_smul, zero_smul]
    · have hbS : b ∈ stabM ρ := by simp [stabM, hb]
      have := mem_perp.1 hw b hbS
      rw [pauli_comm w b, this]
      simp [sgn]
  rw [expand ρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Matrix.mul_smul, Matrix.smul_mul, key b]

theorem sandwich_eq_zero (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {a : Label W} (ha : a ∉ perp (stabM ρ)) : ρ * pauli a * ρ = 0 := by
  rw [mem_perp] at ha
  push Not at ha
  obtain ⟨g, hg, hag⟩ := ha
  have hag' : omega a g = true := by simpa using hag
  obtain ⟨e, he⟩ := stabM_eigen hρ hd ht hg
  have he' : ρ * pauli g = sgn e • ρ := by
    have := congrArg conjTranspose he
    rwa [conjTranspose_mul, conjTranspose_smul, pauli_conjTranspose, hρ.isHermitian.eq,
      star_sgn'] at this
  have hc := pauli_comm a g
  rw [hag'] at hc
  have hρ' : ρ = sgn e • (pauli g * ρ) := by rw [he, smul_smul, sgn_mul_self', one_smul]
  have h : ρ * pauli a * ρ = -(ρ * pauli a * ρ) := by
    calc ρ * pauli a * ρ = ρ * pauli a * (sgn e • (pauli g * ρ)) := by rw [← hρ']
      _ = sgn e • (ρ * (pauli a * pauli g) * ρ) := by
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
      _ = sgn e • (ρ * (-(pauli g * pauli a)) * ρ) := by rw [hc]; simp [sgn]
      _ = -(sgn e • ((ρ * pauli g) * pauli a * ρ)) := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, smul_neg, Matrix.mul_assoc]
      _ = -(sgn e • (sgn e • ρ * pauli a * ρ)) := by rw [he']
      _ = -(ρ * pauli a * ρ) := by
          rw [Matrix.smul_mul, Matrix.smul_mul, smul_smul, sgn_mul_self', one_smul]
  exact eq_zero_of_eq_neg' h

/-! ## The outputs -/

/-- A pure stabilizer state is positive semidefinite. -/
private lemma IsStab.posSemidef {ϕ : Matrix (Word W) (Word W) ℂ} (h : IsStab ϕ) :
    ϕ.PosSemidef := by
  have := posSemidef_conjTranspose_mul_self ϕ
  rwa [h.1.eq, h.2.1] at this

/-- A pure stabilizer state has rank one. -/
private lemma IsStab.rank_eq_one {ϕ : Matrix (Word W) (Word W) ℂ} (h : IsStab ϕ) :
    ϕ.rank = 1 := by
  have hfl := flat h.posSemidef h.2.2.2
  rw [h.2.1, h.2.2.1, one_mul, one_pow] at hfl
  exact_mod_cast hfl

/-- A rank one matrix is an outer product. -/
private lemma outer_of_rank_one {ϕ : Matrix (Word W) (Word W) ℂ} (h : ϕ.rank = 1) :
    ∃ u v : Word W → ℂ, ∀ i j, ϕ i j = u i * v j := by
  unfold Matrix.rank at h
  obtain ⟨x, -, hx⟩ := finrank_eq_one_iff'.mp h
  choose c hc using fun j => hx ⟨ϕ.mulVecLin (Pi.single j 1), LinearMap.mem_range_self _ _⟩
  refine ⟨fun i => (x : Word W → ℂ) i, c, fun i j => ?_⟩
  have := congrArg (fun y : LinearMap.range ϕ.mulVecLin => (y : Word W → ℂ) i) (hc j)
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, Matrix.mulVecLin_apply,
    mulVec_single_one, Matrix.col_apply] at this
  rw [← this, mul_comm]

/-- Sandwiching by a pure state. -/
private lemma IsStab.sandwich {ϕ : Matrix (Word W) (Word W) ℂ} (h : IsStab ϕ)
    (M : Matrix (Word W) (Word W) ℂ) : ϕ * M * ϕ = (M * ϕ).trace • ϕ := by
  obtain ⟨u, v, huv⟩ := outer_of_rank_one h.rank_eq_one
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
    huv, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  ring

private lemma mem_accepted {ϕ : Matrix (Word W) (Word W) ℂ} :
    ϕ ∈ accepted ρ ↔ IsStab ϕ ∧ (ρ * ϕ * ρ).trace ≠ 0 := by
  simp [accepted, mem_stabStates]

private lemma sandwich_isHermitian (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ.IsHermitian) : (ρ * ϕ * ρ).IsHermitian := by
  unfold IsHermitian
  rw [conjTranspose_mul, conjTranspose_mul, hρ.isHermitian.eq, hϕ.eq, Matrix.mul_assoc]

private lemma star_trace_of_isHermitian {M : Matrix (Word W) (Word W) ℂ} (hM : M.IsHermitian) :
    star M.trace = M.trace := by
  rw [← trace_conjTranspose, hM.eq]

theorem output_props (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) :
    (output ρ ϕ).IsHermitian ∧ output ρ ϕ * output ρ ϕ = output ρ ϕ ∧
      (output ρ ϕ).trace = 1 := by
  rw [mem_accepted] at hϕ
  obtain ⟨hs, ht0⟩ := hϕ
  have hH := sandwich_isHermitian hρ hs.1
  have hsq : (ρ * ϕ * ρ) * (ρ * ϕ * ρ) = (ρ * ϕ * ρ).trace • (ρ * ϕ * ρ) := by
    calc (ρ * ϕ * ρ) * (ρ * ϕ * ρ) = ρ * (ϕ * (ρ * ρ) * ϕ) * ρ := by
          simp only [Matrix.mul_assoc]
      _ = ρ * (((ρ * ρ) * ϕ).trace • ϕ) * ρ := by rw [hs.sandwich]
      _ = ((ρ * ρ) * ϕ).trace • (ρ * ϕ * ρ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul]
      _ = (ρ * ϕ * ρ).trace • (ρ * ϕ * ρ) := by rw [trace_mul_cycle ρ ϕ ρ]
  refine ⟨?_, ?_, ?_⟩
  · unfold output IsHermitian
    rw [conjTranspose_smul, hH.eq, star_inv₀, star_trace_of_isHermitian hH]
  · unfold output
    rw [smul_mul_smul_comm, hsq, smul_smul, mul_assoc, inv_mul_cancel₀ ht0, mul_one]
  · unfold output
    rw [trace_smul, smul_eq_mul, inv_mul_cancel₀ ht0]

private lemma star_trace_pauli_mul {σ : Matrix (Word W) (Word W) ℂ} (hσ : σ.IsHermitian)
    (a : Label W) : star (pauli a * σ).trace = (pauli a * σ).trace := by
  rw [← trace_conjTranspose, conjTranspose_mul, hσ.eq, pauli_conjTranspose, trace_mul_comm]

private lemma im_trace_pauli_mul {σ : Matrix (Word W) (Word W) ℂ} (hσ : σ.IsHermitian)
    (a : Label W) : ((pauli a * σ).trace).im = 0 := by
  have h := congrArg Complex.im (star_trace_pauli_mul hσ a)
  rw [Complex.star_def, Complex.conj_im] at h
  linarith

theorem trace_output_bound (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) (a : Label W) :
    ((pauli a * output ρ ϕ).trace).im = 0 ∧ |((pauli a * output ρ ϕ).trace).re| ≤ 1 := by
  obtain ⟨hH, hid, htr⟩ := output_props hρ hϕ
  refine ⟨im_trace_pauli_mul hH a, ?_⟩
  set σ := output ρ ϕ with hσdef
  have hσσ : σ = σᴴ * σ := by rw [hH.eq, hid]
  have key : ∀ s : ℂ, s * s = 1 → star s = s → 0 ≤ (1 + s * (pauli a * σ).trace).re := by
    intro s hss hst
    set Q : Matrix (Word W) (Word W) ℂ := 1 + s • pauli a with hQ
    have hQH : Qᴴ = Q := by
      rw [hQ, conjTranspose_add, conjTranspose_one, conjTranspose_smul, pauli_conjTranspose, hst]
    have hQQ : Q * Q = (2 : ℂ) • Q := by
      rw [hQ, add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
        smul_mul_smul_comm, hss, pauli_mul_self, one_smul, two_smul]
      abel
    have htrQ : (Q * σ).trace = 1 + s * (pauli a * σ).trace := by
      rw [hQ, add_mul, Matrix.one_mul, Matrix.smul_mul, trace_add, trace_smul, htr, smul_eq_mul]
    have hpos : ((σ * Q)ᴴ * (σ * Q)).trace = 2 * (Q * σ).trace := by
      rw [conjTranspose_mul, hQH]
      have : Q * σᴴ * (σ * Q) = Q * σ * Q := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc σᴴ, ← hσσ, ← Matrix.mul_assoc]
      rw [this, trace_mul_cycle Q σ Q, hQQ, Matrix.smul_mul, trace_smul, smul_eq_mul]
    have h0 : 0 ≤ ((σ * Q)ᴴ * (σ * Q)).trace :=
      (posSemidef_conjTranspose_mul_self _).trace_nonneg
    rw [hpos, htrQ] at h0
    have h1 := (Complex.nonneg_iff.mp h0).1
    have h2 : ((2 : ℂ) * (1 + s * (pauli a * σ).trace)).re =
        2 * (1 + s * (pauli a * σ).trace).re := by
      simp [Complex.mul_re]
    linarith
  have h1 := key 1 (by norm_num) (by simp)
  have h2 := key (-1) (by norm_num) (by simp)
  simp only [one_mul, neg_one_mul, Complex.add_re, Complex.one_re, Complex.neg_re] at h1 h2
  rw [abs_le]
  constructor <;> linarith

theorem sum_sq_output (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) :
    ∑ a, ((pauli a * output ρ ϕ).trace) ^ 2 = (2 : ℂ) ^ Fintype.card W := by
  obtain ⟨hH, hid, htr⟩ := output_props hρ hϕ
  have hp := parseval (output ρ ϕ)
  rw [hH.eq, hid, htr] at hp
  simp only [star_trace_pauli_mul hH, ← sq] at hp
  have h2 : (2 : ℂ) ^ Fintype.card W ≠ 0 := pow_ne_zero _ two_ne_zero
  have := (inv_mul_eq_iff_eq_mul₀ h2).mp hp.symm
  rw [this, mul_one]

/-- On a stabilizing label, the output is an eigenvector. -/
private lemma pauli_mul_output (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} {a : Label W} (ha : a ∈ stabM ρ) :
    ∃ e : Bool, pauli a * output ρ ϕ = sgn e • output ρ ϕ := by
  obtain ⟨e, he⟩ := stabM_eigen hρ hd ht ha
  refine ⟨e, ?_⟩
  unfold output
  rw [Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, he, Matrix.smul_mul,
    Matrix.smul_mul, smul_comm]

theorem trace_output_stab (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} (hϕ : ϕ ∈ accepted ρ) {a : Label W} (ha : a ∈ stabM ρ) :
    ((pauli a * output ρ ϕ).trace) ^ 4 = 1 := by
  obtain ⟨e, he⟩ := pauli_mul_output hρ hd ht (ϕ := ϕ) ha
  rw [he, trace_smul, (output_props hρ hϕ).2.2, smul_eq_mul, mul_one, sgn_pow_four]

theorem trace_output_perp (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} (hϕ : ϕ ∈ accepted ρ) {a : Label W}
    (ha : a ∉ perp (stabM ρ)) : (pauli a * output ρ ϕ).trace = 0 := by
  have h0 := sandwich_eq_zero hρ hd ht ha
  unfold output
  rw [Matrix.mul_smul, trace_smul]
  have : (pauli a * (ρ * ϕ * ρ)).trace = (ρ * pauli a * ρ * ϕ).trace := by
    have h := trace_mul_comm (pauli a * (ρ * ϕ)) ρ
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  rw [this, h0, Matrix.zero_mul, trace_zero, smul_zero]

/-! ### Transvections permute the accepted states -/

private lemma tv_commute (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) : tv w * ρ = ρ * tv w := by
  have h := commute_of_perp hρ hd ht hw
  unfold tv
  rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, h]

private lemma tv_conjTranspose_commute (hρ : ρ.PosSemidef) (hd : DiscreteM ρ)
    (ht : ρ.trace = 1) {w : Label W} (hw : w ∈ perp (stabM ρ)) :
    (tv w)ᴴ * ρ = ρ * (tv w)ᴴ := by
  have h := congrArg conjTranspose (tv_commute hρ hd ht hw)
  rw [conjTranspose_mul, conjTranspose_mul, hρ.isHermitian.eq] at h
  exact h.symm

private lemma trace_tv_conj (w : Label W) (X : Matrix (Word W) (Word W) ℂ) :
    (tv w * X * (tv w)ᴴ).trace = X.trace := by
  rw [trace_mul_cycle, (tv_unitary w).1, Matrix.one_mul]

private lemma trace_pauli_tv_conj (w a : Label W) (X : Matrix (Word W) (Word W) ℂ) :
    ∃ e : Bool, (pauli a * (tv w * X * (tv w)ᴴ)).trace =
      sgn e * (pauli (a + if omega a w then w else 0) * X).trace := by
  obtain ⟨e, he⟩ := tv_conj w a
  refine ⟨e, ?_⟩
  have h1 : (pauli a * (tv w * X * (tv w)ᴴ)).trace = ((tv w)ᴴ * pauli a * tv w * X).trace := by
    have h := trace_mul_comm (pauli a * (tv w * X)) (tv w)ᴴ
    simp only [Matrix.mul_assoc] at h ⊢
    exact h
  rw [h1, he, Matrix.smul_mul, trace_smul, smul_eq_mul]

private lemma isStab_tv_conj {w : Label W} {ϕ : Matrix (Word W) (Word W) ℂ} (h : IsStab ϕ) :
    IsStab (tv w * ϕ * (tv w)ᴴ) := by
  obtain ⟨hU1, hU2⟩ := tv_unitary w
  obtain ⟨hH, hid, htr, hd⟩ := h
  have htr' := trace_tv_conj w ϕ
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, hH.eq,
      Matrix.mul_assoc]
  · calc tv w * ϕ * (tv w)ᴴ * (tv w * ϕ * (tv w)ᴴ)
        = tv w * ϕ * ((tv w)ᴴ * tv w) * ϕ * (tv w)ᴴ := by simp only [Matrix.mul_assoc]
      _ = tv w * ϕ * (tv w)ᴴ := by rw [hU1, Matrix.mul_one, Matrix.mul_assoc (tv w), hid]
  · rw [htr', htr]
  · intro a
    obtain ⟨e, he⟩ := trace_pauli_tv_conj w a ϕ
    rw [he, htr']
    rcases hd (a + if omega a w then w else 0) with h | h | h <;> rw [h] <;> cases e <;>
      simp [sgn]

private lemma sandwich_tv_conj (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) (ϕ : Matrix (Word W) (Word W) ℂ) :
    ρ * (tv w * ϕ * (tv w)ᴴ) * ρ = tv w * (ρ * ϕ * ρ) * (tv w)ᴴ := by
  have hC := (tv_commute hρ hd ht hw).symm
  have hCH := tv_conjTranspose_commute hρ hd ht hw
  calc ρ * (tv w * ϕ * (tv w)ᴴ) * ρ = (ρ * tv w) * ϕ * ((tv w)ᴴ * ρ) := by
        simp only [Matrix.mul_assoc]
    _ = (tv w * ρ) * ϕ * (ρ * (tv w)ᴴ) := by rw [hC, hCH]
    _ = tv w * (ρ * ϕ * ρ) * (tv w)ᴴ := by simp only [Matrix.mul_assoc]

private lemma tv_conj_mem_accepted (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) : tv w * ϕ * (tv w)ᴴ ∈ accepted ρ := by
  rw [mem_accepted] at hϕ ⊢
  refine ⟨isStab_tv_conj hϕ.1, ?_⟩
  rw [sandwich_tv_conj hρ hd ht hw, trace_tv_conj]
  exact hϕ.2

private lemma output_tv_conj (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) (ϕ : Matrix (Word W) (Word W) ℂ) :
    output ρ (tv w * ϕ * (tv w)ᴴ) = tv w * output ρ ϕ * (tv w)ᴴ := by
  unfold output
  rw [sandwich_tv_conj hρ hd ht hw, trace_tv_conj, Matrix.mul_smul, Matrix.smul_mul]

private lemma sum_tv_conj (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) (f : Matrix (Word W) (Word W) ℂ → ℂ) :
    ∑ ϕ ∈ accepted ρ, f (tv w * ϕ * (tv w)ᴴ) = ∑ ϕ ∈ accepted ρ, f ϕ := by
  have hinj : Set.InjOn (fun ϕ => tv w * ϕ * (tv w)ᴴ) (accepted ρ : Set _) := by
    intro ϕ _ ψ _ h
    have e : ∀ X : Matrix (Word W) (Word W) ℂ, (tv w)ᴴ * (tv w * X * (tv w)ᴴ) * tv w = X := by
      intro X
      calc (tv w)ᴴ * (tv w * X * (tv w)ᴴ) * tv w
          = ((tv w)ᴴ * tv w) * X * ((tv w)ᴴ * tv w) := by simp only [Matrix.mul_assoc]
        _ = X := by rw [(tv_unitary w).1, Matrix.one_mul, Matrix.mul_one]
    have h' := congrArg (fun X => (tv w)ᴴ * X * tv w) h
    simp only [e] at h'
    exact h'
  have himage : (accepted ρ).image (fun ϕ => tv w * ϕ * (tv w)ᴴ) = accepted ρ := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      rw [Finset.mem_image] at hx
      obtain ⟨ϕ, hϕ, rfl⟩ := hx
      exact tv_conj_mem_accepted hρ hd ht hw hϕ
    · rw [Finset.card_image_of_injOn hinj]
  rw [← Finset.sum_image hinj, himage]

/-- The summed fourth-power score of a label. -/
private def score4 (ρ : Matrix (Word W) (Word W) ℂ) (a : Label W) : ℂ :=
  ∑ ϕ ∈ accepted ρ, (pauli a * output ρ ϕ).trace ^ 4

private lemma score4_tv (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {w : Label W} (hw : w ∈ perp (stabM ρ)) (a : Label W) :
    score4 ρ a = score4 ρ (a + if omega a w then w else 0) := by
  unfold score4
  rw [← sum_tv_conj hρ hd ht hw (fun ϕ => (pauli a * output ρ ϕ).trace ^ 4)]
  refine Finset.sum_congr rfl fun ϕ _ => ?_
  rw [output_tv_conj hρ hd ht hw]
  obtain ⟨e, he⟩ := trace_pauli_tv_conj w a (output ρ ϕ)
  rw [he, mul_pow, sgn_pow_four, one_mul]

/-- All labels commuting with `S` but outside it have the same expected score. -/
theorem symmetric (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1) {a b : Label W}
    (ha : a ∈ perp (stabM ρ) \ stabM ρ) (hb : b ∈ perp (stabM ρ) \ stabM ρ) :
    ∑ ϕ ∈ accepted ρ, (pauli a * output ρ ϕ).trace ^ 4 =
      ∑ ϕ ∈ accepted ρ, (pauli b * output ρ ϕ).trace ^ 4 := by
  show score4 ρ a = score4 ρ b
  have hS : IsSub (stabM ρ) := stabM_isSub hρ hd (by rw [ht]; exact one_ne_zero)
  rw [Finset.mem_sdiff] at ha hb
  have case1 : ∀ a b, a ∈ perp (stabM ρ) → b ∈ perp (stabM ρ) → omega a b = true →
      score4 ρ a = score4 ρ b := by
    intro a b ha hb hab
    have hw : a + b ∈ perp (stabM ρ) := (perp_isSub _).2 a ha b hb
    have h := score4_tv hρ hd ht hw a
    have hom : omega a (a + b) = true := by rw [omega_add_right, omega_self, hab]; rfl
    rw [if_pos hom, ← add_assoc, label_add_self', zero_add] at h
    exact h
  by_cases hab : omega a b = true
  · exact case1 a b ha.1 hb.1 hab
  have hab' : omega a b = false := by simpa using hab
  by_cases hS' : a + b ∈ stabM ρ
  · unfold score4
    refine Finset.sum_congr rfl fun ϕ hϕ => ?_
    obtain ⟨c, hc4, hc⟩ := pauli_mul a (a + b)
    rw [← add_assoc, label_add_self', zero_add] at hc
    obtain ⟨e, he⟩ := pauli_mul_output hρ hd ht (ϕ := ϕ) hS'
    have h2 : c • (pauli b * output ρ ϕ) = sgn e • (pauli a * output ρ ϕ) := by
      rw [← Matrix.smul_mul, ← hc, Matrix.mul_assoc, he, Matrix.mul_smul]
    have h3 := congrArg (fun X => X.trace ^ 4) h2
    simp only [trace_smul, smul_eq_mul, mul_pow, hc4, one_mul, sgn_pow_four] at h3
    exact h3.symm
  · obtain ⟨w, hw, haw, hbw⟩ := exists_both hS ha.1 hb.1 ha.2 hb.2 hS'
    have h1 := score4_tv hρ hd ht hw a
    rw [if_pos haw] at h1
    have h2 : score4 ρ (a + w) = score4 ρ b := by
      apply case1 _ _ ((perp_isSub _).2 a ha.1 w hw) hb.1
      rw [omega_add_left, hab', omega_comm, hbw]
      rfl
    rw [h1, h2]

/-! ### The score -/

/-- The real Pauli mean of an output. -/
private def tau (ρ ϕ : Matrix (Word W) (Word W) ℂ) (a : Label W) : ℝ :=
  ((pauli a * output ρ ϕ).trace).re

private lemma trace_eq_tau (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) (a : Label W) :
    (pauli a * output ρ ϕ).trace = (tau ρ ϕ a : ℂ) := by
  apply Complex.ext
  · simp [tau]
  · simp [tau, (trace_output_bound hρ hϕ a).1]

private lemma sq_eq_one_of_pow_four {x : ℝ} (h : x ^ 4 = 1) : x ^ 2 = 1 := by
  have h1 : (x ^ 2 - 1) * (x ^ 2 + 1) = 0 := by ring_nf; linarith
  rcases mul_eq_zero.mp h1 with h2 | h2
  · linarith
  · nlinarith [sq_nonneg x]

/-- The summed real fourth-power score of a label. -/
private def score4r (ρ : Matrix (Word W) (Word W) ℂ) (a : Label W) : ℝ :=
  ∑ ϕ ∈ accepted ρ, tau ρ ϕ a ^ 4

private lemma score4r_nonneg (a : Label W) : 0 ≤ score4r ρ a :=
  Finset.sum_nonneg fun _ _ => by positivity

private lemma tau_pow_four_stab (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} (hϕ : ϕ ∈ accepted ρ) {a : Label W} (ha : a ∈ stabM ρ) :
    tau ρ ϕ a ^ 4 = 1 := by
  have h := trace_output_stab hρ hd ht hϕ ha
  rw [trace_eq_tau hρ hϕ] at h
  exact_mod_cast h

private lemma tau_perp (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} (hϕ : ϕ ∈ accepted ρ) {a : Label W}
    (ha : a ∉ perp (stabM ρ)) : tau ρ ϕ a = 0 := by
  unfold tau
  rw [trace_output_perp hρ hd ht hϕ ha, Complex.zero_re]

private lemma score4r_stab (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {a : Label W} (ha : a ∈ stabM ρ) : score4r ρ a = (accepted ρ).card := by
  unfold score4r
  rw [Finset.sum_congr rfl fun ϕ hϕ => tau_pow_four_stab hρ hd ht hϕ ha, Finset.sum_const,
    nsmul_eq_mul, mul_one]

private lemma score4r_perp (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {a : Label W} (ha : a ∉ perp (stabM ρ)) : score4r ρ a = 0 := by
  unfold score4r
  exact Finset.sum_eq_zero fun ϕ hϕ => by rw [tau_perp hρ hd ht hϕ ha]; norm_num

private lemma sum_trace_pow_four (hρ : ρ.PosSemidef) (c : Label W) :
    ∑ ϕ ∈ accepted ρ, (pauli c * output ρ ϕ).trace ^ 4 = ((score4r ρ c : ℝ) : ℂ) := by
  unfold score4r
  push_cast
  exact Finset.sum_congr rfl fun ϕ hϕ => by rw [trace_eq_tau hρ hϕ c]

private lemma score4r_symm (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {a b : Label W} (ha : a ∈ perp (stabM ρ) \ stabM ρ) (hb : b ∈ perp (stabM ρ) \ stabM ρ) :
    score4r ρ a = score4r ρ b := by
  have h := symmetric hρ hd ht ha hb
  rw [sum_trace_pow_four hρ, sum_trace_pow_four hρ] at h
  exact_mod_cast h

private lemma sum_tau_sq (hρ : ρ.PosSemidef) {ϕ : Matrix (Word W) (Word W) ℂ}
    (hϕ : ϕ ∈ accepted ρ) : ∑ a, tau ρ ϕ a ^ 2 = (2 : ℝ) ^ Fintype.card W := by
  have h := sum_sq_output hρ hϕ
  have e : ∑ a, (pauli a * output ρ ϕ).trace ^ 2 = ((∑ a, tau ρ ϕ a ^ 2 : ℝ) : ℂ) := by
    push_cast
    exact Finset.sum_congr rfl fun a _ => by rw [trace_eq_tau hρ hϕ a]
  rw [e] at h
  exact_mod_cast h

private lemma sum_tau_sq_rest (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {ϕ : Matrix (Word W) (Word W) ℂ} (hϕ : ϕ ∈ accepted ρ) :
    ∑ a ∈ perp (stabM ρ) \ stabM ρ, tau ρ ϕ a ^ 2 =
      (2 : ℝ) ^ Fintype.card W - (stabM ρ).card := by
  have hSsub := stabM_sub_perp hρ hd ht
  have h1 := sum_tau_sq hρ hϕ
  rw [← Finset.sum_add_sum_compl (perp (stabM ρ)), ← Finset.sum_sdiff hSsub] at h1
  have h2 : ∑ a ∈ (perp (stabM ρ))ᶜ, tau ρ ϕ a ^ 2 = 0 :=
    Finset.sum_eq_zero fun a ha => by
      rw [tau_perp hρ hd ht hϕ (Finset.mem_compl.mp ha)]
      norm_num
  have h3 : ∑ a ∈ stabM ρ, tau ρ ϕ a ^ 2 = (stabM ρ).card := by
    rw [Finset.sum_congr rfl fun a ha =>
        sq_eq_one_of_pow_four (tau_pow_four_stab hρ hd ht hϕ ha),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [h2, h3, add_zero] at h1
  linarith

/-- The common score of the remaining labels is at most `|S| / 2^n` per accepted state. -/
private lemma score4r_rest (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    {a : Label W} (ha : a ∈ perp (stabM ρ) \ stabM ρ) :
    (2 : ℝ) ^ Fintype.card W * score4r ρ a ≤ (accepted ρ).card * (stabM ρ).card := by
  have h0 : ρ.trace ≠ 0 := by rw [ht]; exact one_ne_zero
  have hS : IsSub (stabM ρ) := stabM_isSub hρ hd h0
  have hSsub : stabM ρ ⊆ perp (stabM ρ) := stabM_sub_perp hρ hd ht
  -- the sum over the remaining labels is their number times the common score
  have hsumT : ∑ b ∈ perp (stabM ρ) \ stabM ρ, score4r ρ b =
      (perp (stabM ρ) \ stabM ρ).card * score4r ρ a := by
    rw [Finset.sum_congr rfl fun b hb => score4r_symm hρ hd ht hb ha, Finset.sum_const,
      nsmul_eq_mul]
  -- and it is at most `N (2^n - |S|)`
  have hle : ∑ b ∈ perp (stabM ρ) \ stabM ρ, score4r ρ b ≤
      (accepted ρ).card * ((2 : ℝ) ^ Fintype.card W - (stabM ρ).card) := by
    unfold score4r
    rw [Finset.sum_comm]
    calc ∑ ϕ ∈ accepted ρ, ∑ b ∈ perp (stabM ρ) \ stabM ρ, tau ρ ϕ b ^ 4
        ≤ ∑ ϕ ∈ accepted ρ, ∑ b ∈ perp (stabM ρ) \ stabM ρ, tau ρ ϕ b ^ 2 := by
          refine Finset.sum_le_sum fun ϕ hϕ => Finset.sum_le_sum fun b _ => ?_
          have hb : |tau ρ ϕ b| ≤ 1 := (trace_output_bound hρ hϕ b).2
          have h1 : tau ρ ϕ b ^ 2 ≤ 1 := by
            rw [← sq_abs]
            nlinarith [abs_nonneg (tau ρ ϕ b)]
          nlinarith [sq_nonneg (tau ρ ϕ b)]
      _ = ∑ ϕ ∈ accepted ρ, ((2 : ℝ) ^ Fintype.card W - (stabM ρ).card) :=
          Finset.sum_congr rfl fun ϕ hϕ => sum_tau_sq_rest hρ hd ht hϕ
      _ = (accepted ρ).card * ((2 : ℝ) ^ Fintype.card W - (stabM ρ).card) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have hcardT : ((perp (stabM ρ) \ stabM ρ).card : ℝ) =
      (perp (stabM ρ)).card - (stabM ρ).card := by
    rw [Finset.card_sdiff_of_subset hSsub, Nat.cast_sub (Finset.card_le_card hSsub)]
  have hcp : ((stabM ρ).card : ℝ) * (perp (stabM ρ)).card =
      (2 : ℝ) ^ Fintype.card W * 2 ^ Fintype.card W := by
    rw [← mul_pow]
    norm_num
    exact_mod_cast card_perp hS
  have hTpos : (1 : ℝ) ≤ (perp (stabM ρ) \ stabM ρ).card := by
    have : 0 < (perp (stabM ρ) \ stabM ρ).card := Finset.card_pos.mpr ⟨a, ha⟩
    exact_mod_cast this
  have hSpos : (1 : ℝ) ≤ (stabM ρ).card := by
    have : 0 < (stabM ρ).card := Finset.card_pos.mpr ⟨0, hS.1⟩
    exact_mod_cast this
  have hg := score4r_nonneg (ρ := ρ) a
  have hN0 : (0 : ℝ) ≤ (accepted ρ).card := Nat.cast_nonneg _
  have hx0 : (0 : ℝ) < (2 : ℝ) ^ Fintype.card W := by positivity
  generalize (2 : ℝ) ^ Fintype.card W = x at *
  generalize ((stabM ρ).card : ℝ) = s at *
  generalize ((perp (stabM ρ) \ stabM ρ).card : ℝ) = k at *
  generalize ((perp (stabM ρ)).card : ℝ) = p at *
  generalize ((accepted ρ).card : ℝ) = N at *
  generalize score4r ρ a = g at *
  have hk : k * s = x * x - s * s := by rw [hcardT]; linear_combination hcp
  have hkg : k * g ≤ N * (x - s) := hsumT ▸ hle
  have hks : 1 ≤ k * s := by nlinarith
  have hxs : s < x := by
    by_contra hcon
    push Not at hcon
    nlinarith [mul_le_mul hcon hcon hx0.le (by linarith : (0 : ℝ) ≤ s)]
  have h1 : (x - s) * ((x + s) * g) ≤ (x - s) * (N * s) := by
    calc (x - s) * ((x + s) * g) = (k * s) * g := by rw [hk]; ring
      _ = s * (k * g) := by ring
      _ ≤ s * (N * (x - s)) := mul_le_mul_of_nonneg_left hkg (by linarith)
      _ = (x - s) * (N * s) := by ring
  have h2 : (x + s) * g ≤ N * s := le_of_mul_le_mul_left h1 (by linarith)
  have e : x * g = (x + s) * g - s * g := by ring
  rw [e]
  linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ s) hg]

private lemma score4r_bound (hρ : ρ.PosSemidef) (hd : DiscreteM ρ) (ht : ρ.trace = 1)
    (a : Label W) :
    (2 : ℝ) ^ Fintype.card W * score4r ρ a ≤
      (2 : ℝ) ^ Fintype.card W * (accepted ρ).card * (if a ∈ stabM ρ then 1 else 0) +
        (accepted ρ).card * (stabM ρ).card * (if a ∈ perp (stabM ρ) then 1 else 0) := by
  have hSsub := stabM_sub_perp hρ hd ht
  have hN0 : (0 : ℝ) ≤ (accepted ρ).card := Nat.cast_nonneg _
  have hS0 : (0 : ℝ) ≤ (stabM ρ).card := Nat.cast_nonneg _
  by_cases haS : a ∈ stabM ρ
  · rw [if_pos haS, if_pos (hSsub haS), score4r_stab hρ hd ht haS, mul_one, mul_one]
    linarith [mul_nonneg hN0 hS0]
  · by_cases haP : a ∈ perp (stabM ρ)
    · rw [if_neg haS, if_pos haP, mul_zero, zero_add, mul_one]
      exact score4r_rest hρ hd ht (Finset.mem_sdiff.mpr ⟨haP, haS⟩)
    · rw [if_neg haS, if_neg haP, score4r_perp hρ hd ht haP]
      simp

/-- The four-copy score of the stabilizer Scrooge ensemble. -/
theorem scrooge_test (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (hd : DiscreteM ρ)
    (E : Finset W) :
    (scrooge 4 (test E) ρ).im = 0 ∧ 0 ≤ (scrooge 4 (test E) ρ).re ∧
      (scrooge 4 (test E) ρ).re ≤ purM E ρ + purM Eᶜ ρ := by
  have h0 : ρ.trace ≠ 0 := by rw [ht]; exact one_ne_zero
  have hS : IsSub (stabM ρ) := stabM_isSub hρ hd h0
  have hterm : ∀ ϕ ∈ accepted ρ, moment 4 (test E) (output ρ ϕ) =
      ((((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, tau ρ ϕ a ^ 4 : ℝ) : ℂ) := by
    intro ϕ hϕ
    rw [moment_test]
    push_cast
    congr 1
    exact Finset.sum_congr rfl fun a _ => by rw [trace_eq_tau hρ hϕ a]
  have hscr : scrooge 4 (test E) ρ = ((((accepted ρ).card : ℝ)⁻¹ *
      (((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, score4r ρ a) : ℝ) : ℂ) := by
    unfold scrooge
    rw [Complex.ofReal_mul ((accepted ρ).card : ℝ)⁻¹, Complex.ofReal_inv, Complex.ofReal_natCast]
    congr 1
    rw [Finset.sum_congr rfl hterm, ← Complex.ofReal_sum]
    congr 1
    unfold score4r
    rw [← Finset.mul_sum, Finset.sum_comm]
  rw [hscr, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, ?_, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun a _ => score4r_nonneg a))
  -- the label-by-label bound, summed over the region
  have hsum : (2 : ℝ) ^ Fintype.card W * ∑ a ∈ supported E, score4r ρ a ≤
      (2 : ℝ) ^ Fintype.card W * (accepted ρ).card * (stabM ρ ∩ supported E).card +
        (accepted ρ).card * (stabM ρ).card * (perp (stabM ρ) ∩ supported E).card := by
    rw [Finset.mul_sum]
    refine (Finset.sum_le_sum fun a _ => score4r_bound hρ hd ht a).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_boole,
      Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
      Finset.inter_comm (supported E), Finset.inter_comm (supported E)]
  have hcpi : ((perp (stabM ρ) ∩ supported E).card : ℝ) * (stabM ρ).card =
      2 ^ E.card * 2 ^ E.card * (stabM ρ ∩ supported Eᶜ).card := by
    rw [← mul_pow]
    norm_num
    exact_mod_cast card_perp_inter hS E
  have hx : (2 : ℝ) ^ Fintype.card W = 2 ^ E.card * 2 ^ Eᶜ.card := by
    rw [← pow_add, Finset.card_add_card_compl]
  rw [purM_eq_card hd h0 E, purM_eq_card hd h0 Eᶜ]
  have hu : (0 : ℝ) < 2 ^ E.card := by positivity
  have hv : (0 : ℝ) < 2 ^ Eᶜ.card := by positivity
  have hA0 : (0 : ℝ) ≤ (stabM ρ ∩ supported E).card := Nat.cast_nonneg _
  have hq0 : (0 : ℝ) ≤ (stabM ρ ∩ supported Eᶜ).card := Nat.cast_nonneg _
  have hT0 : 0 ≤ ∑ a ∈ supported E, score4r ρ a :=
    Finset.sum_nonneg fun a _ => score4r_nonneg a
  have hN0 : (0 : ℝ) ≤ (accepted ρ).card := Nat.cast_nonneg _
  rw [hx] at hsum
  generalize (2 : ℝ) ^ E.card = u at *
  generalize (2 : ℝ) ^ Eᶜ.card = v at *
  generalize ∑ a ∈ supported E, score4r ρ a = T at *
  generalize ((stabM ρ ∩ supported E).card : ℝ) = A at *
  generalize ((stabM ρ ∩ supported Eᶜ).card : ℝ) = q at *
  generalize ((perp (stabM ρ) ∩ supported E).card : ℝ) = p at *
  generalize ((stabM ρ).card : ℝ) = s at *
  generalize ((accepted ρ).card : ℝ) = N at *
  rcases eq_or_lt_of_le hN0 with hN | hN
  · rw [← hN, _root_.inv_zero, zero_mul]
    positivity
  have key : v * T ≤ v * N * A + N * u * q := by
    have h1 : u * (v * T) ≤ u * (v * N * A + N * u * q) := by
      calc u * (v * T) = u * v * T := by ring
        _ ≤ u * v * N * A + N * s * p := hsum
        _ = u * v * N * A + N * (p * s) := by ring
        _ = u * v * N * A + N * (u * u * q) := by rw [hcpi]
        _ = u * (v * N * A + N * u * q) := by ring
    exact le_of_mul_le_mul_left h1 hu
  have hNuv : 0 ≤ N⁻¹ * u⁻¹ * v⁻¹ := by positivity
  calc N⁻¹ * (u⁻¹ * T) = N⁻¹ * u⁻¹ * v⁻¹ * (v * T) := by field_simp
    _ ≤ N⁻¹ * u⁻¹ * v⁻¹ * (v * N * A + N * u * q) := mul_le_mul_of_nonneg_left key hNuv
    _ = u⁻¹ * A + v⁻¹ * q := by field_simp

end A43.Clifford
