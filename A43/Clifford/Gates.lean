import A43.Clifford.Discrete

/-!
# Clifford gates satisfy `CliffordMat`

A check on the hypothesis `Valid` of the refutation: it admits real Clifford
circuits. The gates `H ⊗ 1`, `1 ⊗ H`, `S ⊗ 1`, `1 ⊗ S`, `CNOT` and `SWAP`
satisfy `CliffordMat`, and so does every product of them times any unit
phase. These gates generate the two-qubit Clifford group up to phase, so every
gate of the uniform Clifford brickwork qualifies.
-/
set_option linter.unusedSimpArgs false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

/-- CNOT, controlled by the first site. -/
def cnot : Matrix Pair Pair ℂ := Matrix.of fun s t => if s = (t.1, xor t.1 t.2) then 1 else 0

/-- Exchange of the two sites. -/
def swapM : Matrix Pair Pair ℂ := Matrix.of fun s t => if s = (t.2, t.1) then 1 else 0

/-- `√2` times the Hadamard matrix. -/
def had2 : Matrix Bool Bool ℂ := Matrix.of fun i j => if i && j then -1 else 1

/-- The Hadamard matrix. -/
def hadamard : Matrix Bool Bool ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • had2

/-- The phase gate `diag(1, i)`. -/
def phaseS : Matrix Bool Bool ℂ := Matrix.of fun i j => if i = j then (if i then Complex.I else 1) else 0

/-- A one-qubit matrix acting on the first site. -/
def onFirst (M : Matrix Bool Bool ℂ) : Matrix Pair Pair ℂ :=
  Matrix.of fun s t => M s.1 t.1 * (if s.2 = t.2 then 1 else 0)

/-- A one-qubit matrix acting on the second site. -/
def onSecond (M : Matrix Bool Bool ℂ) : Matrix Pair Pair ℂ :=
  Matrix.of fun s t => (if s.1 = t.1 then 1 else 0) * M s.2 t.2

/-- The generating set. -/
def generators : Set (Matrix Pair Pair ℂ) :=
  {cnot, swapM, onFirst hadamard, onSecond hadamard, onFirst phaseS, onSecond phaseS}

/-- Entrywise check of a two-qubit matrix identity with Gaussian-integer entries. -/
local macro "pauli_ext" : tactic => `(tactic| (
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (config := {decide := true}) [cnot, swapM, had2, phaseS, onFirst, onSecond, pauli2, sigma,
      sgn, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      Matrix.one_apply, Matrix.smul_apply] <;> norm_num))

/-- The same check for dense matrices: expand every sum first, then evaluate. -/
local macro "pauli_ext2" : tactic => `(tactic| (
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    Fintype.sum_prod_type, Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (config := {decide := true}) [had2, onFirst, onSecond, pauli2, sigma, sgn,
      Matrix.conjTranspose_apply] <;> ring))

theorem cliffordMat_one : CliffordMat (1 : Matrix Pair Pair ℂ) :=
  ⟨by simp, fun p q => ⟨p, q, false, by simp [sgn]⟩⟩

theorem CliffordMat.mul {G H : Matrix Pair Pair ℂ} (hG : CliffordMat G) (hH : CliffordMat H) :
    CliffordMat (G * H) := by
  refine ⟨?_, fun p q => ?_⟩
  · rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG.1, Matrix.one_mul, hH.1]
  · obtain ⟨p', q', e, he⟩ := hG.2 p q
    obtain ⟨p'', q'', e', he'⟩ := hH.2 p' q'
    refine ⟨p'', q'', e + e', ?_⟩
    calc (G * H)ᴴ * pauli2 p q * (G * H) = Hᴴ * (Gᴴ * pauli2 p q * G) * H := by
          rw [conjTranspose_mul]
          simp only [Matrix.mul_assoc]
      _ = sgn e • (Hᴴ * pauli2 p' q' * H) := by
          rw [he, Matrix.mul_smul, Matrix.smul_mul]
      _ = sgn (e + e') • pauli2 p'' q'' := by
          rw [he', smul_smul, sgn_mul]

theorem CliffordMat.smul {G : Matrix Pair Pair ℂ} (hG : CliffordMat G) {c : ℂ}
    (hc : star c * c = 1) : CliffordMat (c • G) := by
  refine ⟨?_, fun p q => ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG.1, hc, one_smul]
  · obtain ⟨p', q', e, he⟩ := hG.2 p q
    refine ⟨p', q', e, ?_⟩
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, hc,
      one_smul]

/-- A multiple `r` of a Clifford matrix, rescaled by `c` with `|c|^2 r = 1`. -/
theorem cliffordMat_of_scaled {A : Matrix Pair Pair ℂ} {c r : ℂ} (hc : star c * c * r = 1)
    (h1 : Aᴴ * A = r • 1)
    (h2 : ∀ p q : Bool × Bool, ∃ p' q' : Bool × Bool, ∃ e : Bool,
      Aᴴ * pauli2 p q * A = r • (sgn e • pauli2 p' q')) :
    CliffordMat (c • A) := by
  refine ⟨?_, fun p q => ?_⟩
  · rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h1, smul_smul, hc,
      one_smul]
  · obtain ⟨p', q', e, he⟩ := h2 p q
    refine ⟨p', q', e, ?_⟩
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he,
      smul_smul, hc, one_smul]

theorem onFirst_smul (c : ℂ) (M : Matrix Bool Bool ℂ) : onFirst (c • M) = c • onFirst M := by
  ext s t
  simp [onFirst, mul_assoc]

theorem onSecond_smul (c : ℂ) (M : Matrix Bool Bool ℂ) : onSecond (c • M) = c • onSecond M := by
  ext s t
  simp only [onSecond, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private theorem inv_sqrt_two : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2 = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have h0 : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    intro h'
    rw [h', zero_mul] at h
    norm_num at h
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, h]
  norm_num

set_option maxHeartbeats 4000000 in
theorem cliffordMat_cnot : CliffordMat (cnot) := by
  refine ⟨by pauli_ext, ?_⟩
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, true), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (true, true), true, by pauli_ext⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, true), true, by pauli_ext⟩

set_option maxHeartbeats 4000000 in
theorem cliffordMat_swap : CliffordMat (swapM) := by
  refine ⟨by pauli_ext, ?_⟩
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, true), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (true, true), false, by pauli_ext⟩

set_option maxHeartbeats 4000000 in
theorem cliffordMat_s1 : CliffordMat (onFirst phaseS) := by
  refine ⟨by pauli_ext, ?_⟩
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, false), true, by pauli_ext⟩
  · exact ⟨(true, true), (false, true), true, by pauli_ext⟩
  · exact ⟨(true, true), (true, false), true, by pauli_ext⟩
  · exact ⟨(true, true), (true, true), true, by pauli_ext⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, true), false, by pauli_ext⟩

set_option maxHeartbeats 4000000 in
theorem cliffordMat_s2 : CliffordMat (onSecond phaseS) := by
  refine ⟨by pauli_ext, ?_⟩
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, false), (true, true), true, by pauli_ext⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(false, true), (true, true), true, by pauli_ext⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, false), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, false), (true, true), true, by pauli_ext⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, false), false, by pauli_ext⟩
  · exact ⟨(true, true), (false, true), false, by pauli_ext⟩
  · exact ⟨(true, true), (true, true), true, by pauli_ext⟩
  · exact ⟨(true, true), (true, false), false, by pauli_ext⟩

set_option maxHeartbeats 4000000 in
private theorem had2_h1 : ∀ p q : Bool × Bool, ∃ p' q' : Bool × Bool, ∃ e : Bool,
    (onFirst had2)ᴴ * pauli2 p q * (onFirst had2) = (2 : ℂ) • (sgn e • pauli2 p' q') := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext2⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext2⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext2⟩
  · exact ⟨(false, false), (true, true), false, by pauli_ext2⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext2⟩
  · exact ⟨(true, false), (false, true), false, by pauli_ext2⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext2⟩
  · exact ⟨(true, false), (true, true), false, by pauli_ext2⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext2⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext2⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext2⟩
  · exact ⟨(false, true), (true, true), false, by pauli_ext2⟩
  · exact ⟨(true, true), (false, false), true, by pauli_ext2⟩
  · exact ⟨(true, true), (false, true), true, by pauli_ext2⟩
  · exact ⟨(true, true), (true, false), true, by pauli_ext2⟩
  · exact ⟨(true, true), (true, true), true, by pauli_ext2⟩

set_option maxHeartbeats 4000000 in
private theorem had2_h2 : ∀ p q : Bool × Bool, ∃ p' q' : Bool × Bool, ∃ e : Bool,
    (onSecond had2)ᴴ * pauli2 p q * (onSecond had2) = (2 : ℂ) • (sgn e • pauli2 p' q') := by
  rintro ⟨_ | _, _ | _⟩ ⟨_ | _, _ | _⟩
  · exact ⟨(false, false), (false, false), false, by pauli_ext2⟩
  · exact ⟨(false, false), (true, false), false, by pauli_ext2⟩
  · exact ⟨(false, false), (false, true), false, by pauli_ext2⟩
  · exact ⟨(false, false), (true, true), true, by pauli_ext2⟩
  · exact ⟨(false, true), (false, false), false, by pauli_ext2⟩
  · exact ⟨(false, true), (true, false), false, by pauli_ext2⟩
  · exact ⟨(false, true), (false, true), false, by pauli_ext2⟩
  · exact ⟨(false, true), (true, true), true, by pauli_ext2⟩
  · exact ⟨(true, false), (false, false), false, by pauli_ext2⟩
  · exact ⟨(true, false), (true, false), false, by pauli_ext2⟩
  · exact ⟨(true, false), (false, true), false, by pauli_ext2⟩
  · exact ⟨(true, false), (true, true), true, by pauli_ext2⟩
  · exact ⟨(true, true), (false, false), false, by pauli_ext2⟩
  · exact ⟨(true, true), (true, false), false, by pauli_ext2⟩
  · exact ⟨(true, true), (false, true), false, by pauli_ext2⟩
  · exact ⟨(true, true), (true, true), true, by pauli_ext2⟩

theorem cliffordMat_h1 : CliffordMat (onFirst hadamard) := by
  rw [hadamard, onFirst_smul]
  exact cliffordMat_of_scaled inv_sqrt_two (by pauli_ext2) had2_h1

theorem cliffordMat_h2 : CliffordMat (onSecond hadamard) := by
  rw [hadamard, onSecond_smul]
  exact cliffordMat_of_scaled inv_sqrt_two (by pauli_ext2) had2_h2

theorem cliffordMat_of_mem_closure {G : Matrix Pair Pair ℂ}
    (hG : G ∈ Submonoid.closure generators) : CliffordMat G := by
  induction hG using Submonoid.closure_induction with
  | mem x hx =>
    simp only [generators, Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [cliffordMat_cnot, cliffordMat_swap, cliffordMat_h1, cliffordMat_h2, cliffordMat_s1,
      cliffordMat_s2]
  | one => exact cliffordMat_one
  | mul x y _ _ hx hy => exact hx.mul hy

/-- A gate on two distinct sites whose matrix is a unit phase times a product of
the generators is a Clifford gate in the sense of `Valid`. -/
theorem _root_.A43.Circuit.Gate.clifford_of_closure {W : Type} [Fintype W] [DecidableEq W]
    (g : Gate W) (huv : g.u ≠ g.v) {c : ℂ} (hc : star c * c = 1) {G : Matrix Pair Pair ℂ}
    (hG : G ∈ Submonoid.closure generators) (hmat : g.mat = c • G) : g.clifford :=
  ⟨huv, hmat ▸ (cliffordMat_of_mem_closure hG).smul hc⟩

end A43.Clifford
