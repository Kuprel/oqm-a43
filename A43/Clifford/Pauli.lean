import A43.Circuit
import Mathlib.Algebra.Ring.BooleanRing
import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Pauli strings on a register of qubits

A configuration of a register `W` is a map `W → Bool`. Mathlib makes `Bool`
a Boolean ring: addition is exclusive or and multiplication is conjunction.
A label records the X part and the Z part of a Pauli string. Its matrix is
the tensor product of the single-qubit matrices I, X, Z and Y = iXZ, so
every string is Hermitian and squares to the identity.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The X part and the Z part of a Pauli string. -/
abbrev Label (W : Type) := (W → Bool) × (W → Bool)

/-- Parity of the overlap of two bit strings. -/
def dot (u v : W → Bool) : Bool := ∑ w, u w * v w

/-- The symplectic form. It is `true` exactly when two strings anticommute. -/
def omega (a b : Label W) : Bool := dot a.1 b.2 + dot a.2 b.1

/-- The sign `(-1)^b`. -/
def sgn (b : Bool) : ℂ := if b then -1 else 1

/-- Single-qubit Paulis: `(x,z) = (0,0), (1,0), (0,1), (1,1)` give I, X, Z, Y. -/
def sigma (p : Bool × Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun i j => if i = j + p.1 then
    (if p.1 && p.2 then Complex.I else 1) * sgn (p.2 && j) else 0

/-- The Pauli string of a label, a tensor product over the sites. -/
def pauli (a : Label W) : Matrix (Word W) (Word W) ℂ :=
  Matrix.of fun s t => ∏ w, sigma (a.1 w, a.2 w) (s w) (t w)

/-- Labels whose X and Z parts vanish outside a region. -/
def supported (E : Finset W) : Finset (Label W) :=
  Finset.univ.filter fun a => ∀ w, w ∉ E → a.1 w = false ∧ a.2 w = false

theorem sgn_mul (a b : Bool) : sgn a * sgn b = sgn (a + b) := by
  show sgn a * sgn b = sgn (xor a b)
  cases a <;> cases b <;> simp [sgn]

private theorem dot_comm (u v : W → Bool) : dot u v = dot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

private theorem dot_add_left (u v x : W → Bool) : dot (u + v) x = dot u x + dot v x := by
  simp only [dot, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem omega_comm (a b : Label W) : omega a b = omega b a := by
  rw [omega, omega, dot_comm a.1, dot_comm a.2, add_comm]

theorem omega_self (a : Label W) : omega a a = false := by
  rw [omega, dot_comm a.2]
  exact BooleanRing.add_self _

theorem omega_add_left (a b c : Label W) : omega (a + b) c = omega a c + omega b c := by
  simp only [omega, Prod.fst_add, Prod.snd_add, dot_add_left]
  abel

theorem omega_add_right (a b c : Label W) : omega a (b + c) = omega a b + omega a c := by
  rw [omega_comm, omega_add_left, omega_comm b, omega_comm c]

theorem omega_zero_left (a : Label W) : omega 0 a = false := by
  simp [omega, dot]
  rfl

/-! ### Single-qubit facts -/

/-- The phase in the single-qubit multiplication table:
`sigma p * sigma q = phase p q • sigma (p + q)`. -/
private def phase (p q : Bool × Bool) : ℂ :=
  (if p.1 && p.2 then Complex.I else 1) * (if q.1 && q.2 then Complex.I else 1) *
    sgn (p.2 && q.1) * (if (p.1 ^^ q.1) && (p.2 ^^ q.2) then -Complex.I else 1)

private theorem sigma_conjTranspose (p : Bool × Bool) : (sigma p)ᴴ = sigma p := by
  obtain ⟨x, z⟩ := p
  ext i j
  cases x <;> cases z <;> cases i <;> cases j <;> simp [sigma, sgn, Bool.add_eq_xor]

private theorem sigma_mul_self (p : Bool × Bool) : sigma p * sigma p = 1 := by
  obtain ⟨x, z⟩ := p
  ext i j
  cases x <;> cases z <;> cases i <;> cases j <;>
    simp [sigma, sgn, Matrix.mul_apply, Bool.add_eq_xor]

private theorem sigma_zero : sigma (false, false) = 1 := by
  ext i j
  cases i <;> cases j <;> simp [sigma, sgn, Bool.add_eq_xor]

private theorem sigma_mul_sigma (p q : Bool × Bool) :
    sigma p * sigma q = phase p q • sigma (p + q) := by
  obtain ⟨x, z⟩ := p
  obtain ⟨x', z'⟩ := q
  ext i j
  cases x <;> cases z <;> cases x' <;> cases z' <;> cases i <;> cases j <;>
    simp [sigma, phase, sgn, Matrix.mul_apply, Bool.add_eq_xor]

private theorem phase_pow_four (p q : Bool × Bool) : phase p q ^ 4 = 1 := by
  have h : (-Complex.I) ^ 4 = 1 := by rw [neg_pow, Complex.I_pow_four]; norm_num
  obtain ⟨x, z⟩ := p
  obtain ⟨x', z'⟩ := q
  cases x <;> cases z <;> cases x' <;> cases z' <;> simp [phase, sgn, Complex.I_pow_four, h]

private theorem phase_self (p : Bool × Bool) : phase p p = 1 := by
  obtain ⟨x, z⟩ := p
  cases x <;> cases z <;> simp [phase, sgn]

private theorem phase_comm (p q : Bool × Bool) :
    phase p q = sgn (p.1 * q.2 + p.2 * q.1) * phase q p := by
  obtain ⟨x, z⟩ := p
  obtain ⟨x', z'⟩ := q
  cases x <;> cases z <;> cases x' <;> cases z' <;>
    simp [phase, sgn, Bool.add_eq_xor, Bool.mul_eq_and]

private theorem sigma_comm (p q : Bool × Bool) :
    sigma p * sigma q = sgn (p.1 * q.2 + p.2 * q.1) • (sigma q * sigma p) := by
  rw [sigma_mul_sigma, sigma_mul_sigma, add_comm q p, smul_smul, ← phase_comm]

private theorem trace_sigma (p : Bool × Bool) :
    (sigma p).trace = if p.1 = false ∧ p.2 = false then 2 else 0 := by
  obtain ⟨x, z⟩ := p
  cases x <;> cases z <;> simp [sigma, sgn, Matrix.trace, Bool.add_eq_xor]

private theorem sigma_complete (i j k l : Bool) :
    ∑ x : Bool, ∑ z : Bool, sigma (x, z) i j * sigma (x, z) k l =
      if i = l ∧ j = k then 2 else 0 := by
  cases i <;> cases j <;> cases k <;> cases l <;>
    simp [sigma, sgn, Bool.add_eq_xor] <;> norm_num

/-! ### Tensor products over the sites -/

/-- The tensor product of one single-qubit matrix per site. -/
private def tens (A : W → Matrix Bool Bool ℂ) : Matrix (Word W) (Word W) ℂ :=
  Matrix.of fun s t => ∏ w, A w (s w) (t w)

private theorem pauli_eq_tens (a : Label W) :
    pauli a = tens fun w => sigma (a.1 w, a.2 w) := rfl

private theorem tens_mul (A B : W → Matrix Bool Bool ℂ) :
    tens A * tens B = tens fun w => A w * B w := by
  ext s t
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

private theorem tens_smul (c : W → ℂ) (A : W → Matrix Bool Bool ℂ) :
    (tens fun w => c w • A w) = (∏ w, c w) • tens A := by
  ext s t
  simp [tens, Finset.prod_mul_distrib]

private theorem tens_one : (tens fun _ : W => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext s t
  simp only [tens, Matrix.of_apply, Matrix.one_apply]
  rw [Fintype.prod_boole]
  simp [funext_iff]

private theorem tens_conjTranspose (A : W → Matrix Bool Bool ℂ) :
    (tens A)ᴴ = tens fun w => (A w)ᴴ := by
  ext s t
  simp [tens, Matrix.conjTranspose_apply, star_prod]

private theorem trace_tens (A : W → Matrix Bool Bool ℂ) :
    (tens A).trace = ∏ w, (A w).trace := by
  simp only [Matrix.trace, tens, Matrix.diag_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]

private theorem prod_sgn (s : Finset W) (f : W → Bool) :
    ∏ w ∈ s, sgn (f w) = sgn (∑ w ∈ s, f w) := by
  induction s using Finset.induction_on with
  | empty => simp [sgn, Bool.zero_eq_false]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_mul]

/-! ### Pauli strings -/

theorem pauli_conjTranspose (a : Label W) : (pauli a)ᴴ = pauli a := by
  rw [pauli_eq_tens, tens_conjTranspose]
  simp only [sigma_conjTranspose]

theorem pauli_isHermitian (a : Label W) : (pauli a).IsHermitian := pauli_conjTranspose a

theorem pauli_mul_self (a : Label W) : pauli a * pauli a = 1 := by
  rw [pauli_eq_tens, tens_mul]
  simp only [sigma_mul_self]
  exact tens_one

theorem pauli_zero : pauli (0 : Label W) = 1 := by
  rw [pauli_eq_tens]
  exact (congrArg tens (funext fun _ => sigma_zero)).trans tens_one

/-- The product of two strings with its explicit phase. -/
private theorem pauli_mul_eq (a b : Label W) :
    pauli a * pauli b = (∏ w, phase (a.1 w, a.2 w) (b.1 w, b.2 w)) • pauli (a + b) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, pauli_eq_tens, ← tens_smul]
  congr 1
  funext w
  rw [sigma_mul_sigma]
  rfl

/-- Multiplication is closed up to a fourth root of unity. -/
theorem pauli_mul (a b : Label W) :
    ∃ c : ℂ, c ^ 4 = 1 ∧ pauli a * pauli b = c • pauli (a + b) :=
  ⟨_, by rw [← Finset.prod_pow]; exact Finset.prod_eq_one fun w _ => phase_pow_four _ _,
    pauli_mul_eq a b⟩

/-- Two strings commute or anticommute according to the symplectic form. -/
theorem pauli_comm (a b : Label W) :
    pauli a * pauli b = sgn (omega a b) • (pauli b * pauli a) := by
  rw [pauli_eq_tens, pauli_eq_tens, tens_mul, tens_mul]
  simp only [sigma_comm (a.1 _, a.2 _)]
  rw [tens_smul, prod_sgn]
  congr 2
  simp only [omega, dot, Finset.sum_add_distrib]

/-- The product of two commuting strings is a signed string. -/
theorem pauli_mul_of_commute {a b : Label W} (h : omega a b = false) :
    ∃ e : Bool, pauli a * pauli b = sgn e • pauli (a + b) := by
  obtain ⟨c, -, hc⟩ := pauli_mul a b
  have hcomm : pauli a * pauli b = pauli b * pauli a := by
    rw [pauli_comm, h]
    simp [sgn]
  have hsq : (pauli a * pauli b) * (pauli a * pauli b) = 1 := by
    calc (pauli a * pauli b) * (pauli a * pauli b)
        = pauli a * (pauli b * pauli a) * pauli b := by simp only [mul_assoc]
      _ = pauli a * (pauli a * pauli b) * pauli b := by rw [hcomm]
      _ = (pauli a * pauli a) * (pauli b * pauli b) := by simp only [mul_assoc]
      _ = 1 := by rw [pauli_mul_self, pauli_mul_self, one_mul]
  rw [hc, smul_mul_smul, pauli_mul_self] at hsq
  have hc2 : c * c = 1 := by
    have := congrFun (congrFun hsq (fun _ => false)) (fun _ => false)
    simpa using this
  rcases mul_self_eq_one_iff.mp hc2 with h1 | h1
  · exact ⟨false, by rw [hc, h1]; simp [sgn]⟩
  · exact ⟨true, by rw [hc, h1]; simp [sgn]⟩

private theorem label_eq_zero_iff (a : Label W) :
    a = 0 ↔ ∀ w, a.1 w = false ∧ a.2 w = false := by
  constructor
  · rintro rfl w
    exact ⟨rfl, rfl⟩
  · intro h
    ext w
    · exact (h w).1
    · exact (h w).2

theorem trace_pauli (a : Label W) :
    (pauli a).trace = if a = 0 then (2 : ℂ) ^ Fintype.card W else 0 := by
  rw [pauli_eq_tens, trace_tens]
  simp only [trace_sigma]
  rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
  simp only [label_eq_zero_iff]

private theorem label_add_self (a : Label W) : a + a = 0 :=
  Prod.ext (funext fun _ => BooleanRing.add_self _) (funext fun _ => BooleanRing.add_self _)

private theorem label_add_eq_zero_iff (a b : Label W) : a + b = 0 ↔ a = b := by
  constructor
  · intro h
    have h' := congrArg (· + b) h
    simp only [zero_add] at h'
    rw [← h', add_assoc, label_add_self, add_zero]
  · rintro rfl
    exact label_add_self a

theorem trace_pauli_mul (a b : Label W) :
    (pauli a * pauli b).trace = if a = b then (2 : ℂ) ^ Fintype.card W else 0 := by
  rw [pauli_mul_eq, Matrix.trace_smul, trace_pauli]
  by_cases h : a = b
  · subst h
    rw [if_pos (label_add_self a), if_pos rfl]
    simp only [phase_self, Finset.prod_const_one, one_smul]
  · rw [if_neg (by rwa [label_add_eq_zero_iff]), if_neg h, smul_zero]

/-- Completeness of the Pauli strings, entrywise. -/
private theorem pauli_complete (i j k l : Word W) :
    ∑ a : Label W, pauli a i j * pauli a k l =
      if i = l ∧ j = k then (2 : ℂ) ^ Fintype.card W else 0 := by
  have h1 : ∀ x : Word W, ∑ z : Word W,
      ∏ w, sigma (x w, z w) (i w) (j w) * sigma (x w, z w) (k w) (l w) =
        ∏ w, ∑ zb : Bool, sigma (x w, zb) (i w) (j w) * sigma (x w, zb) (k w) (l w) := by
    intro x
    rw [Fintype.prod_sum]
  have h2 : ∑ x : Word W,
      ∏ w, ∑ zb : Bool, sigma (x w, zb) (i w) (j w) * sigma (x w, zb) (k w) (l w) =
        ∏ w, ∑ xb : Bool, ∑ zb : Bool,
          sigma (xb, zb) (i w) (j w) * sigma (xb, zb) (k w) (l w) := by
    rw [Fintype.prod_sum]
  calc ∑ a : Label W, pauli a i j * pauli a k l
      = ∑ x : Word W, ∑ z : Word W,
          ∏ w, sigma (x w, z w) (i w) (j w) * sigma (x w, z w) (k w) (l w) := by
        rw [Fintype.sum_prod_type]
        simp only [pauli, Matrix.of_apply, Finset.prod_mul_distrib]
    _ = ∏ w, ∑ xb : Bool, ∑ zb : Bool,
          sigma (xb, zb) (i w) (j w) * sigma (xb, zb) (k w) (l w) := by
        simp only [h1, h2]
    _ = ∏ w, if i w = l w ∧ j w = k w then (2 : ℂ) else 0 := by
        simp only [sigma_complete]
    _ = if i = l ∧ j = k then (2 : ℂ) ^ Fintype.card W else 0 := by
        rw [Fintype.prod_ite_zero, Finset.prod_const, Finset.card_univ]
        simp only [funext_iff, forall_and]

/-- The strings form an orthogonal basis for the trace inner product. -/
theorem expand (M : Matrix (Word W) (Word W) ℂ) :
    M = ((2 : ℂ) ^ Fintype.card W)⁻¹ • ∑ a, (pauli a * M).trace • pauli a := by
  have key : ∑ a, (pauli a * M).trace • pauli a = ((2 : ℂ) ^ Fintype.card W) • M := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag_apply,
      Matrix.mul_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Label W)) (t := Finset.univ (α := Word W)),
      mul_right_comm (pauli _ _ _) (M _ _) (pauli _ _ _), ← Finset.sum_mul, pauli_complete]
    simp [ite_mul, ite_and, Finset.sum_ite_irrel]
  rw [key, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]

/-- Parseval's identity in the Pauli basis. -/
theorem parseval (M : Matrix (Word W) (Word W) ℂ) :
    (M * Mᴴ).trace =
      ((2 : ℂ) ^ Fintype.card W)⁻¹ * ∑ a, (pauli a * M).trace * star (pauli a * M).trace := by
  have h := congrArg Matrix.conjTranspose (expand M)
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum, pauli_conjTranspose] at h
  rw [h, Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  congr 1
  · simp [star_inv₀, star_pow]
  · refine Finset.sum_congr rfl fun a _ => ?_
    rw [Matrix.trace_mul_comm, mul_comm]

theorem mem_supported {E : Finset W} {a : Label W} :
    a ∈ supported E ↔ ∀ w, w ∉ E → a.1 w = false ∧ a.2 w = false := by
  simp [supported]

theorem zero_mem_supported (E : Finset W) : (0 : Label W) ∈ supported E := by
  rw [mem_supported]
  intro w _
  exact ⟨rfl, rfl⟩

theorem add_mem_supported {E : Finset W} {a b : Label W} (ha : a ∈ supported E)
    (hb : b ∈ supported E) : a + b ∈ supported E := by
  rw [mem_supported] at *
  intro w hw
  obtain ⟨h1, h2⟩ := ha w hw
  obtain ⟨h3, h4⟩ := hb w hw
  show a.1 w + b.1 w = false ∧ a.2 w + b.2 w = false
  rw [h1, h2, h3, h4]
  exact ⟨rfl, rfl⟩

theorem card_supported (E : Finset W) : (supported E).card = 4 ^ E.card := by
  set A : Finset (W → Bool) :=
    Fintype.piFinset fun w => if w ∈ E then Finset.univ else {false} with hAdef
  have hA : A.card = 2 ^ E.card := by
    rw [hAdef, Fintype.card_piFinset]
    simp only [apply_ite Finset.card, Finset.card_univ, Fintype.card_bool, Finset.card_singleton]
    rw [Fintype.prod_ite_mem, Finset.prod_const]
  have hS : supported E = A ×ˢ A := by
    ext ⟨x, z⟩
    simp only [supported, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, hAdef,
      Fintype.mem_piFinset]
    constructor
    · intro h
      refine ⟨fun w => ?_, fun w => ?_⟩ <;> by_cases hw : w ∈ E <;> simp [hw, h w]
    · rintro ⟨hx, hz⟩ w hw
      have h1 := hx w
      have h2 := hz w
      simp only [hw, if_false, Finset.mem_singleton] at h1 h2
      exact ⟨h1, h2⟩
  rw [hS, Finset.card_product, hA, ← mul_pow]
  norm_num

theorem supported_univ : supported (Finset.univ : Finset W) = Finset.univ := by
  simp [supported]

end A43.Clifford
