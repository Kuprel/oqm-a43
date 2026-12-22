import A43.Clifford.Symplectic
import A43.CircuitMass

/-!
# Discrete Pauli means

A wave has discrete Pauli means when every normalized Pauli expectation is
0 or ±1. This holds for the computational input, survives two-qubit gates
that normalize the Pauli group, and survives projections onto Pauli
eigenspaces, in particular computational measurements. No stabilizer
tableau is needed: if a mean is ±1 the wave is an eigenvector.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Unnormalized Pauli expectation. -/
def expect (a : Label W) (ψ : Wave W) : ℂ := star ψ ⬝ᵥ (pauli a *ᵥ ψ)

/-- Squared norm, as a complex number. -/
def norm2 (ψ : Wave W) : ℂ := star ψ ⬝ᵥ ψ

/-- Every Pauli expectation is 0 or plus or minus the squared norm. -/
def Discrete (ψ : Wave W) : Prop :=
  ∀ a, expect a ψ = 0 ∨ expect a ψ = norm2 ψ ∨ expect a ψ = -norm2 ψ

/-- Labels whose string fixes the wave up to sign. -/
def stab (ψ : Wave W) : Finset (Label W) :=
  Finset.univ.filter fun a => expect a ψ = norm2 ψ ∨ expect a ψ = -norm2 ψ

/-- Two-qubit Paulis on the ordered pair of bits `(u, v)` used by `Gate.act`. -/
def pauli2 (p q : Bool × Bool) : Matrix Pair Pair ℂ :=
  Matrix.of fun s t => sigma p s.1 t.1 * sigma q s.2 t.2

/-- A unitary two-qubit matrix normalizing the Pauli group up to sign.
Every two-qubit Clifford gate, with any global phase, qualifies. -/
def CliffordMat (G : Matrix Pair Pair ℂ) : Prop :=
  Gᴴ * G = 1 ∧ ∀ p q : Bool × Bool, ∃ p' q' : Bool × Bool, ∃ e : Bool,
    Gᴴ * pauli2 p q * G = sgn e • pauli2 p' q'

def _root_.A43.Circuit.Gate.clifford (g : Gate W) : Prop := g.u ≠ g.v ∧ CliffordMat g.mat

/-- Keep the amplitudes agreeing with `x` on `B`. -/
def proj (B : Finset W) (x : Word W) (ψ : Wave W) : Wave W :=
  fun s => if ∀ v ∈ B, s v = x v then ψ s else 0

/-- Projection onto the `sgn e` eigenspace of a Pauli string, `(1 + sgn e P)/2`. -/
def pproj (a : Label W) (e : Bool) (ψ : Wave W) : Wave W :=
  (1 / 2 : ℂ) • (ψ + sgn e • (pauli a *ᵥ ψ))

/-- The wave vanishes on strings disagreeing with `y` somewhere in `H`. -/
def Frozen (ψ : Wave W) (H : Finset W) (y : Word W) : Prop :=
  ∀ s, (∃ v ∈ H, s v ≠ y v) → ψ s = 0

/-- The squared norm is the real number `∑ ‖ψ s‖²`. -/
private theorem norm2_eq_ofReal (ψ : Wave W) : norm2 ψ = ((∑ s, ‖ψ s‖ ^ 2 : ℝ) : ℂ) := by
  unfold norm2
  rw [dotProduct]
  push_cast
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.star_apply, Complex.star_def, Complex.conj_mul']

theorem norm2_re (ψ : Wave W) : (norm2 ψ).re = ∑ s, ‖ψ s‖ ^ 2 := by
  rw [norm2_eq_ofReal, Complex.ofReal_re]

theorem norm2_im (ψ : Wave W) : (norm2 ψ).im = 0 := by
  rw [norm2_eq_ofReal, Complex.ofReal_im]

theorem norm2_eq_zero {ψ : Wave W} : norm2 ψ = 0 ↔ ψ = 0 := by
  constructor
  · intro h
    rw [norm2_eq_ofReal, Complex.ofReal_eq_zero,
      Finset.sum_eq_zero_iff_of_nonneg (fun s _ => by positivity)] at h
    funext s
    have := h s (Finset.mem_univ s)
    simpa using this
  · rintro rfl
    simp [norm2]

/-- The sesquilinear form moves a matrix to the other side as its adjoint. -/
private theorem star_mulVec_dot (M : Matrix (Word W) (Word W) ℂ) (x y : Wave W) :
    star (M *ᵥ x) ⬝ᵥ y = star x ⬝ᵥ (Mᴴ *ᵥ y) := by
  rw [star_mulVec, ← dotProduct_mulVec]

private theorem sgn_star_eq (e : Bool) : star (sgn e) = sgn e := by
  cases e <;> simp [sgn]

private theorem sgn_mul_sgn_self (e : Bool) : sgn e * sgn e = 1 := by
  cases e <;> simp [sgn]

/-- Pauli expectations are real: each string is Hermitian. -/
private theorem star_expect_eq (a : Label W) (ψ : Wave W) : star (expect a ψ) = expect a ψ := by
  unfold expect
  rw [← star_dotProduct_star, star_star, star_mulVec, ← dotProduct_mulVec, pauli_conjTranspose]

theorem expect_im (a : Label W) (ψ : Wave W) : (expect a ψ).im = 0 := by
  rw [← Complex.conj_eq_iff_im, ← Complex.star_def]
  exact star_expect_eq a ψ

theorem expect_zero (ψ : Wave W) : expect 0 ψ = norm2 ψ := by
  simp [expect, norm2, pauli_zero]

/-- A mean of modulus one forces an eigenvector. -/
theorem eigen_of_expect {a : Label W} {ψ : Wave W} {e : Bool}
    (h : expect a ψ = sgn e * norm2 ψ) : pauli a *ᵥ ψ = sgn e • ψ := by
  rw [← sub_eq_zero, ← norm2_eq_zero]
  have h1 : star (pauli a *ᵥ ψ) ⬝ᵥ (pauli a *ᵥ ψ) = norm2 ψ := by
    rw [star_mulVec_dot, mulVec_mulVec, pauli_conjTranspose, pauli_mul_self, one_mulVec]
    rfl
  have h2 : star (pauli a *ᵥ ψ) ⬝ᵥ ψ = expect a ψ := by
    rw [star_mulVec_dot, pauli_conjTranspose]
    rfl
  have h3 : star ψ ⬝ᵥ (pauli a *ᵥ ψ) = expect a ψ := rfl
  have h4 : star ψ ⬝ᵥ ψ = norm2 ψ := rfl
  unfold norm2
  simp only [star_sub, star_smul, sgn_star_eq, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, h1, h2, h3, h4, smul_eq_mul, h]
  linear_combination (-norm2 ψ) * sgn_mul_sgn_self e

theorem discrete_vacuum : Discrete (vacuum : Wave W) := by
  intro a
  have hN : norm2 (vacuum : Wave W) = 1 := by
    simp [norm2, vacuum, dotProduct]
  have hE : expect a (vacuum : Wave W) = pauli a (fun _ => false) (fun _ => false) := by
    simp [expect, vacuum, dotProduct, mulVec]
  rw [hN, hE]
  simp only [pauli, Matrix.of_apply, sigma]
  by_cases hx : ∀ w, a.1 w = false
  · right; left
    apply Finset.prod_eq_one
    intro w _
    simp [hx w, sgn]
  · left
    obtain ⟨w, hw⟩ := not_forall.mp hx
    have hw' : a.1 w = true := by simpa using hw
    apply Finset.prod_eq_zero (Finset.mem_univ w)
    simp [hw']

theorem norm2_act {g : Gate W} (hg : g.clifford) (ψ : Wave W) :
    norm2 (g.act ψ) = norm2 ψ := by
  rw [norm2_eq_ofReal, norm2_eq_ofReal]
  have := g.mass_act hg.1 hg.2.1 ψ
  simp only [mass] at this
  rw [this]

/-- Sum over all words, split into the bits off a pair of sites and the bits on it. -/
private theorem sum_pairWord_split {u v : W} (huv : u ≠ v) (F : Word W → ℂ) :
    ∑ s, F s = ∑ r : {w : W // w ≠ u ∧ w ≠ v} → Bool, ∑ x : Pair, F (pairWord u v r x) := by
  rw [← Equiv.sum_comp (pairEquiv u v huv) F, Fintype.sum_prod_type]
  rfl

/-- A Pauli string factors as a string off the pair times a two-qubit string on it. -/
private theorem pauli_pairWord_factor (a : Label W) {u v : W} (huv : u ≠ v)
    (r r' : {w : W // w ≠ u ∧ w ≠ v} → Bool) (x y : Pair) :
    pauli a (pairWord u v r x) (pairWord u v r' y) =
      (∏ w : {w : W // w ≠ u ∧ w ≠ v}, sigma (a.1 w, a.2 w) (r w) (r' w)) *
        pauli2 (a.1 u, a.2 u) (a.1 v, a.2 v) x y := by
  simp only [pauli, pauli2, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
    ← Finset.mul_prod_erase (Finset.univ.erase u) _
      (Finset.mem_erase.mpr ⟨huv.symm, Finset.mem_univ v⟩),
    Finset.prod_subtype ((Finset.univ.erase u).erase v) (p := fun w => w ≠ u ∧ w ≠ v)
      (fun w => by simp [and_comm])]
  have hu : ∀ (r : {w : W // w ≠ u ∧ w ≠ v} → Bool) (x : Pair), pairWord u v r x u = x.1 := by
    intro r x; simp [pairWord]
  have hv : ∀ (r : {w : W // w ≠ u ∧ w ≠ v} → Bool) (x : Pair), pairWord u v r x v = x.2 := by
    intro r x; simp [pairWord, huv.symm]
  have hw : ∀ (r : {w : W // w ≠ u ∧ w ≠ v} → Bool) (x : Pair) (w : {w : W // w ≠ u ∧ w ≠ v}),
      pairWord u v r x w = r w := by
    intro r x w; simp [pairWord, w.2.1, w.2.2]
  simp only [hu, hv, hw]
  ring

/-- An expectation, written through the fibers over the bits off a pair of sites. -/
private theorem expect_pairWord (a : Label W) {u v : W} (huv : u ≠ v) (ψ : Wave W) :
    expect a ψ = ∑ r : {w : W // w ≠ u ∧ w ≠ v} → Bool, ∑ r' : {w : W // w ≠ u ∧ w ≠ v} → Bool,
      (∏ w : {w : W // w ≠ u ∧ w ≠ v}, sigma (a.1 w, a.2 w) (r w) (r' w)) *
        (star (fun b => ψ (pairWord u v r b)) ⬝ᵥ
          (pauli2 (a.1 u, a.2 u) (a.1 v, a.2 v) *ᵥ fun b => ψ (pairWord u v r' b))) := by
  simp only [expect, dotProduct, mulVec, Pi.star_apply]
  simp_rw [sum_pairWord_split huv]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp_rw [pauli_pairWord_factor a huv, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r' _ => ?_
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun y _ => ?_
  ring

theorem Discrete.act {ψ : Wave W} (h : Discrete ψ) {g : Gate W} (hg : g.clifford) :
    Discrete (g.act ψ) := by
  obtain ⟨huv, hU, hC⟩ := hg
  intro a
  obtain ⟨p', q', e, hpq⟩ := hC (a.1 g.u, a.2 g.u) (a.1 g.v, a.2 g.v)
  set a' : Label W := (fun w => if w = g.u then p'.1 else if w = g.v then q'.1 else a.1 w,
    fun w => if w = g.u then p'.2 else if w = g.v then q'.2 else a.2 w) with ha'
  have hact : ∀ r, (fun b => g.act ψ (pairWord g.u g.v r b)) =
      g.mat *ᵥ fun b => ψ (pairWord g.u g.v r b) := by
    intro r; funext b; exact g.act_pair huv ψ r b
  have hp : (a'.1 g.u, a'.2 g.u) = p' := by simp [ha']
  have hq : (a'.1 g.v, a'.2 g.v) = q' := by simp [ha', huv.symm]
  have key : expect a (g.act ψ) = sgn e * expect a' ψ := by
    rw [expect_pairWord a huv, expect_pairWord a' huv, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r' _ => ?_
    have hQ : (∏ w : {w : W // w ≠ g.u ∧ w ≠ g.v}, sigma (a.1 w, a.2 w) (r w) (r' w)) =
        ∏ w : {w : W // w ≠ g.u ∧ w ≠ g.v}, sigma (a'.1 w, a'.2 w) (r w) (r' w) := by
      refine Finset.prod_congr rfl fun w _ => ?_
      simp [ha', w.2.1, w.2.2]
    rw [hact, hact, hQ, hp, hq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      hpq, smul_mulVec, dotProduct_smul, smul_eq_mul]
    ring
  have hN : norm2 (g.act ψ) = norm2 ψ := norm2_act ⟨huv, hU, hC⟩ ψ
  rw [key, hN]
  rcases h a' with h0 | h1 | h2
  · left; rw [h0, mul_zero]
  · rw [h1]; cases e <;> simp [sgn]
  · rw [h2]; cases e <;> simp [sgn]

theorem Discrete.run {ψ : Wave W} (h : Discrete ψ) {gs : List (Gate W)}
    (hg : ∀ g ∈ gs, g.clifford) : Discrete (run gs ψ) := by
  induction gs generalizing ψ with
  | nil => exact h
  | cons g gs ih =>
    exact ih (h.act (hg g List.mem_cons_self)) (fun k hk => hg k (List.mem_cons_of_mem _ hk))

theorem norm2_run {gs : List (Gate W)} (hg : ∀ g ∈ gs, g.clifford) (ψ : Wave W) :
    norm2 (run gs ψ) = norm2 ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    exact (ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) _).trans
      (norm2_act (hg g List.mem_cons_self) ψ)

/-- Expectations after a projection: zero for anticommuting labels, and an average
of two expectations for commuting ones. -/
private theorem expect_pproj_formula (a b : Label W) (e : Bool) (ψ : Wave W) :
    expect b (pproj a e ψ) = (1 / 4 : ℂ) * (1 + sgn (omega a b)) *
      (expect b ψ + sgn e * (star ψ ⬝ᵥ ((pauli b * pauli a) *ᵥ ψ))) := by
  have hc := pauli_comm a b
  have hs := sgn_mul_sgn_self e
  have T2 : star ψ ⬝ᵥ (pauli b *ᵥ (pauli a *ᵥ ψ)) = star ψ ⬝ᵥ ((pauli b * pauli a) *ᵥ ψ) := by
    rw [mulVec_mulVec]
  have T3 : star (pauli a *ᵥ ψ) ⬝ᵥ (pauli b *ᵥ ψ) =
      sgn (omega a b) * (star ψ ⬝ᵥ ((pauli b * pauli a) *ᵥ ψ)) := by
    rw [star_mulVec_dot, pauli_conjTranspose, mulVec_mulVec, hc, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have T4 : star (pauli a *ᵥ ψ) ⬝ᵥ (pauli b *ᵥ (pauli a *ᵥ ψ)) =
      sgn (omega a b) * (star ψ ⬝ᵥ (pauli b *ᵥ ψ)) := by
    rw [star_mulVec_dot, pauli_conjTranspose, mulVec_mulVec, mulVec_mulVec, hc, smul_mul_assoc,
      Matrix.mul_assoc, pauli_mul_self, Matrix.mul_one, smul_mulVec, dotProduct_smul,
      smul_eq_mul]
  have h2 : star (1 / 2 : ℂ) = 1 / 2 := by simp
  unfold pproj expect
  simp only [star_smul, star_add, mulVec_smul, mulVec_add, smul_dotProduct, dotProduct_smul,
    add_dotProduct, dotProduct_add, sgn_star_eq, smul_eq_mul, T2, T3, T4, h2]
  linear_combination (1 / 4 * sgn (omega a b) * (star ψ ⬝ᵥ (pauli b *ᵥ ψ))) * hs

private theorem expect_smul_eq (a : Label W) (c : ℂ) (ψ : Wave W) :
    expect a (c • ψ) = (star c * c) * expect a ψ := by
  simp only [expect, star_smul, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem norm2_smul_eq (c : ℂ) (ψ : Wave W) : norm2 (c • ψ) = (star c * c) * norm2 ψ := by
  simp only [norm2, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  ring

private theorem discrete_smul_aux {ψ : Wave W} (h : Discrete ψ) (c : ℂ) : Discrete (c • ψ) := by
  intro a
  rw [expect_smul_eq, norm2_smul_eq]
  rcases h a with h0 | h1 | h2
  · left; rw [h0, mul_zero]
  · right; left; rw [h1]
  · right; right; rw [h2, mul_neg]

private theorem tri_mul_left {x N : ℂ} (c : ℂ) (h : x = 0 ∨ x = N ∨ x = -N) :
    c * x = 0 ∨ c * x = c * N ∨ c * x = -(c * N) := by
  rcases h with h | h | h <;> simp [h]

private theorem tri_sgn_mul {x N : ℂ} (e : Bool) (h : x = 0 ∨ x = N ∨ x = -N) :
    sgn e * x = 0 ∨ sgn e * x = N ∨ sgn e * x = -N := by
  cases e <;> rcases h with h | h | h <;> simp [sgn, h]

private theorem pproj_eq_of_eigen {a : Label W} {ψ : Wave W} {f : Bool}
    (hP : pauli a *ᵥ ψ = sgn f • ψ) (e : Bool) :
    pproj a e ψ = ((1 / 2 : ℂ) * (1 + sgn e * sgn f)) • ψ := by
  unfold pproj
  rw [hP]
  funext s
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

private theorem discrete_pproj_aux {ψ : Wave W} (h : Discrete ψ) (a : Label W) (e : Bool) :
    Discrete (pproj a e ψ) := by
  rcases h a with h0 | h1 | h1
  · have homega0 : omega a 0 = false := by rw [omega_comm]; exact omega_zero_left a
    have hN : norm2 (pproj a e ψ) = (1 / 2 : ℂ) * norm2 ψ := by
      rw [← expect_zero, expect_pproj_formula, homega0, expect_zero, pauli_zero, Matrix.one_mul]
      change 1 / 4 * (1 + sgn false) * (norm2 ψ + sgn e * expect a ψ) = _
      rw [h0, show sgn false = 1 from rfl]
      ring
    intro b
    rw [expect_pproj_formula, hN]
    cases hω : omega a b
    · have hBA : pauli b * pauli a = pauli a * pauli b := by
        have := pauli_comm a b
        rw [hω, show sgn false = 1 from rfl, one_smul] at this
        exact this.symm
      rw [show sgn false = 1 from rfl]
      rcases h b with hb | hb | hb
      · obtain ⟨e', he'⟩ := pauli_mul_of_commute hω
        rw [hBA, he', smul_mulVec, dotProduct_smul, smul_eq_mul, hb]
        have := tri_mul_left (1 / 2 : ℂ) (tri_sgn_mul e (tri_sgn_mul e' (h (a + b))))
        have key : (1 / 4 : ℂ) * (1 + 1) *
            (0 + sgn e * (sgn e' * (star ψ ⬝ᵥ (pauli (a + b) *ᵥ ψ)))) =
            1 / 2 * (sgn e * (sgn e' * expect (a + b) ψ)) := by
          unfold expect; ring
        rw [key]
        exact this
      · have hB : pauli b *ᵥ ψ = sgn false • ψ :=
          eigen_of_expect (by rw [hb, show sgn false = 1 from rfl, one_mul])
        have hT : star ψ ⬝ᵥ ((pauli b * pauli a) *ᵥ ψ) = 0 := by
          rw [hBA, ← mulVec_mulVec, hB, mulVec_smul, dotProduct_smul, smul_eq_mul]
          change sgn false * expect a ψ = 0
          rw [h0, mul_zero]
        rw [hT, hb]
        right; left; ring
      · have hB : pauli b *ᵥ ψ = sgn true • ψ :=
          eigen_of_expect (by rw [hb, show sgn true = -1 from rfl]; ring)
        have hT : star ψ ⬝ᵥ ((pauli b * pauli a) *ᵥ ψ) = 0 := by
          rw [hBA, ← mulVec_mulVec, hB, mulVec_smul, dotProduct_smul, smul_eq_mul]
          change sgn true * expect a ψ = 0
          rw [h0, mul_zero]
        rw [hT, hb]
        right; right; ring
    · left
      rw [show sgn true = -1 from rfl]
      ring
  · have hP : pauli a *ᵥ ψ = sgn false • ψ :=
      eigen_of_expect (by rw [h1, show sgn false = 1 from rfl, one_mul])
    rw [pproj_eq_of_eigen hP]
    exact discrete_smul_aux h _
  · have hP : pauli a *ᵥ ψ = sgn true • ψ :=
      eigen_of_expect (by rw [h1, show sgn true = -1 from rfl]; ring)
    rw [pproj_eq_of_eigen hP]
    exact discrete_smul_aux h _

theorem Discrete.pproj {ψ : Wave W} (h : Discrete ψ) (a : Label W) (e : Bool) :
    Discrete (pproj a e ψ) :=
  discrete_pproj_aux h a e

private theorem proj_proj_aux (B B' : Finset W) (x : Word W) (ψ : Wave W) :
    proj B x (proj B' x ψ) = proj (B ∪ B') x ψ := by
  funext s
  simp only [proj, Finset.mem_union]
  by_cases h1 : ∀ v ∈ B, s v = x v <;> by_cases h2 : ∀ v ∈ B', s v = x v
  · rw [if_pos h1, if_pos h2, if_pos]; rintro v (hv | hv); exacts [h1 v hv, h2 v hv]
  · rw [if_pos h1, if_neg h2, if_neg]; intro h; exact h2 fun v hv => h v (Or.inr hv)
  · rw [if_neg h1, if_neg]; intro h; exact h1 fun v hv => h v (Or.inl hv)
  · rw [if_neg h1, if_neg]; intro h; exact h1 fun v hv => h v (Or.inl hv)

/-- The Z string at one site acts diagonally by the sign of that bit. -/
private theorem pauliZ_mulVec_apply (w : W) (ψ : Wave W) (s : Word W) :
    (pauli ((0, fun v => decide (v = w)) : Label W) *ᵥ ψ) s = sgn (s w) * ψ s := by
  simp only [mulVec, dotProduct, pauli, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · congr 1
    rw [Finset.prod_eq_single w]
    · simp [sigma, sgn]
    · intro v _ hv
      simp [sigma, hv, sgn]
    · simp
  · intro t _ ht
    obtain ⟨v, hv⟩ : ∃ v, s v ≠ t v := by
      by_contra hc
      push Not at hc
      exact ht (funext hc).symm
    rw [Finset.prod_eq_zero (Finset.mem_univ v)]
    · simp
    · simp [sigma, hv]
  · simp

/-- A computational measurement at one site is a Pauli projection. -/
private theorem proj_singleton_eq_pproj (w : W) (x : Word W) (ψ : Wave W) :
    proj {w} x ψ = pproj ((0, fun v => decide (v = w)) : Label W) (x w) ψ := by
  funext s
  simp only [pproj, proj, Pi.smul_apply, Pi.add_apply, pauliZ_mulVec_apply, Finset.mem_singleton,
    forall_eq, smul_eq_mul]
  cases h1 : s w <;> cases h2 : x w <;> simp [sgn] <;> ring

theorem Discrete.proj {ψ : Wave W} (h : Discrete ψ) (B : Finset W) (x : Word W) :
    Discrete (proj B x ψ) := by
  induction B using Finset.induction_on with
  | empty =>
    have : Clifford.proj ∅ x ψ = ψ := by funext s; simp [Clifford.proj]
    rw [this]; exact h
  | insert w B _ ih =>
    rw [Finset.insert_eq, ← proj_proj_aux, proj_singleton_eq_pproj]
    exact discrete_pproj_aux ih _ _

theorem Discrete.smul {ψ : Wave W} (h : Discrete ψ) (c : ℂ) : Discrete (c • ψ) :=
  discrete_smul_aux h c

private theorem mem_stab_iff {ψ : Wave W} {a : Label W} :
    a ∈ stab ψ ↔ expect a ψ = norm2 ψ ∨ expect a ψ = -norm2 ψ := by
  simp [stab]

/-- For a nonzero wave with discrete means, the stabilizing labels form a subgroup. -/
theorem stab_isSub {ψ : Wave W} (h : Discrete ψ) (h0 : ψ ≠ 0) : IsSub (stab ψ) := by
  have hN : norm2 ψ ≠ 0 := fun h' => h0 (norm2_eq_zero.mp h')
  have hsign : ∀ a, a ∈ stab ψ ↔ ∃ e, expect a ψ = sgn e * norm2 ψ := by
    intro a
    rw [mem_stab_iff]
    constructor
    · rintro (h1 | h1)
      · exact ⟨false, by simp [sgn, h1]⟩
      · exact ⟨true, by simp [sgn, h1]⟩
    · rintro ⟨e, he⟩
      cases e
      · left; simpa [sgn] using he
      · right; simpa [sgn] using he
  refine ⟨?_, ?_⟩
  · rw [mem_stab_iff, expect_zero]; left; rfl
  · intro a ha b hb
    obtain ⟨ea, hea⟩ := (hsign a).mp ha
    obtain ⟨eb, heb⟩ := (hsign b).mp hb
    have hPa := eigen_of_expect hea
    have hPb := eigen_of_expect heb
    obtain ⟨c, -, hc⟩ := pauli_mul a b
    have key : c * expect (a + b) ψ = sgn ea * sgn eb * norm2 ψ := by
      have : (c • pauli (a + b)) *ᵥ ψ = sgn ea • sgn eb • ψ := by
        rw [← hc, ← mulVec_mulVec, hPb, mulVec_smul, hPa, smul_comm]
      calc c * expect (a + b) ψ = star ψ ⬝ᵥ ((c • pauli (a + b)) *ᵥ ψ) := by
            rw [smul_mulVec, dotProduct_smul]; rfl
        _ = _ := by
            rw [this, dotProduct_smul, dotProduct_smul]
            simp only [smul_eq_mul, norm2]; ring
    rw [mem_stab_iff]
    rcases h (a + b) with h1 | h1 | h1
    · exfalso
      rw [h1, mul_zero] at key
      have hs : sgn ea * sgn eb ≠ 0 := by cases ea <;> cases eb <;> simp [sgn]
      exact (mul_ne_zero hs hN) key.symm
    · left; exact h1
    · right; exact h1

theorem proj_proj (B B' : Finset W) (x : Word W) (ψ : Wave W) :
    proj B x (proj B' x ψ) = proj (B ∪ B') x ψ :=
  proj_proj_aux B B' x ψ

/-- A gate avoiding the projected sites commutes with the projection. -/
theorem proj_act {B : Finset W} {g : Gate W} (hu : g.u ∉ B) (hv : g.v ∉ B)
    (x : Word W) (ψ : Wave W) : proj B x (g.act ψ) = g.act (proj B x ψ) := by
  funext s
  have key : ∀ z : Pair,
      (∀ w ∈ B, put (put s g.u z.1) g.v z.2 w = x w) ↔ (∀ w ∈ B, s w = x w) := by
    intro z
    refine forall₂_congr fun w hw => ?_
    have h1 : w ≠ g.u := fun h => hu (h ▸ hw)
    have h2 : w ≠ g.v := fun h => hv (h ▸ hw)
    simp [put, h1, h2]
  simp only [proj, Gate.act, key]
  split_ifs <;> simp

theorem proj_run {B : Finset W} {gs : List (Gate W)} (h : ∀ g ∈ gs, g.u ∉ B ∧ g.v ∉ B)
    (x : Word W) (ψ : Wave W) : proj B x (run gs ψ) = run gs (proj B x ψ) := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hu, hv⟩ := h g List.mem_cons_self
    change proj B x (Circuit.run gs (g.act ψ)) = Circuit.run gs (g.act (proj B x ψ))
    rw [ih (fun k hk => h k (List.mem_cons_of_mem _ hk)), proj_act hu hv]

theorem frozen_proj (B : Finset W) (x : Word W) (ψ : Wave W) : Frozen (proj B x ψ) B x := by
  intro s ⟨v, hv, hne⟩
  simp only [Clifford.proj]
  rw [if_neg]
  exact fun h => hne (h v hv)

theorem Frozen.mono {ψ : Wave W} {H H' : Finset W} {y : Word W} (h : Frozen ψ H y)
    (hH : H' ⊆ H) : Frozen ψ H' y := fun s ⟨v, hv, hne⟩ => h s ⟨v, hH hv, hne⟩

theorem Frozen.union {ψ : Wave W} {H H' : Finset W} {y : Word W} (h : Frozen ψ H y)
    (h' : Frozen ψ H' y) : Frozen ψ (H ∪ H') y := by
  intro s ⟨v, hv, hne⟩
  rcases Finset.mem_union.mp hv with hv | hv
  · exact h s ⟨v, hv, hne⟩
  · exact h' s ⟨v, hv, hne⟩

/-- Gates away from the frozen sites keep them frozen. -/
theorem Frozen.act {ψ : Wave W} {H : Finset W} {y : Word W} (h : Frozen ψ H y)
    {g : Gate W} (hu : g.u ∉ H) (hv : g.v ∉ H) : Frozen (g.act ψ) H y := by
  intro s ⟨w, hw, hne⟩
  simp only [Gate.act]
  apply Finset.sum_eq_zero
  intro z _
  have h1 : w ≠ g.u := fun h => hu (h ▸ hw)
  have h2 : w ≠ g.v := fun h => hv (h ▸ hw)
  rw [h _ ⟨w, hw, by simp [put, h1, h2, hne]⟩, mul_zero]

theorem Frozen.run {ψ : Wave W} {H : Finset W} {y : Word W} (h : Frozen ψ H y)
    {gs : List (Gate W)} (hg : ∀ g ∈ gs, g.u ∉ H ∧ g.v ∉ H) : Frozen (run gs ψ) H y := by
  induction gs generalizing ψ with
  | nil => exact h
  | cons g gs ih =>
    obtain ⟨hu, hv⟩ := hg g List.mem_cons_self
    exact ih (h.act hu hv) (fun k hk => hg k (List.mem_cons_of_mem _ hk))

theorem frozen_vacuum (H : Finset W) : Frozen (vacuum : Wave W) H (fun _ => false) := by
  intro s ⟨v, _, hne⟩
  simp only [vacuum]
  rw [if_neg]
  intro hs
  exact hne (congrFun hs v)

theorem vacuum_ne_zero : (vacuum : Wave W) ≠ 0 := by
  intro h
  have := congrFun h (fun _ => false)
  simp [vacuum] at this

end A43.Clifford
