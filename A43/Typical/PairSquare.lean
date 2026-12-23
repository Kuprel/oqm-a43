import A43.Typical.PairForm

/-!
# The second moment of a score

The square of the score of a random unit vector has mean at most `(2k)!` times the square of the
benchmark. The test is first compressed to the symmetric subspace. The square of its score is
then a score on `2k` copies.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical
open Finset Matrix MeasureTheory
open scoped ComplexOrder Kronecker
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Compression to the symmetric subspace -/

/-- The projector on the symmetric subspace of `k` copies. -/
def symP (n : Type) [Fintype n] [DecidableEq n] (k : ℕ) : Matrix (Fin k → n) (Fin k → n) ℂ :=
  Matrix.of fun K I => (k.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), if K = I ∘ σ then 1 else 0

theorem comp_perm_eq {k : ℕ} (I J : Fin k → n) (σ : Equiv.Perm (Fin k)) :
    J = I ∘ σ ↔ I = J ∘ ⇑(σ⁻¹) := by
  constructor
  · rintro rfl; funext a; simp
  · rintro rfl; funext a; simp

theorem symP_mulVec (k : ℕ) (x : n → ℂ) : symP n k *ᵥ kvec k x = kvec k x := by
  funext K
  have h : ∀ σ : Equiv.Perm (Fin k),
      ∑ I : Fin k → n, (if K = I ∘ σ then (1 : ℂ) else 0) * kvec k x I = kvec k x K := by
    intro σ
    simp only [comp_perm_eq _ K, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
    exact Equiv.prod_comp (σ⁻¹) fun a => x (K a)
  simp only [mulVec, dotProduct, symP, Matrix.of_apply, mul_assoc, sum_mul]
  rw [← mul_sum, sum_comm, sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast k.factorial_ne_zero

theorem symP_mul_conjTranspose (k : ℕ) : symP n k * (symP n k)ᴴ = symP n k := by
  ext K L
  have h : ∀ σ : Equiv.Perm (Fin k), ∑ π : Equiv.Perm (Fin k), ∑ I : Fin k → n,
      (if K = I ∘ π then (1 : ℂ) else 0) * (if L = I ∘ σ then 1 else 0) =
      ∑ ρ : Equiv.Perm (Fin k), if K = L ∘ ρ then 1 else 0 := by
    intro σ
    rw [← Equiv.sum_comp (Equiv.mulLeft σ)]
    refine sum_congr rfl fun ρ _ => ?_
    simp only [comp_perm_eq _ L, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, if_true]
    refine if_congr ?_ rfl rfl
    have : (L ∘ ⇑(σ⁻¹)) ∘ ⇑(Equiv.mulLeft σ ρ) = L ∘ ρ := by funext a; simp
    rw [this]
  simp only [mul_apply, conjTranspose_apply, symP, Matrix.of_apply, star_mul', star_sum,
    apply_ite (star : ℂ → ℂ), star_one, star_zero, star_inv₀, star_natCast]
  have h2 : ∀ I : Fin k → n,
      ((k.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), if K = I ∘ σ then 1 else 0) *
        ((k.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin k), if L = I ∘ σ then 1 else 0) =
      (k.factorial : ℂ)⁻¹ * ((k.factorial : ℂ)⁻¹ * ∑ σ : Equiv.Perm (Fin k),
        ∑ π : Equiv.Perm (Fin k),
          (if K = I ∘ π then (1 : ℂ) else 0) * (if L = I ∘ σ then 1 else 0)) := by
    intro I
    rw [sum_comm, ← sum_mul_sum]
    ring
  rw [sum_congr rfl fun I _ => h2 I, ← mul_sum, ← mul_sum, sum_comm,
    sum_congr rfl fun σ _ => (sum_comm.trans (h σ)), sum_const, card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc (k.factorial : ℂ)⁻¹ (k.factorial : ℂ),
    inv_mul_cancel₀, one_mul]
  exact_mod_cast k.factorial_ne_zero

/-- The compression of a test to the symmetric subspace. -/
def symOp {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) : Matrix (Fin k → n) (Fin k → n) ℂ :=
  (symP n k)ᴴ * O * symP n k

theorem symOp_posSemidef {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    (symOp O).PosSemidef := hO.conjTranspose_mul_mul_same _

theorem score_symOp {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (x : n → ℂ) :
    score (symOp O) x = score O x := by
  rw [score, score, symOp, ← mulVec_mulVec, symP_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← star_mulVec, symP_mulVec]

theorem trace_symOp {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    (symOp O).trace.re = symTr O := by
  have h : (symOp O).trace = (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), ∑ I, O I (I ∘ π) := by
    rw [symOp, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc, symP_mul_conjTranspose,
      trace, sum_comm, mul_sum]
    refine sum_congr rfl fun I _ => ?_
    simp only [diag_apply, mul_apply, symP, Matrix.of_apply]
    simp only [mul_left_comm _ (k.factorial : ℂ)⁻¹, ← mul_sum]
    congr 1
    simp only [mul_sum]
    rw [sum_comm]
    simp
  rw [h, symTr, ← Complex.re_sum]
  have hc : (k.factorial : ℂ)⁻¹ = (((k.factorial : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hc, Complex.re_ofReal_mul]

/-! ### Permutations do not increase a positive trace -/

theorem two_re_le {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ} (hM : M.PosSemidef)
    (i j : N) : 2 * (M i j).re ≤ (M i i).re + (M j j).re := by
  have h := (Complex.le_def.1 (hM.dotProduct_mulVec_nonneg (Pi.single i 1 - Pi.single j 1))).1
  have hs : (M j i).re = (M i j).re := by
    rw [← hM.isHermitian.apply i j]; simp
  simp [mulVec_sub, sub_dotProduct, dotProduct_sub] at h
  linarith

theorem perm_trace_le {N : Type} [Fintype N] [DecidableEq N] {M : Matrix N N ℂ}
    (hM : M.PosSemidef) (e : N ≃ N) : (∑ i, M i (e i)).re ≤ M.trace.re := by
  have h : 2 * (∑ i, M i (e i)).re ≤ ∑ i, ((M i i).re + (M (e i) (e i)).re) := by
    rw [Complex.re_sum, mul_sum]
    exact sum_le_sum fun i _ => two_re_le hM i (e i)
  rw [sum_add_distrib, Equiv.sum_comp e fun i => (M i i).re] at h
  have ht : M.trace.re = ∑ i, (M i i).re := by rw [trace, Complex.re_sum]; rfl
  linarith

theorem symTr_le_trace {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    symTr O ≤ O.trace.re := by
  have h : ∑ π : Equiv.Perm (Fin k), (∑ I, O I (I ∘ π)).re ≤ k.factorial * O.trace.re := by
    calc _ ≤ ∑ _π : Equiv.Perm (Fin k), O.trace.re :=
          sum_le_sum fun π _ => perm_trace_le hO (π⁻¹.arrowCongr (Equiv.refl n))
      _ = _ := by rw [sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [symTr]
  have hk : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [inv_mul_le_iff₀ hk]
  exact h

theorem symTr_nonneg {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    0 ≤ symTr O := by
  rw [← trace_symOp]
  exact (Complex.le_def.1 (symOp_posSemidef hO).trace_nonneg).1

/-- A positive test has a nonnegative benchmark. -/
theorem bench_nonneg {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    0 ≤ bench O := div_nonneg (symTr_nonneg hO) (Nat.cast_nonneg _)

/-! ### The square of a score -/

/-- Two copies of a test, as a test on `2k` copies. -/
def twice {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    Matrix (Fin (k + k) → n) (Fin (k + k) → n) ℂ :=
  (O ⊗ₖ O).submatrix (Fin.appendEquiv k k).symm (Fin.appendEquiv k k).symm

theorem twice_posSemidef {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) :
    (twice O).PosSemidef := (hO.kronecker hO).submatrix _

theorem trace_twice {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) :
    (twice O).trace = O.trace * O.trace := by
  rw [← trace_kronecker, trace, trace, ← Equiv.sum_comp (Fin.appendEquiv k k)]
  simp [twice]

theorem kvec_append {k : ℕ} (x : n → ℂ) (p : (Fin k → n) × (Fin k → n)) :
    kvec (k + k) x (Fin.appendEquiv k k p) = kvec k x p.1 * kvec k x p.2 := by
  rw [kvec, Fin.prod_univ_add]
  congr 1
  · exact prod_congr rfl fun a _ => congrArg x (Fin.append_left p.1 p.2 a)
  · exact prod_congr rfl fun a _ => congrArg x (Fin.append_right p.1 p.2 a)

theorem score_twice {k : ℕ} {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef)
    (x : n → ℂ) : score (twice O) x = score O x ^ 2 := by
  have h : star (kvec (k + k) x) ⬝ᵥ (twice O *ᵥ kvec (k + k) x) =
      (star (kvec k x) ⬝ᵥ (O *ᵥ kvec k x)) * (star (kvec k x) ⬝ᵥ (O *ᵥ kvec k x)) := by
    simp only [dotProduct, mulVec]
    rw [← Equiv.sum_comp (Fin.appendEquiv k k), Fintype.sum_prod_type, sum_mul_sum]
    refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
    rw [← Equiv.sum_comp (Fin.appendEquiv k k), Fintype.sum_prod_type, mul_mul_mul_comm,
      sum_mul_sum]
    simp only [Pi.star_apply, kvec_append, star_mul']
    congr 1
    refine sum_congr rfl fun K _ => sum_congr rfl fun L _ => ?_
    simp only [twice, submatrix_apply, Equiv.symm_apply_apply, kroneckerMap_apply]
    ring
  have hr : (star (kvec k x) ⬝ᵥ (O *ᵥ kvec k x)).im = 0 :=
    (Complex.le_def.1 (hO.dotProduct_mulVec_nonneg (kvec k x))).2.symm
  rw [score, h, Complex.mul_re, hr, score]
  ring

/-! ### Dimensions of symmetric subspaces -/

theorem dsym_pos {D : ℕ} (hD : 0 < D) (k : ℕ) : 0 < dsym D k :=
  Nat.choose_pos (by omega)

theorem dsym_sq_le (D k : ℕ) : dsym D k ^ 2 ≤ (2 * k).factorial * dsym D (k + k) := by
  have h1 : k.factorial * dsym D k = D.ascFactorial k :=
    (Nat.ascFactorial_eq_factorial_mul_choose' D k).symm
  have h2 : (2 * k).factorial * dsym D (k + k) = D.ascFactorial (k + k) := by
    rw [two_mul]; exact (Nat.ascFactorial_eq_factorial_mul_choose' D (k + k)).symm
  rw [h2, ← Nat.ascFactorial_mul_ascFactorial, sq]
  have h3 : dsym D k ≤ D.ascFactorial k := by
    rw [← h1]; exact Nat.le_mul_of_pos_left _ k.factorial_pos
  exact Nat.mul_le_mul h3 (h3.trans (Nat.ascFactorial_le k (by omega)))

/-- The second moment of a score is at most `(2k)!` times the square of the benchmark. -/
theorem integral_score_sq_le {k : ℕ} (hD : 0 < Fintype.card n)
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {ψ : n → ℂ} (hψ : Normed ψ) :
    ∫ V, score O (rot V ψ) ^ 2 ∂haarU n ≤ (2 * k).factorial * bench O ^ 2 := by
  have hS := symOp_posSemidef hO
  have h1 : ∀ V : UG n, score O (rot V ψ) ^ 2 = score (twice (symOp O)) (rot V ψ) := by
    intro V; rw [score_twice hS, score_symOp]
  simp only [h1]
  rw [integral_score _ hψ, bench, bench]
  have h2 : symTr (twice (symOp O)) ≤ symTr O ^ 2 := by
    refine (symTr_le_trace (twice_posSemidef hS)).trans_eq ?_
    have him : (symOp O).trace.im = 0 := (Complex.le_def.1 hS.trace_nonneg).2.symm
    rw [trace_twice, Complex.mul_re, him, trace_symOp]
    ring
  have hd1 : (0 : ℝ) < dsym (Fintype.card n) k := by exact_mod_cast dsym_pos hD k
  have hd2 : (0 : ℝ) < dsym (Fintype.card n) (k + k) := by exact_mod_cast dsym_pos hD (k + k)
  have h3 : (dsym (Fintype.card n) k : ℝ) ^ 2 ≤
      (2 * k).factorial * dsym (Fintype.card n) (k + k) := by
    exact_mod_cast dsym_sq_le (Fintype.card n) k
  calc symTr (twice (symOp O)) / dsym (Fintype.card n) (k + k)
      ≤ symTr O ^ 2 / dsym (Fintype.card n) (k + k) := by gcongr
    _ ≤ (2 * k).factorial * (symTr O / dsym (Fintype.card n) k) ^ 2 := by
      rw [div_pow, mul_div_assoc', div_le_div_iff₀ hd2 (by positivity)]
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg (symTr O))]

end A43.Typical
