import A43.Typical.Variance
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Order.PiLex

/-!
# Tests on a subspace

A test on `k` copies of a `q`-dimensional subspace lifts to a test on `k` copies of the whole
space. The score of the lifted test is linear in the test. So `q^(2k)` rank-one tests control
all of them: polarization bounds every entry of the difference between the mean `k`-copy state
and its benchmark, and the entries bound the difference on the symmetric subspace.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory
open scoped ComplexOrder

variable {n : Type} [Fintype n] [DecidableEq n] {Ω : Type} [MeasurableSpace Ω]

section form
variable {q k : ℕ}

open scoped Classical in
/-- The vectors of the net: basis vectors `e_I`, and `(e_I + e_J)/√2` and `(e_I + i e_J)/√2` for
`I` before `J` in the lexicographic order. -/
def netVec (p : (Fin k → Fin q) × (Fin k → Fin q)) : (Fin k → Fin q) → ℂ :=
  if p.1 = p.2 then Pi.single p.1 1
  else if toLex p.1 < toLex p.2 then
    ((√2)⁻¹ : ℂ) • (Pi.single p.1 1 + Pi.single p.2 1)
  else ((√2)⁻¹ : ℂ) • (Pi.single p.2 1 + Complex.I • Pi.single p.1 1)

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The real part of `∑ w_I conj(w_J) D_IJ`. -/
private def qform (D : Matrix ι ι ℂ) (w : ι → ℂ) : ℝ := (∑ I, ∑ J, w I * star (w J) * D I J).re

private lemma qform_single (D : Matrix ι ι ℂ) (I : ι) : qform D (Pi.single I 1) = (D I I).re := by
  simp [qform, Pi.single_apply, apply_ite]

private lemma qform_pair (D : Matrix ι ι ℂ) (hD : ∀ I J, star (D I J) = D J I) (I J : ι) (c : ℂ) :
    qform D (((√2)⁻¹ : ℂ) • (Pi.single I 1 + c • Pi.single J 1)) =
      ((D I I).re + ‖c‖ ^ 2 * (D J J).re) / 2 + (star c * D I J).re := by
  have hs : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h1 : ∑ A, ∑ B, (((√2)⁻¹ : ℂ) • (Pi.single I 1 + c • Pi.single J 1) : ι → ℂ) A *
      star ((((√2)⁻¹ : ℂ) • (Pi.single I 1 + c • Pi.single J 1) : ι → ℂ) B) * D A B =
      1 / 2 * (D I I + star c * D I J + c * D J I + c * star c * D J J) := by
    have h2 : ∀ A B, (((√2)⁻¹ : ℂ) • (Pi.single I 1 + c • Pi.single J 1) : ι → ℂ) A *
      star ((((√2)⁻¹ : ℂ) • (Pi.single I 1 + c • Pi.single J 1) : ι → ℂ) B) * D A B =
      1 / 2 * ((if A = I then (if B = I then D A B else 0) else 0) +
        (if A = I then (if B = J then star c * D A B else 0) else 0) +
        (if A = J then (if B = I then c * D A B else 0) else 0) +
        (if A = J then (if B = J then c * star c * D A B else 0) else 0)) := by
      intro A B
      rw [← hs]
      simp only [Pi.smul_apply, Pi.add_apply, Pi.single_apply, smul_eq_mul, star_mul', star_add,
        apply_ite (star : ℂ → ℂ), star_one, star_zero]
      have : star (((√2 : ℝ) : ℂ)⁻¹) = ((√2 : ℝ) : ℂ)⁻¹ := by
        simp
      rw [this]
      split_ifs <;> ring
    simp only [h2, ← mul_sum, sum_add_distrib, sum_ite_eq', sum_ite_irrel, sum_const_zero, mem_univ,
      if_true]
  have h3 : (c * D J I).re = (star c * D I J).re := by
    rw [← hD I J, ← Complex.conj_re (star c * D I J)]
    simp
  have h4 : c * star c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
    simpa using Complex.mul_conj' c
  rw [qform, h1, h4, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl, Complex.re_ofReal_mul]
  simp only [Complex.add_re, Complex.re_ofReal_mul, h3]
  ring

/-- Polarization: a Hermitian form that is small on the net has small entries. -/
private lemma entry_le {D : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ}
    (hD : ∀ I J, star (D I J) = D J I)
    {c : ℝ} (h : ∀ p, |qform D (netVec p)| ≤ c) (I J : Fin k → Fin q) : ‖D I J‖ ≤ 4 * c := by
  have hd : ∀ I, |(D I I).re| ≤ c := fun I => by
    simpa [netVec, qform_single] using h (I, I)
  have key : ∀ I J : Fin k → Fin q, toLex I < toLex J → ‖D I J‖ ≤ 4 * c := by
    intro I J hIJ
    have hne : I ≠ J := fun e => lt_irrefl _ (e ▸ hIJ)
    have h1 := h (I, J)
    have h2 := h (J, I)
    have e1 : netVec (I, J) = ((√2)⁻¹ : ℂ) • (Pi.single I 1 + (1 : ℂ) • Pi.single J 1) := by
      simp [netVec, hne, hIJ]
    have e2 : netVec (J, I) = ((√2)⁻¹ : ℂ) • (Pi.single I 1 + Complex.I • Pi.single J 1) := by
      have hn : ¬ toLex J < toLex I := fun h' => lt_asymm hIJ h'
      simp only [netVec, if_neg hne.symm, if_neg hn]
    rw [e1, qform_pair D hD] at h1
    rw [e2, qform_pair D hD] at h2
    have a := hd I
    have b := hd J
    have r : |(D I J).re| ≤ 2 * c := by
      simp only [norm_one, star_one, one_mul, one_pow] at h1
      rw [abs_le] at *
      constructor <;> linarith [h1.1, h1.2, a.1, a.2, b.1, b.2]
    have i : |(D I J).im| ≤ 2 * c := by
      simp only [Complex.norm_I, one_pow, one_mul] at h2
      have : (star Complex.I * D I J).re = (D I J).im := by simp
      rw [this] at h2
      rw [abs_le] at *
      constructor <;> linarith [h2.1, h2.2, a.1, a.2, b.1, b.2]
    linarith [Complex.norm_le_abs_re_add_abs_im (D I J)]
  rcases lt_trichotomy (toLex I) (toLex J) with hl | he | hl
  · exact key I J hl
  · obtain rfl : I = J := toLex.injective he
    have hr : (D I I).im = 0 := by
      have := congrArg Complex.im (hD I I)
      simp at this
      linarith
    have := Complex.norm_le_abs_re_add_abs_im (D I I)
    rw [hr, abs_zero, add_zero] at this
    linarith [hd I, abs_nonneg (D I I).re]
  · rw [← hD J I, norm_star]
    exact key J I hl

/-- A form with entries at most `c` is at most `c` times the dimension on unit vectors. -/
private lemma qform_le {D : Matrix ι ι ℂ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ I J, ‖D I J‖ ≤ c)
    (z : ι → ℂ) :
    |qform D z| ≤ c * Fintype.card ι * ∑ I, ‖z I‖ ^ 2 := by
  calc |qform D z| ≤ ‖∑ I, ∑ J, z I * star (z J) * D I J‖ := Complex.abs_re_le_norm _
    _ ≤ ∑ I, ∑ J, ‖z I‖ * ‖z J‖ * c := by
        refine norm_sum_le_of_le _ fun I _ => norm_sum_le_of_le _ fun J _ => ?_
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_left (h I J) (by positivity)
    _ = c * (∑ I, ‖z I‖) ^ 2 := by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun I _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun J _ => by ring
    _ ≤ c * (Fintype.card ι * ∑ I, ‖z I‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (by simpa using
          (sq_sum_le_card_mul_sum_sq (s := (univ : Finset ι)) (f := fun I => ‖z I‖))) hc
    _ = _ := by ring

private lemma qform_one (w : ι → ℂ) : qform 1 w = ∑ I, ‖w I‖ ^ 2 := by
  simp only [qform, one_apply, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
  rw [Complex.re_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma netVec_norm (p : (Fin k → Fin q) × (Fin k → Fin q)) : ∑ I, ‖netVec p I‖ ^ 2 = 1 := by
  have h1 : ∀ I J, star ((1 : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) I J) =
      (1 : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) J I := fun I J => by
    simp only [one_apply, apply_ite (star : ℂ → ℂ), star_one, star_zero, eq_comm]
  rw [← qform_one]
  unfold netVec
  split_ifs with h h'
  · simp [qform_single]
  · have := qform_pair 1 h1 p.1 p.2 1
    rw [one_smul] at this
    rw [this]
    simp [one_apply_ne h]
  · rw [qform_pair 1 h1]
    simp [one_apply_ne (Ne.symm h)]

end form
section lift
variable {q k : ℕ}

/-- The test on `k` copies of the whole space given by a test on `k` copies of the subspace
spanned by the columns of `S`. -/
def lift {q k : ℕ} (S : Matrix n (Fin q) ℂ) (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    Matrix (Fin k → n) (Fin k → n) ℂ :=
  let K : Matrix (Fin k → n) (Fin k → Fin q) ℂ := Matrix.of fun I a => ∏ c, S (I c) (a c)
  K * O * Kᴴ

/-- The tensor power of `S`. -/
private def kmat (k : ℕ) (S : Matrix n (Fin q) ℂ) : Matrix (Fin k → n) (Fin k → Fin q) ℂ :=
  Matrix.of fun I a => ∏ c, S (I c) (a c)

private lemma lift_eq (S : Matrix n (Fin q) ℂ) (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    lift S O = kmat k S * O * (kmat k S)ᴴ := rfl

/-- Lifting keeps a test positive. -/
theorem lift_posSemidef (S : Matrix n (Fin q) ℂ) {O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ}
    (hO : O.PosSemidef) : (lift S O).PosSemidef := by
  rw [lift_eq]
  exact hO.mul_mul_conjTranspose_same _

private lemma sum_prod_pi {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (f : α → β → ℂ) : ∑ I : α → β, ∏ c, f c (I c) = ∏ c, ∑ i, f c i := by
  rw [prod_univ_sum, Fintype.piFinset_univ]

private lemma kmat_isom {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) :
    (kmat k S)ᴴ * kmat k S = 1 := by
  ext a b
  have h : ∀ c, ∑ i, star (S i (a c)) * S i (b c) = if a c = b c then 1 else 0 := fun c => by
    have := congrFun (congrFun hS (a c)) (b c)
    simpa [mul_apply, one_apply] using this
  simp only [mul_apply, conjTranspose_apply, kmat, of_apply, star_prod, ← prod_mul_distrib]
  rw [sum_prod_pi fun c i => star (S i (a c)) * S i (b c)]
  simp only [h, one_apply, funext_iff]
  exact Finset.prod_ite_zero.trans (by simp)

/-- The score of a lifted test is the score of the test on the compressed vector. -/
theorem score_lift (S : Matrix n (Fin q) ℂ) (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ)
    (x : n → ℂ) : score (lift S O) x = score O (Sᴴ *ᵥ x) := by
  have h : (kmat k S)ᴴ *ᵥ kvec k x = kvec k (Sᴴ *ᵥ x) := by
    ext a
    simp only [mulVec, dotProduct, conjTranspose_apply, kmat, of_apply, star_prod, kvec,
      ← prod_mul_distrib]
    exact sum_prod_pi fun c i => star (S i (a c)) * x i
  rw [score, score, lift_eq, ← h, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    star_mulVec, conjTranspose_conjTranspose]

/-- The trace on the symmetric subspace is unchanged by lifting. -/
theorem symTr_lift {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1)
    (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) : symTr (lift S O) = symTr O := by
  have h : ∀ π : Equiv.Perm (Fin k), ∑ I, lift S O I (I ∘ π) = ∑ a, O a (a ∘ π) := by
    intro π
    have h1 : ∀ I, lift S O I (I ∘ π) =
        (kmat k S * O.submatrix id (· ∘ π) * (kmat k S)ᴴ) I I := by
      intro I
      rw [lift_eq, mul_apply, mul_apply]
      refine Fintype.sum_equiv (Equiv.arrowCongr π (Equiv.refl _)) _ _ fun b => ?_
      congr 1
      · simp only [mul_apply, submatrix_apply, id]
        refine sum_congr rfl fun a _ => ?_
        congr 2
        ext c
        simp [Equiv.arrowCongr]
      · simp only [conjTranspose_apply, kmat, of_apply]
        congr 1
        exact Fintype.prod_equiv π _ _ fun c => by simp [Equiv.arrowCongr]
    calc ∑ I, lift S O I (I ∘ π)
        = (kmat k S * O.submatrix id (· ∘ π) * (kmat k S)ᴴ).trace := sum_congr rfl fun I _ => h1 I
      _ = (O.submatrix id (· ∘ π)).trace := by
          rw [trace_mul_comm, ← Matrix.mul_assoc, kmat_isom hS, Matrix.one_mul]
      _ = _ := rfl
  simp only [symTr, h]

/-- The benchmark of a lifted test. -/
theorem bench_lift {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1)
    (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    bench (lift S O) = (dsym (Fintype.card n) k : ℝ)⁻¹ * symTr O := by
  rw [bench, symTr_lift hS, div_eq_inv_mul]

end lift

section sym
variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The average of a tensor over permutations of its indices. -/
private def symv (z : (Fin k → ι) → ℂ) : (Fin k → ι) → ℂ := fun I =>
  (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), z (I ∘ π)

private lemma fact_ne : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast k.factorial_ne_zero

private lemma symv_of_inv {z : (Fin k → ι) → ℂ}
    (h : ∀ I (π : Equiv.Perm (Fin k)), z (I ∘ π) = z I) :
    symv z = z := by
  ext I
  simp only [symv, h, sum_const, card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ fact_ne, one_mul]

private lemma symv_perm (z : (Fin k → ι) → ℂ) (I : Fin k → ι) (σ : Equiv.Perm (Fin k)) :
    symv z (I ∘ σ) = symv z I := by
  simp only [symv]
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun π => rfl

private lemma symv_symv (z : (Fin k → ι) → ℂ) : symv (symv z) = symv z :=
  symv_of_inv fun I π => symv_perm z I π

private lemma symv_kvec (y : ι → ℂ) : symv (kvec k y) = kvec k y :=
  symv_of_inv fun _ π => Fintype.prod_equiv π _ _ fun _ => rfl

private lemma symv_adj (a b : (Fin k → ι) → ℂ) :
    ∑ I, a I * star (symv b I) = ∑ I, symv a I * star (b I) := by
  have h1 : ∀ I, a I * star (symv b I) =
      (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), a I * star (b (I ∘ π)) := fun I => by
    simp only [symv, star_mul', star_sum, mul_sum, star_inv₀, star_natCast]
    exact sum_congr rfl fun π _ => by ring
  have h2 : ∀ I, symv a I * star (b I) =
      (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), a (I ∘ π) * star (b I) := fun I => by
    simp only [symv, mul_assoc, sum_mul]
  rw [sum_congr rfl fun I _ => h1 I, sum_congr rfl fun I _ => h2 I, ← mul_sum, ← mul_sum]
  congr 1
  rw [sum_comm]
  refine Eq.trans ?_ sum_comm
  refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
  refine Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun I => ?_
  congr 2
  ext c
  simp [Equiv.arrowCongr]

private lemma symTr_vec (z : (Fin k → ι) → ℂ) :
    symTr (vecMulVec z (star z)) = (∑ I, z I * star (symv z I)).re := by
  have h1 : ∀ I, z I * star (symv z I) =
      (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), z I * star (z (I ∘ π)) := fun I => by
    simp only [symv, star_mul', star_sum, mul_sum, star_inv₀, star_natCast]
    exact sum_congr rfl fun π _ => by ring
  rw [sum_congr rfl fun I _ => h1 I, ← mul_sum, sum_comm,
    show (k.factorial : ℂ)⁻¹ = ((k.factorial : ℝ)⁻¹ : ℝ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.re_sum]
  rfl

private lemma re_sum_star (z : (Fin k → ι) → ℂ) :
    (∑ I, z I * star (z I)).re = ∑ I, ‖z I‖ ^ 2 := by
  rw [Complex.re_sum]
  refine sum_congr rfl fun I _ => ?_
  rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma symTr_vec_eq (z : (Fin k → ι) → ℂ) :
    symTr (vecMulVec z (star z)) = ∑ I, ‖symv z I‖ ^ 2 := by
  rw [symTr_vec, ← symv_symv z, symv_adj, re_sum_star, symv_symv]

private lemma symTr_symv (z : (Fin k → ι) → ℂ) :
    symTr (vecMulVec (symv z) (star (symv z))) = symTr (vecMulVec z (star z)) := by
  rw [symTr_vec_eq, symTr_vec_eq, symv_symv]

private lemma symTr_vec_le (z : (Fin k → ι) → ℂ) :
    symTr (vecMulVec z (star z)) ≤ ∑ I, ‖z I‖ ^ 2 := by
  have h : ∀ π : Equiv.Perm (Fin k), (∑ I, vecMulVec z (star z) I (I ∘ π)).re ≤ ∑ I, ‖z I‖ ^ 2 := by
    intro π
    have h2 : ∑ I : Fin k → ι, ‖z (I ∘ π)‖ ^ 2 = ∑ I, ‖z I‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.arrowCongr π.symm (Equiv.refl _)) _ _ fun I => by
        congr 2
    calc _ ≤ ∑ I, (‖z I‖ ^ 2 + ‖z (I ∘ π)‖ ^ 2) / 2 := by
          rw [Complex.re_sum]
          refine sum_le_sum fun I _ => ?_
          refine (Complex.re_le_norm _).trans ?_
          rw [vecMulVec_apply, norm_mul, Pi.star_apply, norm_star]
          linarith [two_mul_le_add_sq ‖z I‖ ‖z (I ∘ π)‖]
      _ = _ := by rw [← sum_div, sum_add_distrib, h2]; ring
  have hf : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  rw [symTr, inv_mul_le_iff₀ hf]
  refine (sum_le_sum fun π _ => h π).trans (le_of_eq ?_)
  simp [Fintype.card_perm]

private lemma score_vec (z : (Fin k → ι) → ℂ) (y : ι → ℂ) :
    score (vecMulVec z (star z)) y = ‖∑ I, kvec k y I * star (z I)‖ ^ 2 := by
  have h : star (kvec k y) ⬝ᵥ (vecMulVec z (star z) *ᵥ kvec k y) =
      star (∑ I, kvec k y I * star (z I)) * ∑ I, kvec k y I * star (z I) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, star_sum, sum_mul, mul_sum, Pi.star_apply,
      star_mul', star_star]
    rw [sum_comm]
    exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring
  rw [score, h, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma score_symv (z : (Fin k → ι) → ℂ) (y : ι → ℂ) :
    score (vecMulVec (symv z) (star (symv z))) y = score (vecMulVec z (star z)) y := by
  rw [score_vec, score_vec, symv_adj, symv_kvec]

end sym

section near
variable {q k : ℕ}

/-- A continuous function of the members of an ensemble is integrable. -/
private theorem integrable_comp_vec (E : Ensemble n Ω) {g : (n → ℂ) → ℂ} (hg : Continuous g) :
    Integrable (fun ω => g (E.vec ω)) E.law := by
  have hc : IsCompact (Metric.closedBall (0 : n → ℂ) 1) := isCompact_closedBall _ _
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hg.continuousOn
  refine Integrable.of_bound (hg.measurable.comp E.meas).aestronglyMeasurable C
    (.of_forall fun ω => hC _ ?_)
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : ∑ j, ‖E.vec ω j‖ ^ 2 = 1 := by
    have := congrArg Complex.re (E.unit ω)
    rw [dotProduct, Complex.re_sum, Complex.one_re] at this
    rw [← this]
    refine sum_congr rfl fun j _ => ?_
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have h1 : ‖E.vec ω i‖ ^ 2 ≤ 1 :=
    h ▸ single_le_sum (f := fun j => ‖E.vec ω j‖ ^ 2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact (sq_le_one_iff₀ (norm_nonneg _)).mp h1

/-- The mean state of `k` copies, compressed to the subspace. -/
private def meanMat (k : ℕ) (E : Ensemble n Ω) (S : Matrix n (Fin q) ℂ) (V : UG n) :
    Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ := Matrix.of fun I J =>
  ∫ ω, star (kvec k (Sᴴ *ᵥ rot V (E.vec ω)) I) * kvec k (Sᴴ *ᵥ rot V (E.vec ω)) J ∂E.law

/-- The projector on the symmetric subspace. -/
private def symMat (q k : ℕ) : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ := Matrix.of fun I J =>
  (k.factorial : ℂ)⁻¹ * ∑ π : Equiv.Perm (Fin k), if I ∘ π = J then 1 else 0

private lemma continuous_kvec_entry (S : Matrix n (Fin q) ℂ) (V : UG n) (I : Fin k → Fin q) :
    Continuous fun x : n → ℂ => kvec k (Sᴴ *ᵥ rot V x) I := by
  unfold kvec rot mulVec dotProduct
  fun_prop

private lemma score_eq_lin (E : Ensemble n Ω) (S : Matrix n (Fin q) ℂ) (V : UG n)
    (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    E.score (lift S O) V = (∑ I, ∑ J, O I J * meanMat k E S V I J).re := by
  have hi : ∀ I J : Fin k → Fin q, Integrable (fun ω => O I J *
      (star (kvec k (Sᴴ *ᵥ rot V (E.vec ω)) I) * kvec k (Sᴴ *ᵥ rot V (E.vec ω)) J)) E.law :=
    fun I J => (integrable_comp_vec E (g := fun x => star (kvec k (Sᴴ *ᵥ rot V x) I) *
      kvec k (Sᴴ *ᵥ rot V x) J) ((continuous_kvec_entry S V I).star.mul
        (continuous_kvec_entry S V J))).const_mul _
  have h1 : ∑ I, ∑ J, O I J * meanMat k E S V I J = ∫ ω, ∑ I, ∑ J, O I J *
      (star (kvec k (Sᴴ *ᵥ rot V (E.vec ω)) I) * kvec k (Sᴴ *ᵥ rot V (E.vec ω)) J) ∂E.law := by
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hi I J]
    refine sum_congr rfl fun I _ => ?_
    rw [integral_finsetSum _ fun J _ => hi I J]
    refine sum_congr rfl fun J _ => ?_
    rw [integral_const_mul]
    rfl
  have h2 := integral_re (𝕜 := ℂ) (integrable_finsetSum univ fun I _ =>
    integrable_finsetSum univ fun J _ => hi I J)
  rw [h1, Ensemble.score]
  refine Eq.trans (integral_congr_ae (.of_forall fun ω => ?_)) h2
  change score (lift S O) (rot V (E.vec ω)) = Complex.re _
  rw [score_lift, score]
  simp only [dotProduct, mulVec, mul_sum, Pi.star_apply]
  congr 1
  exact sum_congr rfl fun I _ => sum_congr rfl fun J _ => by ring

private lemma symTr_eq_lin (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    symTr O = (∑ I, ∑ J, O I J * symMat q k I J).re := by
  have h : ∑ I, ∑ J, O I J * symMat q k I J =
      ((k.factorial : ℝ)⁻¹ : ℝ) * ∑ π : Equiv.Perm (Fin k), ∑ I, O I (I ∘ π) := by
    rw [sum_comm (s := (univ : Finset (Equiv.Perm (Fin k)))), mul_sum]
    refine sum_congr rfl fun I _ => ?_
    simp only [symMat, of_apply, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun π _ => ?_
    simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, if_true]
    push_cast
    ring
  rw [h, Complex.re_ofReal_mul, Complex.re_sum, symTr]

/-- The difference between the mean state and its benchmark. -/
private def diffMat (k : ℕ) (E : Ensemble n Ω) (S : Matrix n (Fin q) ℂ) (V : UG n) :
    Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ :=
  meanMat k E S V - ((dsym (Fintype.card n) k : ℝ)⁻¹ : ℂ) • symMat q k

private lemma diff_eq_lin (E : Ensemble n Ω) {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) (V : UG n)
    (O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ) :
    E.score (lift S O) V - bench (lift S O) = (∑ I, ∑ J, O I J * diffMat k E S V I J).re := by
  have h : ∑ I, ∑ J, O I J * diffMat k E S V I J = ∑ I, ∑ J, O I J * meanMat k E S V I J -
      ((dsym (Fintype.card n) k : ℝ)⁻¹ : ℝ) * ∑ I, ∑ J, O I J * symMat q k I J := by
    simp only [mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => ?_
    simp only [diffMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [h, Complex.sub_re, Complex.re_ofReal_mul, ← score_eq_lin, ← symTr_eq_lin, bench_lift hS]

private lemma diffMat_herm (E : Ensemble n Ω) (S : Matrix n (Fin q) ℂ) (V : UG n)
    (I J : Fin k → Fin q) : star (diffMat k E S V I J) = diffMat k E S V J I := by
  have h1 : star (meanMat k E S V I J) = meanMat k E S V J I := by
    simp only [meanMat, of_apply, Complex.star_def, ← integral_conj]
    exact integral_congr_ae (.of_forall fun ω => by simp [mul_comm])
  have h2 : star (symMat q k I J) = symMat q k J I := by
    simp only [symMat, of_apply, star_mul', star_inv₀, star_natCast, star_sum,
      apply_ite (star : ℂ → ℂ), star_one, star_zero]
    congr 1
    refine Fintype.sum_equiv (Equiv.inv _) _ _ fun π => ?_
    refine if_congr ⟨?_, ?_⟩ rfl rfl
    · rintro rfl
      ext c
      simp
    · rintro rfl
      ext c
      simp
  simp only [diffMat, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, star_sub, star_mul', h1, h2]
  simp

/-- The matrix of a net vector, a rank-one projector. -/
def netMat (p : (Fin k → Fin q) × (Fin k → Fin q)) : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ :=
  vecMulVec (netVec p) (star (netVec p))

open scoped Classical in
/-- Finitely many rank-one tests on the subspace: the basis vectors and the polarized pairs. -/
def netTests {q k : ℕ} (S : Matrix n (Fin q) ℂ) : Finset (Matrix (Fin k → n) (Fin k → n) ℂ) :=
  univ.image fun p : (Fin k → Fin q) × (Fin k → Fin q) => lift S (netMat p)

theorem mem_netTests (S : Matrix n (Fin q) ℂ) (p : (Fin k → Fin q) × (Fin k → Fin q)) :
    lift S (netMat p) ∈ netTests S := by
  classical
  exact mem_image_of_mem _ (mem_univ p)

/-- The net tests are positive. -/
theorem netTests_posSemidef {q k : ℕ} (S : Matrix n (Fin q) ℂ)
    {O : Matrix (Fin k → n) (Fin k → n) ℂ}
    (h : O ∈ netTests S) : O.PosSemidef := by
  classical
  obtain ⟨p, -, rfl⟩ := mem_image.mp h
  exact lift_posSemidef S (posSemidef_vecMulVec_self_star _)

/-- There are at most `q^(2k)` net tests. -/
theorem card_netTests {q k : ℕ} (S : Matrix n (Fin q) ℂ) :
    (netTests (k := k) S).card ≤ (q ^ k) ^ 2 := by
  classical
  refine card_image_le.trans (le_of_eq ?_)
  simp [sq]

private lemma near_vec {E : Ensemble n Ω} {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) {V : UG n}
    {t : ℝ} (ht : 0 < t)
    (h : ∀ p, |E.score (lift S (netMat (k := k) p)) V - bench (lift S (netMat p))| ≤
      t / (4 * q ^ k) * bench (lift S (netMat p))) (z : (Fin k → Fin q) → ℂ) :
    |E.score (lift S (vecMulVec z (star z))) V - bench (lift S (vecMulVec z (star z)))| ≤
      t * bench (lift S (vecMulVec z (star z))) := by
  set μ : ℝ := (dsym (Fintype.card n) k : ℝ)⁻¹ with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hq : ∀ w : (Fin k → Fin q) → ℂ, E.score (lift S (vecMulVec w (star w))) V -
      bench (lift S (vecMulVec w (star w))) = qform (diffMat k E S V) w := fun w =>
    diff_eq_lin E hS V _
  have hc : ∀ p, |qform (diffMat k E S V) (netVec p)| ≤ t / (4 * q ^ k) * μ := by
    intro p
    rw [← hq]
    refine (h p).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
    rw [bench_lift hS]
    refine mul_le_of_le_one_right hμ0 ?_
    exact (symTr_vec_le _).trans (netVec_norm p).le
  have hb := qform_le (by positivity) (entry_le (diffMat_herm E S V) hc) (symv z)
  rw [← hq] at hb
  have hs : E.score (lift S (vecMulVec (symv z) (star (symv z)))) V =
      E.score (lift S (vecMulVec z (star z))) V := by
    simp only [Ensemble.score, score_lift, score_symv]
  have hs' : bench (lift S (vecMulVec (symv z) (star (symv z)))) =
      bench (lift S (vecMulVec z (star z))) := by
    rw [bench_lift hS, bench_lift hS, symTr_symv]
  rw [hs, hs', ← symTr_vec_eq] at hb
  refine hb.trans (le_of_eq ?_)
  rw [bench_lift hS, ← hμ]
  by_cases h0 : (q : ℝ) ^ k = 0
  · have he : IsEmpty (Fin k → Fin q) := by
      rw [← Fintype.card_eq_zero_iff]
      simpa using h0
    have : symTr (vecMulVec z (star z)) = 0 := by simp [symTr]
    rw [this, mul_zero, mul_zero, mul_zero]
  · have : (Fintype.card (Fin k → Fin q) : ℝ) = (q : ℝ) ^ k := by simp
    rw [this]
    field_simp

/-- If the net tests are within `t / (4 q^k)` of their benchmarks, every test on the subspace is
within `t` of its benchmark. -/
theorem near_lift {E : Ensemble n Ω} {S : Matrix n (Fin q) ℂ} (hS : Sᴴ * S = 1) {V : UG n}
    {t : ℝ} (ht : 0 < t)
    (h : ∀ p, |E.score (lift S (netMat (k := k) p)) V - bench (lift S (netMat p))| ≤
      t / (4 * q ^ k) * bench (lift S (netMat p)))
    {O : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ} (hO : O.PosSemidef) :
    |E.score (lift S O) V - bench (lift S O)| ≤ t * bench (lift S O) := by
  obtain ⟨m, v, rfl⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp hO
  have hl : ∀ D : Matrix (Fin k → Fin q) (Fin k → Fin q) ℂ,
      (∑ I, ∑ J, (∑ i, vecMulVec (v i) (star (v i))) I J * D I J).re =
        ∑ i, (∑ I, ∑ J, vecMulVec (v i) (star (v i)) I J * D I J).re := by
    intro D
    rw [← Complex.re_sum]
    congr 1
    simp only [Matrix.sum_apply, sum_mul]
    exact (sum_congr rfl fun I _ => sum_comm).trans sum_comm
  have hb : bench (lift S (∑ i, vecMulVec (v i) (star (v i)))) =
      ∑ i, bench (lift S (vecMulVec (v i) (star (v i)))) := by
    simp only [bench_lift hS, symTr_eq_lin, ← mul_sum, hl]
  rw [diff_eq_lin E hS, hl, hb, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← diff_eq_lin E hS]
  exact near_vec hS ht h (v i)

end near
end A43.Typical
