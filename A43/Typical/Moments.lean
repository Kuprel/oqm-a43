import A43.Typical.Group
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Moments of a uniformly random unit vector

The mean of a product of entries and conjugate entries of a uniformly random unit
vector is a count of permutations divided by `D (D + 1) ⋯ (D + k - 1)`. The proof
differentiates the invariance of the mean along one-parameter unitary groups. This
gives a recursion in the number of entries. The mean score of a random unit vector
follows by expanding the quadratic form.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory

variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### Differentiating the invariance -/

section Path
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

/-- A skew-adjoint matrix generates a differentiable path of unitary matrices. -/
private theorem exists_path (A : Matrix n n ℂ) (hA : Aᴴ = -A) :
    ∃ g : ℝ → UG n, g 0 = 1 ∧ ∀ (x : n → ℂ) (t : ℝ) (i : n),
      HasDerivAt (fun s => rot (g s) x i) ((A *ᵥ rot (g t) x) i) t := by
  have hA' : A ∈ skewAdjoint (Matrix n n ℂ) := hA
  have hmem (t : ℝ) : NormedSpace.exp (t • A) ∈ unitary (Matrix n n ℂ) := by
    refine @NormedSpace.exp_mem_unitary_of_mem_skewAdjoint _ _ _ _ _ ?_ _
      (skewAdjoint.smul_mem t hA')
    exact ⟨continuous_id.matrix_conjTranspose⟩
  refine ⟨fun t => ⟨NormedSpace.exp (t • A), hmem t⟩, ?_, fun x t i => ?_⟩
  · ext1; simp
  · have h := hasDerivAt_exp_smul_const' (𝕂 := ℝ) A t
    let L : Matrix n n ℂ →ₗ[ℝ] ℂ :=
      { toFun := fun M => (M *ᵥ x) i
        map_add' := fun M N => by simp [add_mulVec]
        map_smul' := fun c M => by simp [smul_mulVec] }
    have h2 := (LinearMap.toContinuousLinearMap L).hasFDerivAt.comp_hasDerivAt t h
    have h3 : (A *ᵥ (NormedSpace.exp (t • A) *ᵥ x)) i
        = ((A * NormedSpace.exp (t • A)) *ᵥ x) i := by rw [mulVec_mulVec]
    exact h3 ▸ h2

end Path

private theorem continuous_rot_left (ψ : n → ℂ) : Continuous fun V : UG n => rot V ψ :=
  continuous_rot.comp (continuous_id.prodMk continuous_const)

private theorem continuous_rot_right (g : UG n) : Continuous fun x : n → ℂ => rot g x :=
  continuous_rot.comp (continuous_const.prodMk continuous_id)

private theorem integrable_rot {f : (n → ℂ) → ℂ} (hf : Continuous f) (ψ : n → ℂ) :
    Integrable (fun V => f (rot V ψ)) (haarU n) := by
  have hc : Continuous fun V : UG n => f (rot V ψ) :=
    hf.comp (continuous_rot_left ψ)
  exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- The mean of the derivative along a skew-adjoint direction is zero. -/
private theorem integral_deriv (A : Matrix n n ℂ) (hA : Aᴴ = -A) {f f' : (n → ℂ) → ℂ}
    (hf : Continuous f) (hf' : Continuous f')
    (hd : ∀ (y : ℝ → n → ℂ) (t : ℝ), (∀ i, HasDerivAt (fun s => y s i) ((A *ᵥ y t) i) t) →
      HasDerivAt (fun s => f (y s)) (f' (y t)) t) (ψ : n → ℂ) :
    ∫ V, f' (rot V ψ) ∂haarU n = 0 := by
  obtain ⟨g, hg0, hg⟩ := exists_path A hA
  have hc : Continuous fun V : UG n => f' (rot V ψ) :=
    hf'.comp (continuous_rot_left ψ)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := haarU n)
    (F := fun t V => f (rot (g t) (rot V ψ))) (F' := fun t V => f' (rot (g t) (rot V ψ)))
    (x₀ := (0 : ℝ)) (s := Set.univ) (bound := fun _ => C) Filter.univ_mem
    (Filter.Eventually.of_forall fun t =>
      (integrable_rot (hf.comp (continuous_rot_right (g t))) ψ).aestronglyMeasurable)
    (integrable_rot (hf.comp (continuous_rot_right (g 0))) ψ)
    (integrable_rot (hf'.comp (continuous_rot_right (g 0))) ψ).aestronglyMeasurable
    (Filter.Eventually.of_forall fun V t _ => by
      rw [← rot_mul]; exact hC _ (Set.mem_univ _))
    (integrable_const C)
    (Filter.Eventually.of_forall fun V t _ => hd _ t fun i => hg _ t i)).2
  have hconst : (fun t => ∫ V, f (rot (g t) (rot V ψ)) ∂haarU n)
      = fun _ => ∫ V, f (rot V ψ) ∂haarU n := by
    funext t
    simp_rw [← rot_mul]
    exact integral_mul_left_eq_self (fun V => f (rot V ψ)) (g t)
  rw [hconst] at hD
  have := hD.unique (hasDerivAt_const _ _)
  simpa [hg0, rot] using this

private theorem continuous_fderiv_mulVec {r : (n → ℂ) → ℂ} (hr : ContDiff ℂ 1 r)
    (A : Matrix n n ℂ) : Continuous fun x => fderiv ℂ r x (A *ᵥ x) :=
  (hr.continuous_fderiv one_ne_zero).clm_apply (continuous_const.matrix_mulVec continuous_id)

private theorem integrable_parts_left {p q : (n → ℂ) → ℂ} (hp : ContDiff ℂ 1 p)
    (hq : ContDiff ℂ 1 q) (A : Matrix n n ℂ) (ψ : n → ℂ) :
    Integrable (fun V => fderiv ℂ p (rot V ψ) (A *ᵥ rot V ψ) * star (q (rot V ψ))) (haarU n) :=
  integrable_rot ((continuous_fderiv_mulVec hp A).mul hq.continuous.star) ψ

private theorem integrable_parts_right {p q : (n → ℂ) → ℂ} (hp : ContDiff ℂ 1 p)
    (hq : ContDiff ℂ 1 q) (A : Matrix n n ℂ) (ψ : n → ℂ) :
    Integrable (fun V => p (rot V ψ) * star (fderiv ℂ q (rot V ψ) (A *ᵥ rot V ψ))) (haarU n) :=
  integrable_rot (hp.continuous.mul (continuous_fderiv_mulVec hq A).star) ψ

private theorem integral_parts_skew {p q : (n → ℂ) → ℂ} (hp : ContDiff ℂ 1 p)
    (hq : ContDiff ℂ 1 q) (A : Matrix n n ℂ) (hA : Aᴴ = -A) (ψ : n → ℂ) :
    ∫ V, fderiv ℂ p (rot V ψ) (A *ᵥ rot V ψ) * star (q (rot V ψ)) ∂haarU n +
      ∫ V, p (rot V ψ) * star (fderiv ℂ q (rot V ψ) (A *ᵥ rot V ψ)) ∂haarU n = 0 := by
  have hd {r : (n → ℂ) → ℂ} (hr : ContDiff ℂ 1 r) (y : ℝ → n → ℂ) (t : ℝ)
      (hy : ∀ i, HasDerivAt (fun s => y s i) ((A *ᵥ y t) i) t) :
      HasDerivAt (fun s => r (y s)) (fderiv ℂ r (y t) (A *ᵥ y t)) t :=
    ((hr.differentiable one_ne_zero (y t)).hasFDerivAt.restrictScalars ℝ).comp_hasDerivAt t
      (hasDerivAt_pi.2 hy)
  rw [← integral_add (integrable_parts_left hp hq A ψ) (integrable_parts_right hp hq A ψ)]
  exact integral_deriv A hA (f := fun x => p x * star (q x))
    (f' := fun x => fderiv ℂ p x (A *ᵥ x) * star (q x) + p x * star (fderiv ℂ q x (A *ᵥ x)))
    (hp.continuous.mul hq.continuous.star)
    (((continuous_fderiv_mulVec hp A).mul hq.continuous.star).add
      (hp.continuous.mul (continuous_fderiv_mulVec hq A).star))
    (fun y t hy => (hd hp y t hy).mul (hd hq y t hy).star) ψ

/-- Integration by parts on the unit sphere, for holomorphic functions `p` and `q`. -/
private theorem integral_parts {p q : (n → ℂ) → ℂ} (hp : ContDiff ℂ 1 p) (hq : ContDiff ℂ 1 q)
    (B : Matrix n n ℂ) (ψ : n → ℂ) :
    ∫ V, fderiv ℂ p (rot V ψ) (B *ᵥ rot V ψ) * star (q (rot V ψ)) ∂haarU n =
      ∫ V, p (rot V ψ) * star (fderiv ℂ q (rot V ψ) (Bᴴ *ᵥ rot V ψ)) ∂haarU n := by
  have hP (A : Matrix n n ℂ) := integrable_parts_left hp hq A ψ
  have hQ (A : Matrix n n ℂ) := integrable_parts_right hp hq A ψ
  have h1 := integral_parts_skew hp hq (B - Bᴴ) (by simp) ψ
  have h2 := integral_parts_skew hp hq (Complex.I • (B + Bᴴ)) (by simp [add_comm]) ψ
  have hs : star Complex.I = -Complex.I := by simp
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  simp only [sub_mulVec, map_sub, star_sub, sub_mul, mul_sub] at h1
  rw [integral_sub (hP _) (hP _), integral_sub (hQ _) (hQ _)] at h1
  simp only [add_mulVec, smul_mulVec, map_add, map_smul, star_add, smul_eq_mul, star_mul', hs,
    mul_assoc, add_mul, mul_left_comm _ (-Complex.I)] at h2
  simp only [integral_const_mul] at h2
  simp only [mul_add] at h2
  rw [integral_add (hP _) (hP _), integral_add (hQ _) (hQ _)] at h2
  linear_combination (1 / 2 : ℂ) * h1 - (Complex.I / 2) * h2 + (1 / 2 : ℂ) *
    (∫ V, fderiv ℂ p (rot V ψ) (B *ᵥ rot V ψ) * star (q (rot V ψ)) ∂haarU n +
     ∫ V, fderiv ℂ p (rot V ψ) (Bᴴ *ᵥ rot V ψ) * star (q (rot V ψ)) ∂haarU n -
     ∫ V, p (rot V ψ) * star (fderiv ℂ q (rot V ψ) (B *ᵥ rot V ψ)) ∂haarU n -
     ∫ V, p (rot V ψ) * star (fderiv ℂ q (rot V ψ) (Bᴴ *ᵥ rot V ψ)) ∂haarU n) * hI

/-! ### The recursion -/

private theorem contDiff_kvec {k : ℕ} (I : Fin k → n) :
    ContDiff ℂ 1 fun x : n → ℂ => kvec k x I := by
  unfold kvec; fun_prop

private theorem fderiv_kvec {k : ℕ} (I : Fin k → n) (x v : n → ℂ) :
    fderiv ℂ (fun x : n → ℂ => kvec k x I) x v =
      ∑ a, (∏ c ∈ univ.erase a, x (I c)) * v (I a) := by
  have h : HasFDerivAt (fun x : n → ℂ => kvec k x I)
      (∑ a, (∏ c ∈ univ.erase a, x (I c)) •
        (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : n => ℂ) (I a))) x := by
    unfold kvec
    exact HasFDerivAt.finsetProd fun a _ => hasFDerivAt_apply (I a) x
  rw [h.fderiv]
  simp

private theorem single_mulVec' (i j : n) (x : n → ℂ) (l : n) :
    (Matrix.single i j (1 : ℂ) *ᵥ x) l = if l = i then x j else 0 := by
  rw [Matrix.single_mulVec]
  simp [Function.update_apply]

/-- Removing one entry from a moment. -/
private theorem integral_kvec_succ {k : ℕ} {ψ : n → ℂ} (hψ : Normed ψ) (j : n) (I : Fin k → n)
    (J : Fin (k + 1) → n) :
    ((Fintype.card n : ℂ) + k) *
        ∫ V, rot V ψ j * kvec k (rot V ψ) I * star (kvec (k + 1) (rot V ψ) J) ∂haarU n =
      ∑ b, if J b = j then
        ∫ V, kvec k (rot V ψ) I * star (kvec k (rot V ψ) (J ∘ b.succAbove)) ∂haarU n else 0 := by
  have hp (i : n) : ContDiff ℂ 1 fun x : n → ℂ => x i * kvec k x I :=
    (contDiff_apply ℂ ℂ i).mul (contDiff_kvec I)
  have hq := contDiff_kvec J
  have hsum := Finset.sum_congr rfl fun (i : n) (_ : i ∈ univ) =>
    integral_parts (hp i) hq (Matrix.single i j 1) ψ
  rw [← integral_finsetSum _ fun i _ => integrable_parts_left (hp i) hq _ ψ,
    ← integral_finsetSum _ fun i _ => integrable_parts_right (hp i) hq _ ψ] at hsum
  have hL (x : n → ℂ) : ∑ i, fderiv ℂ (fun x : n → ℂ => x i * kvec k x I) x
      (Matrix.single i j 1 *ᵥ x) * star (kvec (k + 1) x J) =
      ((Fintype.card n : ℂ) + k) * (x j * kvec k x I * star (kvec (k + 1) x J)) := by
    have h1 (i : n) : fderiv ℂ (fun x : n → ℂ => x i * kvec k x I) x (Matrix.single i j 1 *ᵥ x) =
        x j * kvec k x I +
          ∑ a, if I a = i then x i * ((∏ c ∈ univ.erase a, x (I c)) * x j) else 0 := by
      rw [fderiv_fun_mul (differentiableAt_apply i x)
        ((contDiff_kvec I).differentiable one_ne_zero x)]
      rw [_root_.add_apply, _root_.smul_apply,
        _root_.smul_apply, fderiv_kvec, (hasFDerivAt_apply i x).fderiv]
      simp only [ContinuousLinearMap.proj_apply, single_mulVec', if_true, smul_eq_mul, mul_ite,
        mul_zero, Finset.mul_sum]
      ring
    have h2 (a : Fin k) : x (I a) * ((∏ c ∈ univ.erase a, x (I c)) * x j) =
        x j * kvec k x I := by
      rw [← mul_assoc, Finset.mul_prod_erase univ (fun c => x (I c)) (Finset.mem_univ a), kvec,
        mul_comm]
    simp_rw [h1]
    rw [← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true, h2, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hR (x : n → ℂ) (hx : Normed x) : ∑ i, x i * kvec k x I *
      star (fderiv ℂ (fun x : n → ℂ => kvec (k + 1) x J) x ((Matrix.single i j 1)ᴴ *ᵥ x)) =
      ∑ b, if J b = j then kvec k x I * star (kvec k x (J ∘ b.succAbove)) else 0 := by
    have h1 (b : Fin (k + 1)) : ∏ c ∈ univ.erase b, x (J c) = kvec k x (J ∘ b.succAbove) := by
      rw [Fin.univ_succAbove k b, Finset.erase_cons, Finset.prod_map]
      rfl
    have h2 : ∑ i, x i * star (x i) = 1 := by
      rw [← hx, dotProduct]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    simp only [fderiv_kvec, h1, conjTranspose_single, star_one, single_mulVec', star_sum,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · calc _ = (∑ i, x i * star (x i)) *
            (kvec k x I * star (kvec k x (J ∘ b.succAbove))) := by
            rw [Finset.sum_mul]
            exact Finset.sum_congr rfl fun i _ => by rw [star_mul']; ring
        _ = _ := by rw [h2, one_mul]
    · simp
  simp_rw [hL, fun V : UG n => hR _ (normed_rot hψ V)] at hsum
  rw [integral_const_mul] at hsum
  rw [hsum, integral_finsetSum]
  · exact Finset.sum_congr rfl fun b _ => by split_ifs <;> simp
  · intro b _
    split_ifs
    · exact integrable_rot
        ((contDiff_kvec I).continuous.mul (contDiff_kvec (J ∘ b.succAbove)).continuous.star) ψ
    · exact integrable_zero _ _ _

/-! ### Counting permutations -/

/-- The permutation that sends `b` to `0` and acts as `σ` on the other positions. -/
private def permCons {k : ℕ} (p : Fin (k + 1) × Equiv.Perm (Fin k)) :
    Equiv.Perm (Fin (k + 1)) :=
  ((finSuccEquiv' p.1).trans p.2.optionCongr).trans (finSuccEquiv' 0).symm

private theorem permCons_self {k : ℕ} (b : Fin (k + 1)) (σ : Equiv.Perm (Fin k)) :
    permCons (b, σ) b = 0 := by
  simp [permCons]

private theorem permCons_succAbove {k : ℕ} (b : Fin (k + 1)) (σ : Equiv.Perm (Fin k))
    (c : Fin k) : permCons (b, σ) (b.succAbove c) = (σ c).succ := by
  simp [permCons]

private theorem permCons_bijective (k : ℕ) :
    Function.Bijective (permCons (k := k)) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, by simp [Fintype.card_perm, Nat.factorial_succ]⟩
  rintro ⟨b, σ⟩ ⟨b', σ'⟩ h
  have hb : b = b' := (permCons (b, σ)).injective <| by
    rw [permCons_self, h, permCons_self]
  subst hb
  congr 1
  ext c
  have := congrArg (fun π : Equiv.Perm (Fin (k + 1)) => π (b.succAbove c)) h
  simp only [permCons_succAbove] at this
  rw [Fin.succ_injective _ this]

private theorem count_succ {k : ℕ} (j : n) (I : Fin k → n) (J : Fin (k + 1) → n) :
    (∑ π : Equiv.Perm (Fin (k + 1)), if (Fin.cons j I : Fin (k + 1) → n) ∘ π = J then (1 : ℂ)
        else 0) =
      ∑ b, if J b = j then ∑ σ : Equiv.Perm (Fin k), if I ∘ σ = J ∘ b.succAbove then 1 else 0
        else 0 := by
  rw [← (permCons_bijective k).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h (σ : Equiv.Perm (Fin k)) : (Fin.cons j I : Fin (k + 1) → n) ∘ permCons (b, σ) = J ↔
      J b = j ∧ I ∘ σ = J ∘ b.succAbove := by
    rw [funext_iff, Fin.forall_iff_succAbove b, funext_iff]
    simp [permCons_self, permCons_succAbove, eq_comm]
  simp_rw [h]
  split_ifs with hb <;> simp [hb]

/-! ### The moments and the mean score -/

private theorem integral_kvec {k : ℕ} {ψ : n → ℂ} (hψ : Normed ψ) (I J : Fin k → n) :
    ((Fintype.card n).ascFactorial k : ℂ) *
        ∫ V, kvec k (rot V ψ) I * star (kvec k (rot V ψ) J) ∂haarU n =
      ∑ π : Equiv.Perm (Fin k), if I ∘ π = J then 1 else 0 := by
  induction k with
  | zero =>
    have h (π : Equiv.Perm (Fin 0)) : I ∘ π = J := Subsingleton.elim _ _
    simp [kvec, h]
  | succ k ih =>
    obtain ⟨j, I, rfl⟩ : ∃ j I', I = (Fin.cons j I' : Fin (k + 1) → n) :=
      ⟨I 0, Fin.tail I, (Fin.cons_self_tail I).symm⟩
    have h (x : n → ℂ) : kvec (k + 1) x (Fin.cons j I) = x j * kvec k x I := by
      simp [kvec, Fin.prod_univ_succ]
    rw [count_succ, Nat.ascFactorial_succ]
    push_cast
    rw [mul_comm ((Fintype.card n : ℂ) + k), mul_assoc]
    simp_rw [h]
    rw [integral_kvec_succ hψ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs
    · exact ih _ _
    · simp

private theorem card_pos_of_normed {ψ : n → ℂ} (hψ : Normed ψ) : 0 < Fintype.card n := by
  rw [Fintype.card_pos_iff]
  by_contra h
  rw [not_nonempty_iff] at h
  simp [Normed, dotProduct] at hψ

/-- Moments of the entries of a uniformly random unit vector. -/
theorem integral_entries {k : ℕ} {ψ : n → ℂ} (hψ : Normed ψ) (I J : Fin k → n) :
    ∫ V, (∏ a, rot V ψ (I a)) * star (∏ a, rot V ψ (J a)) ∂haarU n =
      ((Fintype.card n).ascFactorial k : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin k), if I ∘ π = J then 1 else 0 := by
  have hD : ((Fintype.card n).ascFactorial k : ℂ) ≠ 0 := by
    have := card_pos_of_normed hψ
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero this.ne'
    rw [hm]
    exact_mod_cast (Nat.ascFactorial_pos m k).ne'
  rw [← integral_kvec hψ I J, inv_mul_cancel_left₀ hD]
  rfl

/-- The mean score of a uniformly random unit vector. -/
theorem integral_score {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {ψ : n → ℂ}
    (hψ : Normed ψ) : ∫ V, score O (rot V ψ) ∂haarU n = bench O := by
  have hexp (x : n → ℂ) : star (kvec k x) ⬝ᵥ (O *ᵥ kvec k x) =
      ∑ I, ∑ J, O I J * ((∏ a, x (J a)) * star (∏ a, x (I a))) := by
    simp only [dotProduct, mulVec, Finset.mul_sum, Pi.star_apply, kvec]
    exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring
  have hint (I J : Fin k → n) : Integrable (fun V => O I J *
      ((∏ a, rot V ψ (J a)) * star (∏ a, rot V ψ (I a)))) (haarU n) :=
    integrable_rot (f := fun x => O I J * ((∏ a, x (J a)) * star (∏ a, x (I a))))
      (by fun_prop) ψ
  have hcomplex : ∫ V, star (kvec k (rot V ψ)) ⬝ᵥ (O *ᵥ kvec k (rot V ψ)) ∂haarU n =
      ((Fintype.card n).ascFactorial k : ℂ)⁻¹ *
        ∑ π : Equiv.Perm (Fin k), ∑ I, O I (I ∘ π) := by
    simp_rw [hexp]
    rw [integral_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint I J]
    simp_rw [integral_finsetSum _ fun J _ => hint _ J, integral_const_mul,
      integral_entries hψ, mul_left_comm (O _ _), ← Finset.mul_sum]
    congr 1
    have hin (I : Fin k → n) :
        ∑ J, O I J * ∑ π : Equiv.Perm (Fin k), (if J ∘ π = I then (1 : ℂ) else 0) =
          ∑ π : Equiv.Perm (Fin k), O I (I ∘ ⇑π⁻¹) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun π _ => ?_
      have h (J : Fin k → n) : J ∘ π = I ↔ J = I ∘ ⇑π⁻¹ := by
        rw [Equiv.Perm.inv_def, Equiv.eq_comp_symm]
      simp [h]
    simp_rw [hin]
    rw [Finset.sum_comm]
    exact Equiv.sum_comp (Equiv.inv (Equiv.Perm (Fin k))) fun π => ∑ I, O I (I ∘ π)
  have hre : ∫ V, score O (rot V ψ) ∂haarU n =
      (∫ V, star (kvec k (rot V ψ)) ⬝ᵥ (O *ᵥ kvec k (rot V ψ)) ∂haarU n).re := by
    refine Complex.reCLM.integral_comp_comm ?_
    simp_rw [hexp]
    exact integrable_finsetSum _ fun I _ => integrable_finsetSum _ fun J _ => hint I J
  rw [hre, hcomplex, bench, symTr, dsym, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
    Complex.re_ofReal_mul, Complex.re_sum, Nat.ascFactorial_eq_factorial_mul_choose']
  push_cast
  rw [mul_inv]
  ring

end A43.Typical
