import A43.Clifford.Scrooge
import A43.Typical.Scrooge

/-!
# The four-copy Pauli test: a worked example

The test `T` is the average `2^(-|W|) ∑ₐ Pₐ^⊗4` over the Pauli strings, a fixed positive
observable on four copies. A uniformly random unit vector of the whole space scores
`4 / (2^|W| + 3)` on it, and every stabilizer state scores one. Without a random rotation the
Scrooge ensemble of a stabilizer code state of rank `r` scores `4 / (r + 3)`. So the score at a
prescribed rotation, here the identity, need not be close to the benchmark.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical

open Finset Matrix MeasureTheory
open Clifford (Label pauli test DiscreteM stabM perp moment kpow IsStab sgn)
open Circuit (Word)
open scoped ComplexOrder

variable {n m : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-! ### Permutations of four copies -/

/-- The trace of `A^⊗4` against a permutation of the copies. -/
private def cyc (A : Matrix m m ℂ) (π : Equiv.Perm (Fin 4)) : ℂ :=
  ∑ I : Fin 4 → m, ∏ c, A (I c) (I (π c))

private theorem cyc_conj (A : Matrix m m ℂ) (σ π : Equiv.Perm (Fin 4)) :
    cyc A (σ * π * σ⁻¹) = cyc A π := by
  unfold cyc
  refine Fintype.sum_equiv (Equiv.arrowCongr σ⁻¹ (Equiv.refl m)) _ _ fun I => ?_
  refine Fintype.prod_equiv σ⁻¹ _ _ fun c => ?_
  have h : ∀ x, Equiv.arrowCongr σ⁻¹ (Equiv.refl m) I x = I (σ x) := fun x => rfl
  have h' : σ (σ⁻¹ c) = c := σ.apply_symm_apply c
  simp only [h, h', Equiv.Perm.mul_apply]

private theorem sum_four (f : (Fin 4 → m) → ℂ) :
    ∑ I, f I = ∑ i, ∑ j, ∑ k, ∑ l, f ![i, j, k, l] := by
  have h : ∑ p : m × m × m × m, f ![p.1, p.2.1, p.2.2.1, p.2.2.2] = ∑ I, f I := by
    refine Fintype.sum_equiv ⟨fun p => ![p.1, p.2.1, p.2.2.1, p.2.2.2],
      fun I => (I 0, I 1, I 2, I 3), fun p => rfl, fun I => ?_⟩ _ _ fun p => rfl
    funext c; fin_cases c <;> rfl
  rw [← h]
  simp only [Fintype.sum_prod_type]

/-- The cycle type of a permutation of four copies: with a fixed point, two pairs, or one cycle. -/
private def kind (π : Equiv.Perm (Fin 4)) : Fin 3 :=
  if π 0 = 0 ∨ π 1 = 1 ∨ π 2 = 2 ∨ π 3 = 3 then 0 else if π * π = 1 then 1 else 2

private theorem kind_cases : ∀ π : Equiv.Perm (Fin 4),
    (kind π = 0 ∧ ∃ σ : Equiv.Perm (Fin 4), π = σ * 1 * σ⁻¹ ∨
      π = σ * Equiv.swap 0 1 * σ⁻¹ ∨ π = σ * (Equiv.swap 0 1 * Equiv.swap 1 2) * σ⁻¹) ∨
    (kind π = 1 ∧ ∃ σ, π = σ * (Equiv.swap 0 1 * Equiv.swap 2 3) * σ⁻¹) ∨
      kind π = 2 ∧ ∃ σ, π = σ * finRotate 4 * σ⁻¹ := by
  decide +kernel

private theorem kind_card : #{π | kind π = 1} = 3 ∧ #{π | kind π = 2} = 6 := by
  decide +kernel

/-- For a traceless involution only the permutations without fixed points contribute. -/
private theorem cyc_eq {A : Matrix m m ℂ} (ht : A.trace = 0) (hs : A * A = 1)
    (π : Equiv.Perm (Fin 4)) :
    cyc A π = ![0, (Fintype.card m : ℂ) ^ 2, (Fintype.card m : ℂ)] (kind π) := by
  have h0 : ∑ i, A i i = 0 := ht
  have h1 : ∀ i j, ∑ k, A i k * A k j = if i = j then 1 else 0 := fun i j => by
    rw [← Matrix.mul_apply, hs, Matrix.one_apply]
  rcases kind_cases π with ⟨hk, σ, h | h | h⟩ | ⟨hk, σ, h⟩ | ⟨hk, σ, h⟩
  · rw [hk, h, cyc_conj, cyc, sum_four]
    simp [Fin.prod_univ_four, ← Finset.mul_sum, h0]
  · rw [hk, h, cyc_conj, cyc, sum_four]
    simp [Fin.prod_univ_four, Equiv.swap_apply_def, ← Finset.mul_sum, h0]
  · rw [hk, h, cyc_conj, cyc, sum_four]
    simp [Fin.prod_univ_four, Equiv.swap_apply_def, ← Finset.mul_sum, h0]
  · rw [hk, h, cyc_conj, cyc, sum_four]
    simp [Fin.prod_univ_four, Equiv.swap_apply_def, mul_assoc, ← Finset.mul_sum, h1, sq]
  · rw [hk, h, cyc_conj, cyc, sum_four]
    simp [Fin.prod_univ_four, mul_assoc, ← Finset.mul_sum, h1]

/-- The permutation sum of a traceless involution on four copies. -/
private theorem sum_cyc {A : Matrix m m ℂ} (ht : A.trace = 0) (hs : A * A = 1) :
    ∑ π, cyc A π = 3 * (Fintype.card m : ℂ) ^ 2 + 6 * Fintype.card m := by
  simp_rw [cyc_eq ht hs]
  rw [← Finset.sum_fiberwise' univ kind, Fin.sum_univ_three]
  simp only [Finset.sum_const, kind_card.1, kind_card.2, nsmul_eq_mul]
  simp

/-! ### Tensor powers -/

private theorem kpow_mulVec {k : ℕ} (A : Matrix n n ℂ) (x : n → ℂ) :
    kpow k A *ᵥ kvec k x = kvec k (A *ᵥ x) := by
  funext I
  simp only [mulVec, dotProduct, kvec, kpow, Matrix.of_apply, ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]

private theorem kvec_dot {k : ℕ} (x y : n → ℂ) :
    star (kvec k x) ⬝ᵥ kvec k y = (star x ⬝ᵥ y) ^ k := by
  simp only [dotProduct, kvec, Pi.star_apply, star_prod, ← Finset.prod_mul_distrib]
  rw [← Fin.prod_const, Fintype.prod_sum]

/-- The score of a tensor power is the power of the mean. -/
theorem score_kpow (k : ℕ) (A : Matrix n n ℂ) (x : n → ℂ) :
    score (kpow k A) x = ((star x ⬝ᵥ (A *ᵥ x)) ^ k).re := by
  rw [score, kpow_mulVec, kvec_dot]

/-- The score of a vector is the moment of its density matrix. -/
theorem score_eq_moment {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) (x : n → ℂ) :
    score O x = (moment k O (vecMulVec x (star x))).re := by
  unfold score moment
  congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, mulVec, kvec, kpow,
    Matrix.of_apply, vecMulVec_apply, Pi.star_apply, star_prod, Finset.mul_sum,
    Finset.prod_mul_distrib]
  exact Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by ring

private theorem factorial_mul_dsym (r : ℕ) :
    ((24 : ℕ) : ℝ) * dsym r 4 = (r + 3) * (r + 2) * (r + 1) * r := by
  have h := Nat.descFactorial_eq_factorial_mul_choose (r + 4 - 1) 4
  have h' : (r + 4 - 1).descFactorial 4 = (r + 3) * (r + 2) * (r + 1) * r := by
    simp [Nat.descFactorial_succ]; ring
  rw [dsym, ← Nat.cast_mul, show 24 = Nat.factorial 4 from rfl, ← h, h']
  push_cast
  ring

/-- The mean fourth power of a traceless involution over the unit vectors. -/
theorem bench_kpow {A : Matrix m m ℂ} (ht : A.trace = 0) (hs : A * A = 1) [Nonempty m] :
    bench (kpow 4 A) = 3 / (((Fintype.card m : ℝ) + 1) * (Fintype.card m + 3)) := by
  have h1 : symTr (kpow 4 A) =
      (24 : ℝ)⁻¹ * (3 * (Fintype.card m : ℝ) ^ 2 + 6 * Fintype.card m) := by
    have h : ∑ π : Equiv.Perm (Fin 4), (∑ I, kpow 4 A I (I ∘ π)).re = (∑ π, cyc A π).re := by
      rw [Complex.re_sum]; rfl
    rw [symTr, h, sum_cyc ht hs]
    congr 1
    norm_cast
  have h2 := factorial_mul_dsym (Fintype.card m)
  have hr : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have h3 : (dsym (Fintype.card m) 4 : ℝ) =
      24⁻¹ * ((Fintype.card m + 3) * (Fintype.card m + 2) * (Fintype.card m + 1) *
        Fintype.card m) := by
    rw [← h2]; push_cast; ring
  rw [bench, h1, h3]
  field_simp
  ring

/-! ### Mean values over a code -/

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The test averages the fourth powers of the Pauli means. -/
theorem score_test (x : Word W → ℂ) :
    score (test univ) x =
      ((2 : ℝ) ^ Fintype.card W)⁻¹ * ∑ a : Label W, ((star x ⬝ᵥ (pauli a *ᵥ x)) ^ 4).re := by
  rw [score_eq_moment, Clifford.moment_test, Clifford.supported_univ, Finset.card_univ]
  have h : ((2 : ℂ) ^ Fintype.card W)⁻¹ = ((((2 : ℝ) ^ Fintype.card W)⁻¹ : ℝ) : ℂ) := by
    push_cast; rfl
  rw [h, Complex.re_ofReal_mul, Complex.re_sum]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [mul_vecMulVec, trace_vecMulVec, dotProduct_comm]

private theorem integrable_score {k : ℕ} (O : Matrix (Fin k → m) (Fin k → m) ℂ) (ψ : m → ℂ) :
    Integrable (fun V => score O (rot V ψ)) (haarU m) := by
  have h : Continuous fun V : UG m => score O (rot V ψ) :=
    (continuous_score O).comp (continuous_rot.comp (continuous_id.prodMk continuous_const))
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

section Code

variable {ρ : Matrix (Word W) (Word W) ℂ} {S : Matrix (Word W) m ℂ}

private theorem mul_iso (hS : Sᴴ * S = 1) (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) :
    (Fintype.card m : ℂ) • (ρ * S) = S := by
  rw [← Matrix.smul_mul, ← hS', Matrix.mul_assoc, hS, Matrix.mul_one]

private theorem iso_mul (hS : Sᴴ * S = 1) (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) :
    (Fintype.card m : ℂ) • (Sᴴ * ρ) = Sᴴ := by
  rw [← Matrix.mul_smul, ← hS', ← Matrix.mul_assoc, hS, Matrix.one_mul]

private theorem card_ne [Nonempty m] : (Fintype.card m : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr Fintype.card_ne_zero

/-- A string with mean plus or minus one acts on the code as a sign. -/
private theorem compress_stab (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) {a : Label W} (ha : a ∈ stabM ρ) :
    ∃ e : Bool, Sᴴ * pauli a * S = sgn e • (1 : Matrix m m ℂ) := by
  obtain ⟨e, he⟩ := Clifford.stabM_eigen hρ.1 hd hρ.2 ha
  refine ⟨e, ?_⟩
  conv_lhs => rw [← mul_iso hS hS']
  rw [Matrix.mul_smul, Matrix.mul_assoc, ← Matrix.mul_assoc (pauli a), he, Matrix.smul_mul,
    Matrix.mul_smul, smul_comm, ← Matrix.mul_smul, mul_iso hS hS', hS]

/-- A string that commutes with the stabilizer group acts as a traceless involution. -/
private theorem compress_perp (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) {a : Label W} (ha : a ∈ perp (stabM ρ))
    (ha' : a ∉ stabM ρ) :
    (Sᴴ * pauli a * S).trace = 0 ∧ (Sᴴ * pauli a * S) * (Sᴴ * pauli a * S) = 1 := by
  constructor
  · rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hS', Matrix.smul_mul, Matrix.trace_smul,
      Matrix.trace_mul_comm]
    simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha'
    rw [ha', smul_zero]
  · have hc := Clifford.commute_of_perp hρ.1 hd hρ.2 ha
    calc (Sᴴ * pauli a * S) * (Sᴴ * pauli a * S)
        = Sᴴ * pauli a * (S * Sᴴ) * pauli a * S := by simp only [Matrix.mul_assoc]
      _ = (Fintype.card m : ℂ) • (Sᴴ * (pauli a * ρ) * pauli a * S) := by
          rw [hS', Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = ((Fintype.card m : ℂ) • (Sᴴ * ρ)) * (pauli a * pauli a) * S := by
          rw [hc, Matrix.smul_mul, Matrix.smul_mul]
          simp only [Matrix.mul_assoc]
      _ = 1 := by rw [iso_mul hS hS', Clifford.pauli_mul_self, Matrix.mul_one, hS]

/-- A string that does not commute with the stabilizer group vanishes on the code. -/
private theorem compress_out (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) {a : Label W} (ha : a ∉ perp (stabM ρ)) :
    Sᴴ * pauli a * S = 0 := by
  have h := Clifford.sandwich_eq_zero hρ.1 hd hρ.2 ha
  calc Sᴴ * pauli a * S
      = ((Fintype.card m : ℂ) • (Sᴴ * ρ)) * pauli a * ((Fintype.card m : ℂ) • (ρ * S)) := by
        rw [iso_mul hS hS', mul_iso hS hS']
    _ = (Fintype.card m : ℂ) • (Fintype.card m : ℂ) • (Sᴴ * (ρ * pauli a * ρ) * S) := by
        simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
    _ = 0 := by rw [h, Matrix.mul_zero, Matrix.zero_mul, smul_zero, smul_zero]

/-- The number of strings with a nonzero mean times the dimension of the code. -/
private theorem stab_count (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] :
    ((stabM ρ).card : ℝ) * Fintype.card m = 2 ^ Fintype.card W := by
  have hr : ρ.rank = Fintype.card m := by
    have h1 : (S * Sᴴ).rank = Fintype.card m := by
      rw [rank_self_mul_conjTranspose, ← rank_conjTranspose_mul_self, hS, rank_one]
    rw [← h1, hS']
    exact (rank_smul_of_mem_nonZeroDivisors ρ (mem_nonZeroDivisors_of_ne_zero card_ne)).symm
  have h0 : ρ.trace ≠ 0 := by rw [hρ.2]; exact one_ne_zero
  have h := Clifford.purM_mul_rank hρ.1 hd h0
  rw [Clifford.purM_eq_card hd h0, Clifford.supported_univ, Finset.inter_univ, Finset.card_univ,
    hr] at h
  field_simp at h
  exact h

private theorem perp_count (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] :
    ((perp (stabM ρ)).card : ℝ) = 2 ^ Fintype.card W * Fintype.card m := by
  have h0 : ρ.trace ≠ 0 := by rw [hρ.2]; exact one_ne_zero
  have h1 := stab_count hρ hd hS hS'
  have h2 : ((stabM ρ).card : ℝ) * (perp (stabM ρ)).card = 4 ^ Fintype.card W := by
    exact_mod_cast Clifford.card_perp (Clifford.stabM_isSub hρ.1 hd h0)
  have h3 : (4 : ℝ) ^ Fintype.card W = 2 ^ Fintype.card W * 2 ^ Fintype.card W := by
    rw [← mul_pow]; norm_num
  have h4 : ((stabM ρ).card : ℝ) ≠ 0 := by
    intro h
    rw [h, zero_mul] at h1
    exact (pow_ne_zero _ two_ne_zero) h1.symm
  apply mul_left_cancel₀ h4
  rw [h2, h3, ← h1]
  ring

/-- The mean contribution of one string. -/
private theorem integral_string (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] {ψ : m → ℂ} (hψ : Normed ψ)
    (a : Label W) :
    ∫ V, score (kpow 4 (Sᴴ * pauli a * S)) (rot V ψ) ∂haarU m =
      (if a ∈ stabM ρ then 1 - 3 / (((Fintype.card m : ℝ) + 1) * (Fintype.card m + 3)) else 0) +
        if a ∈ perp (stabM ρ) then 3 / (((Fintype.card m : ℝ) + 1) * (Fintype.card m + 3))
          else 0 := by
  by_cases ha : a ∈ perp (stabM ρ)
  · by_cases ha' : a ∈ stabM ρ
    · obtain ⟨e, he⟩ := compress_stab hρ hd hS hS' ha'
      have h : ∀ V, score (kpow 4 (Sᴴ * pauli a * S)) (rot V ψ) = 1 := by
        intro V
        rw [score_kpow, he, smul_mulVec, one_mulVec, dotProduct_smul, normed_rot hψ V]
        cases e <;> norm_num [sgn]
      simp_rw [h]
      rw [if_pos ha, if_pos ha']
      simp
    · obtain ⟨h1, h2⟩ := compress_perp hρ hd hS hS' ha ha'
      rw [integral_score _ hψ, bench_kpow h1 h2, if_pos ha, if_neg ha', zero_add]
  · have ha' : a ∉ stabM ρ := fun h => ha (Clifford.stabM_sub_perp hρ.1 hd hρ.2 h)
    rw [if_neg ha, if_neg ha', compress_out hρ hd hS hS' ha]
    have h : ∀ V, score (kpow 4 (0 : Matrix m m ℂ)) (rot V ψ) = 0 := by
      intro V
      rw [score_kpow, zero_mulVec, dotProduct_zero]
      simp
    simp_rw [h]
    simp

/-- A uniformly random vector of a code of dimension `r` scores `4 / (r + 3)` on average. -/
theorem integral_code (hρ : IsState ρ) (hd : DiscreteM ρ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) {ψ : m → ℂ} (hψ : Normed ψ) [Nonempty m] :
    ∫ V, score (test univ) (S *ᵥ rot V ψ) ∂haarU m = 4 / ((Fintype.card m : ℝ) + 3) := by
  have h1 : ∀ V : UG m, score (test univ) (S *ᵥ rot V ψ) = ((2 : ℝ) ^ Fintype.card W)⁻¹ *
      ∑ a : Label W, score (kpow 4 (Sᴴ * pauli a * S)) (rot V ψ) := by
    intro V
    rw [score_test]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [score_kpow, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]
  simp_rw [h1]
  rw [integral_const_mul, integral_finsetSum _ fun a _ => integrable_score _ _]
  simp_rw [integral_string hρ hd hS hS' hψ]
  rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.univ_inter, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    perp_count hρ hd hS hS']
  have h2 := stab_count hρ hd hS hS'
  have hr : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have h3 : ((stabM ρ).card : ℝ) = 2 ^ Fintype.card W / Fintype.card m := by
    rw [← h2]; field_simp
  rw [h3]
  have h4 : (2 : ℝ) ^ Fintype.card W ≠ 0 := pow_ne_zero _ two_ne_zero
  field_simp
  ring

end Code

/-! ### The Scrooge ensemble of a normalised projector -/

private theorem iso_dot {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) (z : m → ℂ) :
    star (S *ᵥ z) ⬝ᵥ (S *ᵥ z) = star z ⬝ᵥ z := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, hS, one_mulVec]

private theorem iso_ne {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) {z : m → ℂ} (hz : z ≠ 0) :
    S *ᵥ z ≠ 0 := by
  intro h
  have h' := iso_dot hS z
  rw [h, dotProduct_zero] at h'
  exact hz (dotProduct_star_self_eq_zero.mp h'.symm)

private theorem unitize_iso {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) (e : n → ℂ) (ψ : m → ℂ)
    {z : m → ℂ} (hz : z ≠ 0) : unitize e (S *ᵥ z) = S *ᵥ unitize ψ z := by
  rw [unitize, unitize, if_neg (iso_ne hS hz), if_neg hz, iso_dot hS, mulVec_smul]

private theorem unitize_pos (e e' : n → ℂ) {c : ℝ} (hc : 0 < c) {x : n → ℂ} (hx : x ≠ 0) :
    unitize e ((c : ℂ) • x) = unitize e' x := by
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have h : (star ((c : ℂ) • x) ⬝ᵥ ((c : ℂ) • x)).re = c ^ 2 * (star x ⬝ᵥ x).re := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, Complex.star_def,
      Complex.conj_ofReal, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  rw [unitize, unitize, if_neg (smul_ne_zero hc' hx), if_neg hx, h,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le, smul_smul]
  congr 1
  push_cast
  field_simp

section Sqrt
open scoped MatrixOrder Matrix.Norms.L2Operator

private theorem sqrt_range {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) {ρ : Matrix n n ℂ}
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] :
    CFC.sqrt ρ = (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) • (S * Sᴴ) := by
  have hr : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hr' : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply CFC.sqrt_unique
  · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hr.le]
    have h : S * Sᴴ * (S * Sᴴ) = S * Sᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul]
    rw [h, hS', smul_smul]
    push_cast
    rw [inv_mul_cancel₀ hr', one_smul]
  · apply Matrix.PosSemidef.nonneg
    exact (posSemidef_self_mul_conjTranspose S).smul (by
      rw [Complex.zero_le_real]; positivity)

private theorem weighted_range {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) {ρ : Matrix n n ℂ}
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] (e : n → ℂ) (ψ : m → ℂ)
    (F : (n → ℂ) → ℝ) (x : n → ℂ) :
    (Fintype.card n * (star x ⬝ᵥ (ρ *ᵥ x)).re : ℝ) • F (unitize e (CFC.sqrt ρ *ᵥ x)) =
      (Fintype.card n * (star x ⬝ᵥ (ρ *ᵥ x)).re : ℝ) * F (S *ᵥ unitize ψ (Sᴴ *ᵥ x)) := by
  have hr : (0 : ℝ) < Fintype.card m := by exact_mod_cast Fintype.card_pos
  have hx : CFC.sqrt ρ *ᵥ x =
      (((Real.sqrt (Fintype.card m))⁻¹ : ℝ) : ℂ) • (S *ᵥ (Sᴴ *ᵥ x)) := by
    rw [sqrt_range hS hS', smul_mulVec, mulVec_mulVec]
  by_cases hz : Sᴴ *ᵥ x = 0
  · have h : (Fintype.card m : ℂ) • (ρ *ᵥ x) = 0 := by
      rw [← smul_mulVec, ← hS', ← mulVec_mulVec, hz, mulVec_zero]
    have h' : ρ *ᵥ x = 0 :=
      (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    simp [h']
  · rw [hx, unitize_pos e e (by positivity) (iso_ne hS hz), unitize_iso hS e ψ hz, smul_eq_mul]

end Sqrt

/-- A rotation of the range, extended by the identity. -/
private def extend (S : Matrix n m ℂ) (hS : Sᴴ * S = 1) (U : UG m) : UG n :=
  ⟨S * (U : Matrix m m ℂ) * Sᴴ + (1 - S * Sᴴ), by
    have hU : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 := mem_unitaryGroup_iff'.mp U.2
    have h1 : (S * (U : Matrix m m ℂ) * Sᴴ)ᴴ * (S * (U : Matrix m m ℂ) * Sᴴ) = S * Sᴴ := by
      calc _ = S * ((U : Matrix m m ℂ)ᴴ * (Sᴴ * S) * (U : Matrix m m ℂ)) * Sᴴ := by
            simp only [conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]
        _ = _ := by rw [hS, Matrix.mul_one, hU, Matrix.mul_one]
    have h2 : S * Sᴴ * (S * Sᴴ) = S * Sᴴ := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc Sᴴ, hS, Matrix.one_mul]
    have h3 : S * Sᴴ * (S * (U : Matrix m m ℂ) * Sᴴ) = S * (U : Matrix m m ℂ) * Sᴴ := by
      calc _ = S * (Sᴴ * S) * (U : Matrix m m ℂ) * Sᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [hS, Matrix.mul_one]
    have h4 : (S * (U : Matrix m m ℂ) * Sᴴ)ᴴ * (S * Sᴴ) = (S * (U : Matrix m m ℂ) * Sᴴ)ᴴ := by
      have h := congrArg conjTranspose h3
      rwa [conjTranspose_mul, conjTranspose_mul S Sᴴ, conjTranspose_conjTranspose] at h
    have h5 : (1 - S * Sᴴ)ᴴ = 1 - S * Sᴴ := by
      rw [conjTranspose_sub, conjTranspose_one, conjTranspose_mul, conjTranspose_conjTranspose]
    rw [mem_unitaryGroup_iff', star_eq_conjTranspose, conjTranspose_add, h5, Matrix.add_mul,
      Matrix.mul_add, Matrix.mul_add, h1, Matrix.mul_sub, h4, Matrix.sub_mul, h3, Matrix.mul_sub,
      Matrix.sub_mul, Matrix.sub_mul, h2]
    simp⟩

private theorem adj_extend {S : Matrix n m ℂ} (hS : Sᴴ * S = 1) (U : UG m) (x : n → ℂ) :
    Sᴴ *ᵥ rot (extend S hS U) x = rot U (Sᴴ *ᵥ x) := by
  rw [rot, rot, mulVec_mulVec, mulVec_mulVec]
  congr 1
  show Sᴴ * (S * (U : Matrix m m ℂ) * Sᴴ + (1 - S * Sᴴ)) = _
  rw [Matrix.mul_add, Matrix.mul_sub, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    hS, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, sub_self, add_zero]

private theorem coe_iso (U : UG m) : (U : Matrix m m ℂ)ᴴ * (U : Matrix m m ℂ) = 1 :=
  mem_unitaryGroup_iff'.mp U.2

private theorem bounded_of_continuous {f : UG n → ℝ} (hf : Continuous f) :
    ∃ C, ∀ V, ‖f V‖ ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact ⟨C, fun V => hC V (Set.mem_univ V)⟩

private theorem continuous_rot_left (x : n → ℂ) : Continuous fun V : UG n => rot V x :=
  continuous_rot.comp (continuous_id.prodMk continuous_const)

/-- The mean of a function over the images of the unit vectors does not depend on the start. -/
private theorem integral_start {ψ φ : m → ℂ} (hψ : Normed ψ) (hφ : Normed φ)
    (F : (m → ℂ) → ℝ) : ∫ U, F (rot U φ) ∂haarU m = ∫ U, F (rot U ψ) ∂haarU m := by
  obtain ⟨R, hR⟩ := exists_rot hψ hφ
  simp_rw [← hR, ← rot_mul]
  exact integral_mul_right_eq_self (fun U => F (rot U ψ)) R

section Average

variable {S : Matrix n m ℂ} {ρ : Matrix n n ℂ} {e : n → ℂ} {ψ : m → ℂ} {F : (n → ℂ) → ℝ}

private def wt (ρ : Matrix n n ℂ) (e : n → ℂ) (V : UG n) : ℝ :=
  Fintype.card n * (star (rot V e) ⬝ᵥ (ρ *ᵥ rot V e)).re

private def avg (S : Matrix n m ℂ) (ρ : Matrix n n ℂ) (e : n → ℂ) (ψ : m → ℂ) (F : (n → ℂ) → ℝ)
    (U : UG m) (V : UG n) : ℝ :=
  wt ρ e V * F (S *ᵥ rot U (unitize ψ (Sᴴ *ᵥ rot V e)))

private theorem continuous_wt (ρ : Matrix n n ℂ) (e : n → ℂ) : Continuous (wt ρ e) := by
  have h : Continuous fun x : n → ℂ => (star x ⬝ᵥ (ρ *ᵥ x)).re :=
    Complex.continuous_re.comp (by simp only [dotProduct, mulVec, Pi.star_apply]; fun_prop)
  exact continuous_const.mul (h.comp (continuous_rot_left e))

private theorem wt_range (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] (V : UG n) :
    wt ρ e V = Fintype.card n *
      ((Fintype.card m : ℝ)⁻¹ * (star (Sᴴ *ᵥ rot V e) ⬝ᵥ (Sᴴ *ᵥ rot V e)).re) := by
  have hr : (Fintype.card m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have h : star (rot V e) ⬝ᵥ (ρ *ᵥ rot V e) = (((Fintype.card m : ℝ)⁻¹ : ℝ) : ℂ) *
      (star (Sᴴ *ᵥ rot V e) ⬝ᵥ (Sᴴ *ᵥ rot V e)) := by
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_conjTranspose, hS',
      smul_mulVec, dotProduct_smul, smul_eq_mul]
    push_cast
    rw [inv_mul_cancel_left₀ hr]
  rw [wt, h, Complex.re_ofReal_mul]

/-- Rotating the range is the same as rotating the whole space. -/
private theorem avg_extend (hS : Sᴴ * S = 1) (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ)
    [Nonempty m] (U : UG m) (V : UG n) :
    avg S ρ e ψ F 1 (extend S hS U * V) = avg S ρ e ψ F U V := by
  have h1 : Sᴴ *ᵥ rot (extend S hS U * V) e = rot U (Sᴴ *ᵥ rot V e) := by
    rw [rot_mul, adj_extend]
  have hw : wt ρ e (extend S hS U * V) = wt ρ e V := by
    rw [wt_range hS', wt_range hS', h1, rot, iso_dot (coe_iso U)]
  unfold avg
  rw [hw, h1]
  by_cases hz : Sᴴ *ᵥ rot V e = 0
  · have h0 : wt ρ e V = 0 := by rw [wt_range hS', hz]; simp
    rw [h0, zero_mul, zero_mul]
  · have h2 : unitize ψ (rot U (Sᴴ *ᵥ rot V e)) = rot U (unitize ψ (Sᴴ *ᵥ rot V e)) :=
      unitize_iso (coe_iso U) ψ ψ hz
    have h3 : ∀ y : m → ℂ, rot 1 y = y := fun y => by simp [rot]
    rw [h2, h3]

private theorem measurable_avg (hF : Continuous F) :
    Measurable fun p : UG m × UG n => avg S ρ e ψ F p.1 p.2 := by
  have h1 : Measurable fun p : UG m × (m → ℂ) => F (S *ᵥ rot p.1 p.2) :=
    (hF.comp (Continuous.matrix_mulVec continuous_const continuous_rot)).measurable
  have h2 : Measurable fun V : UG n => Sᴴ *ᵥ rot V e :=
    (Continuous.matrix_mulVec continuous_const (continuous_rot_left e)).measurable
  have h3 : Measurable fun p : UG m × UG n => (p.1, unitize ψ (Sᴴ *ᵥ rot p.2 e)) :=
    measurable_fst.prodMk (((measurable_unitize ψ).comp h2).comp measurable_snd)
  have h4 := h1.comp h3
  exact ((continuous_wt ρ e).measurable.comp measurable_snd).mul h4

private theorem integrable_avg (hψ : Normed ψ) (hF : Continuous F) :
    Integrable (fun p : UG m × UG n => avg S ρ e ψ F p.1 p.2) ((haarU m).prod (haarU n)) := by
  obtain ⟨C1, h1⟩ := bounded_of_continuous (continuous_wt ρ e)
  obtain ⟨C2, h2⟩ := bounded_of_continuous (n := m) (f := fun U => F (S *ᵥ rot U ψ))
    (hF.comp (Continuous.matrix_mulVec continuous_const (continuous_rot_left ψ)))
  refine Integrable.of_bound (C := C1 * C2) (measurable_avg hF).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  obtain ⟨R, hR⟩ := exists_rot hψ (normed_unitize hψ (Sᴴ *ᵥ rot p.2 e))
  have h3 := h2 (p.1 * R)
  rw [rot_mul, hR] at h3
  rw [avg, norm_mul]
  exact mul_le_mul (h1 _) h3 (norm_nonneg _) ((norm_nonneg _).trans (h1 p.2))

/-- The Scrooge ensemble of a normalised projector is the uniform ensemble of its range. -/
private theorem integral_range (hρ : IsState ρ) (he : Normed e) (hψ : Normed ψ)
    (hS : Sᴴ * S = 1) (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m]
    (hF : Continuous F) :
    ∫ V, wt ρ e V * F (S *ᵥ unitize ψ (Sᴴ *ᵥ rot V e)) ∂haarU n =
      ∫ U, F (S *ᵥ rot U ψ) ∂haarU m := by
  have h1 : ∀ U : UG m, ∫ V, avg S ρ e ψ F U V ∂haarU n = ∫ V, avg S ρ e ψ F 1 V ∂haarU n := by
    intro U
    simp_rw [← avg_extend (e := e) (ψ := ψ) (F := F) hS hS' U]
    exact integral_mul_left_eq_self (fun V => avg S ρ e ψ F 1 V) (extend S hS U)
  have h2 : ∀ V : UG n, ∫ U, avg S ρ e ψ F U V ∂haarU m =
      wt ρ e V * ∫ U, F (S *ᵥ rot U ψ) ∂haarU m := by
    intro V
    unfold avg
    rw [integral_const_mul]
    congr 1
    exact integral_start hψ (normed_unitize hψ _) fun y => F (S *ᵥ y)
  have h3 : ∀ V : UG n, wt ρ e V * F (S *ᵥ unitize ψ (Sᴴ *ᵥ rot V e)) = avg S ρ e ψ F 1 V := by
    intro V
    simp [avg, rot]
  calc ∫ V, wt ρ e V * F (S *ᵥ unitize ψ (Sᴴ *ᵥ rot V e)) ∂haarU n
      = ∫ V, avg S ρ e ψ F 1 V ∂haarU n := by simp_rw [h3]
    _ = ∫ U, ∫ V, avg S ρ e ψ F U V ∂haarU n ∂haarU m := by simp_rw [h1]; simp
    _ = ∫ V, ∫ U, avg S ρ e ψ F U V ∂haarU m ∂haarU n :=
        integral_integral_swap (integrable_avg hψ hF)
    _ = ∫ U, F (S *ᵥ rot U ψ) ∂haarU m := by
        simp_rw [h2]
        have h4 : ∫ V, wt ρ e V ∂haarU n = 1 := integral_weight hρ he
        rw [integral_mul_const, h4, one_mul]

end Average

/-- The Scrooge ensemble of a normalised projector scores as a random unit vector of its range. -/
theorem scrooge_range {S : Matrix n m ℂ} {ρ : Matrix n n ℂ} (hρ : IsState ρ) {e : n → ℂ}
    (he : Normed e) {ψ : m → ℂ} (hψ : Normed ψ) (hS : Sᴴ * S = 1)
    (hS' : S * Sᴴ = (Fintype.card m : ℂ) • ρ) [Nonempty m] {k : ℕ}
    (O : Matrix (Fin k → n) (Fin k → n) ℂ) (V : UG n) :
    (scrooge ρ hρ e he).score O V = ∫ U, score O (rot V (S *ᵥ rot U ψ)) ∂haarU m := by
  have hF : Continuous fun y : n → ℂ => score O (rot V y) :=
    (continuous_score O).comp (Continuous.matrix_mulVec continuous_const continuous_id)
  rw [scrooge_score hρ he, ← integral_range hρ he hψ hS hS' hF]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U =>
    weighted_range hS hS' e ψ (fun y => score O (rot V y)) (rot U e))

/-! ### Statements for density matrices -/

/-- Every Hermitian projector is `S Sᴴ` for an isometry `S`. -/
private theorem exists_iso {Q : Matrix n n ℂ} (hH : Q.IsHermitian) (hP : Q * Q = Q) :
    ∃ (m : Type) (_ : Fintype m) (_ : DecidableEq m) (S : Matrix n m ℂ),
      Sᴴ * S = 1 ∧ S * Sᴴ = Q := by
  set U : Matrix n n ℂ := (hH.eigenvectorUnitary : Matrix n n ℂ) with hUdef
  have hU : Uᴴ * U = 1 := mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  set D : Matrix n n ℂ := diagonal fun i => (hH.eigenvalues i : ℂ) with hDdef
  have hD : Q = U * D * Uᴴ := by
    have h := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at h
    exact h
  have hD2 : D * D = D := by
    have h : Uᴴ * Q * U = D := by
      calc Uᴴ * Q * U = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hD]; simp only [Matrix.mul_assoc]
        _ = D := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hU' : U * Uᴴ = 1 := mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    calc D * D = Uᴴ * Q * (U * Uᴴ) * Q * U := by
          conv_lhs => rw [← h]
          simp only [Matrix.mul_assoc]
      _ = Uᴴ * (Q * Q) * U := by rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = D := by rw [hP, h]
  have hev : ∀ i, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have h := congrFun (congrFun hD2 i) i
    rw [hDdef, diagonal_mul_diagonal, diagonal_apply_eq, diagonal_apply_eq] at h
    have h' : hH.eigenvalues i * hH.eigenvalues i = hH.eigenvalues i := by exact_mod_cast h
    have h2 : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by rw [mul_sub, h']; ring
    rcases mul_eq_zero.mp h2 with h3 | h3
    · exact Or.inl h3
    · exact Or.inr (by linarith)
  refine ⟨{i // hH.eigenvalues i = 1}, inferInstance, inferInstance,
    U.submatrix id Subtype.val, ?_, ?_⟩
  · ext i j
    have h := congrFun (congrFun hU i.1) j.1
    rw [Matrix.mul_apply] at h ⊢
    simpa [Matrix.one_apply, Subtype.ext_iff] using h
  · ext i j
    refine Eq.trans ?_ (congrFun (congrFun hD i) j).symm
    rw [Matrix.mul_apply, Matrix.mul_apply]
    simp only [hDdef, mul_diagonal, submatrix_apply, conjTranspose_apply, id]
    rw [← Finset.sum_subtype (univ.filter fun k => hH.eigenvalues k = 1) (by simp)
      fun k => U i k * star (U j k), Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases hev k with h | h <;> simp [h]

/-- A density matrix with discrete Pauli means is a normalised projector. -/
theorem sq_of_discrete {ρ : Matrix (Word W) (Word W) ℂ} (hρ : IsState ρ) (hd : DiscreteM ρ) :
    (ρ.rank : ℂ) • (ρ * ρ) = ρ := by
  have h0 : ρ.trace ≠ 0 := by rw [hρ.2]; exact one_ne_zero
  have h1 := Clifford.purM_mul_rank hρ.1 hd h0
  rw [Clifford.purM_eq_card hd h0, Clifford.supported_univ, Finset.inter_univ, Finset.card_univ]
    at h1
  have h2 : ((stabM ρ).card : ℂ) * ρ.rank = 2 ^ Fintype.card W := by
    have h : ((stabM ρ).card : ℝ) * ρ.rank = 2 ^ Fintype.card W := by
      field_simp at h1
      exact h1
    exact_mod_cast h
  have h3 : ∀ a : Label W, (pauli a * ρ).trace • (pauli a * ρ) =
      if a ∈ stabM ρ then ρ else 0 := by
    intro a
    split_ifs with ha
    · obtain ⟨e, he⟩ := Clifford.stabM_eigen hρ.1 hd hρ.2 ha
      rw [he, trace_smul, hρ.2, smul_smul]
      cases e <;> simp [sgn]
    · simp only [stabM, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at ha
      rw [ha, zero_smul]
  have h4 : ρ * ρ = ((2 : ℂ) ^ Fintype.card W)⁻¹ • ((stabM ρ).card : ℂ) • ρ := by
    have h5 := congrArg (· * ρ) (Clifford.expand ρ)
    simp only [Matrix.smul_mul, Finset.sum_mul, h3, Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_const] at h5
    rw [h5, ← Nat.cast_smul_eq_nsmul ℂ]
  have h6 : (2 : ℂ) ^ Fintype.card W ≠ 0 := pow_ne_zero _ two_ne_zero
  have h7 : (ρ.rank : ℂ) * ((2 : ℂ) ^ Fintype.card W)⁻¹ * (stabM ρ).card = 1 := by
    rw [mul_right_comm, mul_comm (ρ.rank : ℂ), h2, mul_inv_cancel₀ h6]
  rw [h4, smul_smul, smul_smul, h7, one_smul]

private theorem exists_normed (m : Type) [Fintype m] [DecidableEq m] [Nonempty m] :
    ∃ ψ : m → ℂ, Normed ψ :=
  ⟨Pi.single (Classical.arbitrary m) 1, by simp [Normed]⟩

/-- The Scrooge ensemble of a density matrix whose Pauli means are zero or plus or minus one, that
is of a stabilizer code state, scores `4 / (r + 3)` on the four-copy test, where `r` is the rank. -/
theorem scrooge_test {ρ : Matrix (Word W) (Word W) ℂ} (hρ : IsState ρ) (hd : DiscreteM ρ)
    {e : Word W → ℂ} (he : Normed e) :
    (scrooge ρ hρ e he).score (test univ) 1 = 4 / ((ρ.rank : ℝ) + 3) := by
  have hsq := sq_of_discrete hρ hd
  have hH : ((ρ.rank : ℂ) • ρ).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, hρ.1.isHermitian.eq, Complex.star_def,
      Complex.conj_natCast]
  obtain ⟨m, _, _, S, hS, hS'⟩ := exists_iso hH (by
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq])
  have hr : Fintype.card m = ρ.rank := by
    have h := congrArg trace hS'
    rw [Matrix.trace_mul_comm, hS, trace_one, trace_smul, hρ.2, smul_eq_mul, mul_one] at h
    exact_mod_cast h
  have h0 : ρ.rank ≠ 0 := by
    intro h
    rw [h, Nat.cast_zero, zero_smul] at hsq
    have h' := hρ.2
    rw [← hsq, trace_zero] at h'
    exact zero_ne_one h'
  have : Nonempty m := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨ψ, hψ⟩ := exists_normed m
  rw [← hr] at hS' ⊢
  rw [scrooge_range hρ he hψ hS hS']
  have h1 : ∀ y : Word W → ℂ, rot 1 y = y := fun y => by simp [rot]
  simp_rw [h1]
  exact integral_code hρ hd hS hS' hψ

/-- A normalised projector of trace `r ≥ 1` is a density matrix. -/
theorem isState_code {Q : Matrix n n ℂ} (hH : Q.IsHermitian) (hP : Q * Q = Q) {r : ℕ}
    (ht : Q.trace = r) (hr : 1 ≤ r) : IsState ((r : ℂ)⁻¹ • Q) := by
  constructor
  · have h := posSemidef_conjTranspose_mul_self Q
    rw [hH.eq, hP] at h
    exact h.smul (by rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
                     positivity)
  · rw [trace_smul, ht, smul_eq_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega))]

private theorem rank_code {Q : Matrix n n ℂ} (hH : Q.IsHermitian) (hP : Q * Q = Q) {r : ℕ}
    (ht : Q.trace = r) (hr : 1 ≤ r) : ((r : ℂ)⁻¹ • Q).rank = r := by
  obtain ⟨m, _, _, S, hS, hS'⟩ := exists_iso hH hP
  have h1 : Fintype.card m = r := by
    rw [← hS', Matrix.trace_mul_comm, hS, trace_one] at ht
    exact_mod_cast ht
  rw [rank_smul_of_mem_nonZeroDivisors Q (mem_nonZeroDivisors_of_ne_zero
    (inv_ne_zero (Nat.cast_ne_zero.mpr (by omega)))), ← hS', rank_self_mul_conjTranspose,
    ← rank_conjTranspose_mul_self, hS, rank_one, h1]

/-- The same for the normalised projector on a stabilizer code of dimension `r`. -/
theorem scrooge_code {Q : Matrix (Word W) (Word W) ℂ} (hH : Q.IsHermitian) (hP : Q * Q = Q)
    {r : ℕ} (ht : Q.trace = r) (hr : 1 ≤ r) (hd : DiscreteM Q) {e : Word W → ℂ}
    (he : Normed e) :
    (scrooge ((r : ℂ)⁻¹ • Q) (isState_code hH hP ht hr) e he).score (test univ) 1 =
      4 / ((r : ℝ) + 3) := by
  rw [scrooge_test _ (hd.smul _) he, rank_code hH hP ht hr]

/-- Every stabilizer state scores one on the four-copy test. -/
theorem moment_stab {ϕ : Matrix (Word W) (Word W) ℂ} (h : IsStab ϕ) :
    moment 4 (test univ) ϕ = 1 := by
  obtain ⟨hH, hP, ht, hd⟩ := h
  have hpos : ϕ.PosSemidef := by
    have h := posSemidef_conjTranspose_mul_self ϕ
    rwa [hH.eq, hP] at h
  have h1 := Clifford.purM_mul_rank hpos hd (by rw [ht]; exact one_ne_zero)
  have h2 := Clifford.flat hpos hd
  rw [hP, ht, one_mul, one_pow] at h2
  have h3 : (ϕ.rank : ℝ) = 1 := by exact_mod_cast h2
  rw [h3, mul_one] at h1
  rw [Clifford.moment_test_eq hd ht, h1, Complex.ofReal_one]

/-- Every stabilizer vector scores one on the four-copy test. -/
theorem score_stab {x : Word W → ℂ} (h : IsStab (vecMulVec x (star x))) :
    score (test univ) x = 1 := by
  rw [score_eq_moment, moment_stab h, Complex.one_re]

/-- The benchmark of the four-copy test: a uniformly random unit vector of the whole space scores
`4 / (2 ^ |W| + 3)`. -/
theorem bench_test : bench (test (univ : Finset W)) = 4 / ((2 : ℝ) ^ Fintype.card W + 3) := by
  have hc : Fintype.card (Word W) = 2 ^ Fintype.card W := by simp [Word]
  have h0 : (Fintype.card (Word W) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hd : DiscreteM (1 : Matrix (Word W) (Word W) ℂ) := by
    intro a
    rw [Matrix.mul_one, Clifford.trace_pauli, trace_one, hc]
    by_cases ha : a = 0
    · right; left; rw [if_pos ha]; push_cast; rfl
    · left; rw [if_neg ha]
  have hρ : IsState (((Fintype.card (Word W) : ℕ) : ℂ)⁻¹ • (1 : Matrix (Word W) (Word W) ℂ)) :=
    isState_code isHermitian_one (Matrix.one_mul 1) trace_one Fintype.card_pos
  obtain ⟨ψ, hψ⟩ := exists_normed (Word W)
  have h := integral_code hρ (hd.smul _) (S := (1 : Matrix (Word W) (Word W) ℂ))
    (by rw [conjTranspose_one, Matrix.one_mul])
    (by rw [conjTranspose_one, Matrix.one_mul, smul_smul, mul_inv_cancel₀ h0, one_smul]) hψ
  simp_rw [one_mulVec] at h
  rw [integral_score _ hψ, hc] at h
  rw [h]
  push_cast
  rfl

end A43.Typical
