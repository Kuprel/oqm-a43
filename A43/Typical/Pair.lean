import A43.Typical.PairRotate

/-!
# The pair estimate

Two unit vectors are rotated by the same Haar random unitary matrix. The mean product of their
scores is at most the square of the benchmark times `1 + k / (D - 1)` plus a constant times their
squared overlap.

The mean product is a sum over `j` of `r ^ (2 j) (1 - r ^ 2) ^ (k - j)` times a nonnegative number,
where `r` is the overlap. At `r = 0` it is bounded by comparison with two independent random
vectors, whose mean product is the square of the benchmark. At `r ^ 2 = 1 / 2` it is bounded by the
second moment of one score, and this bounds every coefficient.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Typical
open Finset Matrix MeasureTheory
open scoped ComplexOrder
variable {n : Type} [Fintype n] [DecidableEq n]

/-! ### The law of the overlap with a basis vector -/

/-- The score of a diagonal test. -/
theorem score_diagonal {k : ℕ} (g : n → ℝ) (x : n → ℂ) :
    score (diagonal fun I : Fin k → n => ((∏ a, g (I a) : ℝ) : ℂ)) x =
      (∑ i, g i * ‖x i‖ ^ 2) ^ k := by
  have h : star (kvec k x) ⬝ᵥ ((diagonal fun I : Fin k → n => ((∏ a, g (I a) : ℝ) : ℂ)) *ᵥ
      kvec k x) = (((∑ i, g i * ‖x i‖ ^ 2) ^ k : ℝ) : ℂ) := by
    rw [Fintype.sum_pow]
    push_cast
    refine sum_congr rfl fun I _ => ?_
    rw [mulVec_diagonal, Pi.star_apply, kvec, star_prod, prod_mul_distrib, mul_left_comm,
      ← prod_mul_distrib]
    congr 1
    exact prod_congr rfl fun a _ => by rw [Complex.star_def, Complex.conj_mul']
  rw [score, h, Complex.ofReal_re]

/-- The symmetric trace of the identity is the dimension of the symmetric subspace. -/
theorem symTr_one [Nonempty n] (k : ℕ) :
    symTr (1 : Matrix (Fin k → n) (Fin k → n) ℂ) = dsym (Fintype.card n) k := by
  obtain ⟨i⟩ := ‹Nonempty n›
  have h1 := integral_score (1 : Matrix (Fin k → n) (Fin k → n) ℂ) (normed_single i)
  have h2 : ∀ x : n → ℂ, Normed x → score (1 : Matrix (Fin k → n) (Fin k → n) ℂ) x = 1 := by
    intro x hx
    have := score_diagonal (k := k) (fun _ : n => 1) x
    simp only [prod_const_one, Complex.ofReal_one, one_mul, (normed_iff_sum x).1 hx, one_pow,
      diagonal_one] at this
    exact this
  simp only [h2 _ (normed_rot (normed_single i) _)] at h1
  have hd : (dsym (Fintype.card n) k : ℝ) ≠ 0 := by
    exact_mod_cast (dsym_pos (Fintype.card_pos_iff.2 ⟨i⟩) k).ne'
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one] at h1
  rw [bench, eq_div_iff hd, one_mul] at h1
  exact h1.symm

/-- The test that no copy is in the basis state `i₀`. -/
def offTest (k : ℕ) (i₀ : n) : Matrix (Fin k → n) (Fin k → n) ℂ :=
  diagonal fun I => ((∏ a, (if I a = i₀ then 0 else 1 : ℝ) : ℝ) : ℂ)

theorem score_offTest (k : ℕ) (i₀ : n) {x : n → ℂ} (hx : Normed x) :
    score (offTest k i₀) x = (1 - ‖x i₀‖ ^ 2) ^ k := by
  rw [offTest, score_diagonal fun i => if i = i₀ then (0 : ℝ) else 1]
  congr 1
  have h1 : ∑ i ∈ univ.erase i₀, (if i = i₀ then (0 : ℝ) else 1) * ‖x i‖ ^ 2 =
      ∑ i ∈ univ.erase i₀, ‖x i‖ ^ 2 :=
    sum_congr rfl fun i hi => by rw [if_neg (ne_of_mem_erase hi), one_mul]
  have h2 := add_sum_erase univ (fun i => ‖x i‖ ^ 2) (mem_univ i₀)
  rw [(normed_iff_sum x).1 hx] at h2
  rw [← sum_erase univ (a := i₀) (by simp), h1]
  linarith

theorem symTr_offTest (hD : 2 ≤ Fintype.card n) (k : ℕ) (i₀ : n) :
    symTr (offTest k i₀) = dsym (Fintype.card n - 1) k := by
  have hc : Fintype.card {i // i ≠ i₀} = Fintype.card n - 1 := by simp
  have : Nonempty {i // i ≠ i₀} := Fintype.card_pos_iff.1 (by omega)
  rw [← hc, ← symTr_one, symTr, symTr]
  congr 1
  refine sum_congr rfl fun π _ => ?_
  congr 1
  symm
  refine Fintype.sum_of_injective (fun (J : Fin k → {i // i ≠ i₀}) a => (J a).1) ?_ _ _ ?_ ?_
  · intro J J' h
    funext a
    exact Subtype.ext (congrFun h a)
  · intro I hI
    have : ∃ a, I a = i₀ := by
      by_contra hne
      push Not at hne
      exact hI ⟨fun a => ⟨I a, hne a⟩, rfl⟩
    obtain ⟨a, ha⟩ := this
    rw [offTest, diagonal_apply]
    split_ifs
    · rw [prod_eq_zero (mem_univ a) (by rw [if_pos ha]), Complex.ofReal_zero]
    · rfl
  · intro J
    rw [offTest, diagonal_apply, one_apply]
    have h : J = J ∘ π ↔ (fun a => (J a).1) = (fun a => (J a).1) ∘ π := by
      constructor
      · intro h; funext a; exact congrArg Subtype.val (congrFun h a)
      · intro h; funext a; exact Subtype.ext (congrFun h a)
    refine if_congr h ?_ rfl
    simp [(J _).2]

theorem dsym_pred {D : ℕ} (hD : 2 ≤ D) (k : ℕ) :
    (dsym (D - 1) k : ℝ) * (1 + k / (D - 1)) = dsym D k := by
  have h := Nat.choose_mul_succ_eq (D - 1 + k - 1) k
  have h1 : D - 1 + k - 1 + 1 = D + k - 1 := by omega
  have h2 : D + k - 1 - k = D - 1 := by omega
  rw [h1, h2] at h
  have h3 : (dsym (D - 1) k : ℝ) * ((D + k - 1 : ℕ) : ℝ) = dsym D k * ((D - 1 : ℕ) : ℝ) := by
    exact_mod_cast h
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)] at h3
  push_cast at h3
  have h4 : (0 : ℝ) < D - 1 := by
    have : (2 : ℝ) ≤ D := by exact_mod_cast hD
    linarith
  field_simp
  linarith

/-! ### The orthogonal case -/

/-- The mean product of the scores of a fixed and an independent random vector. -/
theorem integral_independent {k : ℕ} (O : Matrix (Fin k → n) (Fin k → n) ℂ) {ψ φ : n → ℂ}
    (hψ : Normed ψ) (hφ : Normed φ) :
    Integrable (fun U => ∫ V, score O (rot V ψ) * score O (rot V (rot U φ)) ∂haarU n) (haarU n) ∧
    ∫ U, ∫ V, score O (rot V ψ) * score O (rot V (rot U φ)) ∂haarU n ∂haarU n = bench O ^ 2 := by
  have hc : Continuous fun p : UG n × UG n =>
      score O (rot p.2 ψ) * score O (rot p.2 (rot p.1 φ)) := by
    refine ((continuous_score_rot O ψ).comp continuous_snd).mul ((continuous_score O).comp ?_)
    exact continuous_rot.comp (continuous_snd.prodMk ((continuous_rot_vec φ).comp continuous_fst))
  have hi : Integrable (fun p : UG n × UG n =>
      score O (rot p.2 ψ) * score O (rot p.2 (rot p.1 φ))) ((haarU n).prod (haarU n)) :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hi.integral_prod_left, ?_⟩
  rw [integral_integral_swap hi]
  have h1 : ∀ V : UG n, ∫ U, score O (rot V ψ) * score O (rot V (rot U φ)) ∂haarU n =
      score O (rot V ψ) * bench O := by
    intro V
    rw [integral_const_mul]
    congr 1
    simp only [← rot_mul]
    rw [integral_mul_left_eq_self (fun U => score O (rot U φ)) V, integral_score O hφ]
  simp only [h1]
  rw [integral_mul_const, integral_score O hψ, sq]

/-- Two orthogonal unit vectors rotated together. -/
theorem coef_zero_le {k : ℕ} (hD : 2 ≤ Fintype.card n) {O : Matrix (Fin k → n) (Fin k → n) ℂ}
    (hO : O.PosSemidef) {ψ z : n → ℂ} (hψ : Normed ψ) (hz : Normed z) (h : star ψ ⬝ᵥ z = 0) :
    coef O 0 ψ z ≤ bench O ^ 2 * (1 + k / (Fintype.card n - 1)) := by
  obtain ⟨i₀, i₁, hi⟩ := Fintype.exists_pair_of_one_lt_card (α := n) (by omega)
  set e : n → ℂ := Pi.single i₀ 1 with he
  have hen : Normed e := normed_single i₀
  have hlow : ∀ φ : n → ℂ, Normed φ → score (offTest k i₀) φ * coef O 0 ψ z ≤
      ∫ V, score O (rot V e) * score O (rot V φ) ∂haarU n := by
    intro φ hφ
    obtain ⟨w, b, hw, hew, hs, hb⟩ := exists_split hD hen hφ
    have h1 : coef O 0 ψ z = coef O 0 e w := by
      rw [coef_zero, coef_zero]
      exact integral_pair_eq hD hψ hz h hen hw hew fun u v => score O u * score O v
    have h2 : star e ⬝ᵥ φ = φ i₀ := by simp [he]
    rw [h1, hs, pair_expansion hD O hen hw hew, ← hs, score_offTest k i₀ hφ]
    refine le_trans (le_of_eq ?_) (single_le_sum (f := fun j => ‖star e ⬝ᵥ φ‖ ^ (2 * j) *
      ‖b‖ ^ (2 * (k - j)) * coef O j e w) (fun j _ => mul_nonneg (by positivity)
        (coef_nonneg hO j e w)) (mem_range.2 (Nat.succ_pos k)))
    rw [h2] at hb
    simp only [mul_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [pow_mul, hb]
  obtain ⟨hint, hval⟩ := integral_independent O hen hen
  have h3 : ∫ U, score (offTest k i₀) (rot U e) * coef O 0 ψ z ∂haarU n ≤ bench O ^ 2 := by
    rw [← hval]
    exact integral_mono
      ((integrable_of_continuous (continuous_score_rot (offTest k i₀) e)).mul_const _) hint
      fun U => hlow _ (normed_rot hen U)
  rw [integral_mul_const, integral_score _ hen, bench, symTr_offTest hD] at h3
  have hd : (0 : ℝ) < dsym (Fintype.card n) k := by exact_mod_cast dsym_pos (by omega) k
  have hd' : (0 : ℝ) < dsym (Fintype.card n - 1) k := by exact_mod_cast dsym_pos (by omega) k
  have hp := dsym_pred hD k
  have hf : (0 : ℝ) < 1 + k / (Fintype.card n - 1) := by
    have : (2 : ℝ) ≤ Fintype.card n := by exact_mod_cast hD
    have : (0 : ℝ) < (Fintype.card n : ℝ) - 1 := by linarith
    positivity
  have h4 : (dsym (Fintype.card n - 1) k : ℝ) / dsym (Fintype.card n) k =
      (1 + (k : ℝ) / ((Fintype.card n : ℝ) - 1))⁻¹ := by
    rw [← hp]; field_simp
  rw [h4, inv_mul_le_iff₀ hf] at h3
  linarith

/-! ### The other coefficients -/

/-- The mean product of two scores is at most the second moment of one score. -/
theorem pair_le_second {k : ℕ} (hD : 0 < Fintype.card n)
    {O : Matrix (Fin k → n) (Fin k → n) ℂ} (hO : O.PosSemidef) {ψ φ : n → ℂ} (hψ : Normed ψ)
    (hφ : Normed φ) :
    ∫ V, score O (rot V ψ) * score O (rot V φ) ∂haarU n ≤ (2 * k).factorial * bench O ^ 2 := by
  have h1 := integral_score_sq_le hD hO hψ
  have h2 := integral_score_sq_le hD hO hφ
  have c1 := continuous_score_rot O ψ
  have c2 := continuous_score_rot O φ
  have i1 : Integrable (fun V : UG n => score O (rot V ψ) ^ 2) (haarU n) :=
    integrable_of_continuous (c1.pow 2)
  have i2 : Integrable (fun V : UG n => score O (rot V φ) ^ 2) (haarU n) :=
    integrable_of_continuous (c2.pow 2)
  have h3 : ∫ V, score O (rot V ψ) * score O (rot V φ) ∂haarU n ≤
      ∫ V, 2⁻¹ * (score O (rot V ψ) ^ 2 + score O (rot V φ) ^ 2) ∂haarU n := by
    refine integral_mono (integrable_of_continuous (c1.mul c2)) ((i1.add i2).const_mul _) ?_
    intro V
    have := sq_nonneg (score O (rot V ψ) - score O (rot V φ))
    dsimp only
    linarith
  rw [integral_const_mul, integral_add i1 i2] at h3
  linarith

theorem sum_coef_le {k : ℕ} (hD : 2 ≤ Fintype.card n) {O : Matrix (Fin k → n) (Fin k → n) ℂ}
    (hO : O.PosSemidef) {ψ z : n → ℂ} (hψ : Normed ψ) (hz : Normed z) (h : star ψ ⬝ᵥ z = 0) :
    ∑ j ∈ range (k + 1), coef O j ψ z ≤ 2 ^ k * ((2 * k).factorial * bench O ^ 2) := by
  set s : ℂ := ((Real.sqrt 2⁻¹ : ℝ) : ℂ) with hs
  have hs2 : ‖s‖ ^ 2 = 2⁻¹ := by
    rw [hs, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by norm_num)]
  have hsc : s * star s = 2⁻¹ := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, hs2]
    norm_num
  have hzψ : star z ⬝ᵥ ψ = 0 := by
    rw [star_dotProduct, h, star_zero]
  have hφ : Normed (s • ψ + s • z) := by
    have h1 : star ψ ⬝ᵥ ψ = 1 := hψ
    have h2 : star z ⬝ᵥ z = 1 := hz
    rw [Normed, star_add, star_smul, star_smul]
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, h, hzψ, h1, h2,
      smul_eq_mul, mul_zero, mul_one, add_zero, zero_add]
    rw [hsc]
    norm_num
  have h1 := pair_le_second (by omega) hO hψ hφ
  rw [pair_expansion hD O hψ hz h] at h1
  have h2 : ∀ j ∈ range (k + 1), ‖s‖ ^ (2 * j) * ‖s‖ ^ (2 * (k - j)) * coef O j ψ z =
      (2 ^ k)⁻¹ * coef O j ψ z := by
    intro j hj
    rw [mem_range] at hj
    rw [pow_mul, pow_mul, hs2, ← pow_add, show j + (k - j) = k by omega, inv_pow]
  rw [sum_congr rfl h2, ← mul_sum, inv_mul_le_iff₀ (by positivity)] at h1
  exact h1

/-- Two states rotated together. -/
theorem pair_le {k : ℕ} (hD : 2 ≤ Fintype.card n) {O : Matrix (Fin k → n) (Fin k → n) ℂ}
    (hO : O.PosSemidef) {ψ φ : n → ℂ} (hψ : Normed ψ) (hφ : Normed φ) :
    ∫ V, score O (rot V ψ) * score O (rot V φ) ∂haarU n ≤
      bench O ^ 2 * (1 + k / (Fintype.card n - 1) + pairConst k * ‖star ψ ⬝ᵥ φ‖ ^ 2) := by
  obtain ⟨z, b, hz, hψz, hs, hb⟩ := exists_split hD hψ hφ
  set c := star ψ ⬝ᵥ φ with hc
  have hc1 : ‖c‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖b‖]
  have hb1 : ‖b‖ ^ 2 ≤ 1 := by nlinarith [sq_nonneg ‖c‖]
  rw [hs, pair_expansion hD O hψ hz hψz, sum_range_succ']
  have h0 := coef_zero_le hD hO hψ hz hψz
  have hg := fun j => coef_nonneg hO j ψ z
  have h1 : ‖c‖ ^ (2 * 0) * ‖b‖ ^ (2 * (k - 0)) * coef O 0 ψ z ≤ coef O 0 ψ z := by
    rw [mul_zero, pow_zero, one_mul, pow_mul]
    exact mul_le_of_le_one_left (hg 0) (pow_le_one₀ (sq_nonneg _) hb1)
  have h2 : ∑ j ∈ range k, ‖c‖ ^ (2 * (j + 1)) * ‖b‖ ^ (2 * (k - (j + 1))) * coef O (j + 1) ψ z ≤
      ‖c‖ ^ 2 * ∑ j ∈ range k, coef O (j + 1) ψ z := by
    rw [mul_sum]
    refine sum_le_sum fun j _ => mul_le_mul_of_nonneg_right ?_ (hg _)
    rw [pow_mul, pow_mul, pow_succ]
    have e1 : (‖c‖ ^ 2) ^ j ≤ 1 := pow_le_one₀ (sq_nonneg _) hc1
    have e2 : (‖b‖ ^ 2) ^ (k - (j + 1)) ≤ 1 := pow_le_one₀ (sq_nonneg _) hb1
    calc (‖c‖ ^ 2) ^ j * ‖c‖ ^ 2 * (‖b‖ ^ 2) ^ (k - (j + 1))
        ≤ 1 * ‖c‖ ^ 2 * 1 := by gcongr
      _ = ‖c‖ ^ 2 := by ring
  have h3 : ∑ j ∈ range k, coef O (j + 1) ψ z ≤ pairConst k * bench O ^ 2 := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp only [range_zero, sum_empty]
      exact mul_nonneg (by unfold pairConst; positivity) (sq_nonneg _)
    · have h4 := sum_coef_le hD hO hψ hz hψz
      rw [sum_range_succ'] at h4
      have := hg 0
      unfold pairConst
      linarith
  have h6 := mul_le_mul_of_nonneg_left h3 (sq_nonneg ‖c‖)
  calc _ ≤ ‖c‖ ^ 2 * (pairConst k * bench O ^ 2) +
        bench O ^ 2 * (1 + k / (Fintype.card n - 1)) :=
        add_le_add (h2.trans h6) (h1.trans h0)
    _ = _ := by ring

end A43.Typical
