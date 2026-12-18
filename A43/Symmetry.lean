import A43.Encoding

/-!
# A symmetry proof of the logical second moment

The finite orbit assumptions only concern permutations of samples. Pauli
conjugation reverses the product of two distinct Pauli means. Clifford
conjugation permutes nonidentity Pauli labels transitively up to sign.
Nothing about fourth moments or entanglement is assumed in this argument.
-/
noncomputable section
namespace A43.Four

open Matrix

variable {I G X : Type} [Fintype I] [Fintype G] [Fintype X] [DecidableEq I]

def coeff (P : Frame I G) (σ : X → Matrix I I ℂ) (g : G) (x : X) :=
  (P.P g * σ x).trace

def cov (P : Frame I G) (p : X → ℝ) (σ : X → Matrix I I ℂ) (g h : G) :=
  ∑ x, (p x : ℂ) * (coeff P σ g x * coeff P σ h x)

structure Symmetry (P : Frame I G) (e : G) (p : X → ℝ) (σ : X → Matrix I I ℂ) : Prop where
  count : Fintype.card G = Fintype.card I ^ 2
  identity : P.P e = 1
  norm : ∑ x, p x = 1
  unit : ∀ x, (σ x).trace = 1
  pure : ∀ x, purity (σ x) = 1
  flip : ∀ g h, g ≠ h → ∃ f : X ≃ X, (∀ x, p (f x) = p x) ∧
    ∀ x, coeff P σ g (f x) * coeff P σ h (f x) = -(coeff P σ g x * coeff P σ h x)
  trans : ∀ g h, g ≠ e → h ≠ e → ∃ f : X ≃ X, (∀ x, p (f x) = p x) ∧
    ∀ x, coeff P σ g (f x) ^ 2 = coeff P σ h x ^ 2

variable {P : Frame I G} {e : G} {p : X → ℝ} {σ : X → Matrix I I ℂ}

theorem Symmetry.off (h : Symmetry P e p σ) {u v : G} (hne : u ≠ v) :
    cov P p σ u v = 0 := by
  obtain ⟨f, hf, hflip⟩ := h.flip u v hne
  have hneg : cov P p σ u v = -cov P p σ u v := by
    unfold cov
    conv_lhs => rw [← Equiv.sum_comp f]
    simp only [hflip, hf, mul_neg, Finset.sum_neg_distrib]
  linear_combination hneg / 2

theorem Symmetry.zero (h : Symmetry P e p σ) : cov P p σ e e = 1 := by
  simp [cov, coeff, h.identity, h.unit, ← Complex.ofReal_sum, h.norm]

theorem Symmetry.total (h : Symmetry P e p σ) : ∑ g, cov P p σ g g = Fintype.card I := by
  have hsum (x : X) : ∑ g, coeff P σ g x * coeff P σ g x = (Fintype.card I : ℂ) := by
    have he := congrArg (fun A => (A * σ x).trace) (P.expand (σ x))
    have hp : (σ x * σ x).trace = 1 := h.pure x
    simpa only [coeff, Matrix.sum_mul, Matrix.smul_mul, trace_sum, trace_smul, smul_eq_mul,
      hp, mul_one] using he
  unfold cov
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hsum]
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, h.norm, Complex.ofReal_one, one_mul]

theorem Symmetry.diag (h : Symmetry P e p σ) {g : G} (hg : g ≠ e) :
    cov P p σ g g = 1 / ((Fintype.card I : ℂ) + 1) := by
  classical
  have heq (k : G) : cov P p σ k k =
      cov P p σ g g + if k = e then 1 - cov P p σ g g else 0 := by
    by_cases hk : k = e
    · rw [if_pos hk, hk, h.zero]; ring
    rw [if_neg hk, add_zero]
    obtain ⟨f, hf, ht⟩ := h.trans k g hk hg
    unfold cov
    conv_lhs => rw [← Equiv.sum_comp f]
    simp only [← sq, hf, ht]
  have ht := h.total
  rw [Finset.sum_congr rfl (fun k _ => heq k)] at ht
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, h.count] at ht
  simp only [nsmul_eq_mul, Nat.cast_pow, Finset.sum_ite_eq', Finset.mem_univ, if_true] at ht
  have hc : 1 < Fintype.card G := Fintype.one_lt_card_iff.mpr ⟨g, e, hg⟩
  rw [h.count] at hc
  have hn : Fintype.card I ≠ 1 := by intro hh; simp [hh] at hc
  have hne : (Fintype.card I : ℂ) - 1 ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hn)
  rw [eq_div_iff (by exact_mod_cast (show Fintype.card I + 1 ≠ 0 by omega))]
  apply mul_left_cancel₀ hne
  linear_combination ht

theorem Frame.expand_pair (P : Frame I G) (p : X → ℝ) (σ : X → Matrix I I ℂ)
    (i j k l : I) :
    (Fintype.card I : ℂ)^2 * (∑ x, (p x : ℂ) * (σ x i j * σ x k l)) =
      ∑ a, ∑ b, cov P p σ a b * (P.P a i j * P.P b k l) := by
  have expand (x : X) (u v : I) :
      (Fintype.card I : ℂ) * σ x u v = ∑ a, coeff P σ a x * P.P a u v := by
    simpa only [coeff, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using
      (congrArg (fun M => M u v) (P.expand (σ x))).symm
  have step (x : X) :
      (Fintype.card I : ℂ)^2 * ((p x : ℂ) * (σ x i j * σ x k l)) =
      ∑ a, ∑ b, ((p x : ℂ) * (coeff P σ a x * coeff P σ b x)) * (P.P a i j * P.P b k l) := by
    calc
      _ = (p x : ℂ) * (Fintype.card I * σ x i j * (Fintype.card I * σ x k l)) := by ring
      _ = _ := by
        rw [expand, expand, Finset.sum_mul_sum]
        simp only [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [Finset.mul_sum]
  simp_rw [step]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp only [cov, Finset.sum_mul]

/-- The second moment of the logical states, with maximally mixed background.
Encoding by the logical isometry now uses Second.encode. -/
theorem Symmetry.logical [Nonempty I] (h : Symmetry P e p σ) :
    Second (Fintype.card I) ((Fintype.card I : ℂ)⁻¹ • (1 : Matrix I I ℂ)) p σ := by
  classical
  intro i j k l
  have hd : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hp : (Fintype.card I : ℂ) + 1 ≠ 0 :=
    by exact_mod_cast (show Fintype.card I + 1 ≠ 0 by omega)
  have hcov (a : G) : cov P p σ a a =
      1 / (Fintype.card I + 1 : ℂ) +
        if a = e then Fintype.card I / (Fintype.card I + 1 : ℂ) else 0 := by
    by_cases he : a = e
    · rw [if_pos he, he, h.zero]
      field_simp
      ring
    rw [if_neg he, add_zero, h.diag he]
  have coll (a : G) : ∑ b, cov P p σ a b * (P.P a i j * P.P b k l) =
      cov P p σ a a * (P.P a i j * P.P a k l) := by
    exact Fintype.sum_eq_single a fun b hb => by rw [h.off hb.symm, zero_mul]
  apply mul_left_cancel₀ (pow_ne_zero 2 hd)
  rw [P.expand_pair]
  simp_rw [coll]
  simp_rw [hcov, add_mul]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, P.complete]
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, h.identity,
    Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
  split_ifs <;> first | tauto | (field_simp <;> ring)

end A43.Four
