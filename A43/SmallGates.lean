import A43.BranchMass

/-!
# A second obstruction, from gates close to the identity

This file works at the level of coefficient matrices across A | BC. The
translation of physical gates into this model and the probabilities of
neighborhoods of the identity are explained in the accompanying note.
-/
noncomputable section
namespace A43.Tail

open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

/-- A two-qubit gate W at the cut acts as the identity plus a sum of
16 terms L T R, with coefficients the entries of W - I. L and R are
local matrix units tensored with identities. The proof only needs them
to be contractions. -/
def SmallStep (δ : ℝ) (T T' : Matrix I J ℂ) : Prop :=
  ∃ (e : Fin 16 → ℂ) (L : Fin 16 → Matrix I I ℂ) (R : Fin 16 → Matrix J J ℂ),
    (∑ i, ‖e i‖) ≤ δ ∧ (∀ i, ‖L i‖ ≤ 1 ∧ ‖R i‖ ≤ 1) ∧
    T' - T = ∑ i, e i • (L i * T * R i)

theorem SmallStep.norm_lower {δ : ℝ} {T T' : Matrix I J ℂ} (h : SmallStep δ T T') :
    (1 - δ) * ‖T‖ ≤ ‖T'‖ := by
  obtain ⟨e, L, R, he, hlr, hdiff⟩ := h
  have ht (i : Fin 16) : ‖L i * T * R i‖ ≤ ‖T‖ := by
    apply (l2_opNorm_mul _ _).trans
    calc
      _ ≤ ‖L i * T‖ * 1 := mul_le_mul_of_nonneg_left (hlr i).2 (norm_nonneg _)
      _ ≤ ‖L i‖ * ‖T‖ := by rw [mul_one]; exact l2_opNorm_mul _ _
      _ ≤ _ := mul_le_of_le_one_left (norm_nonneg _) (hlr i).1
  have hs : ‖T' - T‖ ≤ δ * ‖T‖ := by
    rw [hdiff]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ i, ‖e i‖ * ‖T‖ := by
        apply Finset.sum_le_sum
        intro i _
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_left (ht i) (norm_nonneg _)
      _ ≤ _ := by rw [← Finset.sum_mul]; exact mul_le_mul_of_nonneg_right he (norm_nonneg _)
  rw [norm_sub_rev] at hs
  linarith [norm_sub_norm_le T T']

/-- Coefficient matrices from a normalized product input by local unitaries
on either side and exactly g small crossing gates. -/
inductive History (δ : ℝ) : ℕ → Matrix I J ℂ → Prop where
  | start {T : Matrix I J ℂ} (hw : weight T = 1) (hr : T.rank ≤ 1) : History δ 0 T
  | left {g : ℕ} {T : Matrix I J ℂ} {U : Matrix I I ℂ} (h : History δ g T)
      (hu : Uᴴ * U = 1) : History δ g (U * T)
  | right {g : ℕ} {T : Matrix I J ℂ} {U : Matrix J J ℂ} (h : History δ g T)
      (hu : U * Uᴴ = 1) : History δ g (T * U)
  | step {g : ℕ} {T T' : Matrix I J ℂ} (h : History δ g T)
      (hc : SmallStep δ T T') : History δ (g + 1) T'

theorem History.norm_lower {δ : ℝ} {g : ℕ} {T : Matrix I J ℂ} (h : History δ g T)
    (hd : δ ≤ 1) : (1 - δ) ^ g ≤ ‖T‖ := by
  induction h with
  | @start T hw hr =>
    have hb : weight T ≤ (↑(T * Tᴴ).rank : ℝ) * ‖T * Tᴴ‖ :=
      trace_le_rank_mul_norm _ (posSemidef_self_mul_conjTranspose T).isHermitian
    have hr' : ((T * Tᴴ).rank : ℝ) ≤ 1 := by
      exact_mod_cast (rank_mul_le_left _ _).trans hr
    have ht := hb.trans (mul_le_of_le_one_left (norm_nonneg _) hr')
    rw [hw, gram_norm] at ht
    rw [pow_zero]
    nlinarith [norm_nonneg T]
  | left _ hu ih => rwa [left_norm _ hu]
  | right _ hu ih => rwa [right_norm _ hu]
  | step _ hc ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hd)).trans hc.norm_lower

/-- The permitted sum of absolute entrywise errors in each crossing gate. -/
def radius (c : ℝ) (d : ℕ) := 1 - (2 : ℝ) ^ (-c / (4 * d))

theorem radius_pos {c : ℝ} {d : ℕ} (hc : 0 < c) (hd : 0 < d) : 0 < radius c d := by
  unfold radius
  exact sub_pos.mpr (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num)
    (div_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)))

theorem History.square_lower {c : ℝ} {b d g : ℕ} {T : Matrix I J ℂ}
    (h : History (radius c d) g T) (hc : 0 < c) (hd : 0 < d) (hg : g ≤ d * b) :
    (2 : ℝ) ^ (-(c * b) / 2) ≤ ‖T‖ ^ 2 := by
  have hu : radius c d ≤ 1 := by unfold radius; exact sub_le_self _ (by positivity)
  have hlo := h.norm_lower hu
  have hl : 0 ≤ 1 - radius c d := sub_nonneg.mpr hu
  have hup : 1 - radius c d ≤ 1 := sub_le_self _ (radius_pos hc hd).le
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg hl g) hlo 2)
  apply le_trans _ (pow_le_pow_left₀ (pow_nonneg hl (d * b)) (pow_le_pow_of_le_one hl hup hg) 2)
  rw [radius, sub_sub_cancel, ← pow_mul, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
  apply le_of_eq
  congr 1
  push_cast
  have hdp : (0 : ℝ) < d := by positivity
  field_simp
  ring

/-- On the small-gate event the total Born weight of outcomes violating the
entropy bound is at least half of 2^(-cb/2), whenever cb ≥ 2. -/
theorem rare_failure {c : ℝ} {b d g : ℕ} {T : Matrix I J ℂ}
    (h : History (radius c d) g T) (hc : 0 < c) (hd : 0 < d) (hg : g ≤ d * b)
    (hb : 2 ≤ c * b) {X K : Type} [Fintype X] [Fintype K]
    (M : X → Matrix I K ℂ) (hn : ∑ x, weight (M x) = 1)
    (hblocks : T * Tᴴ = ∑ x, M x * (M x)ᴴ) :
    (1 / 2) * (2 : ℝ) ^ (-(c * b) / 2) ≤ failure M (c * b) := by
  have hl := h.square_lower hc hd hg
  have hu : (2 : ℝ) ^ (-(c * b) / 2) ≤ 1 / 2 := by
    apply (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
      (show -(c * b) / 2 ≤ -1 by linarith)).trans
    norm_num
  have he : (2 : ℝ) ^ (-(c * b)) =
      (2 : ℝ) ^ (-(c * b) / 2) * (2 : ℝ) ^ (-(c * b) / 2) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), add_halves]
  apply le_trans _ (failure_lower T M (c * b) hn hblocks)
  rw [he]
  linarith [mul_le_mul_of_nonneg_right hu (by positivity : (0 : ℝ) ≤ 2 ^ (-(c * b) / 2))]

end A43.Tail
