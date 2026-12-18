import A43.SmallGates

/-! Compare the finite probability floor with equation (5) on opposite corner squares. -/
noncomputable section
namespace A43.Tail

open Filter
open scoped Topology

/-- A bound for the joint failure probability when each of at most d b gates
independently lands in the designated neighborhood with probability p. -/
def floorBound (p c : ℝ) (d b : ℕ) : ℝ :=
  (p ^ (d * b)) * ((1 / 2) * (2 : ℝ) ^ (-(c * b) / 2))

theorem joint_lower {p c F : ℝ} {d b g : ℕ} (hp : 0 < p) (hp' : p ≤ 1)
    (hg : g ≤ d * b) (h : (1 / 2) * (2 : ℝ) ^ (-(c * b) / 2) ≤ F) :
    floorBound p c d b ≤ p ^ g * F := by
  exact mul_le_mul (pow_le_pow_of_le_one hp.le hp' hg) h (by positivity) (by positivity)

/-- Express the floor with a single exponential rate. -/
theorem floor_eq {p : ℝ} (hp : 0 < p) (c : ℝ) (d b : ℕ) :
    floorBound p c d b =
      (1 / 2) * Real.exp (((d : ℝ) * Real.log p - Real.log 2 * c / 2) * b) := by
  have hpow : p ^ (d * b) = Real.exp (↑(d * b) * Real.log p) := by
    rw [Real.exp_nat_mul, Real.exp_log hp]
  rw [floorBound, hpow, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
    mul_left_comm, ← Real.exp_add]
  push_cast
  congr 2
  ring

/-- With b = 2m−1, n = 4m⁴ and scale m², every fixed positive p gives
a lower bound strictly larger than any allowed error envelope, eventually. -/
theorem beats_error {p c K a : ℝ} (hp : 0 < p) (hK : 0 ≤ K) (ha : 0 < a) (d r : ℕ) :
    ∀ᶠ m : ℕ in atTop, K * (4 * (m : ℝ) ^ 4) ^ r * Real.exp (-a * (m : ℝ) ^ 2)
      < floorBound p c d (2 * m - 1) := by
  let u := (d : ℝ) * Real.log p - Real.log 2 * c / 2
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one (4 * r)
    (Real.exp_pos (-1)).le (Real.exp_lt_one_iff.mpr (by norm_num))
  have ht' := ht.const_mul (K * 4 ^ r)
  rw [mul_zero] at ht'
  filter_upwards [eventually_ge_atTop 1,
    tendsto_natCast_atTop_atTop.eventually_gt_atTop ((2 * |u| + 1) / a),
    ht'.eventually_lt_const (show (0 : ℝ) < 1 / 2 by norm_num)] with m hm hlarge hsmall
  have hme : (↑(2 * m - 1 : ℕ) : ℝ) = 2 * m - 1 := by
    rw [Nat.cast_sub (by omega)]
    push_cast
    rfl
  rw [floor_eq hp, hme]
  have hs : K * (4 * (m : ℝ) ^ 4) ^ r * Real.exp (↑m * (-1)) < 1 / 2 := by
    rw [Real.exp_nat_mul, mul_pow, ← pow_mul]
    change K * 4 ^ r * ((m : ℝ) ^ (4 * r) * Real.exp (-1) ^ m) < 1 / 2 at hsmall
    apply lt_of_eq_of_lt _ hsmall
    ring
  have he : -a * (m : ℝ) ^ 2 ≤ ↑m * (-1) + u * (2 * m - 1) := by
    have hmul := mul_lt_mul_of_pos_right ((div_lt_iff₀ ha).mp hlarge)
      (by positivity : (0 : ℝ) < m)
    have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have hmin := mul_le_mul_of_nonneg_right (neg_abs_le u) (show (0 : ℝ) ≤ 2 * m - 1 by linarith)
    nlinarith [abs_nonneg u]
  calc
    _ ≤ K * (4 * (m : ℝ) ^ 4) ^ r * Real.exp (↑m * (-1) + u * (2 * m - 1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr he) (by positivity)
    _ < _ := by
      rw [Real.exp_add, ← mul_assoc]
      exact mul_lt_mul_of_pos_right hs (Real.exp_pos _)

end A43.Tail
