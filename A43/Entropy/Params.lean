import A43.Entropy.Bands
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Choice of scales

With `n = 2^p`, `J = c p` and `n₀ = 2^((c+1) p)` the tile size is `b = 128 n n₀`.
For a large constant `c` and `p → ∞` the three patch bounds tend to zero, even
after summing over the first empty band.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Filter Topology

theorem eventually_sq (C : ℝ) : ∀ᶠ p : ℕ in atTop, C * (p : ℝ) ^ 2 ≤ 2 ^ p := by
  have h := tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))
  have h1 : (0 : ℝ) < 1 / (|C| + 1) := by positivity
  filter_upwards [h.eventually_lt_const h1] with p hp
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hp
  have h2 : C * (p : ℝ) ^ 2 ≤ |C| * (p : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_abs_self C) (sq_nonneg _)
  nlinarith [sq_nonneg (p : ℝ)]

theorem two_pow_le_exp (k : ℕ) : (2 : ℝ) ^ k ≤ Real.exp k := by
  have h : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  calc (2 : ℝ) ^ k ≤ Real.exp 1 ^ k := pow_le_pow_left₀ (by norm_num) h k
    _ = Real.exp k := by rw [← Real.exp_nat_mul, mul_one]

theorem lam_nonneg {τ : ℝ} (h : 0 ≤ τ) : 0 ≤ τ / (1 + τ) := by positivity

theorem lam_le_one {τ : ℝ} (h : 0 ≤ τ) : τ / (1 + τ) ≤ 1 := by
  rw [div_le_one (by positivity)]
  linarith

theorem lam_pow_le {τ : ℝ} (h : 0 ≤ τ) (n : ℕ) : (τ / (1 + τ)) ^ n ≤ Real.exp (-(n / (1 + τ))) := by
  have h1 : τ / (1 + τ) ≤ Real.exp (-(1 / (1 + τ))) := by
    refine le_trans (le_of_eq ?_) (Real.add_one_le_exp _)
    field_simp
    ring
  calc _ ≤ Real.exp (-(1 / (1 + τ))) ^ n := pow_le_pow_left₀ (lam_nonneg h) h1 n
    _ = _ := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

set_option maxHeartbeats 800000 in
/-- The scales. The tile size is `b = 128 n 2^q`. -/
theorem exists_scales {ε : ℝ} (hε : 0 < ε) : ∃ n q J : ℕ, 1 ≤ n ∧ J + 3 ≤ q ∧
    (∃ v : ℝ, 0 < v ∧ 4 * (4 * ((128 * n * 2 ^ q : ℕ) : ℝ)) ^ 2 * Real.exp (-v) ≤ 1 ∧
      (v / Real.log θ / (1 + v / Real.log θ)) ^ n * (4 * ((128 * n * 2 ^ q : ℕ) : ℝ)) ^ 2 ≤ 1) ∧
    2 ^ q * √(2 * Real.exp 2 * (θ ^ n)⁻¹) ≤ ε ∧
    (∃ v₁ v₂ : ℝ, 0 ≤ v₁ ∧ 0 < v₂ ∧ ∀ s N : ℕ, s + 2 * N + 8 ≤ 4 * (128 * n * 2 ^ q) →
      √((θ ^ (J * (n * 2 ^ q)))⁻¹ * (2 * Real.exp (rimCost s N (8 * n) v₁ v₂ +
        ((v₁ + v₂) / Real.log θ / (1 + (v₁ + v₂) / Real.log θ)) ^ (8 * n) *
          ((s + 2 * N : ℕ) : ℝ) ^ 2))) ≤ ε) ∧
    √((θ ^ (128 * n * 2 ^ q - 16))⁻¹) ≤ ε := by
  set lg := Real.log θ with hlg
  have hlg0 : 0 < lg := log_θ_pos
  obtain ⟨c, hc⟩ := exists_nat_ge (128 / lg * (256 * (9 + 4 / lg) + 1))
  have hc' : 256 * (9 + 4 / lg) + 1 ≤ lg * c / 128 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ hlg0] at hc
    rw [le_div_iff₀ (by norm_num)]
    linarith
  set L0 := max 0 (Real.log (2 * Real.exp 2 / ε ^ 2)) with hL0
  have hL0' : 0 ≤ L0 := le_max_left _ _
  have hfin : ∀ x : ℝ, L0 ≤ x → 2 * Real.exp 2 * Real.exp (-x) ≤ ε ^ 2 := by
    intro x hx
    have h1 : Real.log (2 * Real.exp 2 / ε ^ 2) ≤ x := (le_max_right _ _).trans hx
    rw [Real.log_le_iff_le_exp (by positivity), div_le_iff₀ (by positivity)] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos x)]
    linarith
  set V : ℝ := 2 * (c + 12) with hV
  have hV0 : 0 < V := by positivity
  obtain ⟨p, hp1, hp2, hp3⟩ := ((eventually_ge_atTop 3).and
    ((eventually_sq (V * (1 + (V + 1) / lg))).and
      (eventually_sq ((2 * (c + 1) + L0) / lg + L0)))).exists
  have hpR : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hp0 : (0 : ℝ) < p := by linarith
  have hpp : (p : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith
  obtain ⟨n, hn⟩ : ∃ n : ℕ, n = 2 ^ p := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℕ, q = (c + 1) * p := ⟨_, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ℕ, b = 128 * n * 2 ^ q := ⟨_, rfl⟩
  have hnR : (n : ℝ) = 2 ^ p := by rw [hn]; push_cast; rfl
  have hbR : (b : ℝ) = 128 * 2 ^ p * 2 ^ q := by rw [hb, hn]; push_cast; rfl
  have hn1 : 1 ≤ n := hn ▸ Nat.one_le_two_pow
  have hbn : n ≤ b := by
    rw [hb]
    nlinarith [Nat.one_le_two_pow (n := q)]
  have hbnR : (2 : ℝ) ^ p ≤ b := by
    rw [← hnR]
    exact_mod_cast hbn
  have hb1 : (1 : ℝ) ≤ b := (one_le_pow₀ (by norm_num)).trans hbnR
  -- size of the tiles
  have hbexp : (4 * (b : ℝ)) ^ 2 * 4 ≤ Real.exp (V * p) := by
    have h1 : (4 * (b : ℝ)) ^ 2 * 4 = 2 ^ (2 * (p + q + 9) + 2) := by
      rw [hbR]
      ring
    rw [h1]
    refine (two_pow_le_exp _).trans (Real.exp_le_exp.mpr ?_)
    rw [hV, hq]
    push_cast
    nlinarith
  -- relaxation
  have hrel : ∀ v : ℝ, 0 ≤ v → v ≤ (V + 1) * p →
      (v / lg / (1 + v / lg)) ^ n * (4 * (b : ℝ)) ^ 2 ≤ 1 := by
    intro v hv0 hv
    have h0 : 0 ≤ v / lg := div_nonneg hv0 hlg0.le
    have h1 : 1 + v / lg ≤ (1 + (V + 1) / lg) * p := by
      have : v / lg ≤ (V + 1) / lg * p := by
        rw [div_mul_eq_mul_div]
        exact div_le_div_of_nonneg_right hv hlg0.le
      linarith
    have h2 : V * p ≤ n / (1 + v / lg) := by
      rw [le_div_iff₀ (by positivity), hnR]
      calc V * p * (1 + v / lg) ≤ V * p * ((1 + (V + 1) / lg) * p) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = V * (1 + (V + 1) / lg) * p ^ 2 := by ring
        _ ≤ _ := hp2
    calc _ ≤ Real.exp (-(n / (1 + v / lg))) * Real.exp (V * p) := by
          refine mul_le_mul (lam_pow_le h0 n) ?_ (sq_nonneg _) (Real.exp_pos _).le
          nlinarith [sq_nonneg (4 * (b : ℝ))]
      _ ≤ 1 := by
          rw [← Real.exp_add, Real.exp_le_one_iff]
          linarith
  have hL2 : L0 ≤ 2 ^ p := by
    have h1 : L0 * (p : ℝ) ^ 2 ≤ ((2 * (c + 1) + L0) / lg + L0) * (p : ℝ) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have : 0 ≤ (2 * ((c : ℝ) + 1) + L0) / lg := by positivity
      linarith
    nlinarith
  have hgap : 2 * (c + 1) * p + L0 ≤ lg * 2 ^ p := by
    have h1 : (2 * (c + 1) + L0) / lg * (p : ℝ) ^ 2 ≤ 2 ^ p := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hp3
      linarith
    rw [div_mul_eq_mul_div, div_le_iff₀ hlg0] at h1
    have h2 : (2 * ((c : ℝ) + 1) + L0) * p ≤ (2 * (c + 1) + L0) * (p : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hpp (by positivity)
    nlinarith
  have hθexp : ∀ k : ℕ, (θ ^ k)⁻¹ = Real.exp (-(lg * k)) := by
    intro k
    rw [Real.exp_neg, mul_comm, Real.exp_nat_mul, hlg, Real.exp_log θ_pos]
  refine ⟨n, q, c * p, hn1, ?_, ?_⟩
  swap
  rw [← hb]
  refine ⟨⟨V * p, by positivity, ?_, ?_⟩, ?_, ⟨p * Real.log 2, V * p, ?_,
    by positivity, fun s N hsN => ?_⟩, ?_⟩
  · rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    linarith
  · exact hrel _ (by positivity) (by nlinarith)
  · -- isolated tiles
    have h1 : √(2 * Real.exp 2 * (θ ^ n)⁻¹) ≤ ε / 2 ^ q := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      rw [div_pow, le_div_iff₀ (by positivity), hθexp, hnR]
      have h2 : ((2 : ℝ) ^ q) ^ 2 ≤ Real.exp (2 * (c + 1) * p) := by
        rw [← pow_mul]
        refine (two_pow_le_exp _).trans (le_of_eq ?_)
        congr 1
        rw [hq]
        push_cast
        ring
      calc _ ≤ 2 * Real.exp 2 * Real.exp (-(lg * 2 ^ p)) * Real.exp (2 * (c + 1) * p) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * Real.exp 2 * Real.exp (-(lg * 2 ^ p - 2 * (c + 1) * p)) := by
            rw [mul_assoc, ← Real.exp_add]
            congr 2
            ring
        _ ≤ ε ^ 2 := hfin _ (by linarith)
    calc _ ≤ 2 ^ q * (ε / 2 ^ q) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ε := by field_simp
  · exact mul_nonneg hp0.le (Real.log_nonneg (by norm_num))
  · -- surrounded tiles
    have hl2 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have hl20 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hsNR : ((s + 2 * N : ℕ) : ℝ) ≤ 4 * b := by
      exact_mod_cast (show s + 2 * N ≤ 4 * b by omega)
    have hsq : ((s + 2 * N : ℕ) : ℝ) ^ 2 ≤ (4 * b) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) hsNR 2
    set v₁ := (p : ℝ) * Real.log 2 with hv₁
    have hv10 : 0 ≤ v₁ := by positivity
    have hv1p : v₁ ≤ p := by nlinarith
    have hev : Real.exp (-v₁) = (n : ℝ)⁻¹ := by
      rw [Real.exp_neg, hv₁, Real.exp_nat_mul, Real.exp_log (by norm_num), hnR]
    have hn0 : (n : ℝ) ≠ 0 := by rw [hnR]; positivity
    have h1 : rimCost s N (8 * n) v₁ (V * p) ≤ 256 * (9 + 4 / lg) * (p * b) + 1 := by
      unfold rimCost
      have e1 : ((64 * (s + 2 * N + 8) : ℕ) : ℝ) ≤ 256 * b := by
        exact_mod_cast (show 64 * (s + 2 * N + 8) ≤ 256 * b by omega)
      have e2 : 1 + ((8 * n : ℕ) : ℝ) * Real.exp (-v₁) + 4 * (v₁ / lg) ≤ (9 + 4 / lg) * p := by
        rw [hev]
        push_cast
        rw [mul_assoc, mul_inv_cancel₀ hn0]
        have : v₁ / lg ≤ 1 / lg * p := by
          rw [div_mul_eq_mul_div, one_mul]
          exact div_le_div_of_nonneg_right hv1p hlg0.le
        have e3 : (9 + 4 / lg) * (p : ℝ) = 9 * p + 4 * (1 / lg * p) := by ring
        rw [e3]
        linarith
      have e4 : 4 * ((s + 2 * N : ℕ) : ℝ) ^ 2 * Real.exp (-(V * p)) ≤ 1 := by
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
        linarith
      have e5 : 0 ≤ 1 + ((8 * n : ℕ) : ℝ) * Real.exp (-v₁) + 4 * (v₁ / lg) := by positivity
      have e6 := mul_le_mul e1 e2 e5 (by positivity)
      calc _ ≤ 256 * (b : ℝ) * ((9 + 4 / lg) * p) + 1 := add_le_add e6 e4
        _ = _ := by ring
    have h2 : ((v₁ + V * p) / lg / (1 + (v₁ + V * p) / lg)) ^ (8 * n) *
        ((s + 2 * N : ℕ) : ℝ) ^ 2 ≤ 1 := by
      have h3 : 0 ≤ (v₁ + V * p) / lg := by positivity
      refine le_trans (mul_le_mul (pow_le_pow_of_le_one (lam_nonneg h3) (lam_le_one h3)
        (show n ≤ 8 * n by omega)) hsq (sq_nonneg _) (pow_nonneg (lam_nonneg h3) _)) ?_
      exact hrel _ (by positivity) (by nlinarith)
    refine Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩
    have hJ : lg * ((c * p * (n * 2 ^ q) : ℕ) : ℝ) = lg * c / 128 * (p * b) := by
      rw [hbR]
      push_cast
      rw [hnR]
      ring
    have hpb : L0 ≤ (p : ℝ) * b := by nlinarith
    have hpb0 : 0 ≤ (p : ℝ) * b := by positivity
    rw [hθexp, hJ]
    calc _ ≤ Real.exp (-(lg * c / 128 * (p * b))) *
          (2 * Real.exp (256 * (9 + 4 / lg) * (p * b) + 1 + 1)) := by gcongr
      _ = 2 * Real.exp 2 *
          Real.exp (-((lg * c / 128 - 256 * (9 + 4 / lg)) * (p * b))) := by
          rw [mul_left_comm, ← Real.exp_add, mul_assoc 2 (Real.exp 2), ← Real.exp_add]
          congr 2
          ring
      _ ≤ ε ^ 2 := by
          refine hfin _ (hpb.trans ?_)
          nlinarith
  · -- contact with the kept region
    refine Real.sqrt_le_iff.mpr ⟨hε.le, ?_⟩
    rw [hθexp]
    have h1 : 2 ^ p ≤ b - 16 := by
      have h2 : n ≤ n * 2 ^ q := Nat.le_mul_of_pos_right _ (Nat.two_pow_pos q)
      rw [← hn, hb, mul_assoc]
      omega
    have h2 : (2 : ℝ) ^ p ≤ ((b - 16 : ℕ) : ℝ) := by exact_mod_cast h1
    have h3 : L0 ≤ lg * ((b - 16 : ℕ) : ℝ) := by
      have := mul_le_mul_of_nonneg_left h2 hlg0.le
      have h4 : 0 ≤ 2 * ((c : ℝ) + 1) * p := by positivity
      linarith
    refine le_trans ?_ (hfin _ h3)
    have h4 : 1 ≤ 2 * Real.exp 2 := by
      have := Real.add_one_le_exp (2 : ℝ)
      linarith
    exact le_mul_of_one_le_left (Real.exp_pos _).le h4
  · rw [hq]
    nlinarith

end A43.Entropy
