import A43.Entropy.Params
import A43.Entropy.Expand

/-! # Scales at which every selected pair gains a small factor -/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

/-- At these scales the square roots of the patch bounds add up to at most `η`. -/
structure Fine (c : Scale) (η v₀ v₁ v₂ : ℝ) : Prop where
  h0 : 0 < v₀
  h1 : 0 ≤ v₁
  h2 : 0 < v₂
  s1 : 4 * (4 * (c.b : ℝ)) ^ 2 * Real.exp (-v₀) ≤ 1
  s2 : (v₀ / Real.log θ / (1 + v₀ / Real.log θ)) ^ c.n * (4 * (c.b : ℝ)) ^ 2 ≤ 1
  sum : ∀ (t : Tiling) (u : Interface.Pt), ∑ κ ∈ opts t c u, √(cost t c v₁ v₂ u κ) ≤ η

theorem exists_fine {η : ℝ} (hη : 0 < η) : ∃ (c : Scale) (v₀ v₁ v₂ : ℝ), Fine c η v₀ v₁ v₂ := by
  obtain ⟨n, q, J, hn, hq, ⟨v₀, h0, s1, s2⟩, e1, ⟨v₁, v₂, h1, h2, e2⟩, e3⟩ :=
    exists_scales (half_pos hη)
  let c : Scale := ⟨n, q, J, hn, hq⟩
  refine ⟨c, v₀, v₁, v₂, h0, h1, h2, s1, s2, fun t u => ?_⟩
  have hsize : 2 * c.b + 2 * c.N + 8 ≤ 4 * (128 * n * 2 ^ q) := by
    have h3 := c.T_le
    have h4 := c.b_eq
    have h5 := c.T_ge
    have h6 : c.b = 128 * n * 2 ^ q := rfl
    have h7 : c.N = 32 * c.n * 2 ^ c.q + 2 * c.T := rfl
    have h8 : 1 ≤ c.n := hn
    omega
  unfold opts
  split_ifs with hu
  · rw [sum_singleton, cost, if_pos hu]
    have h3 : √((θ ^ (c.b - 16))⁻¹) ≤ η / 2 := e3
    linarith
  · rw [sum_range_succ]
    have h3 : ∑ κ ∈ range (2 ^ c.q), √(cost t c v₁ v₂ u κ) ≤ η / 2 := by
      refine le_trans (le_of_eq ?_) e1
      rw [sum_congr rfl fun κ hκ => by rw [cost, if_neg hu, if_pos (mem_range.mp hκ)], sum_const,
        card_range, nsmul_eq_mul]
      push_cast
      rfl
    have h4 : √(cost t c v₁ v₂ u (2 ^ c.q)) ≤ η / 2 := by
      rw [cost, if_neg hu, if_neg (lt_irrefl _)]
      exact e2 (2 * c.b) c.N hsize
    linarith

/-- Words of zeros and ones, weighted by a quarter per letter. -/
theorem sum_quarter (Γ : Finset (List Bool)) : ∑ γ ∈ Γ, (1 / 4 : ℝ) ^ γ.length ≤ 2 := by
  classical
  have hcard : ∀ n, (Γ.filter fun γ => γ.length = n).card ≤ 2 ^ n := by
    intro n
    have h1 := card_le_card_of_injOn (s := Γ.filter fun γ => γ.length = n)
      (t := (univ : Finset (Fin n → Bool))) (fun γ i => γ.getD i.val false) (fun _ _ => mem_univ _)
      (by
        intro γ hγ δ hδ h
        have h1 : γ.length = n := (mem_filter.mp (mem_coe.mp hγ)).2
        have h2 : δ.length = n := (mem_filter.mp (mem_coe.mp hδ)).2
        refine List.ext_getElem (h1.trans h2.symm) fun i hi hi' => ?_
        have h3 := congrFun h ⟨i, h1 ▸ hi⟩
        simpa [List.getD_eq_getElem?_getD, hi, hi'] using h3)
    simpa using h1
  set M := Γ.sup List.length with hM
  have hmaps : ∀ γ ∈ Γ, γ.length ∈ range (M + 1) := fun γ hγ =>
    mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := List.length) hγ))
  rw [← sum_fiberwise_of_maps_to hmaps]
  calc _ ≤ ∑ n ∈ range (M + 1), (1 / 2 : ℝ) ^ n := by
        refine sum_le_sum fun n _ => ?_
        rw [sum_congr rfl fun γ hγ => by rw [(mem_filter.mp hγ).2], sum_const, nsmul_eq_mul]
        have h1 : ((Γ.filter fun γ => γ.length = n).card : ℝ) ≤ 2 ^ n := by exact_mod_cast hcard n
        calc _ ≤ (2 : ℝ) ^ n * (1 / 4) ^ n := mul_le_mul_of_nonneg_right h1 (by positivity)
          _ = _ := by rw [← mul_pow]; norm_num
    _ ≤ 2 := by
        rw [geom_sum_eq (by norm_num)]
        have : (0 : ℝ) ≤ (1 / 2) ^ (M + 1) := by positivity
        rw [div_le_iff_of_neg (by norm_num)]
        linarith

/-- The gain along an interface beats the number of interfaces and subsets. -/
theorem weigh {neg len pairs sel w k : ℕ} (h1 : neg ≤ len) (h2 : pairs ≤ 6 * 5 ^ 2 * sel)
    (h3 : 2 * w - 1 ≤ pairs) (h4 : len ≤ pairs + 4 * (k + 2)) (h5 : k ≤ w) :
    (2 : ℝ) ^ neg * ((1 / 1024) ^ 150) ^ sel ≤ (1 / 4) ^ len * (2 ^ 31 * (1 / 4) ^ w) := by
  have e1 : (2 : ℝ) ^ neg ≤ 2 ^ len := pow_le_pow_right₀ (by norm_num) h1
  have e2 : (((1 : ℝ) / 1024) ^ 150) ^ sel ≤ (1 / 1024) ^ pairs := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have e3 : (8 : ℝ) ^ len ≤ 8 ^ (3 * pairs + 10) := pow_le_pow_right₀ (by norm_num) (by omega)
  have e4 : ((1 : ℝ) / 2) ^ pairs ≤ 2 * (1 / 4) ^ w := by
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · have : ((1 : ℝ) / 2) ^ pairs ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      simp only [pow_zero, mul_one]
      linarith
    · calc ((1 : ℝ) / 2) ^ pairs ≤ (1 / 2) ^ (2 * w - 1) :=
            pow_le_pow_of_le_one (by norm_num) (by norm_num) h3
        _ = 2 * ((1 / 2) ^ (2 * w - 1) * (1 / 2)) := by ring
        _ = 2 * (1 / 4) ^ w := by
            rw [← pow_succ, show 2 * w - 1 + 1 = 2 * w by omega, pow_mul]
            norm_num
  calc _ ≤ (2 : ℝ) ^ len * (1 / 1024) ^ pairs := mul_le_mul e1 e2 (by positivity) (by positivity)
    _ = (1 / 4) ^ len * (8 ^ len * (1 / 1024) ^ pairs) := by
        rw [← mul_assoc, ← mul_pow]
        norm_num
    _ ≤ (1 / 4) ^ len * (8 ^ (3 * pairs + 10) * (1 / 1024) ^ pairs) := by gcongr
    _ = (1 / 4) ^ len * (2 ^ 30 * (1 / 2) ^ pairs) := by
        congr 1
        rw [pow_add, pow_mul, mul_right_comm, ← mul_pow, mul_comm]
        norm_num
    _ ≤ (1 / 4) ^ len * (2 ^ 30 * (2 * (1 / 4) ^ w)) := by gcongr
    _ = _ := by ring

end A43.Entropy
