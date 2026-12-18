import A43.Cut
import A43.Benchmark

/-!
# Sweeping the grid with a list of fixed four-copy tests

Each prefix of column order has at most one boundary site per row.
If the full stabilizer entropy is large, some prefix and its complement
both have large entropy. The offending prefix can depend on the sample.
The last lemma produces a single fixed test with appreciable failure mass.
-/
noncomputable section
namespace A43.Four

variable {L : ℕ}

def initial (L x y : ℕ) : Finset (Site L) :=
  Finset.univ.filter fun p => p.1.val < x ∨ (p.1.val = x ∧ p.2.val < y)

theorem last_in_row {x y : ℕ} {p : Site L} (hp : p ∈ boundary (initial L x y)) :
    p.1.val + (if p.2.val < y then 0 else 1) = x := by
  obtain ⟨h, v, hv, hd⟩ := Finset.mem_filter.mp hp
  simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and] at h hv
  unfold gridDist at hd
  split <;> omega

theorem boundary_initial (L x y : ℕ) : (boundary (initial L x y)).card ≤ L := by
  have inj : Set.InjOn (fun p : Site L => p.2) (boundary (initial L x y) : Set (Site L)) := by
    intro p hp q hq he
    have h₁ := last_in_row (Finset.mem_coe.mp hp)
    have h₂ := last_in_row (Finset.mem_coe.mp hq)
    change p.2 = q.2 at he
    rw [he] at h₁
    exact Prod.ext (Fin.ext (Nat.add_right_cancel (h₁.trans h₂.symm))) he
  rw [← Finset.card_image_of_injOn inj]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)

open Circuit in
theorem rank_initial (A : Finset (Site L)) (x y : ℕ) (ls : List (Layer L))
    (b : Word (Site L)) :
    (branch (A ∩ initial L x y) (A \ initial L x y) (evolve ls vacuum) b).rank ≤
      2 ^ (2 * ls.length * L) := by
  have h := (vacuum_split (initial L x y)).evolve ls
  rw [zero_add] at h
  have h' := h.mono (Nat.mul_le_mul_left _ (boundary_initial L x y))
  exact h'.branch_rank Finset.inter_subset_right (Finset.disjoint_left.mpr
    (fun _ hp hq => (Finset.mem_sdiff.mp hp).2 hq)) b

/-- A one-qubit increase changes the log-rank of a marginal by at most one.
The needed inequalities are recorded explicitly as inputs. -/
theorem balance {N s t : ℕ} (e f : ℕ → ℕ)
    (h0 : e 0 = 0) (hN : e N = s) (hs : 2 * t ≤ s)
    (step : ∀ i < N, e (i + 1) ≤ e i + 1)
    (sub : ∀ i ≤ N, s ≤ e i + f i) :
    ∃ i ≤ N, t ≤ e i ∧ t ≤ f i := by
  have hex : ∃ i, i ≤ N ∧ t ≤ e i := ⟨N, le_rfl, by omega⟩
  let i := Nat.find hex
  obtain ⟨hi, ht⟩ := Nat.find_spec hex
  change i ≤ N at hi
  change t ≤ e i at ht
  have hu : e i ≤ t := by
    by_cases hz : i = 0
    · rw [hz, h0]; omega
    have hh := Nat.find_min hex (show i - 1 < i by omega)
    have hl := step (i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hl
    omega
  exact ⟨i, hi, ht, by have := sub i hi; omega⟩

/-- If the two log-ranks are both at least q+3, the circuit purity
lower bound beats even twice the sum of the two background purities. -/
theorem score_gap {q a b : ℕ} (ha : q + 3 ≤ a) (hb : q + 3 ≤ b) :
    2 * (((2 : ℝ) ^ a)⁻¹ + ((2 : ℝ) ^ b)⁻¹) < ((2 : ℝ) ^ q)⁻¹ := by
  have h (n : ℕ) (hn : q + 3 ≤ n) : ((2 : ℝ) ^ n)⁻¹ ≤ ((2 : ℝ) ^ (q + 3))⁻¹ :=
    by
      rw [← one_div, ← one_div]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
  have h₁ := h a ha
  have h₂ := h b hb
  rw [pow_add, mul_inv] at h₁ h₂
  linarith [show 0 < ((2 : ℝ) ^ q)⁻¹ by positivity]

/-- Use q = 2dL in a grid sweep. For a successful comparison with relative
error less than one, the benchmark formula bounds the circuit score by
twice the sum of the two background purities. -/
theorem sweep {N s q : ℕ} (e f : ℕ → ℕ)
    (h0 : e 0 = 0) (hN : e N = s)
    (step : ∀ i < N, e (i + 1) ≤ e i + 1)
    (sub : ∀ i ≤ N, s ≤ e i + f i)
    (pass : ∀ i ≤ N, ((2 : ℝ) ^ q)⁻¹ ≤
      2 * (((2 : ℝ) ^ e i)⁻¹ + ((2 : ℝ) ^ f i)⁻¹)) :
    s ≤ 2 * q + 5 := by
  by_contra! hs
  obtain ⟨i, hi, h₁, h₂⟩ := balance (t := q + 3) e f h0 hN (by omega) step sub
  exact (score_gap h₁ h₂).not_ge (pass i hi)

/-- A sample-dependent bad test suffices to contradict a uniform probability
guarantee for each test separately. No choice after seeing the draw is needed. -/
theorem fixed_test {X : Type} [Fintype X] (N : ℕ) (p : X → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1)
    (bad : X → ℕ → Prop) [∀ x i, Decidable (bad x i)]
    (h : ∀ x, ∃ i ≤ N, bad x i) :
    ∃ i ≤ N, 1 / ((N : ℝ) + 1) ≤ ∑ x, if bad x i then p x else 0 := by
  by_contra! hall
  let S := Finset.range (N + 1)
  have step (x : X) : p x ≤ ∑ i ∈ S, if bad x i then p x else 0 := by
    obtain ⟨i, hi, hb⟩ := h x
    have hi' : i ∈ S := Finset.mem_range.mpr (by omega)
    exact (if_pos hb : (if bad x i then p x else (0 : ℝ)) = p x).symm.le.trans
      (Finset.single_le_sum (f := fun j => if bad x j then p x else 0)
        (fun j _ => by split <;> simp [hp]) hi')
  have htot := Finset.sum_le_sum (s := Finset.univ) fun x _ => step x
  rw [hn, Finset.sum_comm] at htot
  have hlt := Finset.sum_lt_sum_of_nonempty
    (show S.Nonempty from ⟨0, Finset.mem_range.mpr (by omega)⟩)
    (fun i hi => hall i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have he : ∑ _ ∈ S, (1 / ((N : ℝ) + 1)) = 1 := by
    simp [S, mul_inv_cancel₀ (by positivity : (N : ℝ) + 1 ≠ 0)]
  exact (htot.trans_lt hlt).ne he.symm

end A43.Four
