import A43.Entropy.Twirl
import A43.Clifford.Discrete

/-!
# Outcomes and signs

`words E` are the bit strings vanishing off `E`. They index both the outcomes on
`E` and the `Z` strings on `E`. The sign `chi z x` is a character in either
argument. Projecting a wave onto an outcome averages its Pauli means over the
`Z` strings with these signs.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Bit strings that vanish off a set. -/
def words (E : Finset V) : Finset (Word V) :=
  Fintype.piFinset fun v => if v ∈ E then univ else {false}

theorem mem_words {E : Finset V} {x : Word V} : x ∈ words E ↔ ∀ v, v ∉ E → x v = false := by
  simp only [words, Fintype.mem_piFinset]
  refine forall_congr' fun v => ?_
  by_cases h : v ∈ E <;> simp [h]

theorem card_words (E : Finset V) : (words E).card = 2 ^ E.card := by
  rw [words, Fintype.card_piFinset]
  have : ∀ v, (if v ∈ E then (univ : Finset Bool) else {false}).card = if v ∈ E then 2 else 1 := by
    intro v
    by_cases h : v ∈ E <;> simp [h]
  simp only [this]
  rw [prod_ite_mem, univ_inter, prod_const]

theorem words_mono {E F : Finset V} (h : E ⊆ F) : words E ⊆ words F := fun _ hx =>
  mem_words.mpr fun v hv => mem_words.mp hx v fun h' => hv (h h')

/-- The part of a string on a set. -/
def cut (E : Finset V) (x : Word V) : Word V := fun v => if v ∈ E then x v else false

theorem cut_mem (E : Finset V) (x : Word V) : cut E x ∈ words E :=
  mem_words.mpr fun v hv => by simp [cut, hv]

theorem add_apply' (x y : Word V) (v : V) : (x + y) v = xor (x v) (y v) := rfl

theorem add_mem_words {E F : Finset V} {x y : Word V} (hx : x ∈ words E) (hy : y ∈ words F) :
    x + y ∈ words (E ∪ F) := by
  refine mem_words.mpr fun v hv => ?_
  rw [mem_union, not_or] at hv
  rw [add_apply', mem_words.mp hx v hv.1, mem_words.mp hy v hv.2]
  rfl

theorem cut_add_left {E F : Finset V} (h : Disjoint E F) {x y : Word V} (hx : x ∈ words E)
    (hy : y ∈ words F) : cut E (x + y) = x := by
  funext v
  unfold cut
  split_ifs with hv
  · rw [add_apply', mem_words.mp hy v (disjoint_left.mp h hv), Bool.xor_false]
  · exact (mem_words.mp hx v hv).symm

theorem cut_add_right {E F : Finset V} (h : Disjoint E F) {x y : Word V} (hx : x ∈ words E)
    (hy : y ∈ words F) : cut F (x + y) = y := by
  funext v
  unfold cut
  split_ifs with hv
  · rw [add_apply', mem_words.mp hx v (disjoint_right.mp h hv), Bool.false_xor]
  · exact (mem_words.mp hy v hv).symm

theorem cut_add_cut {E F : Finset V} (h : Disjoint E F) {x : Word V} (hx : x ∈ words (E ∪ F)) :
    cut E x + cut F x = x := by
  funext v
  rw [add_apply']
  unfold cut
  by_cases h1 : v ∈ E
  · simp [h1, disjoint_left.mp h h1]
  · by_cases h2 : v ∈ F
    · simp [h1, h2]
    · simp [h1, h2, mem_words.mp hx v (by simp [h1, h2])]

/-- Strings on a disjoint union are pairs of strings. -/
theorem sum_words_union {E F : Finset V} (h : Disjoint E F) (f : Word V → ℝ) :
    ∑ x ∈ words (E ∪ F), f x = ∑ x ∈ words E, ∑ y ∈ words F, f (x + y) := by
  rw [← sum_product']
  refine sum_bij' (fun x _ => (cut E x, cut F x)) (fun p _ => p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · exact fun x _ => mem_product.mpr ⟨cut_mem E x, cut_mem F x⟩
  · exact fun p hp => add_mem_words (mem_product.mp hp).1 (mem_product.mp hp).2
  · exact fun x hx => cut_add_cut h hx
  · intro p hp
    obtain ⟨h1, h2⟩ := mem_product.mp hp
    exact Prod.ext (cut_add_left h h1 h2) (cut_add_right h h1 h2)
  · exact fun x hx => by rw [cut_add_cut h hx]

/-- The sign `(-1)^(z·x)`. -/
def chi (z x : Word V) : ℝ := ∏ v, if z v && x v then -1 else 1

theorem chi_sq (z x : Word V) : chi z x * chi z x = 1 := by
  rw [chi, ← prod_mul_distrib]
  exact prod_eq_one fun v _ => by split_ifs <;> norm_num

theorem chi_add_left (z z' x : Word V) : chi (z + z') x = chi z x * chi z' x := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [add_apply']
  cases z v <;> cases z' v <;> cases x v <;> simp

theorem chi_add_right (z x x' : Word V) : chi z (x + x') = chi z x * chi z x' := by
  rw [chi, chi, chi, ← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  rw [add_apply']
  cases z v <;> cases x v <;> cases x' v <;> simp

theorem chi_disjoint {E F : Finset V} (h : Disjoint E F) {z x : Word V} (hz : z ∈ words E)
    (hx : x ∈ words F) : chi z x = 1 := by
  refine prod_eq_one fun v _ => if_neg ?_
  by_cases hv : v ∈ E
  · simp [mem_words.mp hx v (disjoint_left.mp h hv)]
  · simp [mem_words.mp hz v hv]

theorem chi_comm (z x : Word V) : chi z x = chi x z := by
  unfold chi
  exact prod_congr rfl fun v _ => by rw [Bool.and_comm]

/-- Orthogonality of the characters. -/
theorem sum_chi (E : Finset V) (x t : Word V) :
    ∑ z ∈ words E, chi z x * chi z t = if ∀ v ∈ E, t v = x v then 2 ^ E.card else 0 := by
  have h1 : ∀ z, chi z x * chi z t =
      ∏ v, (if z v && x v then (-1 : ℝ) else 1) * (if z v && t v then -1 else 1) :=
    fun z => prod_mul_distrib.symm
  simp only [h1, words]
  rw [← prod_univ_sum (fun v => if v ∈ E then univ else {false})
    (fun v b => (if b && x v then (-1 : ℝ) else 1) * (if b && t v then -1 else 1))]
  have h2 : ∀ v, ∑ b ∈ (if v ∈ E then (univ : Finset Bool) else {false}),
      (if b && x v then (-1 : ℝ) else 1) * (if b && t v then -1 else 1) =
        if v ∈ E then (if t v = x v then 2 else 0) else 1 := by
    intro v
    by_cases h : v ∈ E
    · simp only [h, if_true, Fintype.sum_bool]
      cases x v <;> cases t v <;> norm_num
    · simp [h]
  simp only [h2]
  split_ifs with h
  · rw [prod_congr rfl fun v _ => show (if v ∈ E then (if t v = x v then (2 : ℝ) else 0) else 1) =
      if v ∈ E then 2 else 1 by split_ifs with h3 h4 <;> simp_all]
    rw [prod_ite_mem, univ_inter, prod_const]
  · push Not at h
    obtain ⟨v, hv, hne⟩ := h
    exact prod_eq_zero (mem_univ v) (by simp [hv, hne])

/-- A string is determined by its signs, so the sums over outcomes and over `Z`
strings are related by Parseval. -/
theorem sum_chi_sq (E : Finset V) (g : Word V → ℝ) :
    ∑ x ∈ words E, (∑ z ∈ words E, chi z x * g z) ^ 2 = 2 ^ E.card * ∑ z ∈ words E, g z ^ 2 := by
  have h1 : ∀ x, (∑ z ∈ words E, chi z x * g z) ^ 2 =
      ∑ z ∈ words E, ∑ z' ∈ words E, g z * g z' * (chi x z * chi x z') := by
    intro x
    rw [sq, sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
    rw [chi_comm z x, chi_comm z' x]
    ring
  simp only [h1]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_comm]
  simp only [← mul_sum, sum_chi]
  rw [sum_eq_single z]
  · rw [if_pos fun _ _ => rfl]
    ring
  · intro z' hz' hne
    rw [if_neg, mul_zero]
    intro h
    refine hne (funext fun v => ?_)
    by_cases hv : v ∈ E
    · exact h v hv
    · rw [mem_words.mp hz v hv, mem_words.mp hz' v hv]
  · exact fun h => absurd hz h

/-! ### Projections -/

/-- The `Z` string with the given bits. -/
def zl (z : Word V) : Label V := (0, z)

theorem pauli_add_zl {E : Finset V} {a : Label V} (ha : ∀ v ∈ E, a.1 v = false) {z : Word V}
    (hz : z ∈ words E) (s t : Word V) :
    pauli (a + zl z) s t = pauli a s t * (chi z t : ℂ) := by
  simp only [pauli, Matrix.of_apply, chi, Complex.ofReal_prod]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun v _ => ?_
  have h1 : (a + zl z).1 v = a.1 v := by
    show xor (a.1 v) false = a.1 v
    simp
  have h2 : (a + zl z).2 v = xor (a.2 v) (z v) := rfl
  rw [h1, h2]
  by_cases hv : v ∈ E
  · rw [ha v hv]
    cases a.2 v <;> cases z v <;> cases s v <;> cases t v <;>
      simp (config := {decide := true}) [sigma, sgn]
  · rw [mem_words.mp hz v hv]
    simp

/-- A Pauli mean after projecting on an outcome. -/
theorem expect_proj {E : Finset V} {a : Label V} (ha : ∀ v ∈ E, a.1 v = false) (x : Word V)
    (ψ : Wave V) :
    (expect a (proj E x ψ)).re =
      (2 ^ E.card)⁻¹ * ∑ z ∈ words E, chi z x * (expect (a + zl z) ψ).re := by
  have h1 : expect a (proj E x ψ) =
      ((2 : ℝ) ^ E.card)⁻¹ • ∑ z ∈ words E, chi z x • expect (a + zl z) ψ := by
    have h2 : ∀ z ∈ words E, chi z x • expect (a + zl z) ψ =
        ∑ s, ∑ t, star (ψ s) * (pauli a s t * ψ t) * ((chi z x * chi z t : ℝ) : ℂ) := by
      intro z hz
      simp only [Clifford.expect, dotProduct, mulVec, Pi.star_apply, pauli_add_zl ha hz,
        Complex.real_smul, mul_sum]
      refine sum_congr rfl fun s _ => sum_congr rfl fun t _ => ?_
      push_cast
      ring
    rw [sum_congr rfl h2, sum_comm]
    simp only [Clifford.expect, dotProduct, mulVec, Pi.star_apply, Complex.real_smul, mul_sum]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum, sum_comm, mul_sum]
    refine sum_congr rfl fun t _ => ?_
    simp only [← mul_sum]
    rw [← Complex.ofReal_sum, sum_chi]
    -- entries between strings that differ on `E` vanish
    by_cases ht : ∀ v ∈ E, t v = x v
    · by_cases hs : ∀ v ∈ E, s v = x v
      · simp only [Clifford.proj, if_pos ht, if_pos hs]
        push_cast
        field_simp
      · push Not at hs
        obtain ⟨v, hv, hne⟩ := hs
        have h0 : pauli a s t = 0 := by
          simp only [pauli, Matrix.of_apply]
          refine prod_eq_zero (mem_univ v) ?_
          have hst : s v ≠ t v + false := by
            rw [ht v hv]
            exact fun h => hne (h.trans (Bool.xor_false _))
          rw [ha v hv, sigma, Matrix.of_apply, if_neg hst]
        simp [h0]
    · simp only [Clifford.proj, if_neg ht]
      simp
  rw [h1, Complex.smul_re, Complex.re_sum]
  simp only [Complex.smul_re, smul_eq_mul]

end A43.Entropy
