import A43.Entropy.Waves
import A43.Entropy.Signs
import A43.Entropy.Kinds

/-!
# The norm of the unnormalized background with filters

`N A B m ψ` is the sum over outcomes on `B` of the Hilbert-Schmidt norm of the
state on `A`, with each Pauli coefficient multiplied by `m`. For `m = 1` it is the
norm of `Link`. The set `B` is split into sites `E` projected
first, sites `M` treated by Cauchy-Schwarz, and sites `D` on which `m` vanishes
unless the string is the identity. After averaging the gates off `E`, the norm is
controlled by the squared Pauli means weighted by `twirls l (base k * m ^ 2)`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

variable {V : Type} [Fintype V] [DecidableEq V]

/-- A filtered Pauli coefficient of the background for one outcome. -/
def coef (B : Finset V) (m : Label V → ℝ) (ψ : Wave V) (x : Word V) (a : Label V) : ℝ :=
  (2 ^ B.card)⁻¹ * ∑ z ∈ words B, chi z x * (m (a + zl z) * (expect (a + zl z) ψ).re)

/-- The filtered norm. -/
def N (A B : Finset V) (m : Label V → ℝ) (ψ : Wave V) : ℝ :=
  ∑ x ∈ words B, √((2 ^ A.card)⁻¹ * ∑ a ∈ supported A, coef B m ψ x a ^ 2)

/-- The kinds of the sites after projecting `E`. -/
def kinds (A M : Finset V) (v : V) : Kind := if v ∈ A then .keep else if v ∈ M then .meas else .none

theorem zl_add (z z' : Word V) : zl (z + z') = zl z' + zl z := by
  rw [add_comm]
  exact Prod.ext (add_zero _).symm rfl

theorem supported_apply {A : Finset V} {a : Label V} (ha : a ∈ supported A) {v : V}
    (hv : v ∉ A) : a.1 v = false ∧ a.2 v = false := (mem_supported.mp ha) v hv

/-- Pairs of a string on `A` and a `Z` string on `M`, with their weight. -/
theorem sum_base {A M : Finset V} (h : Disjoint A M) (F : Label V → ℝ) :
    (2 ^ A.card)⁻¹ * ∑ a ∈ supported A, ∑ z ∈ words M, F (a + zl z) =
      ∑ y, base (kinds A M) y * F y := by
  classical
  let Λ : Label V → Prop := fun y =>
    ∀ v, (v ∉ A → y.1 v = false) ∧ (v ∉ A → v ∉ M → y.2 v = false)
  have hb : ∀ y, base (kinds A M) y = if Λ y then (2 ^ A.card)⁻¹ else 0 := by
    intro y
    have h1 : base (kinds A M) y = ∏ v, (if v ∈ A then (1 / 2 : ℝ) else 1) *
        (if (v ∉ A → y.1 v = false) ∧ (v ∉ A → v ∉ M → y.2 v = false) then 1 else 0) := by
      refine prod_congr rfl fun v _ => ?_
      by_cases hA : v ∈ A
      · simp [kinds, hA, fac]
      · by_cases hM : v ∈ M
        · simp [kinds, hA, hM, fac, cell]
        · simp only [kinds, hA, hM, fac, cell, if_false, not_false_eq_true, forall_const, one_mul,
            Prod.mk.injEq]
    rw [h1, prod_mul_distrib]
    have h2 : ∏ v, (if v ∈ A then (1 / 2 : ℝ) else 1) = (2 ^ A.card)⁻¹ := by
      rw [prod_ite_mem, univ_inter, prod_const, one_div, inv_pow]
    rw [h2]
    split_ifs with hy
    · rw [prod_eq_one fun v _ => if_pos (hy v), mul_one]
    · obtain ⟨v, hv⟩ := not_forall.mp hy
      rw [prod_eq_zero (mem_univ v) (if_neg hv), mul_zero]
  simp only [hb, ite_mul, zero_mul]
  rw [← sum_filter]
  simp only [mul_sum]
  rw [← sum_product']
  refine sum_bij' (fun p _ => p.1 + zl p.2) (fun y _ => ((cut A y.1, cut A y.2), cut M y.2))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨a, z⟩ hp
    obtain ⟨ha, hz⟩ := mem_product.mp hp
    replace ha : a ∈ supported A := ha
    replace hz : z ∈ words M := hz
    refine mem_filter.mpr ⟨mem_univ _, fun v => ⟨fun hv => ?_, fun hv hM => ?_⟩⟩
    · show xor (a.1 v) false = false
      rw [(supported_apply ha hv).1]; rfl
    · show xor (a.2 v) (z v) = false
      rw [(supported_apply ha hv).2, mem_words.mp hz v hM]; rfl
  · intro y _
    refine mem_product.mpr ⟨mem_supported.mpr fun v hv => ?_, cut_mem M _⟩
    simp [cut, hv]
  · rintro ⟨a, z⟩ hp
    obtain ⟨ha, hz⟩ := mem_product.mp hp
    replace ha : a ∈ supported A := ha
    replace hz : z ∈ words M := hz
    refine Prod.ext (Prod.ext (funext fun v => ?_) (funext fun v => ?_)) (funext fun v => ?_)
    · show cut A (a.1 + 0) v = a.1 v
      by_cases hv : v ∈ A
      · simp [cut, hv]
      · simp [cut, hv, (supported_apply ha hv).1]
    · show cut A (a.2 + z) v = a.2 v
      by_cases hv : v ∈ A
      · simp only [cut, hv, if_true, add_apply', mem_words.mp hz v (disjoint_left.mp h hv),
          Bool.xor_false]
      · simp [cut, hv, (supported_apply ha hv).2]
    · show cut M (a.2 + z) v = z v
      by_cases hv : v ∈ M
      · simp only [cut, hv, if_true, add_apply', (supported_apply ha (disjoint_right.mp h hv)).2,
          Bool.false_xor]
      · simp [cut, hv, mem_words.mp hz v hv]
  · intro y hy
    have hy := (mem_filter.mp hy).2
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_)
    · show xor (cut A y.1 v) false = y.1 v
      by_cases hv : v ∈ A
      · simp [cut, hv]
      · simp [cut, hv, (hy v).1 hv]
    · show xor (cut A y.2 v) (cut M y.2 v) = y.2 v
      by_cases hv : v ∈ A
      · simp [cut, hv, disjoint_left.mp h hv]
      · by_cases hM : v ∈ M
        · simp [cut, hv, hM]
        · simp [cut, hv, hM, (hy v).2 hv hM]
  · intro p _
    rfl

section split
variable {A B E M D : Finset V} {m : Label V → ℝ}

theorem coef_split (hAB : Disjoint A B) (hB : B = E ∪ M ∪ D) (hEM : Disjoint E M)
    (hED : Disjoint E D) (hMD : Disjoint M D)
    (hD : ∀ y, m y ≠ 0 → ∀ v ∈ D, y.2 v = false)
    (hE : ∀ y, ∀ z ∈ words E, m (y + zl z) = m y) (ψ : Wave V) {xE xM xD : Word V}
    (hxE : xE ∈ words E) (hxM : xM ∈ words M) (hxD : xD ∈ words D) {a : Label V}
    (ha : a ∈ supported A) :
    coef B m ψ (xE + xM + xD) a = (2 ^ B.card)⁻¹ * (2 ^ E.card * ∑ z ∈ words M, chi z xM *
      (m (a + zl z) * (expect (a + zl z) (proj E xE ψ)).re)) := by
  unfold coef
  congr 1
  have hsub : words (E ∪ M) ⊆ words B := words_mono (hB ▸ subset_union_left)
  rw [← sum_subset hsub, sum_words_union hEM, sum_comm, mul_sum]
  · refine sum_congr rfl fun zM hzM => ?_
    have haE : ∀ v ∈ E, (a + zl zM).1 v = false := by
      intro v hv
      have hvA : v ∉ A := disjoint_right.mp hAB (hB ▸ mem_union_left _ (mem_union_left _ hv))
      show xor (a.1 v) false = false
      rw [(supported_apply ha hvA).1]; rfl
    rw [expect_proj haE]
    have h2 : (2 : ℝ) ^ E.card ≠ 0 := by positivity
    have h3 : ∀ c d e : ℝ, 2 ^ E.card * (c * (d * ((2 ^ E.card)⁻¹ * e))) = c * d * e := by
      intro c d e
      field_simp
    rw [h3, mul_sum]
    refine sum_congr rfl fun zE hzE => ?_
    have hc : chi (zE + zM) (xE + xM + xD) = chi zE xE * chi zM xM := by
      rw [chi_add_left, chi_add_right, chi_add_right, chi_add_right, chi_add_right,
        chi_disjoint hEM hzE hxM, chi_disjoint hED hzE hxD, chi_disjoint hEM.symm hzM hxE,
        chi_disjoint hMD hzM hxD]
      ring
    have hl : a + zl (zE + zM) = a + zl zM + zl zE := by rw [zl_add, add_assoc]
    rw [hc, hl, hE _ _ hzE]
    ring
  · intro z hz hz'
    have : m (a + zl z) = 0 := by
      by_contra h0
      refine hz' (mem_words.mpr fun v hv => ?_)
      by_cases hvB : v ∈ B
      · have hvD : v ∈ D := by
          rw [hB, mem_union] at hvB
          exact hvB.resolve_left hv
        have h1 := hD _ h0 v hvD
        have hvA : v ∉ A := disjoint_right.mp hAB hvB
        have h2 : (a + zl z).2 v = xor (a.2 v) (z v) := rfl
        rw [h2, (supported_apply ha hvA).2, Bool.false_xor] at h1
        exact h1
      · exact mem_words.mp hz v hvB
    rw [this]
    ring

/-- Cauchy-Schwarz over the outcomes on `M`. -/
theorem norm_split (hAB : Disjoint A B) (hB : B = E ∪ M ∪ D) (hEM : Disjoint E M)
    (hED : Disjoint E D) (hMD : Disjoint M D)
    (hD : ∀ y, m y ≠ 0 → ∀ v ∈ D, y.2 v = false)
    (hE : ∀ y, ∀ z ∈ words E, m (y + zl z) = m y) (ψ : Wave V) :
    N A B m ψ ≤ ∑ x ∈ words E,
      √(∑ y, base (kinds A M) y * m y ^ 2 * sq (proj E x ψ) y) := by
  have hEMD : Disjoint (E ∪ M) D := disjoint_union_left.mpr ⟨hED, hMD⟩
  have hAM : Disjoint A M := hAB.mono_right (hB ▸ subset_union_right.trans subset_union_left)
  have hcard : B.card = E.card + M.card + D.card := by
    rw [hB, card_union_of_disjoint hEMD, card_union_of_disjoint hEM]
  unfold N
  have hsum : ∑ x ∈ words B, √((2 ^ A.card)⁻¹ * ∑ a ∈ supported A, coef B m ψ x a ^ 2) =
      ∑ xE ∈ words E, ∑ xM ∈ words M, ∑ xD ∈ words D,
        √((2 ^ A.card)⁻¹ * ∑ a ∈ supported A, coef B m ψ (xE + xM + xD) a ^ 2) := by
    have hw : words B = words (E ∪ M ∪ D) := by rw [← hB]
    rw [hw, sum_words_union hEMD, sum_words_union hEM]
  rw [hsum]
  refine sum_le_sum fun xE hxE => ?_
  set g : Label V → Word V → ℝ := fun a z =>
    m (a + zl z) * (expect (a + zl z) (proj E xE ψ)).re with hg
  -- the right side in terms of `g`
  have hR : ∑ y, base (kinds A M) y * m y ^ 2 * sq (proj E xE ψ) y =
      (2 ^ A.card)⁻¹ * ∑ a ∈ supported A, ∑ z ∈ words M, g a z ^ 2 := by
    rw [sum_base hAM fun y => (m y * (expect y (proj E xE ψ)).re) ^ 2]
    exact sum_congr rfl fun y _ => by rw [Entropy.sq]; ring
  -- the left side, one outcome at a time
  have hL : ∀ xM ∈ words M, ∀ xD ∈ words D,
      (2 ^ A.card : ℝ)⁻¹ * ∑ a ∈ supported A, coef B m ψ (xE + xM + xD) a ^ 2 =
        ((2 ^ B.card)⁻¹ * 2 ^ E.card) ^ 2 * ((2 ^ A.card)⁻¹ *
          ∑ a ∈ supported A, (∑ z ∈ words M, chi z xM * g a z) ^ 2) := by
    intro xM hxM xD hxD
    rw [mul_left_comm, mul_sum (s := supported A) (a := ((2 ^ B.card)⁻¹ * 2 ^ E.card) ^ 2)]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [coef_split hAB hB hEM hED hMD hD hE ψ hxE hxM hxD ha]
    ring
  set q : ℝ := (2 ^ B.card)⁻¹ * 2 ^ E.card with hq
  have hq0 : 0 ≤ q := by positivity
  set F : Word V → ℝ := fun xM => (2 ^ A.card)⁻¹ *
    ∑ a ∈ supported A, (∑ z ∈ words M, chi z xM * g a z) ^ 2 with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => by positivity
  have h1 : ∑ xM ∈ words M, ∑ xD ∈ words D,
      √((2 ^ A.card)⁻¹ * ∑ a ∈ supported A, coef B m ψ (xE + xM + xD) a ^ 2) =
        2 ^ D.card * q * ∑ xM ∈ words M, √(F xM) := by
    rw [mul_sum]
    refine sum_congr rfl fun xM hxM => ?_
    rw [sum_congr rfl fun xD hxD => by rw [hL xM hxM xD hxD, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hq0], sum_const, card_words, nsmul_eq_mul]
    push_cast
    ring
  have h2 : ∑ xM ∈ words M, √(F xM) ≤ √(2 ^ M.card * ∑ xM ∈ words M, F xM) := by
    apply Real.le_sqrt_of_sq_le
    have := sum_mul_sq_le_sq_mul_sq (words M) (fun _ => (1 : ℝ)) fun x => √(F x)
    simp only [one_mul, one_pow, sum_const, card_words, nsmul_eq_mul, mul_one] at this
    refine this.trans (le_of_eq ?_)
    push_cast
    congr 1
    exact sum_congr rfl fun x _ => Real.sq_sqrt (hF0 x)
  have h3 : ∑ xM ∈ words M, F xM =
      2 ^ M.card * ((2 ^ A.card)⁻¹ * ∑ a ∈ supported A, ∑ z ∈ words M, g a z ^ 2) := by
    rw [hF, ← mul_sum, sum_comm]
    simp only [sum_chi_sq]
    rw [← mul_sum]
    ring
  rw [h1, hR]
  set R : ℝ := (2 ^ A.card)⁻¹ * ∑ a ∈ supported A, ∑ z ∈ words M, g a z ^ 2
  have h4 : √(2 ^ M.card * (2 ^ M.card * R)) = 2 ^ M.card * √R := by
    rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_mul_self (by positivity)]
  have h5 : (2 : ℝ) ^ D.card * q * 2 ^ M.card = 1 := by
    rw [hq, hcard, pow_add, pow_add]
    field_simp
  calc _ ≤ 2 ^ D.card * q * (2 ^ M.card * √R) := by
        rw [← h4, ← h3]
        exact mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = √R := by rw [← mul_assoc, h5, one_mul]

end split

/-- The outcomes on a set exhaust the norm. -/
theorem sum_norm2_proj (E : Finset V) (ψ : Wave V) :
    ∑ x ∈ words E, (norm2 (proj E x ψ)).re = (norm2 ψ).re := by
  simp only [norm2_re]
  rw [sum_comm]
  refine sum_congr rfl fun s _ => ?_
  rw [sum_eq_single (cut E s)]
  · rw [Clifford.proj, if_pos fun v hv => by simp [cut, hv]]
  · intro x hx hne
    rw [Clifford.proj, if_neg, norm_zero]
    · ring
    · intro h
      refine hne (funext fun v => ?_)
      by_cases hv : v ∈ E
      · simp [cut, hv, h v hv]
      · simp [cut, hv, mem_words.mp hx v hv]
  · exact fun h => absurd (cut_mem E s) h

variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}
variable {X : Type} {edge : X → V × V} {U : X → Matrix Pair Pair ℂ}

theorem avg_proj {E : Finset V} {l : List X} (hl : ∀ e ∈ l, (edge e).1 ∉ E ∧ (edge e).2 ∉ E)
    (x : Word V) (F : Wave V → ℝ) (ψ : Wave V) :
    avg (act mat edge U) l (fun ψ => F (proj E x ψ)) ψ =
      avg (act mat edge U) l F (proj E x ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons e l ih =>
    simp only [avg]
    congr 1
    funext i
    rw [ih fun f hf => hl f (List.mem_cons_of_mem _ hf)]
    congr 1
    exact proj_act (g := gate (fun i => mat i * U e) (edge e) i) (hl e List.mem_cons_self).1
      (hl e List.mem_cons_self).2 x ψ

/-- The averaged norm. The operations of `l`, listed from the last to the first, avoid
the sites `E` projected first. -/
theorem avg_norm_le (h : Uniform mat) (hU : ∀ x, (U x)ᴴ * U x = 1)
    {A B E M D : Finset V} {m : Label V → ℝ}
    (hAB : Disjoint A B) (hB : B = E ∪ M ∪ D) (hEM : Disjoint E M)
    (hED : Disjoint E D) (hMD : Disjoint M D)
    (hD : ∀ y, m y ≠ 0 → ∀ v ∈ D, y.2 v = false)
    (hE : ∀ y, ∀ z ∈ words E, m (y + zl z) = m y)
    {l : List X} (hl : ∀ e ∈ l, (edge e).1 ≠ (edge e).2)
    (hlE : ∀ e ∈ l, (edge e).1 ∉ E ∧ (edge e).2 ∉ E) {K : ℝ}
    (hK : Cap (twirls (l.map edge) fun y => base (kinds A M) y * m y ^ 2) K) (hK0 : 0 ≤ K)
    (ψ : Wave V) :
    avg (act mat edge U) l.reverse (N A B m) ψ ≤ √K * (norm2 ψ).re := by
  have := h.nonempty
  set c : Label V → ℝ := fun y => base (kinds A M) y * m y ^ 2 with hc
  have hc0 : ∀ y, 0 ≤ c y := fun y => mul_nonneg (base_nonneg _ y) (_root_.sq_nonneg _)
  have hn : ∀ ψ : Wave V, 0 ≤ (norm2 ψ).re := fun ψ => by
    rw [norm2_re]
    positivity
  have hrl : ∀ e ∈ l.reverse, (edge e).1 ∉ E ∧ (edge e).2 ∉ E :=
    fun e he => hlE e (List.mem_reverse.mp he)
  calc avg (act mat edge U) l.reverse (N A B m) ψ
      ≤ avg (act mat edge U) l.reverse
          (fun ψ => ∑ x ∈ words E, √(∑ y, c y * sq (proj E x ψ) y)) ψ :=
        avg_mono (fun φ => norm_split hAB hB hEM hED hMD hD hE φ) ψ
    _ = ∑ x ∈ words E, avg (act mat edge U) l.reverse
          (fun ψ => √(∑ y, c y * sq (proj E x ψ) y)) ψ :=
        avg_sum _ _ _ _
    _ ≤ ∑ x ∈ words E, √K * (norm2 (proj E x ψ)).re := by
        refine sum_le_sum fun x _ => ?_
        calc _ ≤ √(avg (act mat edge U) l.reverse (fun ψ => ∑ y, c y * sq (proj E x ψ) y) ψ) :=
              avg_sqrt_le (fun φ => sum_nonneg fun y _ => mul_nonneg (hc0 y) (sq_nonneg' _ y)) ψ
          _ = √(∑ y, twirls (l.map edge) c y * sq (proj E x ψ) y) := by
              congr 1
              rw [avg_proj hrl x (fun ψ => ∑ y, c y * sq ψ y)]
              have := avg_sq h hU (l := l.reverse)
                (fun e he => hl e (List.mem_reverse.mp he)) c (proj E x ψ)
              rw [List.map_reverse, List.reverse_reverse] at this
              exact this
          _ ≤ √(K * (norm2 (proj E x ψ)).re ^ 2) := Real.sqrt_le_sqrt (hK _)
          _ = _ := by rw [Real.sqrt_mul hK0, Real.sqrt_sq (hn _)]
    _ = _ := by rw [← mul_sum, sum_norm2_proj]

end A43.Entropy
