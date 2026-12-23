import A43.Entropy.Waves
import A43.Clifford.Bridge

/-!
# Gates with a fixed unitary part

An operation applies a fixed two-qubit unitary matrix and then a uniform Clifford
gate. The fixed part does not change the averages of squared Pauli means, since
the sum of the squares over the Pauli strings on two sites is unitarily invariant.
Clifford circuits have the identity as fixed part. For Haar gates the fixed part is
itself random.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford
open private expect_pairWord from A43.Clifford.Discrete

variable {V : Type} [Fintype V] [DecidableEq V]
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

/-! ### Pauli strings on two sites -/

theorem sigma_complete (a b a' b' : Bool) :
    ∑ c : Cell, sigma c a b * star (sigma c a' b') = if a = a' ∧ b = b' then 2 else 0 := by
  rw [Fintype.sum_prod_type]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp (config := {decide := true}) [sigma, sgn] <;> norm_num

theorem pp_complete (i j i' j' : Pair) :
    ∑ q : Duo, pp q i j * star (pp q i' j') = if i = i' ∧ j = j' then 4 else 0 := by
  have h : ∀ q : Duo, pp q i j * star (pp q i' j') =
      (sigma q.1 i.1 j.1 * star (sigma q.1 i'.1 j'.1)) *
        (sigma q.2 i.2 j.2 * star (sigma q.2 i'.2 j'.2)) := by
    intro q
    simp only [pp, pauli2, Matrix.of_apply, star_mul']
    ring
  simp only [h]
  rw [Fintype.sum_prod_type]
  simp only [← mul_sum, ← sum_mul, sigma_complete]
  by_cases h1 : i.1 = i'.1 <;> by_cases h2 : j.1 = j'.1 <;> by_cases h3 : i.2 = i'.2 <;>
    by_cases h4 : j.2 = j'.2 <;> simp [h1, h2, h3, h4, Prod.ext_iff] <;> norm_num

/-- Parseval's identity on two sites. -/
theorem pp_parseval (R : Matrix Pair Pair ℂ) :
    ∑ q : Duo, (pp q * R).trace * star (pp q * R).trace = 4 * (R * Rᴴ).trace := by
  have h1 : ∀ q : Duo, (pp q * R).trace * star (pp q * R).trace =
      ∑ z : Pair × Pair, ∑ z' : Pair × Pair, (R z.2 z.1 * star (R z'.2 z'.1)) *
        (pp q z.1 z.2 * star (pp q z'.1 z'.2)) := by
    intro q
    have h2 : (pp q * R).trace = ∑ z : Pair × Pair, pp q z.1 z.2 * R z.2 z.1 := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [h2, star_sum, sum_mul_sum]
    refine sum_congr rfl fun z _ => sum_congr rfl fun z' _ => ?_
    rw [star_mul']
    ring
  rw [sum_congr rfl fun q _ => h1 q, sum_comm]
  have h2 : ∀ z : Pair × Pair, (∑ q : Duo, ∑ z' : Pair × Pair, (R z.2 z.1 * star (R z'.2 z'.1)) *
      (pp q z.1 z.2 * star (pp q z'.1 z'.2))) = ∑ z' : Pair × Pair,
        (R z.2 z.1 * star (R z'.2 z'.1)) * (if z.1 = z'.1 ∧ z.2 = z'.2 then (4 : ℂ) else 0) := by
    intro z
    rw [sum_comm]
    exact sum_congr rfl fun z' _ => by rw [← mul_sum, pp_complete]
  rw [sum_congr rfl fun z _ => h2 z]
  have h3 : ∀ z z' : Pair × Pair, (R z.2 z.1 * star (R z'.2 z'.1)) *
      (if z.1 = z'.1 ∧ z.2 = z'.2 then (4 : ℂ) else 0) =
        if z = z' then 4 * (R z.2 z.1 * star (R z.2 z.1)) else 0 := by
    intro z z'
    by_cases h : z = z'
    · subst h
      simp [mul_comm]
    · rw [if_neg fun h' => h (Prod.ext h'.1 h'.2), if_neg h, mul_zero]
  simp only [h3, sum_ite_eq, mem_univ, if_true]
  rw [← mul_sum, Fintype.sum_prod_type, sum_comm]
  rfl

/-- The part of a wave seen by Pauli strings that agree with `x` off the edge. -/
def red (x : Label V) (e : V × V) (ψ : Wave V) : Matrix Pair Pair ℂ :=
  ∑ r : {w : V // w ≠ e.1 ∧ w ≠ e.2} → Bool, ∑ r' : {w : V // w ≠ e.1 ∧ w ≠ e.2} → Bool,
    (∏ w : {w : V // w ≠ e.1 ∧ w ≠ e.2}, sigma (x.1 w, x.2 w) (r w) (r' w)) •
      vecMulVec (fun b => ψ (pairWord e.1 e.2 r' b)) (star fun b => ψ (pairWord e.1 e.2 r b))

theorem expect_red {e : V × V} (he : e.1 ≠ e.2) (x : Label V) (q : Duo) (ψ : Wave V) :
    expect (put2 x e q) ψ = (pp q * red x e ψ).trace := by
  have hp : ((put2 x e q).1 e.1, (put2 x e q).2 e.1) = q.1 := cell_put2_fst x e q
  have hq : ((put2 x e q).1 e.2, (put2 x e q).2 e.2) = q.2 := cell_put2_snd he x q
  rw [expect_pairWord _ he, red, mul_sum, trace_sum]
  refine sum_congr rfl fun r _ => ?_
  rw [mul_sum, trace_sum]
  refine sum_congr rfl fun r' _ => ?_
  rw [hp, hq, Matrix.mul_smul, trace_smul, smul_eq_mul, mul_vecMulVec, trace_vecMulVec,
    dotProduct_comm]
  congr 1
  refine prod_congr rfl fun w _ => ?_
  simp [put2, w.2.1, w.2.2]

theorem red_act {g : Gate V} (huv : g.u ≠ g.v) (x : Label V) (ψ : Wave V) :
    red x (g.u, g.v) (g.act ψ) = g.mat * red x (g.u, g.v) ψ * g.matᴴ := by
  have hact : ∀ r, (fun b => g.act ψ (pairWord g.u g.v r b)) =
      g.mat *ᵥ fun b => ψ (pairWord g.u g.v r b) := by
    intro r; funext b; exact g.act_pair huv ψ r b
  simp only [red, hact, mul_sum, sum_mul, Matrix.mul_smul, Matrix.smul_mul, mul_vecMulVec,
    vecMulVec_mul, star_mulVec]

/-- The fixed part of an operation. -/
def fixed (e : V × V) (U : Matrix Pair Pair ℂ) : Gate V := ⟨e.1, e.2, U⟩

theorem sq_eq (ψ : Wave V) (x : Label V) : ((sq ψ x : ℝ) : ℂ) = expect x ψ * star (expect x ψ) := by
  have h : expect x ψ = ((expect x ψ).re : ℂ) := Complex.ext rfl (expect_im _ _)
  rw [h, Complex.star_def, Complex.conj_ofReal, sq]
  push_cast
  ring

variable {e : V × V} {U : Matrix Pair Pair ℂ}

theorem red_fixed (he : e.1 ≠ e.2) (ψ : Wave V) (x : Label V) :
    red x e ((fixed e U).act ψ) = U * red x e ψ * Uᴴ := red_act (g := fixed e U) he x ψ

theorem sq_fixed_idd (he : e.1 ≠ e.2) (hU : Uᴴ * U = 1) (ψ : Wave V) (x : Label V) :
    sq ((fixed e U).act ψ) (put2 x e idd) = sq ψ (put2 x e idd) := by
  have h : expect (put2 x e idd) ((fixed e U).act ψ) = expect (put2 x e idd) ψ := by
    rw [expect_red he, expect_red he, red_fixed he, pp_idd, one_mul, one_mul,
      trace_mul_comm, ← Matrix.mul_assoc, hU, one_mul]
  rw [sq, sq, h]

/-- The squares over the strings on two sites keep their sum. -/
theorem sum_sq_fixed (he : e.1 ≠ e.2) (hU : Uᴴ * U = 1) (ψ : Wave V) (x : Label V) :
    ∑ q : Duo, sq ((fixed e U).act ψ) (put2 x e q) = ∑ q : Duo, sq ψ (put2 x e q) := by
  have h : ∀ φ : Wave V, ((∑ q : Duo, sq φ (put2 x e q) : ℝ) : ℂ) =
      4 * (red x e φ * (red x e φ)ᴴ).trace := by
    intro φ
    rw [← pp_parseval, Complex.ofReal_sum]
    exact sum_congr rfl fun q _ => by rw [sq_eq, expect_red he]
  refine Complex.ofReal_injective ?_
  rw [h, h, red_fixed he]
  congr 1
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  calc (U * red x e ψ * Uᴴ * (U * ((red x e ψ)ᴴ * Uᴴ))).trace
      = (U * (red x e ψ * (Uᴴ * U) * (red x e ψ)ᴴ * Uᴴ)).trace := by
        congr 1
        simp only [Matrix.mul_assoc]
    _ = (red x e ψ * (Uᴴ * U) * (red x e ψ)ᴴ * (Uᴴ * U)).trace := by
        rw [trace_mul_comm]
        simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, mul_one, mul_one]

/-- A fixed unitary matrix does not change twirled sums. -/
theorem sum_twirl_fixed (he : e.1 ≠ e.2) (hU : Uᴴ * U = 1) (c : Label V → ℝ) (ψ : Wave V) :
    ∑ x, twirl e c x * sq ((fixed e U).act ψ) x = ∑ x, twirl e c x * sq ψ x := by
  rw [← sum_twirl e he, ← sum_twirl e he]
  refine sum_congr rfl fun x _ => ?_
  congr 1
  unfold twirl
  split_ifs with h0
  · have h1 : (cell x e.1, cell x e.2) = idd := Prod.ext h0.1 h0.2
    have h2 := sq_fixed_idd he hU ψ x
    rwa [← h1, put2_self] at h2
  · congr 1
    have h1 := sum_sq_fixed he hU ψ x
    rw [← add_sum_erase _ _ (mem_univ idd), ← add_sum_erase _ _ (mem_univ idd),
      sq_fixed_idd he hU] at h1
    exact add_left_cancel h1

/-! ### Operations -/

theorem act_act {g h : Gate V} (hu : h.u = g.u) (hv : h.v = g.v) (huv : g.u ≠ g.v) (ψ : Wave V) :
    g.act (h.act ψ) = (⟨g.u, g.v, g.mat * h.mat⟩ : Gate V).act ψ := by
  obtain ⟨u, v, G⟩ := g
  obtain ⟨u', v', H⟩ := h
  change u' = u at hu
  change v' = v at hv
  subst hu hv
  change u' ≠ v' at huv
  funext s
  have hs : ∀ z : Pair, put (put s u' z.1) v' z.2 u' = z.1 := fun z => by simp [put, huv]
  have hs' : ∀ z : Pair, put (put s u' z.1) v' z.2 v' = z.2 := fun z => by simp [put]
  have hss : ∀ z z' : Pair, put (put (put (put s u' z.1) v' z.2) u' z'.1) v' z'.2 =
      put (put s u' z'.1) v' z'.2 := by
    intro z z'
    funext w
    by_cases h1 : w = v'
    · simp [put, h1]
    · by_cases h2 : w = u' <;> simp [put, h1, h2]
  simp only [Gate.act, hs, hs', hss, Matrix.mul_apply, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun z' _ => by ring

/-- The operation `x` at the edge `edge x` applies the fixed matrix `U x` and then
the member `i` of the family. -/
def act (mat : ι → Matrix Pair Pair ℂ) {E : Type} (edge : E → V × V)
    (U : E → Matrix Pair Pair ℂ) (x : E) (i : ι) (ψ : Wave V) : Wave V :=
  (gate (fun i => mat i * U x) (edge x) i).act ψ

variable {E : Type} {edge : E → V × V} {U : E → Matrix Pair Pair ℂ}

theorem act_eq {x : E} (hx : (edge x).1 ≠ (edge x).2) (i : ι) (ψ : Wave V) :
    act mat edge U x i ψ = (gate mat (edge x) i).act ((fixed (edge x) (U x)).act ψ) :=
  (act_act (g := gate mat (edge x) i) (h := fixed (edge x) (U x)) rfl rfl hx ψ).symm

/-- Average over a list of operations, the first of which acts first. -/
theorem avg_sq (h : Uniform mat) (hU : ∀ x, (U x)ᴴ * U x = 1) {l : List E}
    (hl : ∀ x ∈ l, (edge x).1 ≠ (edge x).2) (c : Label V → ℝ) (ψ : Wave V) :
    avg (act mat edge U) l (fun ψ => ∑ x, c x * sq ψ x) ψ =
      ∑ x, twirls (l.map edge).reverse c x * sq ψ x := by
  induction l generalizing ψ with
  | nil => rfl
  | cons e l ih =>
    have he := hl e List.mem_cons_self
    simp only [avg, List.map_cons, List.reverse_cons, twirls_append, twirls_cons, twirls_nil]
    rw [← sum_twirl_fixed he (hU e), ← mean_sq he h]
    refine congrArg mean (funext fun i => ?_)
    rw [ih fun f hf => hl f (List.mem_cons_of_mem _ hf), act_eq he]

theorem norm2_act_unitary {g : Gate V} (huv : g.u ≠ g.v) (hg : g.matᴴ * g.mat = 1) (ψ : Wave V) :
    norm2 (g.act ψ) = norm2 ψ := by
  have h := g.mass_act huv hg ψ
  refine Complex.ext ?_ ((norm2_im _).trans (norm2_im _).symm)
  rw [norm2_re, norm2_re]
  exact h

theorem unitary_mul {G H : Matrix Pair Pair ℂ} (hG : Gᴴ * G = 1) (hH : Hᴴ * H = 1) :
    (G * H)ᴴ * (G * H) = 1 := by
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Gᴴ, hG, one_mul, hH]

/-- Operations preserve the norm. -/
theorem norm2_act_op (h : Uniform mat) (hU : ∀ x, (U x)ᴴ * U x = 1) {x : E}
    (hx : (edge x).1 ≠ (edge x).2) (i : ι) (ψ : Wave V) :
    norm2 (act mat edge U x i ψ) = norm2 ψ :=
  norm2_act_unitary (g := gate (fun i => mat i * U x) (edge x) i) hx
    (unitary_mul (h.clifford i).1 (hU x)) ψ

/-! ### Purity -/

/-- The squared entries of `M Mᴴ` add up to at most the squared trace. -/
theorem gram_sq_le {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] (M : Matrix I J ℂ) :
    ((M * Mᴴ) * (M * Mᴴ)ᴴ).trace.re ≤ (M * Mᴴ).trace.re ^ 2 := by
  have h0 : ∀ {K : Type} [Fintype K] (N : Matrix I K ℂ),
      (N * Nᴴ).trace.re = ∑ i, ∑ j, ‖N i j‖ ^ 2 := fun N => weight_eq N
  rw [h0, h0, pow_two, sum_mul_sum]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have h1 : (M * Mᴴ) i j = ∑ k, M i k * star (M j k) := rfl
  rw [h1]
  calc ‖∑ k, M i k * star (M j k)‖ ^ 2 ≤ (∑ k, ‖M i k‖ * ‖M j k‖) ^ 2 := by
        refine pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (le_of_eq ?_)) 2
        exact sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
    _ ≤ _ := sum_mul_sq_le_sq_mul_sq _ _ _

/-- The purity of a region is at most the squared norm. -/
theorem purity_le (E : Finset V) (ψ : Wave V) :
    ((2 : ℝ) ^ E.card)⁻¹ * ∑ a ∈ supported E, sq ψ a ≤ (norm2 ψ).re ^ 2 := by
  classical
  set M := branch E Eᶜ ψ (fun _ => false) with hM
  have hproj : proj (E ∪ Eᶜ)ᶜ (fun _ => false) ψ = ψ := by
    funext s
    simp [Clifford.proj]
  have h1 : ∀ b : Label ↥E, (pauli b * (M * Mᴴ)).trace = expect (ext E b) ψ := by
    intro b
    rw [hM, trace_pauli_gram disjoint_compl_right, hproj]
  have h2 : (M * Mᴴ).trace = norm2 ψ := by rw [hM, trace_gram disjoint_compl_right, hproj]
  have h3 := gram_sq_le M
  rw [h2, parseval] at h3
  refine le_trans (le_of_eq ?_) h3
  have h4 : ((2 : ℂ) ^ Fintype.card ↥E)⁻¹ = (((2 : ℝ) ^ E.card)⁻¹ : ℝ) := by
    rw [Fintype.card_coe]
    push_cast
    rfl
  simp only [h1, ← sq_eq]
  rw [h4, ← Complex.ofReal_sum, ← Complex.ofReal_mul, Complex.ofReal_re]
  congr 1
  refine sum_nbij' (fun c => (fun w => c.1 w.1, fun w => c.2 w.1)) (ext E) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · intro b _
    exact mem_supported.mpr fun w hw => by simp [Clifford.ext, hw]
  · intro c hc
    have hc' := mem_supported.mp hc
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · by_cases hP : w ∈ E
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (hc' w hP).1]
    · by_cases hP : w ∈ E
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (hc' w hP).2]
  · intro b _
    exact Prod.ext (funext fun w => by simp [Clifford.ext]) (funext fun w => by simp [Clifford.ext])
  · intro c hc
    have hc' := mem_supported.mp hc
    congr 1
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · by_cases hP : w ∈ E
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (hc' w hP).1]
    · by_cases hP : w ∈ E
      · simp [Clifford.ext, hP]
      · simp [Clifford.ext, hP, (hc' w hP).2]

/-- A normalized swap word pairs with the squared means to a purity, which is at
most the squared norm. -/
theorem sum_sw_le (ψ : Wave V) (S : Spins V) : ∑ x, sw S x * sq ψ x ≤ (norm2 ψ).re ^ 2 := by
  classical
  set E : Finset V := univ.filter fun v => S v = true with hE
  have hsw : ∀ x, sw S x = if x ∈ supported E then ((2 : ℝ) ^ E.card)⁻¹ else 0 := by
    intro x
    have h1 : sw S x = ∏ v, (if S v then (1 / 2 : ℝ) else 1) *
        (if S v = false ∧ cell x v ≠ idc then 0 else 1) := by
      refine prod_congr rfl fun v _ => ?_
      unfold loc
      cases S v <;> by_cases h : cell x v = idc <;> simp [h]
    rw [h1, prod_mul_distrib]
    have h2 : ∏ v, (if S v then (1 / 2 : ℝ) else 1) = ((2 : ℝ) ^ E.card)⁻¹ := by
      rw [← prod_filter, prod_const, ← hE, one_div, inv_pow]
    rw [h2]
    split_ifs with hx
    · rw [prod_eq_one, mul_one]
      intro v _
      rw [if_neg]
      rintro ⟨h3, h4⟩
      have h5 := (mem_supported.mp hx) v (by simp [hE, h3])
      exact h4 (Prod.ext h5.1 h5.2)
    · rw [mem_supported] at hx
      push Not at hx
      obtain ⟨v, hv, hc⟩ := hx
      have h3 : S v = false := by simpa [hE] using hv
      rw [prod_eq_zero (mem_univ v), mul_zero]
      rw [if_pos]
      refine ⟨h3, fun h4 => ?_⟩
      exact hc (congrArg Prod.fst h4) (congrArg Prod.snd h4)
  refine le_trans (le_of_eq ?_) (purity_le E ψ)
  simp only [hsw, ite_mul, zero_mul]
  rw [← sum_filter, filter_mem_eq_inter, univ_inter, mul_sum]

end A43.Entropy
