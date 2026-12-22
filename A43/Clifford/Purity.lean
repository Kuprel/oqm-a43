import A43.Clifford.Bridge

/-!
# Pauli purities of waves with discrete means

For a nonzero wave whose Pauli means are discrete, the purity of a region
counts the stabilizing labels supported there. The stabilizing labels form
a commuting subgroup with `2 ^ n` elements, which gives the inverse
Schmidt rank, the symmetry between a region and its complement,
subadditivity, and the effect of bits frozen by a projection.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {W : Type} [Fintype W] [DecidableEq W]

theorem pur_nonneg (E : Finset W) (φ : Wave W) : 0 ≤ pur E φ := by
  unfold pur
  exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)

private theorem pu_norm2_ne_zero {φ : Wave W} (h0 : φ ≠ 0) : norm2 φ ≠ 0 :=
  fun h => h0 (norm2_eq_zero.mp h)

theorem pur_pos {φ : Wave W} (h0 : φ ≠ 0) (E : Finset W) : 0 < pur E φ := by
  unfold pur
  have hn' : 0 < ‖norm2 φ‖ := norm_pos_iff.mpr (pu_norm2_ne_zero h0)
  apply mul_pos (by positivity)
  calc (0:ℝ) < ‖expect 0 φ‖ ^ 2 / ‖norm2 φ‖ ^ 2 := by rw [expect_zero]; positivity
    _ ≤ _ := Finset.single_le_sum (f := fun a => ‖expect a φ‖ ^ 2 / ‖norm2 φ‖ ^ 2)
          (fun _ _ => by positivity) (zero_mem_supported E)

private theorem pu_supported_empty : supported (∅ : Finset W) = {0} := by
  ext a
  simp only [mem_supported, Finset.notMem_empty, not_false_eq_true, forall_const,
    Finset.mem_singleton]
  constructor
  · intro h
    exact Prod.ext (funext fun w => (h w).1) (funext fun w => (h w).2)
  · rintro rfl w
    exact ⟨rfl, rfl⟩

theorem pur_empty {φ : Wave W} (h0 : φ ≠ 0) : pur ∅ φ = 1 := by
  unfold pur
  rw [pu_supported_empty, Finset.sum_singleton, expect_zero]
  have hn' : ‖norm2 φ‖ ≠ 0 := norm_ne_zero_iff.mpr (pu_norm2_ne_zero h0)
  simp [hn']

private theorem pu_expect_smul (a : Label W) (φ : Wave W) (c : ℂ) :
    expect a (c • φ) = (star c * c) * expect a φ := by
  unfold expect
  rw [Matrix.mulVec_smul, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul]
  ring

private theorem pu_norm2_smul (φ : Wave W) (c : ℂ) :
    norm2 (c • φ) = (star c * c) * norm2 φ := by
  unfold norm2
  rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  ring

theorem pur_smul (E : Finset W) (φ : Wave W) {c : ℂ} (hc : c ≠ 0) :
    pur E (c • φ) = pur E φ := by
  unfold pur
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  have hk : star c * c ≠ 0 := mul_ne_zero (star_ne_zero.mpr hc) hc
  rw [pu_expect_smul, pu_norm2_smul]
  generalize star c * c = k at hk ⊢
  rw [norm_mul, norm_mul, mul_pow, mul_pow,
    mul_div_mul_left _ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hk))]

private theorem pu_mem_stab_iff {φ : Wave W} {a : Label W} :
    a ∈ stab φ ↔ ∃ e : Bool, expect a φ = sgn e * norm2 φ := by
  simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro (h | h)
    · exact ⟨false, by simp [sgn, h]⟩
    · exact ⟨true, by simp [sgn, h]⟩
  · rintro ⟨e, he⟩
    cases e
    · left; simpa [sgn] using he
    · right; simpa [sgn] using he

theorem pur_eq_card {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) (E : Finset W) :
    pur E φ = ((2 : ℝ) ^ E.card)⁻¹ * (stab φ ∩ supported E).card := by
  unfold pur
  congr 1
  have hn : norm2 φ ≠ 0 := pu_norm2_ne_zero h0
  have hn' : ‖norm2 φ‖ ≠ 0 := norm_ne_zero_iff.mpr hn
  rw [Finset.inter_comm, ← Finset.filter_mem_eq_inter, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro a _
  rcases h a with h1 | h1 | h1
  · have : a ∉ stab φ := by
      simp only [stab, Finset.mem_filter, Finset.mem_univ, true_and, h1, not_or]
      exact ⟨fun h2 => hn h2.symm, fun h2 => hn (neg_eq_zero.mp h2.symm)⟩
    simp [h1, this]
  · have : a ∈ stab φ := by simp [stab, h1]
    simp [h1, this, hn']
  · have : a ∈ stab φ := by simp [stab, h1]
    simp [h1, this, hn']

/-- The Pauli mean of the rank-one matrix of a wave. -/
private theorem pu_trace_pauli_vecMulVec (a : Label W) (φ : Wave W) :
    (pauli a * Matrix.vecMulVec φ (star φ)).trace = expect a φ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, expect,
    dotProduct, Matrix.mulVec, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pu_trace_vecMulVec_sq (φ : Wave W) :
    (Matrix.vecMulVec φ (star φ) * (Matrix.vecMulVec φ (star φ))ᴴ).trace =
      norm2 φ * norm2 φ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.vecMulVec_apply,
    norm2, dotProduct, Pi.star_apply, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem pu_norm2_eq_ofReal (φ : Wave W) : norm2 φ = ((‖norm2 φ‖ : ℝ) : ℂ) := by
  have him := norm2_im φ
  have hre : 0 ≤ (norm2 φ).re := by rw [norm2_re]; positivity
  apply Complex.ext
  · simp only [Complex.ofReal_re]
    rw [Complex.norm_eq_sqrt_sq_add_sq, him]
    simp [Real.sqrt_sq hre]
  · simp [him]

/-- Every nonzero wave is pure on the whole register. -/
theorem pur_univ {φ : Wave W} (h0 : φ ≠ 0) : pur Finset.univ φ = 1 := by
  have hp := parseval (Matrix.vecMulVec φ (star φ))
  simp only [pu_trace_vecMulVec_sq, pu_trace_pauli_vecMulVec] at hp
  have hp' :
      ‖norm2 φ‖ ^ 2 = ((2 : ℝ) ^ Fintype.card W)⁻¹ * ∑ a, ‖expect a φ‖ ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [← pu_norm2_eq_ofReal, sq, hp]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    rw [← Complex.mul_conj']
    rfl
  have hn' : ‖norm2 φ‖ ≠ 0 := norm_ne_zero_iff.mpr (pu_norm2_ne_zero h0)
  unfold pur
  rw [supported_univ, Finset.card_univ, ← Finset.sum_div, ← mul_div_assoc, ← hp']
  field_simp

theorem card_stab {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) :
    (stab φ).card = 2 ^ Fintype.card W := by
  have h1 := pur_univ h0
  rw [pur_eq_card h h0, supported_univ, Finset.inter_univ, Finset.card_univ] at h1
  have h2 : ((stab φ).card : ℝ) = 2 ^ Fintype.card W := by
    have h3 : (0 : ℝ) < 2 ^ Fintype.card W := by positivity
    field_simp at h1
    linarith
  exact_mod_cast h2

/-- Stabilizing labels commute. -/
theorem omega_stab {φ : Wave W} (h0 : φ ≠ 0) {a b : Label W} (ha : a ∈ stab φ)
    (hb : b ∈ stab φ) : omega a b = false := by
  obtain ⟨e, he⟩ := pu_mem_stab_iff.mp ha
  obtain ⟨f, hf⟩ := pu_mem_stab_iff.mp hb
  have pa := eigen_of_expect he
  have pb := eigen_of_expect hf
  have hc : (pauli a * pauli b) *ᵥ φ = (sgn (omega a b) • (pauli b * pauli a)) *ᵥ φ := by
    rw [pauli_comm a b]
  rw [← Matrix.mulVec_mulVec, pb, Matrix.mulVec_smul, pa, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, pa, Matrix.mulVec_smul, pb] at hc
  obtain ⟨s, hs⟩ := Function.ne_iff.mp h0
  have hcs := congrFun hc s
  cases hω : omega a b
  · rfl
  · exfalso
    rw [hω] at hcs
    simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hcs hs
    cases e <;> cases f <;> simp [sgn] at hcs <;>
      first
      | exact hs (by linear_combination hcs / 2)
      | exact hs (by linear_combination -hcs / 2)

/-- For a pure stabilizer wave the stabilizing labels are their own complement. -/
theorem perp_stab {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) : perp (stab φ) = stab φ := by
  have hsub : stab φ ⊆ perp (stab φ) := fun a ha =>
    mem_perp.mpr fun s hs => omega_stab h0 ha hs
  have hc := card_perp (stab_isSub h h0)
  rw [card_stab h h0] at hc
  have h4 : (4 : ℕ) ^ Fintype.card W = 2 ^ Fintype.card W * 2 ^ Fintype.card W := by
    rw [← mul_pow]
    norm_num
  rw [h4] at hc
  have hp : (perp (stab φ)).card = 2 ^ Fintype.card W :=
    Nat.eq_of_mul_eq_mul_left (by positivity) hc
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hp, card_stab h h0])).symm

private theorem pu_lift_univ (E : Finset W) : lift (Finset.univ : Finset ↥E) = E := by
  rw [lift, Finset.univ_eq_attach, Finset.attach_map_val]

open scoped ComplexOrder in
/-- Purity is the inverse Schmidt rank. -/
theorem pur_mul_rank {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) (E : Finset W) :
    pur E φ * (reshape E φ).rank = 1 := by
  have hdisj : Disjoint E Eᶜ := disjoint_compl_right
  have hproj : proj (E ∪ Eᶜ)ᶜ (fun _ => false) φ = φ := by
    rw [Finset.union_compl, Finset.compl_univ]
    funext s
    simp [proj]
  have hpsd : (reshape E φ * (reshape E φ)ᴴ).PosSemidef :=
    Matrix.posSemidef_self_mul_conjTranspose _
  have hd : DiscreteM (reshape E φ * (reshape E φ)ᴴ) :=
    discreteM_gram hdisj (ψ := φ) (y := fun _ => false) (by rw [hproj]; exact h)
  have htr : (reshape E φ * (reshape E φ)ᴴ).trace ≠ 0 := by
    have := trace_gram hdisj φ (fun _ => false)
    rw [hproj] at this
    rw [reshape, this]
    exact pu_norm2_ne_zero h0
  have hpur : purM Finset.univ (reshape E φ * (reshape E φ)ᴴ) = pur E φ := by
    have := purM_gram hdisj φ (fun _ => false) Finset.univ
    rw [hproj, pu_lift_univ] at this
    exact this
  have := purM_mul_rank hpsd hd htr
  rw [hpur, Matrix.rank_self_mul_conjTranspose] at this
  exact this

/-- The two sides of a pure state have the same purity. -/
theorem pur_compl {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) (E : Finset W) :
    pur Eᶜ φ = pur E φ := by
  rw [pur_eq_card h h0, pur_eq_card h h0]
  have hc := card_perp_inter (stab_isSub h h0) E
  rw [perp_stab h h0, card_stab h h0] at hc
  have hn : Fintype.card W = E.card + Eᶜ.card := by
    rw [Finset.card_compl]
    have := Finset.card_le_univ E
    omega
  have hcR : ((stab φ ∩ supported E).card : ℝ) * (2 ^ E.card * 2 ^ Eᶜ.card) =
      (2 ^ E.card * 2 ^ E.card) * (stab φ ∩ supported Eᶜ).card := by
    rw [← pow_add, ← hn, ← mul_pow]
    exact_mod_cast hc
  have h1 : (0 : ℝ) < 2 ^ E.card := by positivity
  have h2 : (0 : ℝ) < 2 ^ Eᶜ.card := by positivity
  rw [inv_mul_eq_div, inv_mul_eq_div, div_eq_div_iff h2.ne' h1.ne']
  exact mul_left_cancel₀ h1.ne' (by linear_combination -hcR : (2 : ℝ) ^ E.card *
    ((stab φ ∩ supported Eᶜ).card * 2 ^ E.card) =
      2 ^ E.card * ((stab φ ∩ supported E).card * 2 ^ Eᶜ.card))

private theorem pu_supported_mono {E F : Finset W} (hEF : E ⊆ F) {a : Label W}
    (ha : a ∈ supported E) : a ∈ supported F := by
  rw [mem_supported] at ha ⊢
  exact fun w hw => ha w (fun h => hw (hEF h))

private theorem pu_bool_add_false (x : Bool) : x + false = x := by cases x <;> rfl

private theorem pu_false_add_bool (x : Bool) : false + x = x := by cases x <;> rfl

/-- A sum of labels supported on disjoint regions determines its summands. -/
private theorem pu_eq_of_add_eq {E F : Finset W} (hEF : Disjoint E F) {a a' b b' : Label W}
    (ha : a ∈ supported E) (ha' : a' ∈ supported E) (hb : b ∈ supported F)
    (hb' : b' ∈ supported F) (h : a + b = a' + b') : a = a' ∧ b = b' := by
  rw [mem_supported] at ha ha' hb hb'
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [Prod.fst_add, Prod.snd_add] at h1 h2
  have key : ∀ w, a.1 w = a'.1 w ∧ a.2 w = a'.2 w ∧ b.1 w = b'.1 w ∧ b.2 w = b'.2 w := by
    intro w
    have e1 := congrFun h1 w
    have e2 := congrFun h2 w
    simp only [Pi.add_apply] at e1 e2
    by_cases hw : w ∈ E
    · have hwF : w ∉ F := Finset.disjoint_left.mp hEF hw
      obtain ⟨hb1, hb2⟩ := hb w hwF
      obtain ⟨hb1', hb2'⟩ := hb' w hwF
      rw [hb1, hb1', pu_bool_add_false, pu_bool_add_false] at e1
      rw [hb2, hb2', pu_bool_add_false, pu_bool_add_false] at e2
      exact ⟨e1, e2, hb1.trans hb1'.symm, hb2.trans hb2'.symm⟩
    · obtain ⟨ha1, ha2⟩ := ha w hw
      obtain ⟨ha1', ha2'⟩ := ha' w hw
      rw [ha1, ha1', pu_false_add_bool, pu_false_add_bool] at e1
      rw [ha2, ha2', pu_false_add_bool, pu_false_add_bool] at e2
      exact ⟨ha1.trans ha1'.symm, ha2.trans ha2'.symm, e1, e2⟩
  exact ⟨Prod.ext (funext fun w => (key w).1) (funext fun w => (key w).2.1),
    Prod.ext (funext fun w => (key w).2.2.1) (funext fun w => (key w).2.2.2)⟩

/-- Subadditivity of the log-rank, in multiplicative form. -/
theorem pur_union {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) {E F : Finset W}
    (hEF : Disjoint E F) : pur E φ * pur F φ ≤ pur (E ∪ F) φ := by
  rw [pur_eq_card h h0, pur_eq_card h h0, pur_eq_card h h0,
    Finset.card_union_of_disjoint hEF, pow_add]
  have hS := stab_isSub h h0
  have key : (stab φ ∩ supported E).card * (stab φ ∩ supported F).card ≤
      (stab φ ∩ supported (E ∪ F)).card := by
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => p.1 + p.2)
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter] at hp ⊢
      exact ⟨hS.2 _ hp.1.1 _ hp.2.1, add_mem_supported
        (pu_supported_mono Finset.subset_union_left hp.1.2)
        (pu_supported_mono Finset.subset_union_right hp.2.2)⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter] at hp hq
      obtain ⟨h1, h2⟩ := pu_eq_of_add_eq hEF hp.1.2 hq.1.2 hp.2.2 hq.2.2 hpq
      exact Prod.ext h1 h2
  have key' : ((stab φ ∩ supported E).card : ℝ) * (stab φ ∩ supported F).card ≤
      (stab φ ∩ supported (E ∪ F)).card := by exact_mod_cast key
  rw [mul_inv]
  calc _ = ((2 : ℝ) ^ E.card)⁻¹ * ((2 : ℝ) ^ F.card)⁻¹ *
        (((stab φ ∩ supported E).card : ℝ) * (stab φ ∩ supported F).card) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left key' (by positivity)

/-- The Z-type label of a set of sites. -/
private def pu_zlab (T : Finset W) : Label W := (0, fun w => decide (w ∈ T))

private theorem pu_sigma_false (b i j : Bool) :
    sigma (false, b) i j = if i = j then sgn (b && j) else 0 := by
  cases b <;> cases i <;> cases j <;> simp [sigma, sgn] <;> rfl

private theorem pu_pauli_zlab_mulVec (T : Finset W) (φ : Wave W) (s : Word W) :
    (pauli (pu_zlab T) *ᵥ φ) s = (∏ w, sgn (decide (w ∈ T) && s w)) * φ s := by
  simp only [Matrix.mulVec, dotProduct, pauli, pu_zlab, Matrix.of_apply]
  rw [Finset.sum_eq_single s]
  · congr 1
    apply Finset.prod_congr rfl
    intro w _
    simp [Bool.zero_eq_false, pu_sigma_false]
  · intro t _ hts
    obtain ⟨w, hw⟩ := Function.ne_iff.mp hts
    rw [Finset.prod_eq_zero (Finset.mem_univ w)]
    · simp
    · simp [Bool.zero_eq_false, pu_sigma_false, Ne.symm hw]
  · intro hs
    exact absurd (Finset.mem_univ s) hs

private theorem pu_prod_sgn (s : Finset W) (f : W → Bool) :
    ∏ w ∈ s, sgn (f w) = sgn (∑ w ∈ s, f w) := by
  induction s using Finset.induction_on with
  | empty => simp [sgn]
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, sgn_mul]

/-- Z strings on frozen sites stabilize the wave. -/
private theorem pu_zlab_mem_stab {φ : Wave W} {H : Finset W} {y : Word W} (hf : Frozen φ H y)
    {T : Finset W} (hT : T ⊆ H) : pu_zlab T ∈ stab φ := by
  have hP : pauli (pu_zlab T) *ᵥ φ = sgn (∑ w, (decide (w ∈ T) && y w)) • φ := by
    funext s
    rw [pu_pauli_zlab_mulVec, Pi.smul_apply, smul_eq_mul]
    by_cases hs : φ s = 0
    · simp [hs]
    · congr 1
      rw [pu_prod_sgn]
      congr 1
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w ∈ T
      · have : s w = y w := by
          by_contra hne
          exact hs (hf s ⟨w, hT hw, hne⟩)
        simp [hw, this]
      · simp [hw]
  rw [pu_mem_stab_iff]
  refine ⟨∑ w, (decide (w ∈ T) && y w), ?_⟩
  unfold expect norm2
  rw [hP, dotProduct_smul, smul_eq_mul]

private theorem pu_zlab_mem_supported {T Δ : Finset W} (hT : T ⊆ Δ) :
    pu_zlab T ∈ supported Δ := by
  rw [mem_supported]
  intro w hw
  have : w ∉ T := fun h => hw (hT h)
  simp [pu_zlab, this, Bool.zero_eq_false]

private theorem pu_zlab_injective {T T' : Finset W} (h : pu_zlab T = pu_zlab T') : T = T' := by
  have h2 := congrArg Prod.snd h
  ext w
  have := congrFun h2 w
  simp only [pu_zlab] at this
  simpa using this

private theorem pu_omega_zlab_single (c : Label W) (w : W) : omega c (pu_zlab {w}) = c.1 w := by
  simp only [omega, dot, pu_zlab, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single w]
  · simp [Bool.mul_eq_and]
  · intro v _ hv
    simp [hv, Bool.mul_eq_and, Bool.zero_eq_false]
  · simp

/-- Adding a region costs at most one bit for each qubit that is not frozen. -/
theorem pur_add {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) {H : Finset W} {y : Word W}
    (hf : Frozen φ H y) {E Δ : Finset W} (hd : Disjoint E Δ) :
    ((2 : ℝ) ^ (Δ \ H).card)⁻¹ * pur E φ ≤ pur (E ∪ Δ) φ := by
  rw [pur_eq_card h h0, pur_eq_card h h0, Finset.card_union_of_disjoint hd]
  have hS := stab_isSub h h0
  have key : (stab φ ∩ supported E).card * 2 ^ (Δ ∩ H).card ≤
      (stab φ ∩ supported (E ∪ Δ)).card := by
    rw [← Finset.card_powerset, ← Finset.card_product]
    apply Finset.card_le_card_of_injOn (fun p => p.1 + pu_zlab p.2)
    · intro p hp
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
        Finset.mem_powerset] at hp ⊢
      exact ⟨hS.2 _ hp.1.1 _ (pu_zlab_mem_stab hf (hp.2.trans Finset.inter_subset_right)),
        add_mem_supported (pu_supported_mono Finset.subset_union_left hp.1.2)
          (pu_supported_mono Finset.subset_union_right
            (pu_zlab_mem_supported (hp.2.trans Finset.inter_subset_left)))⟩
    · intro p hp q hq hpq
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_inter,
        Finset.mem_powerset] at hp hq
      obtain ⟨h1, h2⟩ := pu_eq_of_add_eq hd hp.1.2 hq.1.2
        (pu_zlab_mem_supported (hp.2.trans Finset.inter_subset_left))
        (pu_zlab_mem_supported (hq.2.trans Finset.inter_subset_left)) hpq
      exact Prod.ext h1 (pu_zlab_injective h2)
  have key' : ((stab φ ∩ supported E).card : ℝ) * 2 ^ (Δ ∩ H).card ≤
      (stab φ ∩ supported (E ∪ Δ)).card := by exact_mod_cast key
  have hcard : (Δ \ H).card + (Δ ∩ H).card = Δ.card := Finset.card_sdiff_add_card_inter Δ H
  rw [← hcard, pow_add, pow_add]
  calc ((2 : ℝ) ^ (Δ \ H).card)⁻¹ * ((2 ^ E.card)⁻¹ * (stab φ ∩ supported E).card)
      = (2 ^ E.card * (2 ^ (Δ \ H).card * 2 ^ (Δ ∩ H).card))⁻¹ *
          ((stab φ ∩ supported E).card * 2 ^ (Δ ∩ H).card) := by
        field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key' (by positivity)

/-- Frozen qubits do not change the purity. -/
theorem pur_frozen {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) {Δ : Finset W} {y : Word W}
    (hf : Frozen φ Δ y) {E : Finset W} (hd : Disjoint E Δ) : pur (E ∪ Δ) φ = pur E φ := by
  apply le_antisymm
  · rw [pur_eq_card h h0, pur_eq_card h h0, Finset.card_union_of_disjoint hd]
    have hS := stab_isSub h h0
    have key : (stab φ ∩ supported (E ∪ Δ)).card ≤
        (stab φ ∩ supported E).card * 2 ^ Δ.card := by
      rw [← Finset.card_powerset, ← Finset.card_product]
      apply Finset.card_le_card_of_injOn
        (fun c => (c + pu_zlab (Δ.filter fun w => c.2 w = true), Δ.filter fun w => c.2 w = true))
      · intro c hc
        simp only [Finset.mem_coe, Finset.mem_inter, Finset.coe_product, Set.mem_prod,
          Finset.mem_powerset] at hc ⊢
        refine ⟨⟨hS.2 _ hc.1 _ (pu_zlab_mem_stab hf (Finset.filter_subset _ _)), ?_⟩,
          Finset.filter_subset _ _⟩
        have hc2 := hc.2
        rw [mem_supported] at hc2 ⊢
        intro w hw
        by_cases hwΔ : w ∈ Δ
        · have hx : c.1 w = false := by
            have := omega_stab h0 hc.1 (pu_zlab_mem_stab hf (Finset.singleton_subset_iff.mpr hwΔ))
            rwa [pu_omega_zlab_single] at this
          cases hc2w : c.2 w <;>
            simp [pu_zlab, hx, hwΔ, hc2w, Bool.zero_eq_false, Bool.add_eq_xor]
        · have hw' : w ∉ E ∪ Δ := by simp [hw, hwΔ]
          obtain ⟨h1, h2⟩ := hc2 w hw'
          simp [pu_zlab, h1, h2, hwΔ, Bool.zero_eq_false, Bool.add_eq_xor]
      · intro c _ c' _ hcc
        simp only [Prod.mk.injEq] at hcc
        obtain ⟨h1, h2⟩ := hcc
        rw [h2] at h1
        exact add_right_cancel h1
    have key' : ((stab φ ∩ supported (E ∪ Δ)).card : ℝ) ≤
        (stab φ ∩ supported E).card * 2 ^ Δ.card := by exact_mod_cast key
    rw [pow_add, mul_inv]
    calc ((2 : ℝ) ^ E.card)⁻¹ * (2 ^ Δ.card)⁻¹ * (stab φ ∩ supported (E ∪ Δ)).card
        ≤ (2 ^ E.card)⁻¹ * (2 ^ Δ.card)⁻¹ *
            ((stab φ ∩ supported E).card * 2 ^ Δ.card) :=
          mul_le_mul_of_nonneg_left key' (by positivity)
      _ = (2 ^ E.card)⁻¹ * (stab φ ∩ supported E).card := by
          field_simp
  · have := pur_add h h0 hf hd
    rwa [Finset.sdiff_self, Finset.card_empty, pow_zero, inv_one, one_mul] at this

theorem pur_le_one {φ : Wave W} (h : Discrete φ) (h0 : φ ≠ 0) (E : Finset W) :
    pur E φ ≤ 1 := by
  have h1 := pur_mul_rank h h0 E
  have h2 := pur_pos h0 E
  have h3 : (1 : ℝ) ≤ (reshape E φ).rank := by
    rcases Nat.eq_zero_or_pos (reshape E φ).rank with h4 | h4
    · rw [h4] at h1
      simp at h1
    · exact_mod_cast h4
  nlinarith

end A43.Clifford
