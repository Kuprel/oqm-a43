import A43.Clifford.Purity

/-!
# Product waves

A wave depending only on the bits of `R`, multiplied by a wave depending
only on the bits outside `R`, is a product state. Gates outside `R` act on
the second factor only, Pauli means factorize, and so do Pauli purities.
The indicator of the strings vanishing on a region is a product of
single-qubit states, hence pure on every region.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The value only depends on the bits in `R`. -/
def Depends (f : Wave W) (R : Finset W) : Prop :=
  ∀ s t : Word W, (∀ v ∈ R, s v = t v) → f s = f t

/-- The indicator of the strings that vanish on `R`. -/
def zeroOn (R : Finset W) : Wave W := fun s => if ∀ v ∈ R, s v = false then 1 else 0

theorem depends_zeroOn (R : Finset W) : Depends (zeroOn R) R := by
  intro s t h
  unfold zeroOn
  congr 1
  apply propext
  constructor
  · intro hs v hv
    rw [← h v hv]
    exact hs v hv
  · intro ht v hv
    rw [h v hv]
    exact ht v hv

theorem vacuum_eq_mul (R : Finset W) : (vacuum : Wave W) = zeroOn R * zeroOn Rᶜ := by
  funext s
  simp only [vacuum, zeroOn, Pi.mul_apply]
  by_cases h : s = fun _ => false
  · subst h
    simp
  · rw [if_neg h]
    have : ∃ v, s v = true := by
      by_contra hc
      push Not at hc
      exact h (funext fun v => by simpa using hc v)
    obtain ⟨v, hv⟩ := this
    by_cases hvR : v ∈ R
    · rw [if_neg (show ¬∀ w ∈ R, s w = false from fun h' => by simp [h' v hvR] at hv),
        zero_mul]
    · rw [if_neg (show ¬∀ w ∈ Rᶜ, s w = false from
        fun h' => by simp [h' v (Finset.mem_compl.2 hvR)] at hv), mul_zero]

theorem zeroOn_ne_zero (R : Finset W) : zeroOn R ≠ 0 := by
  intro h
  have := congrFun h (fun _ => false)
  simp [zeroOn] at this

/-! ### Sums over strings that factor across a region -/

private lemma pw_paste_swap (R : Finset W) (s t : Word W) :
    paste R (paste R s t) (paste R t s) = s := by
  funext w
  simp only [paste]
  split_ifs <;> rfl

/-- Exchange the parts of two strings outside `R`. -/
private def pwSwap (R : Finset W) (p : Word W × Word W) : Word W × Word W :=
  (paste R p.1 p.2, paste R p.2 p.1)

private lemma pw_swap_involutive (R : Finset W) : Function.Involutive (pwSwap R) := by
  intro p
  simp only [pwSwap, pw_paste_swap]

/-- A sum of a product of a function of the bits in `R` and a function of the
bits outside `R` factorizes. -/
private lemma pw_sum_mul_sum {F G : Word W → ℂ} {R : Finset W} (hF : Depends F R)
    (hG : Depends G Rᶜ) :
    (∑ s, F s) * (∑ s, G s) = (Fintype.card (Word W) : ℂ) * ∑ s, F s * G s := by
  rw [Finset.sum_mul_sum]
  have h1 : ∑ s, ∑ t, F s * G t = ∑ s, ∑ t, F (paste R s t) * G (paste R s t) := by
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => ?_
    rw [hF (paste R s t) s fun v hv => by simp [paste, hv],
      hG (paste R s t) t fun v hv => by simp [paste, Finset.mem_compl.1 hv]]
  rw [h1, ← Fintype.sum_prod_type' (fun s t => F (paste R s t) * G (paste R s t))]
  have h2 := Equiv.sum_comp (Function.Involutive.toPerm _ (pw_swap_involutive R))
    (fun p => F p.1 * G p.1)
  simp only [Function.Involutive.coe_toPerm, pwSwap] at h2
  rw [h2, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

/-! ### Pauli strings acting on waves -/

private lemma pw_bool_zero : (0 : Bool) = false := rfl

private lemma pw_bool_add_false (x : Bool) : x + false = x := by cases x <;> rfl

private lemma pw_bool_false_add (x : Bool) : false + x = x := by cases x <;> rfl

private lemma pw_bool_true_add_true : true + true = false := rfl

private lemma pw_bool_eq_add_iff (x y z : Bool) : x = y + z ↔ y = x + z := by
  cases x <;> cases y <;> cases z <;> decide

/-- The nonzero entry of a single-qubit Pauli in the column of `j`. -/
private def pwPh (p : Bool × Bool) (j : Bool) : ℂ :=
  (if p.1 && p.2 then Complex.I else 1) * sgn (p.2 && j)

private lemma pw_sigma_apply (p : Bool × Bool) (i j : Bool) :
    sigma p i j = if i = j + p.1 then pwPh p j else 0 := rfl

/-- The phase of a Pauli string on the row of `s`. -/
private def pwPhase (a : Label W) (s : Word W) : ℂ := ∏ w, pwPh (a.1 w, a.2 w) (s w + a.1 w)

private lemma pw_mulVec_pauli (a : Label W) (ψ : Wave W) (s : Word W) :
    (pauli a *ᵥ ψ) s = pwPhase a s * ψ (s + a.1) := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.sum_eq_single (s + a.1)]
  · congr 1
    simp only [pauli, Matrix.of_apply, pwPhase]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [pw_sigma_apply, if_pos]
    · rfl
    · exact (pw_bool_eq_add_iff _ _ _).2 rfl
  · intro t _ ht
    have : ∃ w, t w ≠ s w + a.1 w := by
      by_contra hc
      push Not at hc
      exact ht (funext hc)
    obtain ⟨w, hw⟩ := this
    have h0 : sigma (a.1 w, a.2 w) (s w) (t w) = 0 := by
      rw [pw_sigma_apply, if_neg]
      rw [pw_bool_eq_add_iff]
      exact hw
    simp only [pauli, Matrix.of_apply]
    rw [Finset.prod_eq_zero (Finset.mem_univ w) h0, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

private lemma pw_expect_eq (a : Label W) (ψ : Wave W) :
    expect a ψ = ∑ s, star (ψ s) * (pwPhase a s * ψ (s + a.1)) := by
  simp only [expect, dotProduct, pw_mulVec_pauli, Pi.star_apply]

/-- The part of a label on a region. -/
private def pwRes (R : Finset W) (a : Label W) : Label W :=
  (fun w => if w ∈ R then a.1 w else false, fun w => if w ∈ R then a.2 w else false)

private lemma pw_ph_false (j : Bool) : pwPh (false, false) j = 1 := by
  simp [pwPh, sgn]

private lemma pw_phase_res (R : Finset W) (a : Label W) (s : Word W) :
    pwPhase a s = pwPhase (pwRes R a) s * pwPhase (pwRes Rᶜ a) s := by
  unfold pwPhase
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w ∈ R
  · simp [pwRes, hw, pw_ph_false]
  · simp [pwRes, hw, pw_ph_false]

private lemma pw_phase_res_congr (R : Finset W) (a : Label W) {s t : Word W}
    (h : ∀ v ∈ R, s v = t v) : pwPhase (pwRes R a) s = pwPhase (pwRes R a) t := by
  unfold pwPhase
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w ∈ R
  · simp [pwRes, hw, h w hw]
  · simp [pwRes, hw, pw_ph_false]

private lemma pw_expect_mul {f χ : Wave W} {R : Finset W} (hf : Depends f R) (hχ : Depends χ Rᶜ)
    (a : Label W) :
    (Fintype.card (Word W) : ℂ) * expect a (f * χ) =
      expect (pwRes R a) f * expect (pwRes Rᶜ a) χ := by
  have hF :
      Depends (fun s => star (f s) * (pwPhase (pwRes R a) s * f (s + (pwRes R a).1))) R := by
    intro s t h
    simp only
    rw [hf s t h, pw_phase_res_congr R a h,
      hf (s + (pwRes R a).1) (t + (pwRes R a).1) fun v hv => by simp [h v hv]]
  have hG :
      Depends (fun s => star (χ s) * (pwPhase (pwRes Rᶜ a) s * χ (s + (pwRes Rᶜ a).1))) Rᶜ := by
    intro s t h
    simp only
    rw [hχ s t h, pw_phase_res_congr Rᶜ a h,
      hχ (s + (pwRes Rᶜ a).1) (t + (pwRes Rᶜ a).1) fun v hv => by simp [h v hv]]
  rw [pw_expect_eq, pw_expect_eq, pw_expect_eq, pw_sum_mul_sum hF hG]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have e1 : f (s + a.1) = f (s + (pwRes R a).1) := hf _ _ fun v hv => by simp [pwRes, hv]
  have e2 : χ (s + a.1) = χ (s + (pwRes Rᶜ a).1) := hχ _ _ fun v hv => by
    simp [pwRes, Finset.mem_compl.1 hv]
  rw [Pi.mul_apply, Pi.mul_apply, pw_phase_res R a s, e1, e2, star_mul']
  ring

private lemma pw_norm2_mul {f χ : Wave W} {R : Finset W} (hf : Depends f R) (hχ : Depends χ Rᶜ) :
    (Fintype.card (Word W) : ℂ) * norm2 (f * χ) = norm2 f * norm2 χ := by
  have hF : Depends (fun s => star (f s) * f s) R := by
    intro s t h
    simp only
    rw [hf s t h]
  have hG : Depends (fun s => star (χ s) * χ s) Rᶜ := by
    intro s t h
    simp only
    rw [hχ s t h]
  simp only [norm2, dotProduct, Pi.star_apply]
  rw [pw_sum_mul_sum hF hG]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Pi.mul_apply, star_mul']
  ring

private lemma pw_norm_ratio {e m X Y N M c : ℂ} (hc : c ≠ 0) (he : c * e = X * Y)
    (hm : c * m = N * M) :
    ‖e‖ ^ 2 / ‖m‖ ^ 2 = (‖X‖ ^ 2 / ‖N‖ ^ 2) * (‖Y‖ ^ 2 / ‖M‖ ^ 2) := by
  have hc' : ‖c‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hc)
  rw [div_mul_div_comm, ← mul_pow, ← mul_pow, ← norm_mul, ← norm_mul, ← he, ← hm, norm_mul,
    norm_mul, mul_pow, mul_pow, mul_div_mul_left _ _ hc']

private lemma pw_sum_supported_split (R E : Finset W) (F G : Label W → ℝ) :
    ∑ a ∈ supported E, F (pwRes R a) * G (pwRes Rᶜ a) =
      (∑ b ∈ supported (E ∩ R), F b) * (∑ c ∈ supported (E ∩ Rᶜ), G c) := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  refine Finset.sum_nbij' (fun a => (pwRes R a, pwRes Rᶜ a)) (fun p => p.1 + p.2) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_supported] at ha
    simp only [Finset.mem_product, mem_supported]
    constructor
    · intro w hw
      by_cases hwR : w ∈ R
      · have : w ∉ E := fun h => hw (Finset.mem_inter.2 ⟨h, hwR⟩)
        simp [pwRes, hwR, ha w this]
      · simp [pwRes, hwR]
    · intro w hw
      by_cases hwR : w ∈ R
      · simp [pwRes, hwR]
      · have : w ∉ E := fun h => hw (Finset.mem_inter.2 ⟨h, Finset.mem_compl.2 hwR⟩)
        simp [pwRes, hwR, ha w this]
  · intro p hp
    simp only [Finset.mem_product, mem_supported] at hp
    rw [mem_supported]
    intro w hw
    have h1 := hp.1 w (fun h => hw (Finset.mem_inter.1 h).1)
    have h2 := hp.2 w (fun h => hw (Finset.mem_inter.1 h).1)
    simp [h1.1, h1.2, h2.1, h2.2, pw_bool_zero]
  · intro a _
    ext w <;> by_cases hw : w ∈ R <;> simp [pwRes, hw, pw_bool_zero]
  · intro p hp
    simp only [Finset.mem_product, mem_supported] at hp
    obtain ⟨hp1, hp2⟩ := hp
    have k1 : ∀ w, w ∉ R → p.1.1 w = false ∧ p.1.2 w = false :=
      fun w hw => hp1 w (fun h => hw (Finset.mem_inter.1 h).2)
    have k2 : ∀ w, w ∈ R → p.2.1 w = false ∧ p.2.2 w = false :=
      fun w hw => hp2 w (fun h => Finset.mem_compl.1 (Finset.mem_inter.1 h).2 hw)
    ext w <;> by_cases hw : w ∈ R
    · simp [pwRes, hw, pw_bool_zero, (k2 w hw).1]
    · simp [pwRes, hw, (k1 w hw).1]
    · simp [pwRes, hw, pw_bool_zero, (k2 w hw).2]
    · simp [pwRes, hw, (k1 w hw).2]
    · simp [pwRes, hw, (k2 w hw).1]
    · simp [pwRes, hw, pw_bool_zero, (k1 w hw).1]
    · simp [pwRes, hw, (k2 w hw).2]
    · simp [pwRes, hw, pw_bool_zero, (k1 w hw).2]
  · intro a _
    rfl

private theorem pw_pur_mul {f χ : Wave W} {R : Finset W} (hf : Depends f R)
    (hχ : Depends χ Rᶜ) (E : Finset W) :
    pur E (f * χ) = pur (E ∩ R) f * pur (E ∩ Rᶜ) χ := by
  have hc : (Fintype.card (Word W) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have key : ∀ a, ‖expect a (f * χ)‖ ^ 2 / ‖norm2 (f * χ)‖ ^ 2 =
      (‖expect (pwRes R a) f‖ ^ 2 / ‖norm2 f‖ ^ 2) *
        (‖expect (pwRes Rᶜ a) χ‖ ^ 2 / ‖norm2 χ‖ ^ 2) :=
    fun a => pw_norm_ratio hc (pw_expect_mul hf hχ a) (pw_norm2_mul hf hχ)
  unfold pur
  rw [Finset.sum_congr rfl fun a _ => key a,
    pw_sum_supported_split R E (fun b => ‖expect b f‖ ^ 2 / ‖norm2 f‖ ^ 2)
      (fun c => ‖expect c χ‖ ^ 2 / ‖norm2 χ‖ ^ 2)]
  have hcard : E.card = (E ∩ R).card + (E ∩ Rᶜ).card := by
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_inter_add_card_sdiff]
  rw [hcard, pow_add, mul_inv]
  ring

/-! ### The indicator of strings vanishing on a region -/

/-- The single-site factor of `zeroOn R`. -/
private def pwZw (R : Finset W) (w : W) (b : Bool) : ℂ := if w ∈ R ∧ b = true then 0 else 1

private lemma pw_zeroOn_eq_prod (R : Finset W) (s : Word W) :
    zeroOn R s = ∏ w, pwZw R w (s w) := by
  unfold zeroOn pwZw
  by_cases h : ∀ v ∈ R, s v = false
  · rw [if_pos h, Finset.prod_eq_one]
    intro w _
    rw [if_neg]
    rintro ⟨hw, hs⟩
    rw [h w hw] at hs
    exact Bool.false_ne_true hs
  · rw [if_neg h]
    push Not at h
    obtain ⟨v, hv, hs⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v)]
    rw [if_pos]
    exact ⟨hv, by simpa using hs⟩

private lemma pw_star_zeroOn (R : Finset W) (s : Word W) : star (zeroOn R s) = zeroOn R s := by
  unfold zeroOn
  split_ifs <;> simp

private lemma pw_sum_prod_word (g : W → Bool → ℂ) :
    ∑ s : Word W, ∏ w, g w (s w) = ∏ w, ∑ b, g w b :=
  (Fintype.prod_sum g).symm

/-- The single-site factor of a Pauli mean of `zeroOn R`. -/
private def pwZeroMean (R : Finset W) (a : Label W) (w : W) : ℂ :=
  if w ∈ R then (if a.1 w then 0 else 1) else (if a.2 w then 0 else 2)

private lemma pw_expect_zeroOn (R : Finset W) (a : Label W) :
    expect a (zeroOn R) = ∏ w, pwZeroMean R a w := by
  rw [pw_expect_eq]
  have h : ∀ s : Word W, star (zeroOn R s) * (pwPhase a s * zeroOn R (s + a.1)) =
      ∏ w, (pwZw R w (s w) * (pwPh (a.1 w, a.2 w) (s w + a.1 w) * pwZw R w (s w + a.1 w))) := by
    intro s
    rw [pw_star_zeroOn, pw_zeroOn_eq_prod, pw_zeroOn_eq_prod, pwPhase, ← Finset.prod_mul_distrib,
      ← Finset.prod_mul_distrib]
    rfl
  rw [Finset.sum_congr rfl fun s _ => h s]
  refine (pw_sum_prod_word
    (fun w b => pwZw R w b * (pwPh (a.1 w, a.2 w) (b + a.1 w) * pwZw R w (b + a.1 w)))).trans ?_
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [Fintype.sum_bool]
  unfold pwZeroMean pwZw pwPh
  by_cases hw : w ∈ R <;> cases a.1 w <;> cases a.2 w <;>
    simp [hw, sgn, pw_bool_add_false, pw_bool_false_add, pw_bool_true_add_true] <;> norm_num

private lemma pw_phase_zero (s : Word W) : pwPhase 0 s = 1 := by
  unfold pwPhase
  exact Finset.prod_eq_one fun w _ => pw_ph_false _

private lemma pw_norm2_eq_expect_zero (ψ : Wave W) : norm2 ψ = expect 0 ψ := by
  rw [pw_expect_eq]
  simp only [norm2, dotProduct, Pi.star_apply, pw_phase_zero, one_mul, Prod.fst_zero, add_zero]

private lemma pw_zeroOn_split (S E : Finset W) : zeroOn S = zeroOn (S ∩ E) * zeroOn (S \ E) := by
  funext s
  simp only [zeroOn, Pi.mul_apply]
  by_cases h1 : ∀ v ∈ S ∩ E, s v = false
  · by_cases h2 : ∀ v ∈ S \ E, s v = false
    · rw [if_pos, if_pos h1, if_pos h2, mul_one]
      intro v hv
      by_cases hvE : v ∈ E
      · exact h1 v (Finset.mem_inter.2 ⟨hv, hvE⟩)
      · exact h2 v (Finset.mem_sdiff.2 ⟨hv, hvE⟩)
    · rw [if_neg, if_neg h2, mul_zero]
      intro h
      exact h2 fun v hv => h v (Finset.mem_sdiff.1 hv).1
  · rw [if_neg, if_neg h1, zero_mul]
    intro h
    exact h1 fun v hv => h v (Finset.mem_inter.1 hv).1

private lemma pw_reshape_mul {f χ : Wave W} {R : Finset W} (hf : Depends f R) (hχ : Depends χ Rᶜ) :
    reshape R (f * χ) = vecMulVec (fun i => f (pin R i (fun _ => false)))
      (fun j => χ (pin Rᶜ j (fun _ => false))) := by
  ext i j
  simp only [reshape, branch, Matrix.of_apply, vecMulVec_apply, Pi.mul_apply]
  rw [hf _ (pin R i (fun _ => false)) fun v hv => by simp [pin, hv],
    hχ _ (pin Rᶜ j (fun _ => false)) fun v hv => by simp [pin, Finset.mem_compl.1 hv]]

theorem discrete_zeroOn (R : Finset W) : Discrete (zeroOn R) := by
  intro a
  rw [pw_norm2_eq_expect_zero, pw_expect_zeroOn, pw_expect_zeroOn]
  by_cases h1 : ∃ w ∈ R, a.1 w = true
  · left
    obtain ⟨w, hw, ha⟩ := h1
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [pwZeroMean, hw, ha])
  by_cases h2 : ∃ w, w ∉ R ∧ a.2 w = true
  · left
    obtain ⟨w, hw, ha⟩ := h2
    exact Finset.prod_eq_zero (Finset.mem_univ w) (by simp [pwZeroMean, hw, ha])
  right
  left
  push Not at h1 h2
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases hw : w ∈ R
  · simp [pwZeroMean, hw, h1 w hw, pw_bool_zero]
  · simp [pwZeroMean, hw, h2 w hw, pw_bool_zero]

/-- A product of single-qubit states is pure on every region. -/
theorem pur_zeroOn (R E : Finset W) : pur E (zeroOn R) = 1 := by
  have hd1 : Depends (zeroOn (R ∩ E)) E := fun s t h =>
    depends_zeroOn (R ∩ E) s t fun v hv => h v (Finset.mem_inter.1 hv).2
  have hd2 : Depends (zeroOn (R \ E)) Eᶜ := fun s t h =>
    depends_zeroOn (R \ E) s t fun v hv => h v (Finset.mem_compl.2 (Finset.mem_sdiff.1 hv).2)
  have h1 := pw_pur_mul hd1 hd2 E
  have h2 := pw_pur_mul hd1 hd2 Finset.univ
  rw [← pw_zeroOn_split] at h1 h2
  rw [Finset.inter_self, Finset.inter_compl, pur_empty (zeroOn_ne_zero _), mul_one] at h1
  rw [Finset.univ_inter, Finset.univ_inter, pur_univ (zeroOn_ne_zero _)] at h2
  have a1 := pur_le_one (discrete_zeroOn (R ∩ E)) (zeroOn_ne_zero _) E
  have a2 := pur_le_one (discrete_zeroOn (R \ E)) (zeroOn_ne_zero _) Eᶜ
  have b1 := pur_nonneg E (zeroOn (R ∩ E))
  rw [h1]
  refine le_antisymm a1 ?_
  nlinarith

theorem rank_reshape_zeroOn (R S : Finset W) : (reshape R (zeroOn S)).rank = 1 := by
  apply le_antisymm
  · have hd1 : Depends (zeroOn (S ∩ R)) R := fun s t h =>
      depends_zeroOn (S ∩ R) s t fun v hv => h v (Finset.mem_inter.1 hv).2
    have hd2 : Depends (zeroOn (S \ R)) Rᶜ := fun s t h =>
      depends_zeroOn (S \ R) s t fun v hv => h v (Finset.mem_compl.2 (Finset.mem_sdiff.1 hv).2)
    rw [pw_zeroOn_split S R, pw_reshape_mul hd1 hd2]
    exact rank_vecMulVec_le _ _
  · have hdet : ((reshape R (zeroOn S)).submatrix (fun _ : Unit => fun _ => false)
        (fun _ : Unit => fun _ => false)).det ≠ 0 := by
      rw [det_unique]
      simp [reshape, branch, pin, zeroOn]
    have h := rank_submatrix_le (reshape R (zeroOn S)) (fun _ : Unit => fun _ => false)
      (fun _ : Unit => fun _ => false)
    rwa [rank_of_det_ne_zero hdet, Fintype.card_unit] at h

theorem frozen_zeroOn (R : Finset W) : Frozen (zeroOn R) R (fun _ => false) := by
  intro s ⟨v, hv, hne⟩
  simp only [zeroOn]
  rw [if_neg]
  intro h
  exact hne (h v hv)

theorem Depends.act {f : Wave W} {R : Finset W} (hf : Depends f R) {g : Gate W}
    (hu : g.u ∈ R) (hv : g.v ∈ R) : Depends (g.act f) R := by
  intro s t h
  unfold Gate.act
  rw [h g.u hu, h g.v hv]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  apply hf
  intro w hw
  simp only [put]
  split_ifs <;> simp [h w hw]

theorem Depends.run {f : Wave W} {R : Finset W} (hf : Depends f R) {gs : List (Gate W)}
    (hg : ∀ g ∈ gs, g.u ∈ R ∧ g.v ∈ R) : Depends (run gs f) R := by
  induction gs generalizing f with
  | nil => exact hf
  | cons g gs ih =>
    obtain ⟨hu, hv⟩ := hg g List.mem_cons_self
    exact ih (hf.act hu hv) (fun k hk => hg k (List.mem_cons_of_mem _ hk))

theorem Depends.proj {f : Wave W} {R : Finset W} (hf : Depends f R) {B : Finset W}
    (hB : B ⊆ R) (x : Word W) : Depends (Clifford.proj B x f) R := by
  intro s t h
  simp only [Clifford.proj]
  have hiff : (∀ v ∈ B, s v = x v) ↔ (∀ v ∈ B, t v = x v) := by
    constructor
    · intro hs v hv
      rw [← h v (hB hv)]
      exact hs v hv
    · intro ht v hv
      rw [h v (hB hv)]
      exact ht v hv
  by_cases hs : ∀ v ∈ B, s v = x v
  · rw [if_pos hs, if_pos (hiff.1 hs), hf s t h]
  · rw [if_neg hs, if_neg (fun ht => hs (hiff.2 ht))]

theorem Depends.mono {f : Wave W} {R S : Finset W} (hf : Depends f R) (h : R ⊆ S) :
    Depends f S := fun s t hst => hf s t fun v hv => hst v (h hv)

/-- A gate outside `R` passes through a factor depending only on `R`. -/
theorem act_mul {f : Wave W} {R : Finset W} (hf : Depends f R) {g : Gate W}
    (hu : g.u ∉ R) (hv : g.v ∉ R) (χ : Wave W) : g.act (f * χ) = f * g.act χ := by
  funext s
  simp only [Gate.act, Pi.mul_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have : f (put (put s g.u z.1) g.v z.2) = f s := by
    apply hf
    intro w hw
    have hwu : w ≠ g.u := fun h => hu (h ▸ hw)
    have hwv : w ≠ g.v := fun h => hv (h ▸ hw)
    simp [put, hwu, hwv]
  rw [this]
  ring

theorem run_mul {f : Wave W} {R : Finset W} (hf : Depends f R) {gs : List (Gate W)}
    (hg : ∀ g ∈ gs, g.u ∉ R ∧ g.v ∉ R) (χ : Wave W) : run gs (f * χ) = f * run gs χ := by
  induction gs generalizing χ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hu, hv⟩ := hg g List.mem_cons_self
    change Circuit.run gs (g.act (f * χ)) = f * Circuit.run gs (g.act χ)
    rw [act_mul hf hu hv, ih (fun k hk => hg k (List.mem_cons_of_mem _ hk))]

theorem proj_mul (B : Finset W) (x : Word W) (f χ : Wave W) :
    Clifford.proj B x (f * χ) = Clifford.proj B x f * χ := by
  funext s
  simp only [Clifford.proj, Pi.mul_apply]
  split <;> simp

theorem mul_ne_zero_of_depends {f χ : Wave W} {R : Finset W} (hf : Depends f R)
    (hχ : Depends χ Rᶜ) (hf0 : f ≠ 0) (hχ0 : χ ≠ 0) : f * χ ≠ 0 := by
  obtain ⟨s, hs⟩ := Function.ne_iff.1 hf0
  obtain ⟨t, ht⟩ := Function.ne_iff.1 hχ0
  intro h
  have h1 := congrFun h (paste R s t)
  rw [Pi.mul_apply, Pi.zero_apply] at h1
  have e1 : f (paste R s t) = f s := hf _ _ fun v hv => by simp [paste, hv]
  have e2 : χ (paste R s t) = χ t := hχ _ _ fun v hv => by simp [paste, Finset.mem_compl.1 hv]
  rw [e1, e2] at h1
  exact mul_ne_zero hs ht h1

theorem ne_zero_left {f χ : Wave W} (h : f * χ ≠ 0) : f ≠ 0 := by
  rintro rfl
  exact h (zero_mul χ)

theorem ne_zero_right {f χ : Wave W} (h : f * χ ≠ 0) : χ ≠ 0 := by
  rintro rfl
  exact h (mul_zero f)

/-- Pauli purity factorizes over a region and its complement. -/
theorem pur_mul {f χ : Wave W} {R : Finset W} (hf : Depends f R) (hχ : Depends χ Rᶜ)
    (hf0 : f ≠ 0) (hχ0 : χ ≠ 0) (E : Finset W) :
    pur E (f * χ) = pur (E ∩ R) f * pur (E ∩ Rᶜ) χ := by
  exact pw_pur_mul hf hχ E

/-- A pure state on `R`, viewed on the whole register, has equal purities on
the two parts of any splitting of `R`. -/
theorem pur_split_eq {χ : Wave W} {R : Finset W} (hχ : Depends χ R) (hd : Discrete χ)
    (h0 : χ ≠ 0) {E F : Finset W} (hEF : Disjoint E F) (hcov : E ∪ F = R) :
    pur E χ = pur F χ := by
  have h1 : zeroOn (∅ : Finset W) = 1 := by
    funext s
    simp [zeroOn]
  have hdep : Depends (zeroOn (∅ : Finset W)) Rᶜ := fun s t _ => by rw [h1]; rfl
  have h2 := pur_mul hχ hdep h0 (zeroOn_ne_zero ∅) Eᶜ
  rw [pur_zeroOn, mul_one, h1, mul_one] at h2
  have h3 : Eᶜ ∩ R = F := by
    ext v
    simp only [Finset.mem_inter, Finset.mem_compl]
    constructor
    · rintro ⟨hvE, hvR⟩
      rw [← hcov, Finset.mem_union] at hvR
      exact hvR.resolve_left hvE
    · intro hvF
      refine ⟨fun hvE => Finset.disjoint_left.1 hEF hvE hvF, ?_⟩
      rw [← hcov]
      exact Finset.mem_union_right _ hvF
  rw [h3, pur_compl hd h0] at h2
  exact h2

end A43.Clifford
