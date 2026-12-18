import A43.Symmetry

/-!
# The two outer bands of a Clifford circuit

An entangled state fixed across the middle can have arbitrarily small
positive reduced purity t. It contributes the same factor to both tests,
so even a tiny purity gives a constant *relative* discrepancy.
-/
noncomputable section
namespace A43.Four

open Matrix

/-- Ratio between the ideal and circuit scores when the two outer ranks are r,s. -/
def ratio (r s : ℕ) : ℝ := ((r : ℝ) + s) / ((r : ℝ) * s + 1)

theorem strip_benchmark {I J G X : Type} [Fintype I] [Fintype J] [Fintype G] [Fintype X]
    [Nonempty I] [DecidableEq I] (P : Frame I G) {ρ : Matrix (I × J) (I × J) ℂ}
    {p : X → ℝ} {σ : X → Matrix (I × J) (I × J) ℂ} {r s : ℕ} {t : ℝ}
    (hr : 0 < r) (hs : 0 < s) (hdis : ∀ x, P.Discrete (left (σ x)))
    (h : Second (r * s) ρ p σ)
    (hL : purity (left ρ) = (t : ℂ) / r) (hR : purity (right ρ) = (t : ℂ) / s) :
    score P p σ = ((t * ratio r s : ℝ) : ℂ) := by
  rw [benchmark P hdis h, hL, hR, ratio]
  push_cast
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  have hd : (r : ℂ) * s + 1 ≠ 0 := by exact_mod_cast (show r * s + 1 ≠ 0 by omega)
  field_simp
  ring

theorem ratio_le {r s : ℕ} (hr : 2 ≤ r) (hs : 2 ≤ s) : ratio r s ≤ 4 / 5 := by
  have h₁ : 2 ≤ (r : ℝ) := by exact_mod_cast hr
  have h₂ : 2 ≤ (s : ℝ) := by exact_mod_cast hs
  rw [ratio, div_le_iff₀ (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr h₂)]

/-- Both outer factors mixed force relative error at least 1/4. If they
are both pure, the full background has rank one and entropy zero. -/
theorem one_active {r s : ℕ} {t ε : ℝ} (hr : 0 < r) (hs : 0 < s)
    (ht : 0 < t) (hε : ε < 1 / 4) (hent : 1 < r * s)
    (hmom : t ≤ (1 + ε) * (t * ratio r s)) :
    (r = 1 ∧ 1 < s) ∨ (1 < r ∧ s = 1) := by
  by_cases h₁ : r = 1
  · subst r
    simp at hent
    exact Or.inl ⟨rfl, hent⟩
  by_cases h₂ : s = 1
  · exact Or.inr ⟨by omega, h₂⟩
  have h := ratio_le (r := r) (s := s) (by omega) (by omega)
  have hp : 0 < t * ratio r s := by unfold ratio; positivity
  have hl := mul_lt_mul_of_pos_right (show 1 + ε < 5 / 4 by linarith) hp
  nlinarith [mul_le_mul_of_nonneg_left h ht.le]

/-- The rank distribution of each outer band can be arbitrary. This upper
bound uses only the product law for two independent, identically distributed
outer bands. Extra random variables need no distributional assumptions since
the exclusion holds for every positive t. -/
theorem half {X : Type} [Fintype X] (p : X → ℝ) (r : X → ℕ)
    (hp : ∀ x, 0 ≤ p x) (hn : ∑ x, p x = 1) (hr : ∀ x, 0 < r x)
    (success : X → X → Prop) [DecidableRel success] {ε : ℝ} (hε : ε < 1 / 4)
    (h : ∀ x y, success x y → 1 < r x * r y ∧
      ∃ t : ℝ, 0 < t ∧ t ≤ (1 + ε) * (t * ratio (r x) (r y))) :
    ∑ x, ∑ y, (if success x y then p x * p y else 0) ≤ 1 / 2 := by
  let u x := if r x = 1 then p x else 0
  let v x := if r x = 1 then 0 else p x
  have step (x y : X) : (if success x y then p x * p y else 0) ≤ u x * v y + v x * u y := by
    by_cases hs : success x y
    · obtain ⟨he, t, ht, hm⟩ := h x y hs
      rcases one_active (hr x) (hr y) ht hε he hm with ⟨hx, hy⟩ | ⟨hx, hy⟩
      · simp [hs, u, v, hx, hy.ne']
      · simp [hs, u, v, hx.ne', hy]
    · rw [if_neg hs]
      have hu (i) : 0 ≤ u i := by unfold u; split <;> simp [hp]
      have hv (i) : 0 ≤ v i := by unfold v; split <;> simp [hp]
      exact add_nonneg (mul_nonneg (hu x) (hv y)) (mul_nonneg (hv x) (hu y))
  have total : (∑ x, u x) + (∑ x, v x) = 1 := by
    rw [← Finset.sum_add_distrib, ← hn]
    apply Finset.sum_congr rfl
    intro x _
    unfold u v
    split <;> simp
  refine (Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => step x y).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  nlinarith [sq_nonneg ((∑ x, u x) - ∑ x, v x), congrArg (fun a : ℝ => a ^ 2) total]

/-- Combine the two laws on one fixed branch. The matrix V embeds the
logical space into the physical register. The physical inputs are the
outer ranks and marginal purities from the separation of the three cones.
All assumptions on the samples and scores are explicit. -/
theorem joint_condition {I J G U H X Y : Type}
    [Fintype I] [Fintype J] [Fintype G] [Fintype U] [Fintype H] [Fintype X] [Fintype Y]
    [DecidableEq I] [DecidableEq U] [Nonempty I] [Nonempty U]
    (P : Frame I G) {Q : Frame U H} {e : H} (V : Matrix (I × J) U ℂ)
    {p : X → ℝ} {σ : X → Matrix (I × J) (I × J) ℂ}
    {w : Y → ℝ} {τ : Y → Matrix U U ℂ}
    {r s : ℕ} {t ε : ℝ}
    (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hε : ε < 1 / 4)
    (hD : Fintype.card U = r * s)
    (hp : ∑ x, p x = 1) (hpau : ∀ x, P.Discrete (left (σ x)))
    (hact : ∀ x, purity (left (σ x)) = (t : ℂ))
    (hlogic : Symmetry Q e w τ)
    (hdis : ∀ y, P.Discrete (left (V * τ y * Vᴴ)))
    (hL : purity (left (V * ((Fintype.card U : ℂ)⁻¹ • (1 : Matrix U U ℂ)) * Vᴴ)) = (t : ℂ) / r)
    (hR : purity (right (V * ((Fintype.card U : ℂ)⁻¹ • (1 : Matrix U U ℂ)) * Vᴴ)) = (t : ℂ) / s)
    (hent : 1 < r * s)
    (hmom : (score P p σ).re ≤ (1 + ε) * (score P w (fun y => V * τ y * Vᴴ)).re) :
    (r = 1 ∧ 1 < s) ∨ (1 < r ∧ s = 1) := by
  have he := hlogic.logical.encode V
  conv at he => arg 1; rw [hD]
  have hid := strip_benchmark P hr hs hdis he hL hR
  rw [constant_score P p σ hp hpau hact, hid, Complex.ofReal_re, Complex.ofReal_re] at hmom
  exact one_active hr hs ht hε hent hmom

end A43.Four
