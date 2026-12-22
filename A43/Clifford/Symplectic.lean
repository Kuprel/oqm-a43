import A43.Clifford.Pauli

/-!
# Counting with the symplectic form

A set of labels containing zero and closed under addition is a subgroup of
the binary symplectic space. Its complement has the complementary size,
the double complement returns the subgroup, and the commutant of a subgroup
inside a coordinate region is counted by the part of the subgroup supported
outside that region. All counts come from character sums over `Bool`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix

variable {W : Type} [Fintype W] [DecidableEq W]

/-- A finite set of labels containing zero and closed under addition. -/
def IsSub (S : Finset (Label W)) : Prop :=
  (0 : Label W) ∈ S ∧ ∀ a ∈ S, ∀ b ∈ S, a + b ∈ S

/-- The symplectic complement. -/
def perp (S : Finset (Label W)) : Finset (Label W) :=
  Finset.univ.filter fun a => ∀ s ∈ S, omega a s = false

theorem mem_perp {S : Finset (Label W)} {a : Label W} :
    a ∈ perp S ↔ ∀ s ∈ S, omega a s = false := by
  simp [perp]

theorem perp_isSub (S : Finset (Label W)) : IsSub (perp S) := by
  refine ⟨mem_perp.2 fun s _ => omega_zero_left s, fun a ha b hb => mem_perp.2 fun s hs => ?_⟩
  rw [omega_add_left, mem_perp.1 ha s hs, mem_perp.1 hb s hs]
  rfl

theorem IsSub.inter {S T : Finset (Label W)} (hS : IsSub S) (hT : IsSub T) :
    IsSub (S ∩ T) := by
  refine ⟨Finset.mem_inter.2 ⟨hS.1, hT.1⟩, fun a ha b hb => ?_⟩
  rw [Finset.mem_inter] at ha hb ⊢
  exact ⟨hS.2 a ha.1 b hb.1, hT.2 a ha.2 b hb.2⟩

theorem supported_isSub (E : Finset W) : IsSub (supported E) :=
  ⟨zero_mem_supported E, fun _ ha _ hb => add_mem_supported ha hb⟩

/-! ### Integer signs and character sums -/

/-- The integer sign `(-1)^b`. -/
private def sg (b : Bool) : ℤ := if b then -1 else 1

private lemma sg_false : sg false = 1 := rfl

private lemma sg_true : sg true = -1 := rfl

private lemma sg_add (a b : Bool) : sg (a + b) = sg a * sg b := by
  cases a <;> cases b <;> rfl

private lemma label_add_self (x : Label W) : x + x = 0 := by
  ext w <;> exact BooleanRing.add_self _

/-- Character sum of an additive `Bool`-valued map over a subgroup: it is the
size of the subgroup if the map vanishes there, and zero otherwise. -/
private lemma sum_sg {G : Finset (Label W)} (hG : IsSub G) (f : Label W → Bool)
    (hf : ∀ x y, f (x + y) = f x + f y) :
    ∑ x ∈ G, sg (f x) = if ∀ x ∈ G, f x = false then (G.card : ℤ) else 0 := by
  split_ifs with h
  · rw [Finset.sum_congr rfl (fun x hx => by rw [h x hx, sg_false] : ∀ x ∈ G, sg (f x) = 1),
      Finset.sum_const, nsmul_eq_mul, mul_one]
  · push Not at h
    obtain ⟨x0, hx0, hfx0⟩ := h
    have hfx0' : f x0 = true := by simpa using hfx0
    have hf0 : f 0 = false := by
      have h00 := hf 0 0
      rw [add_zero, BooleanRing.add_self] at h00
      exact h00
    refine Finset.sum_involution (fun x _ => x + x0) ?_ ?_ ?_ ?_
    · intro x _
      rw [hf, hfx0', sg_add, sg_true]
      ring
    · intro x _ _ heq
      have h0 : x0 = 0 := add_left_cancel (heq.trans (add_zero x).symm)
      rw [h0, hf0] at hfx0'
      exact absurd hfx0' (by decide)
    · intro x hx
      exact hG.2 x hx x0 hx0
    · intro x _
      rw [add_assoc, label_add_self, add_zero]

/-! ### Single-site labels and labels supported in a region -/

/-- The indicator bit string of a site. -/
private def delta (w : W) : W → Bool := fun v => decide (v = w)

private lemma dot_delta (w : W) (u : W → Bool) : dot (delta w) u = u w := by
  unfold dot
  rw [Finset.sum_eq_single w]
  · rw [show delta w w = true from decide_eq_true rfl]
    exact one_mul _
  · intro v _ hv
    rw [show delta w v = false from decide_eq_false hv]
    exact zero_mul _
  · intro h
    exact absurd (Finset.mem_univ w) h

private lemma dot_zero_left (u : W → Bool) : dot 0 u = 0 := by
  unfold dot
  exact Finset.sum_eq_zero fun v _ => zero_mul (u v)

/-- A label supported in `E` commutes with a label supported off `E`. -/
private lemma omega_eq_false_of_supported {E : Finset W} {a x : Label W}
    (ha : a ∈ supported E) (hx : x ∈ supported Eᶜ) : omega a x = false := by
  rw [mem_supported] at ha hx
  have h1 : ∀ w, a.1 w * x.2 w = 0 := by
    intro w
    by_cases hw : w ∈ E
    · rw [(hx w fun h => Finset.mem_compl.1 h hw).2]
      exact mul_zero _
    · rw [(ha w hw).1]
      exact zero_mul _
  have h2 : ∀ w, a.2 w * x.1 w = 0 := by
    intro w
    by_cases hw : w ∈ E
    · rw [(hx w fun h => Finset.mem_compl.1 h hw).1]
      exact mul_zero _
    · rw [(ha w hw).2]
      exact zero_mul _
  unfold omega dot
  rw [Finset.sum_eq_zero fun w _ => h1 w, Finset.sum_eq_zero fun w _ => h2 w]
  rfl

/-- A label commuting with every label supported in `E` is supported off `E`. -/
private lemma mem_supported_compl_of {E : Finset W} {x : Label W}
    (h : ∀ a ∈ supported E, omega a x = false) : x ∈ supported Eᶜ := by
  rw [mem_supported]
  intro w hw
  have hwE : w ∈ E := by
    by_contra hwE
    exact hw (Finset.mem_compl.2 hwE)
  have hdelta : ∀ v, v ∉ E → delta w v = false := by
    intro v hv
    refine decide_eq_false ?_
    rintro rfl
    exact hv hwE
  have hmemX : ((0 : W → Bool), delta w) ∈ supported E :=
    mem_supported.2 fun v hv => ⟨rfl, hdelta v hv⟩
  have hmemZ : (delta w, (0 : W → Bool)) ∈ supported E :=
    mem_supported.2 fun v hv => ⟨hdelta v hv, rfl⟩
  have hX := h _ hmemX
  have hZ := h _ hmemZ
  unfold omega at hX hZ
  rw [dot_zero_left, dot_delta, zero_add] at hX
  rw [dot_zero_left, dot_delta, add_zero] at hZ
  exact ⟨hX, hZ⟩

private lemma forall_omega_iff {E : Finset W} {x : Label W} :
    (∀ a ∈ supported E, omega a x = false) ↔ x ∈ supported Eᶜ :=
  ⟨mem_supported_compl_of, fun hx _ ha => omega_eq_false_of_supported ha hx⟩

/-- Double counting of `∑_{a ∈ supported E} ∑_{x ∈ S} (-1)^{omega a x}`. -/
private lemma card_perp_inter_aux {S : Finset (Label W)} (hS : IsSub S) (E : Finset W) :
    (perp S ∩ supported E).card * S.card = 4 ^ E.card * (S ∩ supported Eᶜ).card := by
  have h1 : ∑ a ∈ supported E, ∑ x ∈ S, sg (omega a x) =
      ((perp S ∩ supported E).card : ℤ) * S.card := by
    have hs : ∀ a ∈ supported E, ∑ x ∈ S, sg (omega a x) =
        if ∀ x ∈ S, omega a x = false then (S.card : ℤ) else 0 :=
      fun a _ => sum_sg hS (omega a) (omega_add_right a)
    rw [Finset.sum_congr rfl hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have hf : (supported E).filter (fun a => ∀ x ∈ S, omega a x = false) =
        perp S ∩ supported E := by
      ext a
      rw [Finset.mem_filter, Finset.mem_inter, mem_perp, and_comm]
    rw [hf]
  have h2 : ∑ a ∈ supported E, ∑ x ∈ S, sg (omega a x) =
      (4 : ℤ) ^ E.card * (S ∩ supported Eᶜ).card := by
    rw [Finset.sum_comm]
    have hs : ∀ x ∈ S, ∑ a ∈ supported E, sg (omega a x) =
        if ∀ a ∈ supported E, omega a x = false then ((supported E).card : ℤ) else 0 :=
      fun x _ => sum_sg (supported_isSub E) (fun a => omega a x)
        (fun a b => omega_add_left a b x)
    rw [Finset.sum_congr rfl hs, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_supported, mul_comm]
    have hf : S.filter (fun x => ∀ a ∈ supported E, omega a x = false) =
        S ∩ supported Eᶜ := by
      ext x
      rw [Finset.mem_filter, Finset.mem_inter, forall_omega_iff]
    rw [hf]
    push_cast
    ring
  have h := h1.symm.trans h2
  exact_mod_cast h

/-- Size of the commutant inside a coordinate region, for a subgroup
supported in that region. -/
theorem card_perp_supported {S : Finset (Label W)} (hS : IsSub S) {E : Finset W}
    (hE : S ⊆ supported E) :
    S.card * (perp S ∩ supported E).card = 4 ^ E.card := by
  have h := card_perp_inter_aux hS E
  have h0 : S ∩ supported Eᶜ = {0} := by
    ext x
    rw [Finset.mem_inter, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, hx'⟩
      have hxE := mem_supported.1 (hE hx)
      have hxE' := mem_supported.1 hx'
      ext w
      · by_cases hw : w ∈ E
        · exact (hxE' w fun h => Finset.mem_compl.1 h hw).1
        · exact (hxE w hw).1
      · by_cases hw : w ∈ E
        · exact (hxE' w fun h => Finset.mem_compl.1 h hw).2
        · exact (hxE w hw).2
    · rintro rfl
      exact ⟨hS.1, zero_mem_supported _⟩
  rw [h0, Finset.card_singleton, mul_one] at h
  rw [mul_comm]
  exact h

theorem card_perp {S : Finset (Label W)} (hS : IsSub S) :
    S.card * (perp S).card = 4 ^ Fintype.card W := by
  have h := card_perp_supported hS (E := Finset.univ)
    (by rw [supported_univ]; exact Finset.subset_univ S)
  rw [supported_univ, Finset.inter_univ, Finset.card_univ] at h
  exact h

theorem perp_perp {S : Finset (Label W)} (hS : IsSub S) : perp (perp S) = S := by
  have hsub : S ⊆ perp (perp S) := by
    intro s hs
    rw [mem_perp]
    intro t ht
    rw [omega_comm]
    exact mem_perp.1 ht s hs
  have h1 := card_perp hS
  have h2 := card_perp (perp_isSub S)
  have hpos : 0 < (perp S).card := Finset.card_pos.2 ⟨0, (perp_isSub S).1⟩
  have hcard : (perp (perp S)).card = S.card := by
    have : (perp S).card * (perp (perp S)).card = (perp S).card * S.card := by
      rw [h2, mul_comm, h1]
    exact Nat.eq_of_mul_eq_mul_left hpos this
  exact (Finset.eq_of_subset_of_card_le hsub hcard.le).symm

/-- The commutant inside E is counted by the part of S supported off E. -/
theorem card_perp_inter {S : Finset (Label W)} (hS : IsSub S) (E : Finset W) :
    (perp S ∩ supported E).card * S.card = 4 ^ E.card * (S ∩ supported Eᶜ).card :=
  card_perp_inter_aux hS E

/-- Two labels in the commutant that are independent modulo S can be
detected by a single element of the commutant. -/
theorem exists_both {S : Finset (Label W)} (hS : IsSub S) {a b : Label W}
    (ha : a ∈ perp S) (hb : b ∈ perp S) (ha' : a ∉ S) (hb' : b ∉ S) (hab : a + b ∉ S) :
    ∃ w ∈ perp S, omega a w = true ∧ omega b w = true := by
  -- A label outside `S = perp (perp S)` anticommutes with some element of `perp S`.
  have key : ∀ c, c ∉ S → ∃ w ∈ perp S, omega c w = true := by
    intro c hc
    by_contra h
    apply hc
    rw [← perp_perp hS, mem_perp]
    intro w hw
    cases hcw : omega c w
    · rfl
    · exact absurd ⟨w, hw, hcw⟩ h
  obtain ⟨w1, hw1, h1⟩ := key a ha'
  obtain ⟨w2, hw2, h2⟩ := key b hb'
  cases hb1 : omega b w1
  · cases ha2 : omega a w2
    · -- `w1 + w2` detects both
      refine ⟨w1 + w2, (perp_isSub S).2 w1 hw1 w2 hw2, ?_, ?_⟩
      · rw [omega_add_right, h1, ha2]
        rfl
      · rw [omega_add_right, h2, hb1]
        rfl
    · exact ⟨w2, hw2, ha2, h2⟩
  · exact ⟨w1, hw1, h1, hb1⟩

end A43.Clifford
