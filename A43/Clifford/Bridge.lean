import A43.Clifford.Flat
import A43.Born

/-!
# From branch matrices to waves

A branch matrix fixes the bits outside its row and column regions. Its Gram
matrix is the reduced state on the row region of the projected wave, so the
Pauli means of the Gram matrix are Pauli means of the projected wave, for
labels extended by zero. A Born column is a branch whose column region is
empty.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {V : Type} [Fintype V] [DecidableEq V]

/-- Extend a label on a region by zero. -/
def ext (P : Finset V) (b : Label ↥P) : Label V :=
  (fun w => if h : w ∈ P then b.1 ⟨w, h⟩ else false,
   fun w => if h : w ∈ P then b.2 ⟨w, h⟩ else false)

/-- The sites of `V` of a set of sites of `P`. -/
def lift {P : Finset V} (E : Finset ↥P) : Finset V := E.map (Function.Embedding.subtype _)

theorem mem_lift {P : Finset V} {E : Finset ↥P} {v : V} :
    v ∈ lift E ↔ ∃ h : v ∈ P, (⟨v, h⟩ : ↥P) ∈ E := by
  simp [lift]

theorem lift_compl {P : Finset V} (E : Finset ↥P) : lift Eᶜ = P \ lift E := by
  ext v
  simp only [mem_lift, Finset.mem_compl, Finset.mem_sdiff]
  constructor
  · rintro ⟨h, hE⟩
    exact ⟨h, fun ⟨_, h'⟩ => hE h'⟩
  · rintro ⟨h, hE⟩
    exact ⟨h, fun h' => hE ⟨h, h'⟩⟩

theorem card_lift {P : Finset V} (E : Finset ↥P) : (lift E).card = E.card := by
  simp [lift]

theorem lift_union {P : Finset V} (E F : Finset ↥P) : lift (E ∪ F) = lift E ∪ lift F := by
  simp [lift, Finset.map_union]

theorem lift_empty {P : Finset V} : lift (∅ : Finset ↥P) = ∅ := by
  simp [lift]

theorem disjoint_lift_compl {P : Finset V} (E : Finset ↥P) : Disjoint (lift E) (lift Eᶜ) := by
  rw [lift, lift, Finset.disjoint_map]
  exact disjoint_compl_right

/-! ### Words split along a region -/

/-- The word with bits `i` on the region and bits `k` off it. -/
private def glue (P : Finset V) (i : ↥P → Bool) (k : ↥Pᶜ → Bool) : Word V :=
  pin P i (pin Pᶜ k (fun _ => false))

private theorem reshape_apply (P : Finset V) (φ : Wave V) (i : ↥P → Bool) (k : ↥Pᶜ → Bool) :
    reshape P φ i k = φ (glue P i k) := rfl

private theorem glue_mem {P : Finset V} (i : ↥P → Bool) (k : ↥Pᶜ → Bool) {w : V} (h : w ∈ P) :
    glue P i k w = i ⟨w, h⟩ := by
  simp [glue, pin, h]

private theorem glue_not_mem {P : Finset V} (i : ↥P → Bool) (k : ↥Pᶜ → Bool) {w : V}
    (h : w ∉ P) : glue P i k w = k ⟨w, Finset.mem_compl.2 h⟩ := by
  simp [glue, pin, h]

/-- Words split into their bits on a region and off it. -/
private def glueEquiv (P : Finset V) : (↥P → Bool) × (↥Pᶜ → Bool) ≃ Word V where
  toFun p := glue P p.1 p.2
  invFun s := (fun w => s w.1, fun w => s w.1)
  left_inv := by
    rintro ⟨i, k⟩
    refine Prod.ext ?_ ?_
    · funext w
      exact glue_mem _ _ w.2
    · funext w
      exact glue_not_mem _ _ (Finset.mem_compl.1 w.2)
  right_inv s := by
    funext w
    by_cases h : w ∈ P
    · exact glue_mem _ _ h
    · exact glue_not_mem _ _ h

private theorem sum_word {M : Type} [AddCommMonoid M] (P : Finset V) (f : Word V → M) :
    ∑ s, f s = ∑ i : ↥P → Bool, ∑ k : ↥Pᶜ → Bool, f (glue P i k) := by
  rw [← (glueEquiv P).sum_comp, Fintype.sum_prod_type]
  rfl

private theorem sigma_id (a b : Bool) : sigma (false, false) a b = if a = b then 1 else 0 := by
  cases a <;> cases b <;> (simp [sigma, sgn]; try rfl)

/-- A label extended by zero acts as the identity off its region. -/
private theorem pauli_ext_glue (P : Finset V) (b : Label ↥P) (i i' : ↥P → Bool)
    (k k' : ↥Pᶜ → Bool) :
    pauli (ext P b) (glue P i k) (glue P i' k') = pauli b i i' * if k = k' then 1 else 0 := by
  simp only [pauli, Matrix.of_apply]
  rw [← Finset.prod_mul_prod_compl P]
  congr 1
  · rw [← Finset.prod_coe_sort P]
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [A43.Clifford.ext, glue_mem _ _ w.2]
  · rw [← Finset.prod_coe_sort Pᶜ]
    have hw : ∀ w : ↥Pᶜ, sigma ((ext P b).1 w.1, (ext P b).2 w.1) (glue P i k w.1)
        (glue P i' k' w.1) = if k w = k' w then 1 else 0 := by
      intro w
      have h := Finset.mem_compl.1 w.2
      simp only [A43.Clifford.ext, h, dif_neg, not_false_eq_true, glue_not_mem _ _ h, sigma_id]
    rw [Finset.prod_congr rfl fun w _ => hw w, Finset.prod_boole]
    simp [funext_iff]

private theorem trace_reshape (P : Finset V) (φ : Wave V) :
    (reshape P φ * (reshape P φ)ᴴ).trace = norm2 φ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, norm2,
    dotProduct, Pi.star_apply, reshape_apply]
  rw [sum_word P]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => mul_comm _ _

private theorem trace_pauli_reshape (P : Finset V) (φ : Wave V) (b : Label ↥P) :
    (pauli b * (reshape P φ * (reshape P φ)ᴴ)).trace = expect (ext P b) φ := by
  simp only [expect, dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.trace, Matrix.diag,
    Matrix.mul_apply, Matrix.conjTranspose_apply, reshape_apply]
  simp only [sum_word P, pauli_ext_glue, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, if_true, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i' _ => ?_
  ring

/-! ### Branch columns inside the reshaped projected wave -/

/-- The configuration off `P` that a branch column fixes. -/
private def kmap (P Q : Finset V) (y : Word V) (j : ↥Q → Bool) : ↥Pᶜ → Bool :=
  fun w => pin Q j y w.1

private theorem glue_kmap (P Q : Finset V) (y : Word V) (i : ↥P → Bool) (j : ↥Q → Bool) :
    glue P i (kmap P Q y j) = pin P i (pin Q j y) := by
  funext w
  by_cases hw : w ∈ P
  · rw [glue_mem _ _ hw]
    simp [pin, hw]
  · rw [glue_not_mem _ _ hw]
    simp [kmap, pin, hw]

private theorem reshape_kmap {P Q : Finset V} (ψ : Wave V) (y : Word V) (i : ↥P → Bool)
    (j : ↥Q → Bool) :
    reshape P (proj (P ∪ Q)ᶜ y ψ) i (kmap P Q y j) = branch P Q ψ y i j := by
  rw [reshape_apply, glue_kmap]
  simp only [proj, branch, Matrix.of_apply]
  rw [if_pos]
  intro v hv
  simp only [Finset.mem_compl, Finset.mem_union, not_or] at hv
  simp [pin, hv.1, hv.2]

private theorem kmap_injective {P Q : Finset V} (hPQ : Disjoint P Q) (y : Word V) :
    Function.Injective (kmap P Q y) := by
  intro j j' h
  funext w
  have hw : w.1 ∉ P := Finset.disjoint_right.1 hPQ w.2
  have := congrFun h ⟨w.1, Finset.mem_compl.2 hw⟩
  simpa [kmap, pin, w.2] using this

private theorem reshape_not_kmap {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V)
    (y : Word V) {k : ↥Pᶜ → Bool} (hk : k ∉ Set.range (kmap P Q y)) (i : ↥P → Bool) :
    reshape P (proj (P ∪ Q)ᶜ y ψ) i k = 0 := by
  rw [reshape_apply]
  simp only [proj]
  rw [if_neg]
  intro hc
  apply hk
  refine ⟨fun w => k ⟨w.1, Finset.mem_compl.2 (Finset.disjoint_right.1 hPQ w.2)⟩, ?_⟩
  funext w
  have hwP : w.1 ∉ P := Finset.mem_compl.1 w.2
  by_cases hwQ : w.1 ∈ Q
  · simp [kmap, pin, hwQ]
  · have h := hc w.1 (by simp [hwQ])
    rw [glue_not_mem _ _ hwP] at h
    simp only [kmap, pin, hwQ, dif_neg, not_false_eq_true]
    exact h.symm

/-- The Gram matrix of a branch is the Gram matrix of the reshaped projected wave. -/
private theorem gram_eq {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V) :
    branch P Q ψ y * (branch P Q ψ y)ᴴ =
      reshape P (proj (P ∪ Q)ᶜ y ψ) * (reshape P (proj (P ∪ Q)ᶜ y ψ))ᴴ := by
  ext i i'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Fintype.sum_of_injective (kmap P Q y) (kmap_injective hPQ y) _ _ ?_ ?_
  · intro k hk
    rw [reshape_not_kmap hPQ ψ y hk i, zero_mul]
  · intro j
    rw [reshape_kmap, reshape_kmap]

theorem trace_gram {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V) :
    (branch P Q ψ y * (branch P Q ψ y)ᴴ).trace = norm2 (proj (P ∪ Q)ᶜ y ψ) := by
  rw [gram_eq hPQ, trace_reshape]

theorem trace_pauli_gram {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V)
    (b : Label ↥P) :
    (pauli b * (branch P Q ψ y * (branch P Q ψ y)ᴴ)).trace =
      expect (ext P b) (proj (P ∪ Q)ᶜ y ψ) := by
  rw [gram_eq hPQ, trace_pauli_reshape]

theorem discreteM_gram {P Q : Finset V} (hPQ : Disjoint P Q) {ψ : Wave V} {y : Word V}
    (h : Discrete (proj (P ∪ Q)ᶜ y ψ)) :
    DiscreteM (branch P Q ψ y * (branch P Q ψ y)ᴴ) := by
  intro a
  rw [trace_pauli_gram hPQ, trace_gram hPQ]
  exact h (ext P a)

/-- Restrict a label to a region. -/
private def restr (P : Finset V) (c : Label V) : Label ↥P :=
  (fun w => c.1 w.1, fun w => c.2 w.1)

theorem purM_gram {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V)
    (E : Finset ↥P) :
    purM E (branch P Q ψ y * (branch P Q ψ y)ᴴ) = pur (lift E) (proj (P ∪ Q)ᶜ y ψ) := by
  unfold purM pur
  rw [card_lift]
  congr 1
  simp only [trace_pauli_gram hPQ, trace_gram hPQ]
  refine Finset.sum_nbij' (ext P) (restr P) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    rw [mem_supported] at ha ⊢
    intro w hw
    by_cases hP : w ∈ P
    · have hE : (⟨w, hP⟩ : ↥P) ∉ E := fun h => hw (mem_lift.2 ⟨hP, h⟩)
      simpa [A43.Clifford.ext, hP] using ha _ hE
    · simp [A43.Clifford.ext, hP]
  · intro c hc
    rw [mem_supported] at hc ⊢
    intro w hw
    exact hc w.1 fun h => hw (mem_lift.1 h).2
  · intro a _
    exact Prod.ext (funext fun w => by simp [restr, A43.Clifford.ext])
      (funext fun w => by simp [restr, A43.Clifford.ext])
  · intro c hc
    rw [mem_supported] at hc
    refine Prod.ext (funext fun w => ?_) (funext fun w => ?_)
    · by_cases hP : w ∈ P
      · simp [A43.Clifford.ext, restr, hP]
      · simp only [A43.Clifford.ext, hP, dif_neg, not_false_eq_true]
        exact (hc w fun h => hP (mem_lift.1 h).1).1.symm
    · by_cases hP : w ∈ P
      · simp [A43.Clifford.ext, restr, hP]
      · simp only [A43.Clifford.ext, hP, dif_neg, not_false_eq_true]
        exact (hc w fun h => hP (mem_lift.1 h).1).2.symm
  · intro a _
    rfl

theorem weight_branch {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V) :
    weight (branch P Q ψ y) = (norm2 (proj (P ∪ Q)ᶜ y ψ)).re := by
  unfold weight
  rw [trace_gram hPQ]

theorem rank_branch_le {P Q : Finset V} (hPQ : Disjoint P Q) (ψ : Wave V) (y : Word V) :
    (branch P Q ψ y).rank ≤ (reshape P (proj (P ∪ Q)ᶜ y ψ)).rank := by
  have h : branch P Q ψ y = (reshape P (proj (P ∪ Q)ᶜ y ψ)).submatrix id (kmap P Q y) := by
    ext i j
    rw [Matrix.submatrix_apply, id, reshape_kmap]
  rw [h]
  exact Matrix.rank_submatrix_le _ _ _

/-- A Born column is a branch with an empty column region. -/
theorem column_gram (P Q : Finset V) (ψ : Wave V) (y : Word V) (j : ↥Q → Bool) :
    Born.column (branch P Q ψ y) j * (Born.column (branch P Q ψ y) j)ᴴ =
      branch P ∅ ψ (pin Q j y) * (branch P ∅ ψ (pin Q j y))ᴴ := by
  have hpin : ∀ (j' : ↥(∅ : Finset V) → Bool) (x : Word V), pin ∅ j' x = x := fun j' x => by
    funext w
    simp [pin]
  ext i i'
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Born.column, branch, hpin]

theorem weight_column (P Q : Finset V) (ψ : Wave V) (y : Word V) (j : ↥Q → Bool) :
    weight (Born.column (branch P Q ψ y) j) = weight (branch P ∅ ψ (pin Q j y)) := by
  unfold weight
  rw [column_gram]

end A43.Clifford
