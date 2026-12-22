import A43.Clifford.Flat

/-!
# Schmidt rank under gates

Across a fixed region a two-qubit gate is a sum of at most four products,
so the rank of the reshaped amplitudes grows at most fourfold, and does not
grow at all if the gate stays on one side. Running the adjoint gates
backwards gives the reverse inequality for unitary gates. Fixing bits is a
diagonal operation on each side and cannot increase the rank.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Clifford

open Matrix Circuit

variable {W : Type} [Fintype W] [DecidableEq W]

/-- The gate with the adjoint matrix on the same ordered pair of sites. -/
def _root_.A43.Circuit.Gate.inv (g : Gate W) : Gate W := ⟨g.u, g.v, g.matᴴ⟩

private theorem put_same (s : Word W) (u : W) (a : Bool) : put s u a u = a := by
  simp [put]

private theorem put_ne (s : Word W) {u w : W} (h : w ≠ u) (a : Bool) : put s u a w = s w := by
  simp [put, h]

private theorem put_self (s : Word W) (u : W) : put s u (s u) = s := by
  funext w
  by_cases h : w = u
  · subst h
    simp [put]
  · simp [put, h]

private theorem put_put4 (s : Word W) {u v : W} (hne : u ≠ v) (a b c d : Bool) :
    put (put (put (put s u a) v b) u c) v d = put (put s u c) v d := by
  funext w
  by_cases hv : w = v
  · simp [put, hv]
  · by_cases hu : w = u
    · simp [put, hu, hne]
    · simp [put, hu, hv]

theorem inv_act {g : Gate W} (hne : g.u ≠ g.v) (hu : g.matᴴ * g.mat = 1) (φ : Wave W) :
    g.inv.act (g.act φ) = φ := by
  funext s
  have h1 : ∀ z : Pair, (put (put s g.u z.1) g.v z.2) g.u = z.1 := fun z => by
    rw [put_ne _ hne, put_same]
  have h2 : ∀ z : Pair, (put (put s g.u z.1) g.v z.2) g.v = z.2 := fun z => put_same _ _ _
  simp only [Gate.inv, Gate.act, h1, h2, put_put4 _ hne, Prod.mk.eta, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul]
  have h3 : ∀ z' : Pair, ∑ z : Pair, g.matᴴ (s g.u, s g.v) z * g.mat z z' =
      (g.matᴴ * g.mat) (s g.u, s g.v) z' := fun z' => Matrix.mul_apply.symm
  simp only [h3, hu, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, if_true, put_self]

theorem act_zero (g : Gate W) : g.act (0 : Wave W) = 0 := by
  funext s
  simp [Gate.act]

theorem run_zero (gs : List (Gate W)) : run gs (0 : Wave W) = 0 := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    change Circuit.run gs (g.act 0) = 0
    rw [act_zero, ih]

/-! ### Rank of sums of products -/

private theorem rank_add_le' {I K : Type} [Fintype K] (A B : Matrix I K ℂ) :
    (A + B).rank ≤ A.rank + B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  exact (Submodule.finrank_mono (LinearMap.range_add_le _ _)).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)

private theorem rank_sum_le' {I K T : Type} [Fintype K] [DecidableEq T] (s : Finset T)
    (f : T → Matrix I K ℂ) : (∑ t ∈ s, f t).rank ≤ ∑ t ∈ s, (f t).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (rank_add_le' _ _).trans (Nat.add_le_add_left ih _)

private theorem rank_sum_mul_le {I K T : Type} [Fintype I] [Fintype K] [Fintype T]
    [DecidableEq T] (A : T → Matrix I I ℂ) (X : Matrix I K ℂ) (B : T → Matrix K K ℂ) :
    (∑ t, A t * X * B t).rank ≤ Fintype.card T * X.rank := by
  refine (rank_sum_le' _ _).trans ?_
  calc ∑ t, (A t * X * B t).rank ≤ ∑ _t : T, X.rank :=
        Finset.sum_le_sum fun t _ => (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)
    _ = Fintype.card T * X.rank := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-! ### Reshaped amplitudes -/

/-- The word with bits `i` on the region and bits `k` off it. -/
private def glue (R : Finset W) (i : ↥R → Bool) (k : ↥Rᶜ → Bool) : Word W :=
  pin R i (pin Rᶜ k (fun _ => false))

private theorem reshape_apply (R : Finset W) (φ : Wave W) (i : ↥R → Bool) (k : ↥Rᶜ → Bool) :
    reshape R φ i k = φ (glue R i k) := rfl

private theorem glue_mem {R : Finset W} (i : ↥R → Bool) (k : ↥Rᶜ → Bool) {w : W} (h : w ∈ R) :
    glue R i k w = i ⟨w, h⟩ := by
  simp [glue, pin, h]

private theorem glue_not_mem {R : Finset W} (i : ↥R → Bool) (k : ↥Rᶜ → Bool) {w : W}
    (h : w ∉ R) : glue R i k w = k ⟨w, Finset.mem_compl.2 h⟩ := by
  simp [glue, pin, h]

private theorem put_glue_mem {R : Finset W} (i : ↥R → Bool) (k : ↥Rᶜ → Bool) {u : W}
    (hu : u ∈ R) (a : Bool) :
    put (glue R i k) u a = glue R (Function.update i ⟨u, hu⟩ a) k := by
  funext w
  by_cases hw : w ∈ R
  · rw [glue_mem _ _ hw]
    by_cases hwu : w = u
    · subst hwu
      simp [put]
    · simp [put, hwu, glue_mem _ _ hw]
  · have hwu : w ≠ u := fun h => hw (h ▸ hu)
    simp [put, hwu, glue_not_mem _ _ hw]

private theorem put_glue_not_mem {R : Finset W} (i : ↥R → Bool) (k : ↥Rᶜ → Bool) {u : W}
    (hu : u ∉ R) (a : Bool) :
    put (glue R i k) u a = glue R i (Function.update k ⟨u, Finset.mem_compl.2 hu⟩ a) := by
  funext w
  by_cases hw : w ∈ R
  · have hwu : w ≠ u := fun h => hu (h ▸ hw)
    simp [put, hwu, glue_mem _ _ hw]
  · rw [glue_not_mem _ _ hw]
    by_cases hwu : w = u
    · subst hwu
      simp [put]
    · simp [put, hwu, glue_not_mem _ _ hw]

/-- A gate inside the region acts on the rows. -/
private theorem reshape_act_in {R : Finset W} {g : Gate W} (hu : g.u ∈ R) (hv : g.v ∈ R)
    (φ : Wave W) :
    reshape R (g.act φ) = (Matrix.of fun i i' : ↥R → Bool => ∑ z : Pair,
      if i' = Function.update (Function.update i ⟨g.u, hu⟩ z.1) ⟨g.v, hv⟩ z.2 then
        g.mat (i ⟨g.u, hu⟩, i ⟨g.v, hv⟩) z else 0) * reshape R φ := by
  ext i k
  rw [reshape_apply, Matrix.mul_apply]
  simp only [Gate.act, glue_mem _ _ hu, glue_mem _ _ hv, put_glue_mem _ _ hu, put_glue_mem _ _ hv,
    Matrix.of_apply, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, reshape_apply]

/-- A gate outside the region acts on the columns. -/
private theorem reshape_act_out {R : Finset W} {g : Gate W} (hu : g.u ∉ R) (hv : g.v ∉ R)
    (φ : Wave W) :
    reshape R (g.act φ) = reshape R φ * (Matrix.of fun k' k : ↥Rᶜ → Bool => ∑ z : Pair,
      if k' = Function.update (Function.update k ⟨g.u, Finset.mem_compl.2 hu⟩ z.1)
          ⟨g.v, Finset.mem_compl.2 hv⟩ z.2 then
        g.mat (k ⟨g.u, Finset.mem_compl.2 hu⟩, k ⟨g.v, Finset.mem_compl.2 hv⟩) z else 0) := by
  ext i k
  rw [reshape_apply, Matrix.mul_apply]
  simp only [Gate.act, glue_not_mem _ _ hu, glue_not_mem _ _ hv, put_glue_not_mem _ _ hu,
    put_glue_not_mem _ _ hv, Matrix.of_apply, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, reshape_apply, mul_comm]

/-- A gate across the region, first site inside: expand over the old and new
values of the first bit. -/
private theorem reshape_act_cross {R : Finset W} {g : Gate W} (hu : g.u ∈ R) (hv : g.v ∉ R)
    (φ : Wave W) :
    reshape R (g.act φ) = ∑ p : Pair,
      (Matrix.of fun i i' : ↥R → Bool =>
        if i ⟨g.u, hu⟩ = p.1 ∧ i' = Function.update i ⟨g.u, hu⟩ p.2 then (1 : ℂ) else 0) *
      reshape R φ *
      (Matrix.of fun k' k : ↥Rᶜ → Bool => ∑ d : Bool,
        if k' = Function.update k ⟨g.v, Finset.mem_compl.2 hv⟩ d then
          g.mat (p.1, k ⟨g.v, Finset.mem_compl.2 hv⟩) (p.2, d) else 0) := by
  ext i k
  rw [reshape_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Gate.act, glue_mem _ _ hu, glue_not_mem _ _ hv,
    put_glue_mem _ _ hu, put_glue_not_mem _ _ hv, Matrix.of_apply, ite_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mul_sum, mul_ite, mul_zero]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (↥Rᶜ → Bool))), Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, reshape_apply, mul_comm]

/-- A gate across the region, second site inside: expand over the old and new
values of the second bit. -/
private theorem reshape_act_cross' {R : Finset W} {g : Gate W} (hu : g.u ∉ R) (hv : g.v ∈ R)
    (φ : Wave W) :
    reshape R (g.act φ) = ∑ p : Pair,
      (Matrix.of fun i i' : ↥R → Bool =>
        if i ⟨g.v, hv⟩ = p.1 ∧ i' = Function.update i ⟨g.v, hv⟩ p.2 then (1 : ℂ) else 0) *
      reshape R φ *
      (Matrix.of fun k' k : ↥Rᶜ → Bool => ∑ c : Bool,
        if k' = Function.update k ⟨g.u, Finset.mem_compl.2 hu⟩ c then
          g.mat (k ⟨g.u, Finset.mem_compl.2 hu⟩, p.1) (c, p.2) else 0) := by
  ext i k
  rw [reshape_apply, Matrix.sum_apply]
  simp only [Matrix.mul_apply, Gate.act, glue_mem _ _ hv, glue_not_mem _ _ hu,
    put_glue_mem _ _ hv, put_glue_not_mem _ _ hu, Matrix.of_apply, ite_and, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.mul_sum, mul_ite, mul_zero]
  simp only [Finset.sum_comm (s := (Finset.univ : Finset (↥Rᶜ → Bool))), Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Fintype.sum_prod_type, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, reshape_apply, mul_comm]
  exact Finset.sum_comm

private theorem card_pair : Fintype.card Pair = 4 := rfl

theorem rank_act_le (R : Finset W) (g : Gate W) (φ : Wave W) :
    (reshape R (g.act φ)).rank ≤ (if g.crosses R then 4 else 1) * (reshape R φ).rank := by
  by_cases hu : g.u ∈ R <;> by_cases hv : g.v ∈ R
  · have hc : g.crosses R = false := by simp [Gate.crosses, hu, hv]
    rw [hc, if_neg (by decide), one_mul, reshape_act_in hu hv]
    exact rank_mul_le_right _ _
  · have hc : g.crosses R = true := by simp [Gate.crosses, hu, hv]
    rw [hc, if_pos rfl, reshape_act_cross hu hv, ← card_pair]
    exact rank_sum_mul_le _ _ _
  · have hc : g.crosses R = true := by simp [Gate.crosses, hu, hv]
    rw [hc, if_pos rfl, reshape_act_cross' hu hv, ← card_pair]
    exact rank_sum_mul_le _ _ _
  · have hc : g.crosses R = false := by simp [Gate.crosses, hu, hv]
    rw [hc, if_neg (by decide), one_mul, reshape_act_out hu hv]
    exact rank_mul_le_left _ _

theorem rank_run_le (R : Finset W) (gs : List (Gate W)) (φ : Wave W) :
    (reshape R (run gs φ)).rank ≤
      4 ^ (gs.filter (Gate.crosses R)).length * (reshape R φ).rank := by
  induction gs generalizing φ with
  | nil => simp [run]
  | cons g gs ih =>
    change (reshape R (Circuit.run gs (g.act φ))).rank ≤ _
    refine (ih (g.act φ)).trans ?_
    have h := rank_act_le R g φ
    cases hc : g.crosses R
    · rw [hc, if_neg (by decide), one_mul] at h
      rw [List.filter_cons_of_neg (by simp [hc])]
      exact Nat.mul_le_mul_left _ h
    · rw [hc, if_pos rfl] at h
      rw [List.filter_cons_of_pos hc, List.length_cons, pow_succ]
      calc 4 ^ (gs.filter (Gate.crosses R)).length * (reshape R (g.act φ)).rank
          ≤ 4 ^ (gs.filter (Gate.crosses R)).length * (4 * (reshape R φ).rank) :=
            Nat.mul_le_mul_left _ h
        _ = _ := by ring

theorem rank_run_ge (R : Finset W) {gs : List (Gate W)}
    (hg : ∀ g ∈ gs, g.u ≠ g.v ∧ g.matᴴ * g.mat = 1) (φ : Wave W) :
    (reshape R φ).rank ≤
      4 ^ (gs.filter (Gate.crosses R)).length * (reshape R (run gs φ)).rank := by
  induction gs generalizing φ with
  | nil => simp [run]
  | cons g gs ih =>
    change _ ≤ _ * (reshape R (Circuit.run gs (g.act φ))).rank
    have ih' := ih (fun k hk => hg k (List.mem_cons_of_mem _ hk)) (g.act φ)
    obtain ⟨hne, hu⟩ := hg g List.mem_cons_self
    have h := rank_act_le R g.inv (g.act φ)
    rw [inv_act hne hu, show g.inv.crosses R = g.crosses R from rfl] at h
    cases hc : g.crosses R
    · rw [hc, if_neg (by decide), one_mul] at h
      rw [List.filter_cons_of_neg (by simp [hc])]
      exact h.trans ih'
    · rw [hc, if_pos rfl] at h
      rw [List.filter_cons_of_pos hc, List.length_cons, pow_succ]
      calc (reshape R φ).rank ≤ 4 * (reshape R (g.act φ)).rank := h
        _ ≤ 4 * (4 ^ (gs.filter (Gate.crosses R)).length *
            (reshape R (Circuit.run gs (g.act φ))).rank) := Nat.mul_le_mul_left _ ih'
        _ = _ := by ring

/-- Fixing bits multiplies by diagonal matrices on both sides. -/
private theorem reshape_proj (R B : Finset W) (x : Word W) (φ : Wave W) :
    reshape R (proj B x φ) =
      Matrix.diagonal (fun i : ↥R → Bool =>
        if ∀ w : ↥R, w.1 ∈ B → i w = x w.1 then (1 : ℂ) else 0) *
      reshape R φ *
      Matrix.diagonal (fun k : ↥Rᶜ → Bool =>
        if ∀ w : ↥Rᶜ, w.1 ∈ B → k w = x w.1 then (1 : ℂ) else 0) := by
  ext i k
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul, reshape_apply, reshape_apply]
  simp only [proj]
  have hiff : (∀ v ∈ B, glue R i k v = x v) ↔
      ((∀ w : ↥R, w.1 ∈ B → i w = x w.1) ∧ (∀ w : ↥Rᶜ, w.1 ∈ B → k w = x w.1)) := by
    constructor
    · intro h
      exact ⟨fun w hw => by rw [← h w.1 hw, glue_mem _ _ w.2],
        fun w hw => by rw [← h w.1 hw, glue_not_mem _ _ (Finset.mem_compl.1 w.2)]⟩
    · rintro ⟨h1, h2⟩ v hv
      by_cases hvR : v ∈ R
      · rw [glue_mem _ _ hvR]
        exact h1 ⟨v, hvR⟩ hv
      · rw [glue_not_mem _ _ hvR]
        exact h2 ⟨v, Finset.mem_compl.2 hvR⟩ hv
  by_cases h1 : ∀ w : ↥R, w.1 ∈ B → i w = x w.1
  · by_cases h2 : ∀ w : ↥Rᶜ, w.1 ∈ B → k w = x w.1
    · rw [if_pos (hiff.2 ⟨h1, h2⟩), if_pos h1, if_pos h2, one_mul, mul_one]
    · rw [if_neg (fun h => h2 (hiff.1 h).2), if_neg h2, mul_zero]
  · rw [if_neg (fun h => h1 (hiff.1 h).1), if_neg h1, zero_mul, zero_mul]

theorem rank_proj_le (R B : Finset W) (x : Word W) (φ : Wave W) :
    (reshape R (proj B x φ)).rank ≤ (reshape R φ).rank := by
  rw [reshape_proj]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

/-- A gate with both sites in a region crosses the intersection with another
region exactly when it crosses that other region. -/
theorem crosses_inter {S : Finset W} {g : Gate W} (hu : g.u ∈ S) (hv : g.v ∈ S)
    (X : Finset W) : g.crosses (S ∩ X) = g.crosses X := by
  unfold Gate.crosses
  simp only [Finset.mem_inter, hu, hv, true_and]

theorem crosses_sdiff {S : Finset W} {g : Gate W} (hu : g.u ∈ S) (hv : g.v ∈ S)
    (X : Finset W) : g.crosses (S \ X) = g.crosses X := by
  unfold Gate.crosses
  simp only [Finset.mem_sdiff, hu, hv, true_and]
  apply Bool.decide_congr
  tauto

theorem not_crosses {S : Finset W} {g : Gate W} (hu : g.u ∈ S) (hv : g.v ∈ S) :
    g.crosses S = false := by
  unfold Gate.crosses
  simp [hu, hv]

end A43.Clifford
