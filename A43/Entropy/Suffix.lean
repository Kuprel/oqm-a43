import A43.Entropy.Circuits
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Redrawing the gates outside the light cone

Gates that act inside `C` do not change the reduced state on `A` given the outcome
on `B`. So the gates outside the light cone of `A ∪ B` can be redrawn, or kept, and
the reduced state stays the same. This holds for all unitary gates.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

section gram
variable {W : Type} [Fintype W] [DecidableEq W]

theorem act_add' (g : Gate W) (φ χ : Wave W) : g.act (φ + χ) = g.act φ + g.act χ := by
  funext s
  simp only [Gate.act, Pi.add_apply, mul_add, sum_add_distrib]

theorem act_smul' (g : Gate W) (c : ℂ) (φ : Wave W) : g.act (c • φ) = c • g.act φ := by
  funext s
  simp only [Gate.act, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun z _ => by ring

/-- A unitary gate preserves inner products. -/
theorem inner_act (g : Gate W) (hne : g.u ≠ g.v) (h : g.isometry) (φ χ : Wave W) :
    g.act χ ⬝ᵥ star (g.act φ) = χ ⬝ᵥ star φ := by
  let T : EuclideanSpace ℂ (Word W) →ₗ[ℂ] EuclideanSpace ℂ (Word W) :=
    { toFun := fun φ => WithLp.toLp 2 (g.act φ.ofLp)
      map_add' := fun φ χ => congrArg (WithLp.toLp 2) (act_add' g φ.ofLp χ.ofLp)
      map_smul' := fun c φ => congrArg (WithLp.toLp 2) (act_smul' g c φ.ofLp) }
  have hT : ∀ φ, ‖T φ‖ = ‖φ‖ := fun φ => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    exact congrArg Real.sqrt (g.mass_act hne h φ.ofLp)
  have h1 := LinearIsometry.inner_map_map (⟨T, hT⟩ : EuclideanSpace ℂ (Word W) →ₗᵢ[ℂ]
    EuclideanSpace ℂ (Word W)) (WithLp.toLp 2 φ) (WithLp.toLp 2 χ)
  exact h1

variable {A C : Finset W}

theorem pin_put (hAC : Disjoint A C) {u : W} (hu : u ∈ C) (i : ↥A → Bool) (j : ↥C → Bool)
    (y : Word W) (a : Bool) :
    put (pin A i (pin C j y)) u a = pin A i (pin C (put j ⟨u, hu⟩ a) y) := by
  funext w
  unfold put pin
  by_cases hw : w = u
  · subst hw
    simp [disjoint_right.mp hAC hu, hu]
  · by_cases hA : w ∈ A
    · simp [hw, hA]
    · by_cases hC : w ∈ C <;> simp [hw, hA, hC]

/-- A unitary gate inside `C` does not change the reduced state on `A`. -/
theorem gram_act (hAC : Disjoint A C) {g : Gate W} (hu : g.u ∈ C) (hv : g.v ∈ C)
    (hne : g.u ≠ g.v) (h : g.isometry) (ψ : Wave W) (y : Word W) :
    branch A C (g.act ψ) y * (branch A C (g.act ψ) y)ᴴ =
      branch A C ψ y * (branch A C ψ y)ᴴ := by
  let g' : Gate ↥C := ⟨⟨g.u, hu⟩, ⟨g.v, hv⟩, g.mat⟩
  have hrow : ∀ i, (branch A C (g.act ψ) y) i = g'.act ((branch A C ψ y) i) := by
    intro i
    funext j
    show ∑ z : Pair, g.mat (pin A i (pin C j y) g.u, pin A i (pin C j y) g.v) z *
      ψ (put (put (pin A i (pin C j y)) g.u z.1) g.v z.2) =
        ∑ z : Pair, g.mat (j ⟨g.u, hu⟩, j ⟨g.v, hv⟩) z *
      ψ (pin A i (pin C (put (put j ⟨g.u, hu⟩ z.1) ⟨g.v, hv⟩ z.2) y))
    have h1 : pin A i (pin C j y) g.u = j ⟨g.u, hu⟩ := by
      simp [pin, disjoint_right.mp hAC hu, hu]
    have h2 : pin A i (pin C j y) g.v = j ⟨g.v, hv⟩ := by
      simp [pin, disjoint_right.mp hAC hv, hv]
    refine sum_congr rfl fun z _ => ?_
    rw [h1, h2, pin_put hAC hu, pin_put hAC hv]
  ext i i'
  rw [mul_apply', mul_apply']
  show (branch A C (g.act ψ) y) i ⬝ᵥ star ((branch A C (g.act ψ) y) i') =
    (branch A C ψ y) i ⬝ᵥ star ((branch A C ψ y) i')
  rw [hrow, hrow]
  exact inner_act g' (fun h => hne (congrArg Subtype.val h)) h _ _

theorem gram_run (hAC : Disjoint A C) {gs : List (Gate W)}
    (h : ∀ g ∈ gs, (g.u ∈ C ∧ g.v ∈ C) ∧ g.u ≠ g.v ∧ g.isometry) (ψ : Wave W) (y : Word W) :
    branch A C (run gs ψ) y * (branch A C (run gs ψ) y)ᴴ =
      branch A C ψ y * (branch A C ψ y)ᴴ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h g List.mem_cons_self
    exact (ih (fun g hg => h g (List.mem_cons_of_mem _ hg)) _).trans
      (gram_act hAC h1 h2 h3 h4 ψ y)

end gram

variable {m : Thick.Shape}

/-- Resampling outside the light cone of `A ∪ B` keeps the reduced state on `A`. -/
theorem gram_resample {ls ls' : List (Layer m.L)} (hls : unitaryLayers ls)
    (hls' : unitaryLayers ls') (hr : Strip.Resample ls ls' (Thick.A m ∪ Thick.B m))
    (x : ↥(Thick.B m) → Bool) :
    Thick.branchOf ls' x * (Thick.branchOf ls' x)ᴴ =
      Thick.branchOf ls x * (Thick.branchOf ls x)ᴴ := by
  have hN : ∀ {l : List (Layer m.L)}, unitaryLayers l → ∀ g ∈
      ((flat l).filter fun z => !Strip.inCone ls (Thick.A m ∪ Thick.B m) z).map Prod.snd,
      (g.u ∈ Thick.C m ∧ g.v ∈ Thick.C m) ∧ g.u ≠ g.v ∧ g.isometry := by
    intro l hl g hg
    obtain ⟨a, ha, hga⟩ := Thick.mem_layers hg
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
    have hc : Strip.inCone ls (Thick.A m ∪ Thick.B m) z = false := by
      have := (List.mem_filter.mp hz).2
      simpa using this
    refine ⟨Thick.noncone_sites hc, fun he => ?_, hl a ha _ hga⟩
    have := a.adjacent _ hga
    simp [gridDist, he] at this
  unfold Thick.branchOf
  rw [Strip.evolve_cone hr, Strip.evolve_cone (Strip.resample_refl ls _),
    gram_run (Thick.disjoint_AC m) (hN hls'), gram_run (Thick.disjoint_AC m) (hN hls)]

/-! ### The two conventions -/

variable {L d : ℕ}

/-- The light cone depends only on the places of the gates. -/
theorem past_congr {ls ls' : List (Layer L)}
    (h : ls.map (fun l => l.gates.map fun g => (g.u, g.v)) =
      ls'.map fun l => l.gates.map fun g => (g.u, g.v)) (S : Finset (Site L)) :
    Strip.past ls S = Strip.past ls' S := by
  induction ls generalizing ls' with
  | nil => cases ls' with
    | nil => rfl
    | cons l' ls' => simp at h
  | cons l ls ih => cases ls' with
    | nil => simp at h
    | cons l' ls' =>
      rw [List.map_cons, List.map_cons, List.cons.injEq] at h
      have h2 : ∀ {a b : Layer L} {T : Finset (Site L)} {w : Site L},
          a.gates.map (fun g => (g.u, g.v)) = b.gates.map (fun g => (g.u, g.v)) →
          (∃ g ∈ a.gates, g.touches w ∧ (g.u ∈ T ∨ g.v ∈ T)) →
          ∃ g ∈ b.gates, g.touches w ∧ (g.u ∈ T ∨ g.v ∈ T) := by
        rintro a b T w hab ⟨g, hg, h3, h4⟩
        have h5 := List.mem_map_of_mem (f := fun g : Gate (Site L) => (g.u, g.v)) hg
        rw [hab] at h5
        obtain ⟨g', hg', h6⟩ := List.mem_map.mp h5
        have h7 := congrArg Prod.fst h6
        have h8 := congrArg Prod.snd h6
        simp only at h7 h8
        refine ⟨g', hg', ?_, by rw [h7, h8]; exact h4⟩
        unfold Gate.touches at h3 ⊢
        rw [h7, h8]
        exact h3
      unfold Strip.past
      rw [ih h.2]
      congr 1
      ext w
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨h2 h.1, h2 h.1.symm⟩

theorem Pattern.places (P : Pattern L d) (G G' : Op L d → Matrix Pair Pair ℂ) :
    (P.circuit G).map (fun l => l.gates.map fun g => (g.u, g.v)) =
      (P.circuit G').map fun l => l.gates.map fun g => (g.u, g.v) := by
  unfold Pattern.circuit
  rw [List.map_ofFn, List.map_ofFn]
  congr 1
  funext s
  simp only [Function.comp, gates, List.map_map]
  rfl

/-- The operation `o` lies in the light cone of `S`. -/
def Pattern.inner (P : Pattern L d) (S : Finset (Site L)) (o : Op L d) : Prop :=
  Strip.inCone (P.circuit fun _ => 1) S (o.1.val, fixed o.2 1) = true

theorem Pattern.inCone_eq (P : Pattern L d) (S : Finset (Site L)) (G : Op L d → Matrix Pair Pair ℂ)
    (s : ℕ) (e : Site L × Site L) (U U' : Matrix Pair Pair ℂ) :
    Strip.inCone (P.circuit G) S (s, fixed e U) =
      Strip.inCone (P.circuit fun _ => 1) S (s, fixed e U') := by
  have h : Strip.past ((P.circuit G).drop (s + 1)) S =
      Strip.past ((P.circuit fun _ => 1).drop (s + 1)) S := by
    refine past_congr ?_ S
    rw [List.map_drop, List.map_drop, P.places G fun _ => 1]
  unfold Strip.inCone
  simp only [h]
  rfl

theorem filter_map_congr {X Y : Type} {l : List X} {f f' : X → Y} {p : Y → Bool}
    (h : ∀ x ∈ l, p (f x) = p (f' x) ∧ (p (f x) = true → f x = f' x)) :
    (l.map f).filter p = (l.map f').filter p := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨h1, h2⟩ := h x List.mem_cons_self
    have h3 := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.map_cons, List.map_cons, List.filter_cons, List.filter_cons, h3, ← h1]
    split_ifs with h4
    · rw [h2 h4]
    · rfl

/-- Two choices of gates that agree in the light cone. -/
theorem Pattern.resample (P : Pattern L d) (S : Finset (Site L))
    {G G' : Op L d → Matrix Pair Pair ℂ} (h : ∀ o, P.inner S o → G' o = G o) :
    Strip.Resample (P.circuit G) (P.circuit G') S := by
  refine ⟨by simp [Pattern.circuit], fun l h1 h2 => ?_⟩
  have hl : l < d := by simpa [Pattern.circuit] using h1
  simp only [Pattern.circuit, List.getElem_ofFn, gates]
  refine filter_map_congr fun e _ => ⟨?_, fun hp => ?_⟩
  · exact (P.inCone_eq S G l e _ 1).trans (P.inCone_eq S G l e _ 1).symm
  · have h3 : P.inner S (⟨l, hl⟩, e) := (P.inCone_eq S G l e _ 1).symm.trans hp
    rw [h _ h3]

end A43.Entropy
