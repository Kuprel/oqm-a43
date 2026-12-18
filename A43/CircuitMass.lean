import A43.Born

/-!
# Normalization of the actual circuit readouts

Group the amplitudes into fibers indexed by the two bits of a gate.
Unitarity preserves the squared norm on each fiber. This gives the Born
normalization for the circuit model used by the entropy theorem.
-/

noncomputable section
namespace A43.Circuit
open Matrix

variable {V : Type} [DecidableEq V]

/-- Split a word into the other bits and an ordered pair of selected bits. -/
def pairWord (u v : V) (r : {w : V // w ≠ u ∧ w ≠ v} → Bool) (a : Pair) : Word V :=
  fun w => if hu : w = u then a.1 else if hv : w = v then a.2 else r ⟨w,hu,hv⟩

def pairEquiv (u v : V) (hne : u ≠ v) :
    (({w : V // w ≠ u ∧ w ≠ v} → Bool) × Pair) ≃ Word V where
  toFun a := pairWord u v a.1 a.2
  invFun w := (fun z => w z, w u, w v)
  left_inv := by
    rintro ⟨r,a,b⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext w
      simp [pairWord,w.property.1,w.property.2]
    · simp [pairWord]
    · simp [pairWord,hne.symm]
  right_inv w := by
    funext z
    simp [pairWord]
    split_ifs <;> simp_all

theorem pair_put {u v : V} (hne : u ≠ v) (r : {w : V // w ≠ u ∧ w ≠ v} → Bool)
    (a b : Pair) :
    put (put (pairWord u v r a) u b.1) v b.2 = pairWord u v r b := by
  funext w
  by_cases h : w = u
  · simp [h, put, pairWord, hne]
  · by_cases k : w = v <;> simp [put, pairWord, h, k, hne.symm]

def Gate.isometry (g : Gate V) : Prop := g.matᴴ * g.mat = 1

omit [DecidableEq V] in
theorem Gate.preserves (g : Gate V) (h : g.isometry) (x y : Pair → ℂ) :
    star (g.mat *ᵥ x) ⬝ᵥ (g.mat *ᵥ y) = star x ⬝ᵥ y := by
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, show g.matᴴ * g.mat = 1 from h,
    one_mulVec]

omit [DecidableEq V] in
theorem Gate.norm_sum (g : Gate V) (h : g.isometry) (x : Pair → ℂ) :
    ∑ a, ‖(g.mat *ᵥ x) a‖ ^ 2 = ∑ a, ‖x a‖ ^ 2 := by
  have hn (y : Pair → ℂ) : (star y ⬝ᵥ y).re = ∑ a, ‖y a‖ ^ 2 := by
    rw [dotProduct_comm]
    simp [dotProduct, Complex.re_sum, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      -Complex.ofReal_pow]
  rw [← hn, ← hn, g.preserves h]

theorem Gate.act_pair (g : Gate V) (hne : g.u ≠ g.v) (ψ : Wave V)
    (r : {w : V // w ≠ g.u ∧ w ≠ g.v} → Bool) (a : Pair) :
    g.act ψ (pairWord g.u g.v r a) =
      (g.mat *ᵥ fun b => ψ (pairWord g.u g.v r b)) a := by
  simp only [Gate.act, pair_put hne, Matrix.mulVec, dotProduct]
  simp [pairWord, hne.symm]

variable [Fintype V]

theorem Gate.mass_act (g : Gate V) (hne : g.u ≠ g.v) (h : g.isometry) (ψ : Wave V) :
    mass (g.act ψ) = mass ψ := by
  unfold mass
  rw [← Equiv.sum_comp (pairEquiv g.u g.v hne) (fun w => ‖g.act ψ w‖ ^ 2),
    ← Equiv.sum_comp (pairEquiv g.u g.v hne) (fun w => ‖ψ w‖ ^ 2)]
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [pairEquiv, Equiv.coe_fn_mk, g.act_pair hne]
  exact g.norm_sum h (fun b => ψ (pairWord g.u g.v r b))

theorem mass_run (gs : List (Gate V)) (h : ∀ g ∈ gs, g.u ≠ g.v ∧ g.isometry)
    (ψ : Wave V) : mass (run gs ψ) = mass ψ := by
  induction gs generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨hne,hu⟩ := h g (List.mem_cons_self ..)
    exact (ih (fun e he => h e (List.mem_cons_of_mem _ he)) _).trans (g.mass_act hne hu ψ)

variable {n : ℕ}

def unitaryLayers (ls : List (Layer n)) : Prop :=
  ∀ l ∈ ls, ∀ g ∈ l.gates, g.isometry

theorem mass_evolve (ls : List (Layer n)) (h : unitaryLayers ls) (ψ : Wave (Site n)) :
    mass (evolve ls ψ) = mass ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    have hg (g : Gate (Site n)) (hg : g ∈ l.gates) : g.u ≠ g.v ∧ g.isometry := by
      refine ⟨?_,h l (List.mem_cons_self ..) g hg⟩
      intro he
      have := l.adjacent g hg
      simp [gridDist, he] at this
    exact (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)) _).trans (mass_run _ hg ψ)

theorem born_normalization {P B Q : Finset (Site n)} (hp : Disjoint P B)
    (hq : Disjoint Q B) (hpq : Disjoint P Q) (cov : P ∪ B ∪ Q = Finset.univ)
    (ls : List (Layer n)) (h : unitaryLayers ls) :
    ∑ b : ↥B → Bool, weight (branch P Q (evolve ls vacuum) (extend B b)) = 1 := by
  rw [sum_branches hp hq hpq cov, mass_evolve ls h, mass_vacuum]

end A43.Circuit
