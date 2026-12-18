import A43.Grid
import A43.Rank

/-!
# A cut bound from the amplitudes of a two-qubit circuit

A gate is an arbitrary two-qubit matrix, so the bound also holds for either
unitary ensemble. We use full strings as row and column labels, ignoring the
unused coordinates on each side. This lets every gate act on the same type.
-/
noncomputable section
namespace A43.Circuit

variable {V : Type} [DecidableEq V]
abbrev Word (V : Type) := V → Bool
abbrev Wave (V : Type) := Word V → ℂ
abbrev Pair := Bool × Bool

structure Gate (V : Type) where
  u : V
  v : V
  mat : Matrix Pair Pair ℂ

def put (s : Word V) (u : V) (a : Bool) : Word V :=
  fun w => if w = u then a else s w

/-- Matrix multiplication on the ordered pair of sites `(u,v)`. -/
def Gate.act (g : Gate V) (ψ : Wave V) (s : Word V) : ℂ :=
  ∑ z : Pair, g.mat (s g.u, s g.v) z * ψ (put (put s g.u z.1) g.v z.2)

/-- The bit string taking its coordinates in `R` from `s` and all others from `t`. -/
def paste (R : Finset V) (s t : Word V) : Word V :=
  fun w => if w ∈ R then s w else t w

/-- A sum of at most `2 ^ q` product amplitudes across the specified cut. -/
def Split (R : Finset V) (ψ : Wave V) (q : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ 2 ^ q ∧
    ∃ f h : K → Wave V, ∀ s t, ψ (paste R s t) = ∑ k, f k s * h k t

variable {R : Finset V} {ψ : Wave V} {q : ℕ} {g : Gate V}

theorem Split.mono (h : Split R ψ q) {p : ℕ} (hle : q ≤ p) : Split R ψ p := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  exact ⟨K, inst, hk.trans (Nat.pow_le_pow_right (by decide) hle), f, j, hf⟩

theorem Split.compl [Fintype V] (h : Split R ψ q) : Split Rᶜ ψ q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨K, inst, hk, j, f, fun s t => ?_⟩
  have he : paste Rᶜ s t = paste R t s := by ext; simp [paste, ite_not]
  rw [he, hf]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _

theorem put_left {u : V} (hu : u ∈ R) (s t : Word V) (a : Bool) :
    put (paste R s t) u a = paste R (put s u a) t := by
  funext w
  by_cases hw : w = u
  · simp [hw, put, paste, hu]
  · simp [put, paste, hw]

theorem put_right {v : V} (hv : v ∉ R) (s t : Word V) (b : Bool) :
    put (paste R s t) v b = paste R s (put t v b) := by
  funext w
  by_cases hw : w = v
  · simp [hw, put, paste, hv]
  · simp [put, paste, hw]

/-- A gate internal to one side changes only the factors on that side. -/
theorem Split.inside (h : Split R ψ q) (hu : g.u ∈ R) (hv : g.v ∈ R) :
    Split R (g.act ψ) q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨K, inst, hk, fun k => g.act (f k), j, fun s t => ?_⟩
  simp only [Gate.act, put_left hu, put_left hv, hf, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [paste, hu, hv, mul_assoc]

/-- Across the cut one expands over the output and input bits on the first
site of the gate. Four terms per old summand suffice, at a cost of two bits. -/
theorem Split.cross (h : Split R ψ q) (hu : g.u ∈ R) (hv : g.v ∉ R) :
    Split R (g.act ψ) (q + 2) := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  refine ⟨Pair × K, inferInstance, ?_, fun p s =>
    if p.1.1 = s g.u then f p.2 (put s g.u p.1.2) else 0,
    fun p t => ∑ b : Bool, g.mat (p.1.1, t g.v) (p.1.2, b) * j p.2 (put t g.v b),
    fun s t => ?_⟩
  · simp only [Pair, Fintype.card_prod, Fintype.card_bool, pow_add]
    omega
  simp only [Gate.act, put_left hu, put_right hv, hf, Fintype.sum_prod_type, ite_mul,
    zero_mul, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_comm]
  simp [paste, hu, hv, mul_left_comm]

/-- The computational basis input with all bits zero. -/
def vacuum [Fintype V] : Wave V := fun w => if w = (fun _ => false) then 1 else 0

theorem vacuum_split [Fintype V] (R : Finset V) : Split R vacuum 0 := by
  let z : Word V := fun _ => false
  refine ⟨Unit, inferInstance, by simp, fun _ s => vacuum (paste R s z),
    fun _ t => vacuum (paste R z t), fun s t => ?_⟩
  have hh : paste R s t = z ↔ paste R s z = z ∧ paste R z t = z := by
    simp only [funext_iff, paste]
    constructor
    · intro he
      constructor <;> intro w <;> specialize he w <;> split <;> simp_all
    · rintro ⟨hs, ht⟩ w
      specialize hs w
      specialize ht w
      split <;> simp_all
  simp only [vacuum, ← show z = (fun _ : V => false) from rfl, hh, Fintype.sum_unique]
  split_ifs <;> simp_all

end A43.Circuit
