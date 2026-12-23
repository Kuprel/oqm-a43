import A43.Entropy.Law
import A43.Clifford.Discrete

/-!
# Squared Pauli means of a random circuit

Averaging `∑ x, c x * |⟨ψ| P_x |ψ⟩|²` over a uniform Clifford gate acting on `ψ`
replaces `c` by `twirl e c`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford
open private expect_pairWord from A43.Clifford.Discrete

variable {V : Type} [Fintype V] [DecidableEq V]
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

/-- The squared Pauli mean of an unnormalized wave. -/
def sq (ψ : Wave V) (x : Label V) : ℝ := (expect x ψ).re ^ 2

theorem sq_nonneg' (ψ : Wave V) (x : Label V) : 0 ≤ sq ψ x := sq_nonneg _

/-- The gate at an edge with the matrix of index `i`. -/
def gate (mat : ι → Matrix Pair Pair ℂ) (e : V × V) (i : ι) : Gate V := ⟨e.1, e.2, mat i⟩

/-- Pauli means are permuted up to sign by a Clifford gate. -/
theorem expect_act {g : Gate V} (huv : g.u ≠ g.v) (ψ : Wave V) (x : Label V) {q : Duo}
    (h : Sends g.mat (cell x g.u, cell x g.v) q) :
    ∃ e, expect x (g.act ψ) = sgn e * expect (put2 x (g.u, g.v) q) ψ := by
  obtain ⟨e, hpq⟩ := h
  refine ⟨e, ?_⟩
  have hact : ∀ r, (fun b => g.act ψ (pairWord g.u g.v r b)) =
      g.mat *ᵥ fun b => ψ (pairWord g.u g.v r b) := by
    intro r; funext b; exact g.act_pair huv ψ r b
  set a' := put2 x (g.u, g.v) q with ha'
  have hp : (a'.1 g.u, a'.2 g.u) = q.1 := cell_put2_fst x (g.u, g.v) q
  have hq : (a'.1 g.v, a'.2 g.v) = q.2 := cell_put2_snd (e := (g.u, g.v)) huv x q
  rw [expect_pairWord x huv, expect_pairWord a' huv, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun r' _ => ?_
  have hQ : (∏ w : {w : V // w ≠ g.u ∧ w ≠ g.v}, sigma (x.1 w, x.2 w) (r w) (r' w)) =
      ∏ w : {w : V // w ≠ g.u ∧ w ≠ g.v}, sigma (a'.1 w, a'.2 w) (r w) (r' w) := by
    refine Finset.prod_congr rfl fun w _ => ?_
    simp [ha', put2, w.2.1, w.2.2]
  have hpq' : g.matᴴ * pauli2 (x.1 g.u, x.2 g.u) (x.1 g.v, x.2 g.v) * g.mat =
      sgn e • pauli2 q.1 q.2 := hpq
  rw [hact, hact, hQ, hp, hq, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
    hpq', smul_mulVec, dotProduct_smul, smul_eq_mul]
  ring

theorem sq_act {e : V × V} (he : e.1 ≠ e.2) (h : Uniform mat) (i : ι) (ψ : Wave V)
    (x : Label V) :
    sq ((gate mat e i).act ψ) x = sq ψ (put2 x e (h.image i (cell x e.1, cell x e.2))) := by
  obtain ⟨b, hb⟩ := expect_act (g := gate mat e i) he ψ x (h.sends i _)
  unfold sq
  rw [hb]
  cases b <;> simp [sgn, gate]

/-- Average over one gate. -/
theorem mean_sq {e : V × V} (he : e.1 ≠ e.2) (h : Uniform mat) (c : Label V → ℝ) (ψ : Wave V) :
    mean (fun i => ∑ x, c x * sq ((gate mat e i).act ψ) x) = ∑ x, twirl e c x * sq ψ x := by
  have := h.nonempty
  rw [← sum_twirl e he, mean_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [mean_mul_left]
  congr 1
  simp only [sq_act he h]
  unfold twirl
  split_ifs with h0
  · have h1 : (cell x e.1, cell x e.2) = idd := Prod.ext h0.1 h0.2
    simp only [h1, h.image_idd]
    rw [← h1, put2_self, mean_const]
  · exact h.mean_image (fun h1 => h0 (by simpa [Prod.ext_iff] using h1)) fun q => sq ψ (put2 x e q)

end A43.Entropy
