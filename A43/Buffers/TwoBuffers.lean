import A43.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Support

/-!
# Fixed tests from a corrected exchange of two inputs

The two-buffer example has two logically separate pieces of finite algebra.
* Alternating rows on many disjoint boxes needs only as many copies as
  the common local rank, regardless of the number of boxes.
* Given a polynomial recovered exchange, a single fixed minor separates
  all the encoded products from a specified entangled vector.

The geometric constructions of the local equations and the genericity
arguments are in TwoBuffers.tex. Their outputs are hypotheses here.
-/
noncomputable section
namespace A43.TwoBuffers

open Finset Matrix
open scoped ComplexOrder

variable {I U V B : Type} {k n : ℕ}

/-- A bra on k copies evaluated at k copies of the same vector. -/
def evalCopies [Fintype I] (c : (Fin k → I) → ℂ) (v : I → ℂ) : ℂ :=
  ∑ s, c s * ∏ j, v (s j)

/-- Homogeneous expressions exhibiting a single fixed bra. -/
def Form [Fintype I] (k : ℕ) (f : (I → ℂ) → ℂ) : Prop :=
  ∃ c : (Fin k → I) → ℂ, ∀ v, f v = evalCopies c v

namespace Form

variable [Fintype I] {f g : (I → ℂ) → ℂ}

theorem constant (a : ℂ) : Form (I := I) 0 (fun _ => a) := by
  refine ⟨fun _ => a, fun v => ?_⟩
  simp [evalCopies]

theorem coord (i : I) : Form 1 (fun v => v i) := by
  classical
  refine ⟨fun s => if s = (fun _ => i) then 1 else 0, fun v => ?_⟩
  simp [evalCopies, ite_mul]

theorem sub (hf : Form k f) (hg : Form k g) :
    Form k (fun v => f v - g v) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  refine ⟨fun s => c s - d s, fun v => ?_⟩
  simp only [hc, hd, evalCopies, sub_mul, sum_sub_distrib]

theorem mul (hf : Form k f) (hg : Form n g) :
    Form (k+n) (fun v => f v * g v) := by
  obtain ⟨c,hc⟩ := hf
  obtain ⟨d,hd⟩ := hg
  let e : (Fin k → I) × (Fin n → I) ≃ (Fin (k+n) → I) := Fin.appendEquiv k n
  refine ⟨fun s => c (e.symm s).1 * d (e.symm s).2, fun v => ?_⟩
  simp only [hc,hd]
  unfold evalCopies
  rw [sum_mul_sum, ← e.sum_comp, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  simp only [e.symm_apply_apply]
  conv_rhs => rhs; rw [Fin.prod_univ_add (a := k) (b := n)]
  change c x * _ * (d y * _) = c x * d y *
      ((∏ j : Fin k, v (Fin.append x y (Fin.castAdd n j))) *
        ∏ j : Fin n, v (Fin.append x y (Fin.natAdd k j)))
  simp only [Fin.append_left, Fin.append_right]
  ring

theorem finite_sum {J : Type} [Fintype J] {f : J → (I → ℂ) → ℂ}
    (h : ∀ j, Form k (f j)) : Form k (fun v => ∑ j, f j v) := by
  unfold Form at h
  choose c hc using h
  refine ⟨fun s => ∑ j, c j s, fun v => ?_⟩
  simp only [hc, evalCopies, sum_mul]
  rw [sum_comm]

theorem finite_prod {J : Type} [Fintype J] {f : J → (I → ℂ) → ℂ}
    (h : ∀ j, Form k (f j)) : Form (Fintype.card J * k) (fun v => ∏ j, f j v) := by
  classical
  suffices h' : ∀ s : Finset J, Form (s.card * k) (fun v => ∏ j ∈ s, f j v) from h' univ
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using constant (I := I) 1
  | @insert i s hi ih =>
    simpa [hi, Nat.succ_mul, add_comm] using (h i).mul ih

theorem linear (u : I → ℂ) : Form 1 (fun v => ∑ i, u i * v i) := by
  apply finite_sum (f := fun i (v : I → ℂ) => u i * v i)
  exact fun i => (constant (u i)).mul (coord i)

theorem prod_linears (u : Fin k → I → ℂ) :
    Form k (fun v => ∏ j, ∑ i, u j i * v i) := by
  simpa using finite_prod (f := fun j (v : I → ℂ) => ∑ i, u j i * v i)
    (fun j => linear (u j))

end Form

section Parallel

variable [Fintype B] [DecidableEq B] {X : B → Type}

/-- A local basis sampled on k rows, producing one k by k matrix per box. -/
def rows (b : ∀ i, X i → Fin k → ℂ) (a : ∀ i, Fin k → X i) (i : B) :
    Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j t => b i (a i j) t

/-- The column-selection matrix may have repeated columns. -/
def sel (p : Fin k → Fin k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j => if i = p j then 1 else 0

theorem select_det (M : Matrix (Fin k) (Fin k) ℂ) (p : Fin k → Fin k) :
    (M.submatrix id p).det = M.det * (sel p).det := by
  rw [← det_mul]
  congr 1
  ext i j
  simp [Matrix.mul_apply, sel]

/-- Alternation in every box, on a common set of k copies. The input
g j is the slice after contraction of the remaining sites in copy j. -/
def alternate (a : ∀ i, Fin k → X i) (g : Fin k → (∀ i, X i) → ℂ) : ℂ :=
  ∑ σ : B → Equiv.Perm (Fin k),
    (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) * ∏ j, g j (fun i => a i (σ i j))

def slice (b : ∀ i, X i → Fin k → ℂ) (c : Fin k → (B → Fin k) → ℂ)
    (j : Fin k) (x : ∀ i, X i) : ℂ :=
  ∑ t : B → Fin k, c j t * ∏ i, b i (x i) (t i)

/-- The same scalar works for every choice of rows a. -/
def factor (c : Fin k → (B → Fin k) → ℂ) : ℂ :=
  ∑ t : Fin k → B → Fin k, (∏ j, c j (t j)) * ∏ i, (sel (fun j => t j i)).det

theorem parallel_minors (a : ∀ i, Fin k → X i) (b : ∀ i, X i → Fin k → ℂ)
    (c : Fin k → (B → Fin k) → ℂ) :
    alternate a (slice b c) = factor c * ∏ i, (rows b a i).det := by
  unfold alternate slice factor
  simp only [Fintype.prod_sum, mul_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro t _
  have e : (∏ i, (sel (fun j => t j i)).det) * (∏ i, (rows b a i).det) =
      ∏ i, ((rows b a i).submatrix id (fun j => t j i)).det := by
    simp only [select_det, prod_mul_distrib, mul_comm]
  rw [mul_assoc, e]
  conv_rhs => simp only [det_apply', Fintype.prod_sum, mul_sum]
  apply sum_congr rfl
  intro σ _
  simp only [prod_mul_distrib, rows, Matrix.submatrix_apply, id_eq, Matrix.of_apply]
  rw [prod_comm (s := (univ : Finset (Fin k))) (t := (univ : Finset B))]
  ring

/-- At a full column image take one exterior bra per copy, selecting
the same column j at every box in copy j. -/
def diagonal (j : Fin k) (t : B → Fin k) : ℂ :=
  if t = (fun _ => j) then 1 else 0

theorem factor_diagonal : factor (diagonal (k := k) (B := B)) = 1 := by
  classical
  have h : sel (fun j : Fin k => j) = 1 := by
    ext i j
    simp [sel, Matrix.one_apply]
  unfold factor
  rw [sum_eq_single (fun (j : Fin k) (_ : B) => j)]
  · simp [diagonal, h]
  · intro t _ ht
    obtain ⟨j,hj⟩ := Function.ne_iff.mp ht
    have : (∏ j, diagonal j (t j)) = 0 := by
      apply prod_eq_zero (mem_univ j)
      simp [diagonal, hj]
    rw [this,zero_mul]
  · simp

theorem reference_minors (a : ∀ i, Fin k → X i) (b : ∀ i, X i → Fin k → ℂ)
    (hb : ∀ i, (rows b a i).det ≠ 0) :
    alternate a (slice b diagonal) ≠ 0 := by
  rw [parallel_minors, factor_diagonal, one_mul]
  exact prod_ne_zero_iff.mpr fun i _ => hb i

/-- The same k copies realize this contraction on any number of boxes. -/
theorem alternate_form [Fintype I] (a : ∀ i, Fin k → X i)
    (l : Fin k → (∀ i, X i) → I → ℂ) :
    Form k (fun v => alternate a (fun j x => ∑ q, l j x q * v q)) := by
  unfold alternate
  refine Form.finite_sum (k := k) (J := B → Equiv.Perm (Fin k))
    (f := fun (σ : B → Equiv.Perm (Fin k)) (v : I → ℂ) =>
    (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ)) *
      ∏ j, ∑ q, l j (fun i => a i (σ i j)) q * v q) ?_
  intro σ
  have h := (Form.constant (I := I) (∏ i, ((Equiv.Perm.sign (σ i) : ℤ) : ℂ))).mul
    (Form.prod_linears (fun j => l j (fun i => a i (σ i j))))
  simpa only [Nat.zero_add] using h

end Parallel

section Exchange

/-- The two-copy vector. -/
def pair (v : I → ℂ) (p : I × I) : ℂ := v p.1 * v p.2

/-- Exchange the first logical subsystem. -/
def exchange (w : U × V → ℂ) (p : (U × V) × (U × V)) : ℂ :=
  w (p.2.1, p.1.2) * w (p.1.1, p.2.2)

def splits (w : U × V → ℂ) : Prop :=
  ∃ (u : U → ℂ) (v : V → ℂ), ∀ p, w p = u p.1 * v p.2

theorem product_exchange {w : U × V → ℂ} (hw : splits w) :
    exchange w = pair w := by
  obtain ⟨u,v,h⟩ := hw
  funext p
  simp only [pair, exchange, h]
  ring

theorem entangled_exchange {w : U × V → ℂ} (hw : ¬ splits w) (z : ℂ) :
    exchange w ≠ z • pair w := by
  intro h
  apply hw
  by_cases hw0 : ∀ i, w i = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun i => by simp [hw0]⟩
  obtain ⟨⟨a,b⟩, hab⟩ := not_forall.mp hw0
  have hz : z = 1 := by
    have t := congrFun h ((a,b),(a,b))
    simp only [exchange, pair, Pi.smul_apply, smul_eq_mul] at t
    exact mul_right_cancel₀ (mul_ne_zero hab hab) (t.symm.trans (one_mul _).symm)
  refine ⟨fun i => w (i,b), fun j => w (a,j) / w (a,b), ?_⟩
  rintro ⟨i,j⟩
  have t := congrFun h ((a,b),(i,j))
  simp only [hz, one_smul, exchange, pair] at t
  dsimp only
  rw [← mul_div_assoc, t, mul_comm, mul_div_cancel_right₀ _ hab]

/-- A common coordinate polynomial for a family of encodings.
Only the maps J and L and the nonzero scalar at the reference can depend
on the realization. L represents two copies of J. -/
structure Encoding (U V I : Type) (G : (I → ℂ) → I × I → ℂ) where
  J : (U × V → ℂ) → (I → ℂ)
  L : (((U × V) × (U × V)) → ℂ) →ₗ[ℂ] (I × I → ℂ)
  inj : Function.Injective L
  tensor : ∀ w, pair (J w) = L (pair w)
  c : (U × V → ℂ) → ℂ
  corrected : ∀ w, G (J w) = c w • L (exchange w)

def minor (G : (I → ℂ) → I × I → ℂ) (x y : I × I) (v : I → ℂ) : ℂ :=
  G v x * pair v y - G v y * pair v x

variable {G : (I → ℂ) → I × I → ℂ}

theorem minor_product (E : Encoding U V I G) (x y : I × I)
    {w : U × V → ℂ} (hw : splits w) : minor G x y (E.J w) = 0 := by
  simp only [minor, E.corrected, product_exchange hw, E.tensor,
    Pi.smul_apply, smul_eq_mul]
  ring

theorem minor_entangled (E : Encoding U V I G) {w : U × V → ℂ}
    (hw : ¬ splits w) (hc : E.c w ≠ 0) : ∃ x y, minor G x y (E.J w) ≠ 0 := by
  classical
  have hp : pair w ≠ 0 := by
    intro hp
    apply hw
    refine ⟨fun _ => 0, fun _ => 0, fun i => ?_⟩
    simpa [pair] using congrFun hp (i,i)
  have hv : pair (E.J w) ≠ 0 := by
    rw [E.tensor, ← E.L.map_zero]
    exact E.inj.ne hp
  obtain ⟨y, hy⟩ := Function.ne_iff.mp hv
  change pair (E.J w) y ≠ 0 at hy
  by_contra! h
  apply entangled_exchange hw ((E.c w)⁻¹ * (G (E.J w) y / pair (E.J w) y))
  apply E.inj
  rw [map_smul, ← E.tensor, mul_smul]
  apply (smul_right_injective _ hc)
  simp only [smul_inv_smul₀ hc, ← E.corrected]
  funext x
  have he := sub_eq_zero.mp (h x y)
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div]
  exact (eq_div_iff hy).mpr he

theorem fixed_witness [Fintype I] (hG : ∀ x, Form n (fun v => G v x))
    (E : Encoding U V I G) {w : U × V → ℂ} (hw : ¬ splits w) (hc : E.c w ≠ 0) :
    ∃ c : (Fin (n+2) → I) → ℂ, 0 < Complex.normSq (evalCopies c (E.J w)) ∧
      ∀ (D : Encoding U V I G) (v : U × V → ℂ), splits v →
        Complex.normSq (evalCopies c (D.J v)) = 0 := by
  obtain ⟨x,y,h⟩ := minor_entangled E hw hc
  have p (i : I × I) : Form 2 (fun v => pair v i) :=
    (Form.coord i.1).mul (Form.coord i.2)
  have hm : Form (n+2) (minor G x y) :=
    ((hG x).mul (p y)).sub ((hG y).mul (p x))
  obtain ⟨c,hem⟩ := hm
  refine ⟨c, ?_, fun D v hv => ?_⟩
  · rw [← hem, Complex.normSq_pos]
    exact h
  · rw [← hem, minor_product D x y hv, map_zero]

end Exchange

section Scores

open MeasureTheory
open scoped Topology
variable [Fintype I]

/-- The physical input to the test on k copies. -/
def ket (k : ℕ) (v : I → ℂ) (s : Fin k → I) : ℂ := ∏ j, v (s j)

def score (Q : Matrix (Fin k → I) (Fin k → I) ℂ) (v : I → ℂ) : ℝ :=
  (Q * vecMulVec (ket k v) (star (ket k v))).trace.re

theorem observable (c : (Fin k → I) → ℂ) :
    (vecMulVec (star c) c).PosSemidef ∧ (vecMulVec (star c) c).rank ≤ 1 ∧
    ∀ v, score (vecMulVec (star c) c) v = Complex.normSq (evalCopies c v) := by
  refine ⟨posSemidef_vecMulVec_star_self c, rank_vecMulVec_le _ _, fun v => ?_⟩
  have hs : star c ⬝ᵥ star (ket k v) = star (c ⬝ᵥ ket k v) := by
    simp [dotProduct, star_sum]
  unfold score
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul, trace_smul, smul_eq_mul,
      trace_vecMulVec, hs, Complex.star_def, Complex.mul_conj]
  rfl

theorem positive_mean (c : (Fin k → I) → ℂ) (μ : Measure (I → ℂ))
    (hi : Integrable (score (vecMulVec (star c) c)) μ)
    {x : I → ℂ} (hx : x ∈ μ.support) (h : 0 < Complex.normSq (evalCopies c x)) :
    0 < ∫ v, score (vecMulVec (star c) c) v ∂μ := by
  have hcont : Continuous (evalCopies c) := by
    apply continuous_finsetSum
    intro s _
    exact continuous_const.mul (continuous_finsetProd _ fun j _ => continuous_apply (s j))
  have hq := (observable c).2.2
  have hnonneg : 0 ≤ score (vecMulVec (star c) c) := fun v => by
    rw [hq]
    exact Complex.normSq_nonneg _
  apply (integral_pos_iff_support_of_nonneg hnonneg hi).2
  apply (Measure.mem_support_iff_forall x).mp hx
  have hc : Continuous (score (vecMulVec (star c) c)) := by
    rw [funext hq]
    exact Complex.continuous_normSq.comp hcont
  apply (isOpen_ne_fun hc continuous_const).mem_nhds
  exact (hq x).trans_ne h.ne'

/-- One Q is fixed before choosing D and both distributions. For the
second law it suffices to know that its support contains a positive-score
point. Transferring the nonzero value from the reference to almost every
circuit is the analytic step of the manuscript. -/
theorem separation {G : (I → ℂ) → I × I → ℂ}
    (hG : ∀ x, Form n (fun v => G v x)) (E : Encoding U V I G)
    {w : U × V → ℂ} (hw : ¬ splits w) (hc : E.c w ≠ 0) :
    ∃ Q : Matrix (Fin (n+2) → I) (Fin (n+2) → I) ℂ,
      Q.PosSemidef ∧ Q.rank ≤ 1 ∧ 0 < score Q (E.J w) ∧
      (∀ (D : Encoding U V I G) (μ : Measure (I → ℂ)),
        (∀ᵐ x ∂μ, ∃ v, splits v ∧ x = D.J v) → (∫ x, score Q x ∂μ) = 0) ∧
      (∀ (ν : Measure (I → ℂ)), Integrable (score Q) ν →
        (∃ x ∈ ν.support, 0 < score Q x) → 0 < ∫ x, score Q x ∂ν) := by
  obtain ⟨c,hpos,hzero⟩ := fixed_witness hG E hw hc
  obtain ⟨hpsd,hr,hs⟩ := observable c
  refine ⟨_, hpsd, hr, (hs _).symm ▸ hpos, ?_, ?_⟩
  · intro D μ h
    apply integral_eq_zero_of_ae
    filter_upwards [h] with x hx
    obtain ⟨v,hv,rfl⟩ := hx
    rw [hs, hzero D v hv]
    rfl
  · rintro ν hi ⟨x,hx,h⟩
    rw [hs] at h
    exact positive_mean c ν hi hx h

end Scores
end A43.TwoBuffers
