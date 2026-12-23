import A43.Entropy.Twirl
import A43.Entropy.Average
import A43.Clifford.Gates

/-!
# The uniform two-qubit Clifford law

`Uniform mat` says that a finite family contains exactly one representative of
every two-qubit Clifford matrix modulo phase. Such families exist. Under a
uniform choice from one, a nonidentity Pauli pair is sent to each of the
fifteen nonidentity pairs with equal probability, so averaging the squared
Pauli means of `g ψ` against any weight is the operation `twirl`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

/-- Pauli pairs. -/
abbrev Duo := Cell × Cell
abbrev idd : Duo := (idc, idc)

/-- The two-qubit Pauli matrix of a pair. -/
def pp (p : Duo) : Matrix Pair Pair ℂ := pauli2 p.1 p.2

/-- Conjugation by `G` sends `p` to `q` up to sign. -/
def Sends (G : Matrix Pair Pair ℂ) (p q : Duo) : Prop := ∃ e, Gᴴ * pp p * G = sgn e • pp q

theorem sgn_ne (e : Bool) : sgn e ≠ 0 := by cases e <;> simp [sgn]
theorem sgn_sq (e : Bool) : sgn e * sgn e = 1 := by cases e <;> simp [sgn]

theorem sigma_orth (p q : Cell) :
    ∑ i, ∑ j, sigma p i j * sigma q j i = if p = q then 2 else 0 := by
  rcases p with ⟨_ | _, _ | _⟩ <;> rcases q with ⟨_ | _, _ | _⟩ <;>
    simp (config := {decide := true}) [sigma, sgn] <;> norm_num

theorem pp_orth (p q : Duo) : (pp p * pp q).trace = if p = q then 4 else 0 := by
  have h : (pp p * pp q).trace = (∑ i, ∑ j, sigma p.1 i j * sigma q.1 j i) *
      ∑ i, ∑ j, sigma p.2 i j * sigma q.2 j i := by
    simp only [pp, pauli2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply,
      Fintype.sum_prod_type, Fintype.sum_bool]
    ring
  rw [h, sigma_orth, sigma_orth]
  by_cases h1 : p.1 = q.1 <;> by_cases h2 : p.2 = q.2 <;> simp [Prod.ext_iff, h1, h2]
  norm_num

theorem pp_inj {p q : Duo} {e f : Bool} (h : sgn e • pp p = sgn f • pp q) : p = q := by
  by_contra hne
  have h1 := congrArg (fun M => (M * pp p).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, pp_orth, if_neg (Ne.symm hne)] at h1
  simp [sgn_ne] at h1

theorem pp_idd : pp idd = 1 := by
  ext ⟨a, b⟩ ⟨c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (config := {decide := true}) [pp, pauli2, sigma, sgn]

section one
variable {G : Matrix Pair Pair ℂ}

theorem Sends.unique {p q q' : Duo} (h : Sends G p q) (h' : Sends G p q') : q = q' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  exact pp_inj (he.symm.trans hf)

theorem exists_sends (hG : CliffordMat G) (p : Duo) : ∃ q, Sends G p q := by
  obtain ⟨p', q', e, h⟩ := hG.2 p.1 p.2
  exact ⟨(p', q'), e, h⟩

theorem mul_star (hG : CliffordMat G) : G * Gᴴ = 1 := mul_eq_one_comm.mp hG.1

theorem Sends.inj (hG : CliffordMat G) {p p' q : Duo} (h : Sends G p q) (h' : Sends G p' q) :
    p = p' := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  have key : ∀ p, G * (Gᴴ * pp p * G) * Gᴴ = pp p := by
    intro p
    calc _ = (G * Gᴴ) * pp p * (G * Gᴴ) := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_star hG, one_mul, mul_one]
  refine pp_inj (e := f) (f := e) ?_
  rw [← key p, ← key p', he, hf]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  rw [mul_comm]

theorem sends_idd (hG : CliffordMat G) : Sends G idd idd :=
  ⟨false, by rw [pp_idd, mul_one, hG.1]; simp [sgn]⟩

theorem Sends.mul {K : Matrix Pair Pair ℂ} {p q r : Duo} (h : Sends G p q) (h' : Sends K q r) :
    Sends (G * K) p r := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := h'
  refine ⟨e + f, ?_⟩
  calc (G * K)ᴴ * pp p * (G * K) = Kᴴ * (Gᴴ * pp p * G) * K := by
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = sgn (e + f) • pp r := by
        rw [he, Matrix.mul_smul, Matrix.smul_mul, hf, smul_smul, sgn_mul]

/-- The inverse of a Clifford matrix is one, and reverses its action. -/
theorem clifford_inv (hG : CliffordMat G) :
    CliffordMat Gᴴ ∧ ∀ p q, Sends G p q → Sends Gᴴ q p := by
  have hrev : ∀ p q, Sends G p q → Sends Gᴴ q p := by
    rintro p q ⟨e, he⟩
    refine ⟨e, ?_⟩
    have h1 : pp q = sgn e • (Gᴴ * pp p * G) := by rw [he, smul_smul, sgn_sq, one_smul]
    rw [conjTranspose_conjTranspose, h1, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    calc G * (Gᴴ * pp p * G) * Gᴴ = (G * Gᴴ) * pp p * (G * Gᴴ) := by
          simp only [Matrix.mul_assoc]
      _ = _ := by rw [mul_star hG, one_mul, mul_one]
  refine ⟨⟨by rw [conjTranspose_conjTranspose, mul_star hG], fun p q => ?_⟩, hrev⟩
  choose f hf using exists_sends hG
  have hinj : Function.Injective f := fun a b h => (hf a).inj hG (h ▸ hf b)
  obtain ⟨r, hr⟩ := (Finite.injective_iff_surjective.mp hinj) (p, q)
  obtain ⟨e, he⟩ := hrev r (p, q) (hr ▸ hf r)
  exact ⟨r.1, r.2, e, he⟩

/-- Invariance under a phase. -/
theorem Sends.smul {p q : Duo} (h : Sends G p q) {c : ℂ} (hc : star c * c = 1) :
    Sends (c • G) p q := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, he, hc,
    one_smul]

/-- A multiple of a Clifford matrix that is itself one differs by a phase. -/
theorem phase_of_smul (hG : CliffordMat G) {c : ℂ} (h : CliffordMat (c • G)) :
    star c * c = 1 := by
  have h1 := h.1
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hG.1] at h1
  simpa using congrFun₂ h1 (false, false) (false, false)

end one

/-! ### Transitivity -/

/-- Some Clifford matrix sends `p` to `q`. -/
def Reach (p q : Duo) : Prop := ∃ K, CliffordMat K ∧ Sends K p q

theorem Reach.trans {p q r : Duo} : Reach p q → Reach q r → Reach p r :=
  fun ⟨K, h, hK⟩ ⟨M, h', hM⟩ => ⟨K * M, h.mul h', hK.mul hM⟩
theorem Reach.symm {p q : Duo} : Reach p q → Reach q p :=
  fun ⟨_, h, hK⟩ => ⟨_, (clifford_inv h).1, (clifford_inv h).2 _ _ hK⟩
theorem Reach.refl (p : Duo) : Reach p p := ⟨1, cliffordMat_one, false, by simp [sgn]⟩

theorem had_sends {A : Matrix Pair Pair ℂ} {p q : Duo}
    (h : Aᴴ * pp p * A = (2 : ℂ) • pp q) :
    Sends ((((Real.sqrt 2 : ℝ) : ℂ))⁻¹ • A) p q := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  refine ⟨false, ?_⟩
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h,
    smul_smul, star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, h2]
  norm_num [sgn]

local macro "pp_check" : tactic => `(tactic| (
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [pp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp (config := {decide := true}) [cnot, swapM, had2, phaseS, onFirst, onSecond, pauli2, sigma,
      sgn, Matrix.conjTranspose_apply] <;> ring_nf))

abbrev xc : Cell := (true, false)

set_option maxHeartbeats 2000000 in
theorem reach_first (c d : Cell) (hc : c ≠ idc) : Reach (c, d) (xc, d) := by
  rcases c with ⟨_ | _, _ | _⟩
  · exact absurd rfl hc
  · refine ⟨_, cliffordMat_h1, ?_⟩
    rw [Clifford.hadamard, onFirst_smul]
    apply had_sends
    rcases d with ⟨_ | _, _ | _⟩ <;> pp_check
  · exact Reach.refl _
  · refine ⟨_, cliffordMat_s1, false, ?_⟩
    rcases d with ⟨_ | _, _ | _⟩ <;> pp_check

theorem reach_swap (c d : Cell) : Reach (c, d) (d, c) := by
  refine ⟨_, cliffordMat_swap, false, ?_⟩
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [pp, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Fintype.sum_prod_type,
    Fintype.sum_bool]
  cases a <;> cases b <;> cases a' <;> cases b' <;>
    simp (config := {decide := true}) [swapM, pauli2, sgn, Matrix.conjTranspose_apply, mul_comm]

set_option maxHeartbeats 1000000 in
theorem reach_cnot : Reach (xc, xc) (xc, idc) := by
  refine ⟨_, cliffordMat_cnot, false, ?_⟩
  pp_check

theorem reach_base {p : Duo} (hp : p ≠ idd) : Reach p (xc, idc) := by
  obtain ⟨c, d⟩ := p
  by_cases hc : c = idc
  · have hd : d ≠ idc := fun hd => hp (by rw [hc, hd])
    exact (reach_swap c d).trans (hc ▸ reach_first d c hd)
  · refine (reach_first c d hc).trans ?_
    by_cases hd : d = idc
    · exact hd ▸ Reach.refl _
    · exact (reach_swap _ _).trans ((reach_first d xc hd).trans reach_cnot)

theorem reach_all {p q : Duo} (hp : p ≠ idd) (hq : q ≠ idd) : Reach p q :=
  (reach_base hp).trans (reach_base hq).symm

/-! ### Uniform families -/

/-- One representative of every two-qubit Clifford matrix modulo phase. -/
structure Uniform {ι : Type} (mat : ι → Matrix Pair Pair ℂ) : Prop where
  clifford : ∀ i, CliffordMat (mat i)
  complete : ∀ G, CliffordMat G → ∃! i, ∃ c : ℂ, mat i = c • G

variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

theorem Uniform.nonempty (h : Uniform mat) : Nonempty ι :=
  let ⟨i, _⟩ := h.complete 1 cliffordMat_one
  ⟨i⟩

/-- The image of a Pauli pair under a member of the family. -/
def Uniform.image (h : Uniform mat) (i : ι) (p : Duo) : Duo :=
  Classical.choose (exists_sends (h.clifford i) p)

theorem Uniform.sends (h : Uniform mat) (i : ι) (p : Duo) : Sends (mat i) p (h.image i p) :=
  Classical.choose_spec (exists_sends (h.clifford i) p)

theorem Uniform.image_idd (h : Uniform mat) (i : ι) : h.image i idd = idd :=
  (h.sends i idd).unique (sends_idd (h.clifford i))

theorem Uniform.image_ne (h : Uniform mat) (i : ι) {p : Duo} (hp : p ≠ idd) :
    h.image i p ≠ idd := fun h' =>
  hp ((h' ▸ h.sends i p).inj (h.clifford i) (sends_idd (h.clifford i)))

theorem Uniform.count_le (h : Uniform mat) (p : Duo) {q q' : Duo} (hr : Reach q q') :
    (univ.filter fun i => h.image i p = q).card ≤ (univ.filter fun i => h.image i p = q').card := by
  classical
  obtain ⟨K, hK, hKq⟩ := hr
  choose f hf hu using fun i => h.complete (mat i * K) ((h.clifford i).mul hK)
  choose c hc using hf
  refine card_le_card_of_injOn f ?_ ?_
  · intro i hi
    have hi := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    have h1 : Sends (mat i * K) p q' := (hi ▸ h.sends i p).mul hKq
    have h2 := h1.smul (phase_of_smul ((h.clifford i).mul hK) (hc i ▸ h.clifford (f i)))
    rw [← hc i] at h2
    exact (h.sends _ p).unique h2
  · intro i _ j _ hij
    -- both products are multiples of the same representative
    have hci := phase_of_smul ((h.clifford i).mul hK) (hc i ▸ h.clifford (f i))
    have hmul : mat i = (star (c i) * c j) • mat j := by
      have h1 : c i • (mat i * K) = c j • (mat j * K) := by rw [← hc i, ← hc j, hij]
      have h2 : mat i * K = (star (c i) * c j) • (mat j * K) := by
        rw [← smul_smul, ← h1, smul_smul, hci, one_smul]
      calc mat i = mat i * K * Kᴴ := by rw [Matrix.mul_assoc, mul_star hK, mul_one]
        _ = _ := by rw [h2, Matrix.smul_mul, Matrix.mul_assoc, mul_star hK, mul_one]
    obtain ⟨k, -, hk⟩ := h.complete (mat j) (h.clifford j)
    rw [hk i ⟨_, hmul⟩, hk j ⟨1, (one_smul _ _).symm⟩]

/-- A nonidentity pair is sent to each nonidentity pair equally often. -/
theorem Uniform.mean_image (h : Uniform mat) {p : Duo} (hp : p ≠ idd) (F : Duo → ℝ) :
    mean (fun i => F (h.image i p)) = 1 / 15 * ∑ q ∈ univ.erase idd, F q := by
  classical
  have := h.nonempty
  set N := (univ.filter fun i => h.image i p = (xc, idc)).card with hN
  have hcount : ∀ q ≠ idd, (univ.filter fun i => h.image i p = q).card = N := fun q hq =>
    le_antisymm (h.count_le p (reach_base hq)) (h.count_le p (reach_base hq).symm)
  have hsum : ∀ F : Duo → ℝ, ∑ i, F (h.image i p) = N * ∑ q ∈ univ.erase idd, F q := by
    intro F
    rw [← sum_fiberwise_of_maps_to (s := univ) (t := univ.erase idd) (g := fun i => h.image i p)
      (fun i _ => mem_erase.mpr ⟨h.image_ne i hp, mem_univ _⟩), mul_sum]
    refine sum_congr rfl fun q hq => ?_
    rw [sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2], sum_const, nsmul_eq_mul,
      hcount q (ne_of_mem_erase hq)]
  have hc : (Fintype.card ι : ℝ) = N * 15 := by
    have h1 := hsum fun _ => 1
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    congr 1
  have h0 : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hN0 : (N : ℝ) ≠ 0 := fun h' => h0 (by rw [hc, h', zero_mul])
  rw [mean, hsum, hc]
  field_simp

/-! ### The effect on squared Pauli means -/

variable {V : Type} [Fintype V] [DecidableEq V]

/-- The average is self-adjoint. -/
theorem sum_twirl (e : V × V) (he : e.1 ≠ e.2) (c d : Label V → ℝ) :
    ∑ x, c x * twirl e d x = ∑ x, twirl e c x * d x := by
  classical
  let I : Label V → Prop := fun x => cell x e.1 = idc ∧ cell x e.2 = idc
  have hI : ∀ x p, I (put2 x e p) ↔ p = idd := by
    intro x p
    simp only [I, cell_put2_fst, cell_put2_snd he, Prod.ext_iff]
  have hput : ∀ x p q, put2 (put2 x e p) e q = put2 x e q := by
    intro x p q
    refine label_ext fun v => ?_
    by_cases h1 : v = e.1
    · subst h1; simp
    · by_cases h2 : v = e.2
      · subst h2; rw [cell_put2_snd he, cell_put2_snd he]
      · simp only [cell_put2_of_ne h1 h2]
  have hback : ∀ x p, put2 (put2 x e p) e (cell x e.1, cell x e.2) = x := fun x p => by
    rw [hput, put2_self]
  have hs : ∀ c d : Label V → ℝ, ∑ x, c x * twirl e d x =
      (∑ x ∈ univ.filter I, c x * d x) + 1 / 15 *
        ∑ z ∈ (univ.filter fun x => ¬ I x) ×ˢ (univ.erase idd), c z.1 * d (put2 z.1 e z.2) := by
    intro c d
    rw [← sum_filter_add_sum_filter_not univ I]
    congr 1
    · exact sum_congr rfl fun x hx => by rw [twirl, if_pos (mem_filter.mp hx).2]
    · rw [sum_product, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      rw [twirl, if_neg (mem_filter.mp hx).2]
      simp only [mul_sum]
      exact sum_congr rfl fun p _ => by ring
  have hs' : ∑ x, twirl e c x * d x = ∑ x, d x * twirl e c x :=
    sum_congr rfl fun x _ => mul_comm _ _
  rw [hs', hs, hs]
  congr 1
  · exact sum_congr rfl fun x _ => mul_comm _ _
  · congr 1
    refine sum_bij' (fun z _ => (put2 z.1 e z.2, (cell z.1 e.1, cell z.1 e.2)))
      (fun z _ => (put2 z.1 e z.2, (cell z.1 e.1, cell z.1 e.2))) ?_ ?_ ?_ ?_ ?_
    · rintro ⟨x, p⟩ hz
      simp only [mem_product, mem_filter, mem_univ, true_and, mem_erase, and_true] at hz ⊢
      exact ⟨fun h => hz.2 ((hI x p).mp h), fun h => hz.1 (by simpa [I, Prod.ext_iff] using h)⟩
    · rintro ⟨x, p⟩ hz
      simp only [mem_product, mem_filter, mem_univ, true_and, mem_erase, and_true] at hz ⊢
      exact ⟨fun h => hz.2 ((hI x p).mp h), fun h => hz.1 (by simpa [I, Prod.ext_iff] using h)⟩
    · rintro ⟨x, p⟩ _
      simp only [hback, cell_put2_fst, cell_put2_snd he]
    · rintro ⟨x, p⟩ _
      simp only [hback, cell_put2_fst, cell_put2_snd he]
    · rintro ⟨x, p⟩ _
      simp only [hback]
      ring

end A43.Entropy
