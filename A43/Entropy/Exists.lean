import A43.Entropy.Law

/-!
# Existence of a uniform two-qubit Clifford family

A Clifford matrix is determined modulo phase by the signed Pauli pairs to which
it sends the sixteen Pauli pairs. There are finitely many such actions, and one
Clifford matrix for each action that occurs gives a uniform family.
-/

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

/-- The signed images of all Pauli pairs under conjugation by `G`. -/
def Acts (G : Matrix Pair Pair ℂ) (f : Duo → Duo × Bool) : Prop :=
  ∀ p, Gᴴ * pp p * G = sgn (f p).2 • pp (f p).1

/-- Every Clifford matrix has an action. -/
theorem exists_acts {G : Matrix Pair Pair ℂ} (hG : CliffordMat G) : ∃ f, Acts G f := by
  choose q e h using exists_sends hG
  exact ⟨fun p => (q p, e p), h⟩

/-- A signed Pauli pair determines its sign. -/
theorem sgn_inj_pp {q : Duo} {e f : Bool} (h : sgn e • pp q = sgn f • pp q) : e = f := by
  have h1 := congrArg (fun M => (M * pp q).trace) h
  simp only [Matrix.smul_mul, Matrix.trace_smul, pp_orth, if_true] at h1
  cases e <;> cases f <;> first | rfl | (norm_num [sgn] at h1)

/-- The action of a matrix is unique. -/
theorem Acts.unique {G : Matrix Pair Pair ℂ} {f f' : Duo → Duo × Bool} (h : Acts G f)
    (h' : Acts G f') : f = f' := by
  funext p
  have h1 := (h p).symm.trans (h' p)
  have h2 := pp_inj h1
  rw [h2] at h1
  exact Prod.ext h2 (sgn_inj_pp h1)

/-- A phase does not change the action. -/
theorem Acts.smul {G : Matrix Pair Pair ℂ} {f : Duo → Duo × Bool} (h : Acts G f) {c : ℂ}
    (hc : star c * c = 1) : Acts (c • G) f := by
  intro p
  rw [conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, h p, hc,
    one_smul]

/-- A matrix commuting with every two-qubit Pauli matrix is a scalar. -/
theorem scalar_of_commute {K : Matrix Pair Pair ℂ} (hK : ∀ p, K * pp p = pp p * K) :
    ∃ c : ℂ, K = c • (1 : Matrix Pair Pair ℂ) := by
  have key := fun p s t => congrFun₂ (hK p) s t
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fintype.sum_bool, pp, pauli2,
    Matrix.of_apply] at key
  have z1 : ∀ a b c d, a ≠ c → K (a, b) (c, d) = 0 := by
    intro a b c d hac
    have h := key ((false, true), idc) (a, b) (c, d)
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact absurd rfl hac
      | (simp (config := {decide := true}) [sigma, sgn] at h
         linear_combination (1 / 2 : ℂ) * h)
      | (simp (config := {decide := true}) [sigma, sgn] at h
         linear_combination (-1 / 2 : ℂ) * h)
  have z2 : ∀ a b c d, b ≠ d → K (a, b) (c, d) = 0 := by
    intro a b c d hbd
    have h := key (idc, (false, true)) (a, b) (c, d)
    cases a <;> cases b <;> cases c <;> cases d <;>
      first
      | exact absurd rfl hbd
      | (simp (config := {decide := true}) [sigma, sgn] at h
         linear_combination (1 / 2 : ℂ) * h)
      | (simp (config := {decide := true}) [sigma, sgn] at h
         linear_combination (-1 / 2 : ℂ) * h)
  have x1 : ∀ b, K (true, b) (true, b) = K (false, b) (false, b) := by
    intro b
    have h := key ((true, false), idc) (true, b) (false, b)
    cases b <;> simpa (config := {decide := true}) [sigma, sgn] using h
  have x2 : ∀ a, K (a, true) (a, true) = K (a, false) (a, false) := by
    intro a
    have h := key (idc, (true, false)) (a, true) (a, false)
    cases a <;> simpa (config := {decide := true}) [sigma, sgn] using h
  refine ⟨K (false, false) (false, false), ?_⟩
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases hac : a = c
  · by_cases hbd : b = d
    · subst hac hbd
      cases a <;> cases b <;> simp [x1, x2]
    · simp [z2 a b c d hbd, hbd]
  · simp [z1 a b c d hac, hac]

/-- Clifford matrices with the same action differ by a scalar. -/
theorem eq_smul_of_acts {G G' : Matrix Pair Pair ℂ} (hG : CliffordMat G) (hG' : CliffordMat G')
    {f : Duo → Duo × Bool} (h : Acts G f) (h' : Acts G' f) : ∃ c : ℂ, G' = c • G := by
  obtain ⟨c, hc⟩ := scalar_of_commute (K := G' * Gᴴ) fun p => by
    calc G' * Gᴴ * pp p = G' * (Gᴴ * pp p * G) * Gᴴ := by
          simp only [Matrix.mul_assoc, mul_star hG, mul_one]
      _ = G' * (G'ᴴ * pp p * G') * Gᴴ := by rw [h p, h' p]
      _ = (G' * G'ᴴ) * pp p * (G' * Gᴴ) := by simp only [Matrix.mul_assoc]
      _ = pp p * (G' * Gᴴ) := by rw [mul_star hG', one_mul]
  refine ⟨c, ?_⟩
  calc G' = G' * Gᴴ * G := by rw [Matrix.mul_assoc, hG.1, mul_one]
    _ = c • G := by rw [hc, Matrix.smul_mul, one_mul]

/-- There is a finite family with exactly one representative of every two-qubit Clifford matrix
modulo phase. -/
theorem exists_uniform : ∃ (n : ℕ) (mat : Fin n → Matrix Pair Pair ℂ), Uniform mat := by
  classical
  let S := {f : Duo → Duo × Bool // ∃ G, CliffordMat G ∧ Acts G f}
  choose rep hrep hact using fun f : S => f.2
  let e := Fintype.equivFin S
  refine ⟨Fintype.card S, fun i => rep (e.symm i), fun i => hrep _, fun G hG => ?_⟩
  obtain ⟨f, hf⟩ := exists_acts hG
  refine ⟨e ⟨f, G, hG, hf⟩, ?_, ?_⟩
  · simp only [Equiv.symm_apply_apply]
    exact eq_smul_of_acts hG (hrep _) hf (hact _)
  · rintro j ⟨c, hc⟩
    have h1 := hf.smul (phase_of_smul hG (hc ▸ hrep (e.symm j)))
    rw [← hc] at h1
    exact (e.symm_apply_eq).mp (Subtype.ext ((hact _).unique h1))

end A43.Entropy
