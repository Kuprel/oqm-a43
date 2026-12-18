import A43.Cut

/-!
# The reviewer's touched-qubit bound

Only the C wires incident to a gate of the prefix U_AB are needed.
An arbitrary suffix acting in C preserves the resulting rank bound.
-/
noncomputable section
namespace A43.Circuit

variable {V : Type} [DecidableEq V] [Fintype V]

/-- X in the notation of Liu et al., p. 3, when gs represents U_AB. -/
def touched (Q : Finset V) (gs : List (Gate V)) : Finset V := by
  classical
  exact Q.filter (fun v => ∃ g ∈ gs, g.touches v)

def Frozen (ψ : Wave V) (v : V) : Prop :=
  ∀ s, s v ≠ false → ψ s = 0

omit [Fintype V] in
theorem Frozen.run {ψ : Wave V} {v : V} (h : Frozen ψ v)
    (gs : List (Gate V)) (hv : ∀ g ∈ gs, ¬g.touches v) : Frozen (run gs ψ) v := by
  induction gs generalizing ψ with
  | nil => exact h
  | cons g gs ih =>
    have hg := hv g List.mem_cons_self
    have hu : v ≠ g.u := fun he => hg (Or.inl he)
    have hw : v ≠ g.v := fun he => hg (Or.inr he)
    apply ih (ψ := g.act ψ) _ (fun k hk => hv k (List.mem_cons_of_mem _ hk))
    intro s hs
    unfold Gate.act
    apply Finset.sum_eq_zero
    intro z _
    rw [h _ (by simp [put, hw, hu, hs]), mul_zero]

/-- In the prefix output, a C index outside X is still in its zero input state. -/
theorem frozen_outside (Q : Finset V) (gs : List (Gate V)) {v : V}
    (hv : v ∈ Q) (hx : v ∉ touched Q gs) : Frozen (run gs vacuum) v := by
  classical
  have h : Frozen (vacuum : Wave V) v := by
    intro s hs
    exact if_neg (fun he => hs (congrFun he v))
  exact h.run gs fun g hg ht => hx (Finset.mem_filter.mpr ⟨hv, g, hg, ht⟩)

/-- Expand on X only. All bits on Q outside X are known to be false. -/
theorem split_of_frozen {Q X : Finset V} {ψ : Wave V}
    (hf : ∀ v ∈ Q, v ∉ X → Frozen ψ v) : Split Q ψ X.card := by
  let valid (s : Word V) := ∀ v ∈ Q, v ∉ X → s v = false
  let read (s : Word V) : ↥X → Bool := fun v => s v
  let fill (i : ↥X → Bool) := pin X i (fun _ => false)
  classical
  refine ⟨↥X → Bool, inferInstance, by simp, fun i s =>
    if read s = i then (if valid s then 1 else 0) else 0,
    fun i t => ψ (paste Q (fill i) t), fun s t => ?_⟩
  rw [Fintype.sum_eq_single (read s) (fun i hi => by simp [Ne.symm hi])]
  by_cases hv : valid s
  · have he : paste Q (fill (read s)) t = paste Q s t := by
      funext v
      by_cases hq : v ∈ Q
      · by_cases hx : v ∈ X
        · simp [paste, hq, fill, pin, hx, read]
        · simp [paste, hq, fill, pin, hx, hv v hq hx]
      · simp [paste, hq]
    simp [hv, he]
  · have hbad := hv
    unfold valid at hbad
    push Not at hbad
    obtain ⟨v, hq, hx, hn⟩ := hbad
    have he := hf v hq hx (paste Q s t) (by simpa [paste, hq] using hn)
    simp [hv, he]

/-- The prefix can be any gate sequence. Only the suffix must act on Q
alone. Taking Q = C and prefix = U_AB gives the refinement in issue 143. -/
theorem entropy_touched {P Q : Finset V} (h : Disjoint P Q)
    (prefixGates suffixGates : List (Gate V))
    (hin : ∀ g ∈ suffixGates, g.u ∈ Q ∧ g.v ∈ Q)
    (x : Word V) (hw : 0 < weight (branch P Q (run suffixGates (run prefixGates vacuum)) x)) :
    minEntropy (background (branch P Q (run suffixGates (run prefixGates vacuum)) x)) ≤
      (touched Q prefixGates).card := by
  have hs := split_of_frozen (fun _ hv hx => frozen_outside Q prefixGates hv hx)
  have he : suffixGates.filter (Gate.crosses Q) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g hg
    obtain ⟨hu, hv⟩ := hin g hg
    simp [Gate.crosses, hu, hv]
  have ht := (hs.run suffixGates).compl
  rw [he, List.length_nil, mul_zero, add_zero] at ht
  exact entropy_le_of_rank _ hw _ (ht.branch_rank
    (fun _ hv => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hv)) disjoint_compl_right x)

end A43.Circuit
