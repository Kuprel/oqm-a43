import A43.Circuit

/-!
# Layers and postselection

A layer consists of disjoint nearest-neighbor gates. Each gate across a
geometric cut uses a different site of its internal vertex boundary.
Fixing an outcome on the other sites just selects rows and columns.
-/
noncomputable section
namespace A43.Circuit

variable {V : Type} [DecidableEq V]

def Gate.touches (g : Gate V) (w : V) : Prop := w = g.u ∨ w = g.v

def Gate.crosses (R : Finset V) (g : Gate V) : Bool :=
  decide ((g.u ∈ R ∧ g.v ∉ R) ∨ (g.u ∉ R ∧ g.v ∈ R))

def Gate.innerSite (R : Finset V) (g : Gate V) : V := if g.u ∈ R then g.u else g.v

theorem Gate.touches_innerSite (R : Finset V) (g : Gate V) : g.touches (g.innerSite R) := by
  unfold Gate.touches Gate.innerSite
  split <;> simp

def run (gs : List (Gate V)) (ψ : Wave V) : Wave V :=
  gs.foldl (fun φ g => g.act φ) ψ

variable [Fintype V] {R : Finset V} {ψ : Wave V} {q : ℕ}

theorem Split.one_gate (h : Split R ψ q) (g : Gate V) :
    Split R (g.act ψ) (if g.crosses R then q + 2 else q) := by
  by_cases hu : g.u ∈ R <;> by_cases hv : g.v ∈ R
  · simpa [Gate.crosses, hu, hv] using h.inside hu hv
  · simpa [Gate.crosses, hu, hv] using h.cross hu hv
  · have hc := h.compl.cross (g := g) (Finset.mem_compl.mpr hu) (by simpa using hv)
    simpa [Gate.crosses, hu, hv] using hc.compl
  · have hc := h.compl.inside (g := g) (Finset.mem_compl.mpr hu) (Finset.mem_compl.mpr hv)
    simpa [Gate.crosses, hu, hv] using hc.compl

theorem Split.run (h : Split R ψ q) (gs : List (Gate V)) :
    Split R (run gs ψ) (q + 2 * (gs.filter (Gate.crosses R)).length) := by
  induction gs generalizing ψ q with
  | nil => simpa [run] using h
  | cons g gs ih =>
    have hs := ih (h.one_gate g)
    change Split R (Circuit.run gs (g.act ψ)) _
    apply hs.mono
    cases hx : g.crosses R <;> simp [List.filter, hx]
    omega

/-- Each layer is an arbitrary matching of the grid. The order recorded
in the list is the order in which its gates are applied. -/
structure Layer (L : ℕ) where
  gates : List (Gate (Site L))
  adjacent : ∀ g ∈ gates, gridDist g.u g.v = 1
  matching : gates.Pairwise (fun g h => ∀ v, g.touches v → h.touches v → False)

variable {L : ℕ}

theorem Layer.crossings_le (l : Layer L) (S : Finset (Site L)) :
    (l.gates.filter (Gate.crosses S)).length ≤ (boundary S).card := by
  let hits := (l.gates.filter (Gate.crosses S)).map (Gate.innerSite S)
  have hn : hits.Nodup := by
    unfold hits List.Nodup
    rw [List.pairwise_map, List.pairwise_filter]
    apply l.matching.imp
    intro g h hdis _ _ he
    exact hdis _ (g.touches_innerSite S) (he.symm ▸ h.touches_innerSite S)
  have hsub : hits.toFinset ⊆ boundary S := by
    intro w hw
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
    obtain ⟨hmem, hcross⟩ := List.mem_filter.mp hg
    have hadj := l.adjacent g hmem
    apply Finset.mem_filter.mpr
    rcases of_decide_eq_true hcross with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [Gate.innerSite, if_pos hu]
      exact ⟨hu, g.v, hv, hadj⟩
    · rw [Gate.innerSite, if_neg hu]
      refine ⟨hv, g.u, hu, ?_⟩
      unfold gridDist at *
      omega
  simpa [List.toFinset_card_of_nodup hn, hits] using Finset.card_le_card hsub

/-- Execute layers in list order, starting at a specified wavefunction. -/
def evolve (ls : List (Layer L)) (φ : Wave (Site L)) : Wave (Site L) :=
  ls.foldl (fun ψ l => run l.gates ψ) φ

theorem Split.evolve {S : Finset (Site L)} {φ : Wave (Site L)}
    (h : Split S φ q) (ls : List (Layer L)) :
    Split S (evolve ls φ) (q + 2 * ls.length * (boundary S).card) := by
  induction ls generalizing φ q with
  | nil => simpa [evolve] using h
  | cons l ls ih =>
    apply (ih (h.run l.gates)).mono
    have hle := l.crossings_le S
    simp only [List.length_cons, Nat.mul_add, Nat.add_mul, Nat.mul_one]
    omega

/-- A full string `x` specifies the outcome on the measured sites only.
The remaining entries are overwritten by the row and column indices. -/
def pin (P : Finset V) (i : ↥P → Bool) (x : Word V) : Word V :=
  fun v => if h : v ∈ P then i ⟨v, h⟩ else x v

def branch (P Q : Finset V) (ψ : Wave V) (x : Word V) :
    Matrix (↥P → Bool) (↥Q → Bool) ℂ :=
  Matrix.of fun i j => ψ (pin P i (pin Q j x))

omit [Fintype V] in
/-- No normalization factor is used in the rank bound. It remains true for
every postselection, including ones of probability zero. -/
theorem Split.branch_rank {P Q : Finset V} (h : Split R ψ q)
    (hp : P ⊆ R) (hq : Disjoint Q R) (x : Word V) :
    (branch P Q ψ x).rank ≤ 2 ^ q := by
  obtain ⟨K, inst, hk, f, j, hf⟩ := h
  let F : Matrix (↥P → Bool) K ℂ := Matrix.of fun i k => f k (pin P i x)
  let G : Matrix K (↥Q → Bool) ℂ := Matrix.of fun k i => j k (pin Q i x)
  have he : branch P Q ψ x = F * G := by
    ext i l
    have hpaste : pin P i (pin Q l x) = paste R (pin P i x) (pin Q l x) := by
      funext v
      by_cases hv : v ∈ R
      · have hn : v ∉ Q := fun h' => Finset.disjoint_left.mp hq h' hv
        simp [pin, paste, hv, hn]
      · have hn : v ∉ P := fun h' => hv (hp h')
        simp [pin, paste, hv, hn]
    simp only [branch, F, G, Matrix.of_apply, Matrix.mul_apply, hpaste, hf]
  rw [he]
  exact (Matrix.rank_mul_le_left F G).trans (F.rank_le_card_width.trans hk)

/-- For every region S containing P and avoiding Q, the conditional entropy
on P after measuring the rest of the grid outside P and Q is at most twice
the depth times the internal boundary size of S. -/
theorem entropy_cut {P Q S : Finset (Site L)} (hp : P ⊆ S) (hq : Disjoint Q S)
    (ls : List (Layer L)) (x : Word (Site L))
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(2 * ls.length * (boundary S).card) := by
  have h := (vacuum_split S).evolve ls
  rw [zero_add] at h
  exact entropy_le_of_rank _ hw _ (h.branch_rank hp hq x)

/-- Reversing the cut gives an immediate bound in terms of the C boundary,
even for regions for which counting the sites in a thickened boundary is loose. -/
theorem entropy_other_boundary {P Q : Finset (Site L)} (h : Disjoint P Q)
    (ls : List (Layer L)) (x : Word (Site L))
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(2 * ls.length * (boundary Q).card) := by
  have hs := ((vacuum_split Q).evolve ls).compl
  rw [zero_add] at hs
  exact entropy_le_of_rank _ hw _ (hs.branch_rank
    (fun _ hv => Finset.mem_compl.mpr (Finset.disjoint_left.mp h hv)) disjoint_compl_right x)

end A43.Circuit
