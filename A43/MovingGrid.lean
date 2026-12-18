import A43.MovingCut

/-! # Moving cuts for arbitrary nearest-neighbor layers on the square grid -/

noncomputable section
namespace A43.Circuit

variable {n : ℕ} {P Q L H R : Finset (Site n)}

theorem layers_eq (ls : List (Layer n)) (ψ : Wave (Site n)) :
    layers (ls.map Layer.gates) ψ = evolve ls ψ := by
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih => exact ih (run l.gates ψ)

theorem grid_separated (h : ∀ u ∈ L, ∀ v, gridDist u v = 1 → v ∈ H)
    (ls : List (Layer n)) : Separated L H (ls.map Layer.gates) := by
  intro gs hg
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp hg
  refine ⟨l.matching, fun g hg => ⟨fun hu => h _ hu _ (l.adjacent g hg), fun hv => h _ hv _ ?_⟩⟩
  have := l.adjacent g hg
  unfold gridDist at *
  omega

/-- Only the changes of cut between layers contribute when the sites
of the separator all lie in the measured region. -/
theorem entropy_grid_separator (lh : L ⊆ H)
    (h : ∀ u ∈ L, ∀ v, gridDist u v = 1 → v ∈ H) (hp : P ⊆ L) (hq : Disjoint Q H)
    (ls : List (Layer n)) (x : Word (Site n))
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑((ls.length - 1) * (H \ L).card) := by
  rw [← layers_eq] at hw ⊢
  simpa only [Nat.zero_add, List.length_map] using entropy_separator lh hp hq
    (grid_separated h ls) (fun S _ _ => vacuum_split S) x hw

/-- A fixed final cut incurs at most one bit per internal boundary
site per layer, including the final return to the prescribed cut. -/
theorem entropy_moving_cut (hp : P ⊆ R) (hq : Disjoint Q R)
    (ls : List (Layer n)) (x : Word (Site n))
    (hw : 0 < weight (branch P Q (evolve ls vacuum) x)) :
    minEntropy (background (branch P Q (evolve ls vacuum) x)) ≤
      ↑(ls.length * (boundary R).card) := by
  have h : ∀ u ∈ R \ boundary R, ∀ v, gridDist u v = 1 → v ∈ R := by
    intro u hu v hv
    obtain ⟨hr,hb⟩ := Finset.mem_sdiff.mp hu
    by_contra hn
    exact hb (Finset.mem_filter.mpr ⟨hr, v, hn, hv⟩)
  rw [← layers_eq] at hw ⊢
  have hb : R \ (R \ boundary R) ⊆ boundary R := by
    intro v hv
    obtain ⟨hr,hd⟩ := Finset.mem_sdiff.mp hv
    exact of_not_not (fun hn => hd (Finset.mem_sdiff.mpr ⟨hr,hn⟩))
  have he := entropy_terminal (show R \ boundary R ⊆ R from Finset.sdiff_subset)
    (Finset.Subset.refl R) hp hq (grid_separated h ls) (fun S _ _ => vacuum_split S) x hw
  simp only [Nat.zero_add, List.length_map] at he
  exact he.trans (by exact_mod_cast Nat.mul_le_mul_left ls.length (Finset.card_le_card hb))

end A43.Circuit
