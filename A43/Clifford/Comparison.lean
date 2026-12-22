import A43.Clifford.Geometry
import A43.Clifford.Product
import A43.Clifford.Scrooge

/-!
# One outcome: purities, the Scrooge score and the sweep

Fix a depth-`d` Clifford circuit on the strips and an outcome on `B` of
positive probability. Write the circuit as the lower cone `V`, the upper
cone `T` and the rest. The state after `V` and `T` is a product of a wave
`f` on the rows below `2m + d` and a wave `ω` on the rows above.

* The Scrooge score of a cut `E | F` of `A` is at most
  `4^{d^2} τ (pur_E ψ_V + pur_F ψ_V)`, where `ψ_V` is the projected state
  after `V` alone and `τ` is the purity of `ω` on either side of the cut.
* Every pure state of the projected ensemble, for this circuit or after
  redrawing the gates outside the light cone of `A ∪ B`, has purity at least
  `4^{-d^2} 2^{-Q} τ` on `E`.
* Sweeping the cut from left to right, a large min-entropy forces some
  internal cut where both purities of `ψ_V` are at most `2^{-P}`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Strip

open Matrix Circuit Clifford

variable {m d : ℕ}

/-- A circuit of depth `d` all of whose gates are two-qubit Clifford gates. -/
def Valid {L : ℕ} (d : ℕ) (ls : List (Layer L)) : Prop :=
  ls.length = d ∧ ∀ l ∈ ls, ∀ g ∈ l.gates, g.clifford

/-- Amplitudes after measuring `B` with outcome `x`: rows on `A`, columns on `C`. -/
def branchOf (ls : List (Layer (Comb.L m))) (x : ↥(B m) → Bool) :
    Matrix (↥(A m) → Bool) (↥(C m) → Bool) ℂ :=
  branch (A m) (C m) (evolve ls vacuum) (extend (B m) x)

/-- The lower cone alone, followed by the measurement of `B`. -/
def psiV (m d : ℕ) (ls : List (Layer (Comb.L m))) (x : ↥(B m) → Bool) : Wave (Point m) :=
  proj (B m) (extend (B m) x) (run (gatesV m d ls) vacuum)

/-- The lower cone acting on the rows below `2m + d`. -/
def fV (m d : ℕ) (ls : List (Layer (Comb.L m))) : Wave (Point m) :=
  run (gatesV m d ls) (zeroOn (Lo m d))

/-- The upper cone acting on the rows from `2m + d` on. -/
def omegaT (m d : ℕ) (ls : List (Layer (Comb.L m))) : Wave (Point m) :=
  run (gatesT m d ls) (zeroOn (Hi m d))

def Q (m d : ℕ) : ℕ := 2 * d * (2 * m + d)
def P (m d : ℕ) : ℕ := Q m d + 4 * d ^ 2 + 2

/-- The `j`-th of `R` vertical cuts. -/
def cut (m R j : ℕ) : ℕ := j * Comb.L m / R

/-- The part of `A` left of the `j`-th cut. -/
def Ecut (m R j : ℕ) : Finset ↥(A m) := Finset.univ.filter fun p => p.1.1.val < cut m R j

/-! ### Regions -/

theorem compl_AC (m : ℕ) : (A m ∪ C m)ᶜ = B m := by
  ext p
  simp only [A, B, C, Finset.mem_compl, Finset.mem_union, Finset.mem_filter,
    Finset.mem_univ, true_and]
  omega

theorem disjoint_AC (m : ℕ) : Disjoint (A m) (C m) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  omega

theorem disjoint_AB (m : ℕ) : Disjoint (A m) (B m) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  omega

theorem disjoint_BC (m : ℕ) : Disjoint (B m) (C m) := by
  rw [Finset.disjoint_left]
  intro p hp hq
  simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
  omega

theorem cover (m : ℕ) : A m ∪ B m ∪ C m = Finset.univ := by
  ext p
  simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    iff_true]
  omega

theorem not_mem_B_of_A {p : Point m} (h : p ∈ A m) : p ∉ B m :=
  Finset.disjoint_left.mp (disjoint_AB m) h

theorem not_mem_Lo_of_Hi {p : Point m} (h : p ∈ Hi m d) : p ∉ Lo m d :=
  Finset.mem_compl.mp h

theorem lift_Ecut (m R j : ℕ) : lift (Ecut m R j) = A m ∩ left m (cut m R j) := by
  ext p
  simp only [mem_lift, Ecut, left, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · rintro ⟨h, hp⟩
    exact ⟨h, hp⟩
  · rintro ⟨h, hp⟩
    exact ⟨h, hp⟩

theorem lift_Ecut_compl (m R j : ℕ) : lift (Ecut m R j)ᶜ = A m \ left m (cut m R j) := by
  rw [lift_compl, lift_Ecut]
  ext p
  simp only [Finset.mem_sdiff, Finset.mem_inter]
  tauto

theorem lift_univ (m : ℕ) : lift (Finset.univ : Finset ↥(A m)) = A m := by
  ext p
  simp only [mem_lift, Finset.mem_univ, exists_prop, and_true]

/-! ### Gates of a valid circuit -/

theorem clifford_of_mem {ls : List (Layer (Comb.L m))} (hls : Valid d ls)
    {p : ℕ × Gate (Point m) → Bool} {g : Gate (Point m)}
    (hg : g ∈ ((flat ls).filter p).map Prod.snd) : g.clifford := by
  obtain ⟨l, hl, hgl⟩ := mem_layers hg
  exact hls.2 l hl g hgl

theorem unitary_of_clifford {g : Gate (Point m)} (hg : g.clifford) :
    g.u ≠ g.v ∧ g.matᴴ * g.mat = 1 := ⟨hg.1, hg.2.1⟩

theorem clifford_flat {ls : List (Layer (Comb.L m))} (hls : Valid d ls) :
    ∀ g ∈ (flat ls).map Prod.snd, g.clifford := by
  intro g hg
  have hg' : g ∈ ((flat ls).filter fun _ => true).map Prod.snd := by
    simpa using hg
  exact clifford_of_mem hls hg'

theorem unitaryLayers_of_valid {ls : List (Layer (Comb.L m))} (hls : Valid d ls) :
    unitaryLayers ls := fun l hl g hg => (hls.2 l hl g hg).2.1

/-! ### The product structure after the two cones -/

theorem runV_vacuum (ls : List (Layer (Comb.L m))) :
    run (gatesV m d ls) vacuum = fV m d ls * zeroOn (Hi m d) := by
  have hv : ∀ g ∈ gatesV m d ls, g.u ∉ Hi m d ∧ g.v ∉ Hi m d := by
    intro g hg
    obtain ⟨hu, hv⟩ := V_sites hg
    exact ⟨fun h => Finset.mem_compl.mp h hu, fun h => Finset.mem_compl.mp h hv⟩
  rw [vacuum_eq_mul (Lo m d), mul_comm]
  change run (gatesV m d ls) (zeroOn (Hi m d) * zeroOn (Lo m d)) = _
  rw [run_mul (depends_zeroOn _) hv, mul_comm]
  rfl

theorem depends_fV (ls : List (Layer (Comb.L m))) : Depends (fV m d ls) (Lo m d) :=
  (depends_zeroOn _).run fun _ hg => V_sites hg

theorem depends_omegaT (ls : List (Layer (Comb.L m))) :
    Depends (omegaT m d ls) (Hi m d) :=
  (depends_zeroOn _).run fun _ hg => T_sites hg

theorem runT_mul (ls : List (Layer (Comb.L m))) :
    run (gatesT m d ls) (fV m d ls * zeroOn (Hi m d)) = fV m d ls * omegaT m d ls := by
  have ht : ∀ g ∈ gatesT m d ls, g.u ∉ Lo m d ∧ g.v ∉ Lo m d := by
    intro g hg
    obtain ⟨hu, hv⟩ := T_sites hg
    exact ⟨not_mem_Lo_of_Hi hu, not_mem_Lo_of_Hi hv⟩
  rw [run_mul (depends_fV ls) ht]
  rfl

theorem rest_avoid {ls : List (Layer (Comb.L m))} (hd : ls.length ≤ d) (X : Finset (Point m))
    (hX : Disjoint (A m) X) : ∀ g ∈ gatesRest m d ls, g.u ∉ X ∧ g.v ∉ X := by
  intro g hg
  obtain ⟨hu, hv⟩ := Rest_sites hd hg
  exact ⟨Finset.disjoint_left.mp hX hu, Finset.disjoint_left.mp hX hv⟩

theorem proj_evolve {ls : List (Layer (Comb.L m))} (hd : ls.length ≤ d) {X : Finset (Point m)}
    (hX : Disjoint (A m) X) (y : Word (Point m)) :
    proj X y (evolve ls vacuum) =
      run (gatesRest m d ls) (proj X y (fV m d ls) * omegaT m d ls) := by
  rw [evolve_split m d, runV_vacuum, runT_mul, proj_run (rest_avoid hd X hX), proj_mul]

theorem psiV_eq (ls : List (Layer (Comb.L m))) (x : ↥(B m) → Bool) :
    psiV m d ls x = proj (B m) (extend (B m) x) (fV m d ls) * zeroOn (Hi m d) := by
  rw [psiV, runV_vacuum, proj_mul]

theorem discrete_fV {ls : List (Layer (Comb.L m))} (hls : Valid d ls) :
    Discrete (fV m d ls) :=
  (discrete_zeroOn _).run fun _ hg => clifford_of_mem hls hg

theorem discrete_omegaT {ls : List (Layer (Comb.L m))} (hls : Valid d ls) :
    Discrete (omegaT m d ls) :=
  (discrete_zeroOn _).run fun _ hg => clifford_of_mem hls hg

theorem discrete_evolve {ls : List (Layer (Comb.L m))} (hls : Valid d ls) :
    Discrete (evolve ls (vacuum : Wave (Point m))) := by
  rw [evolve_eq_run]
  exact discrete_vacuum.run (clifford_flat hls)

theorem depends_projfV (ls : List (Layer (Comb.L m))) {X : Finset (Point m)}
    (hX : X ⊆ Lo m d) (y : Word (Point m)) : Depends (proj X y (fV m d ls)) (Lo m d) :=
  (depends_fV ls).proj hX y

/-! ### Purities and ranks -/

theorem pur_le_of_rank {W : Type} [Fintype W] [DecidableEq W] {φ ψ : Wave W}
    (hφ : Discrete φ) (hφ0 : φ ≠ 0) (hψ : Discrete ψ) (hψ0 : ψ ≠ 0) {X : Finset W} {k : ℕ}
    (h : (reshape X ψ).rank ≤ k * (reshape X φ).rank) : pur X φ ≤ k * pur X ψ := by
  have h1 := pur_mul_rank hφ hφ0 X
  have h2 := pur_mul_rank hψ hψ0 X
  have hr1 : (0 : ℝ) < (reshape X φ).rank := by
    rcases Nat.eq_zero_or_pos (reshape X φ).rank with h0 | h0
    · rw [h0] at h1
      simp at h1
    · exact_mod_cast h0
  have hr2 : (0 : ℝ) < (reshape X ψ).rank := by
    rcases Nat.eq_zero_or_pos (reshape X ψ).rank with h0 | h0
    · rw [h0] at h2
      simp at h2
    · exact_mod_cast h0
  have hp1 : pur X φ = ((reshape X φ).rank : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left h1
  have hp2 : pur X ψ = ((reshape X ψ).rank : ℝ)⁻¹ := eq_inv_of_mul_eq_one_left h2
  have hc : ((reshape X ψ).rank : ℝ) ≤ k * (reshape X φ).rank := by exact_mod_cast h
  rw [hp1, hp2, inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hr1 hr2]
  linarith

/-- The purities of the projected state factor through the lower cone. -/
theorem pur_factor {ls : List (Layer (Comb.L m))} (x : ↥(B m) → Bool)
    (hne : proj (B m) (extend (B m) x) (fV m d ls) * omegaT m d ls ≠ 0) (X : Finset (Point m)) :
    pur X (proj (B m) (extend (B m) x) (fV m d ls) * omegaT m d ls) =
      pur X (psiV m d ls x) * pur (X ∩ Hi m d) (omegaT m d ls) := by
  have hf := depends_projfV (d := d) ls (B_sub_Lo m d) (extend (B m) x)
  have hf0 := ne_zero_left hne
  have hω0 := ne_zero_right hne
  rw [psiV_eq, show Hi m d = (Lo m d)ᶜ from rfl,
    pur_mul hf (depends_omegaT ls) hf0 hω0,
    pur_mul hf (depends_zeroOn _) hf0 (zeroOn_ne_zero _), pur_zeroOn, mul_one]

/-- The upper cone has the same purity on the two sides of a vertical cut. -/
theorem tau_eq {ls : List (Layer (Comb.L m))} (hls : Valid d ls) (hω0 : omegaT m d ls ≠ 0)
    (c : ℕ) :
    pur ((A m ∩ left m c) ∩ Hi m d) (omegaT m d ls) =
      pur ((A m \ left m c) ∩ Hi m d) (omegaT m d ls) := by
  apply pur_split_eq (depends_omegaT ls) (discrete_omegaT hls) hω0
  · rw [Finset.disjoint_left]
    intro p hp hq
    simp only [Finset.mem_inter, Finset.mem_sdiff] at hp hq
    exact hq.1.2 hp.1.2
  · ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact h.2
    · intro h
      have hA : p ∈ A m := Hi_sub_A m d h
      by_cases hl : p ∈ left m c
      · exact Or.inl ⟨⟨hA, hl⟩, h⟩
      · exact Or.inr ⟨⟨hA, hl⟩, h⟩

theorem pur_Hi_omega {ls : List (Layer (Comb.L m))} (hls : Valid d ls)
    (hω0 : omegaT m d ls ≠ 0) : pur (Hi m d) (omegaT m d ls) = 1 := by
  rw [pur_split_eq (depends_omegaT ls) (discrete_omegaT hls) hω0 (Finset.disjoint_empty_right _)
    (Finset.union_empty _), pur_empty hω0]

/-! ### Weights -/

theorem weight_branchOf (ls : List (Layer (Comb.L m))) (x : ↥(B m) → Bool) :
    weight (branchOf ls x) = (norm2 (proj (B m) (extend (B m) x) (evolve ls vacuum))).re := by
  rw [branchOf, weight_branch (disjoint_AC m), compl_AC]

theorem proj_ne_zero_of_weight {ls : List (Layer (Comb.L m))} {x : ↥(B m) → Bool}
    (hw : 0 < weight (branchOf ls x)) :
    proj (B m) (extend (B m) x) (evolve ls vacuum) ≠ 0 := by
  intro h
  rw [weight_branchOf, h] at hw
  simp [norm2] at hw

/-- Redrawing the gates outside the light cone of `A ∪ B` keeps the
probability of every outcome on `B`. -/
theorem weight_resample {ls ls' : List (Layer (Comb.L m))} (hls : Valid d ls)
    (hls' : Valid d ls') (hr : Resample ls ls' (A m ∪ B m)) (x : ↥(B m) → Bool) :
    weight (branchOf ls' x) = weight (branchOf ls x) := by
  have hN : ∀ l : List (Layer (Comb.L m)), ∀ g ∈
      ((flat l).filter fun z => !inCone ls (A m ∪ B m) z).map Prod.snd,
      g.u ∉ B m ∧ g.v ∉ B m := by
    intro l g hg
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hg
    have hc : inCone ls (A m ∪ B m) z = false := by
      have := (List.mem_filter.mp hz).2
      simpa using this
    obtain ⟨hu, hv⟩ := noncone_sites hc
    exact ⟨fun h => Finset.disjoint_left.mp (disjoint_BC m) h hu,
      fun h => Finset.disjoint_left.mp (disjoint_BC m) h hv⟩
  rw [weight_branchOf, weight_branchOf, evolve_cone hr, evolve_cone (resample_refl ls _),
    proj_run (hN ls'), proj_run (hN ls),
    norm2_run (fun g hg => clifford_of_mem hls' hg),
    norm2_run (fun g hg => clifford_of_mem hls hg)]

/-! ### The comparison at one cut -/

theorem pow_P (m d : ℕ) :
    (2 : ℝ) ^ P m d = 4 * ((4 : ℝ) ^ (d ^ 2) * (4 : ℝ) ^ (d ^ 2)) * (2 : ℝ) ^ Q m d := by
  have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
  rw [P, h4, ← pow_mul, ← pow_add, ← pow_add, ← pow_add]
  ring_nf

theorem gap {R j : ℕ} {ls : List (Layer (Comb.L m))} (hls : Valid d ls)
    {x : ↥(B m) → Bool} (hw : 0 < weight (branchOf ls x))
    (hE : pur (lift (Ecut m R j)) (psiV m d ls x) ≤ ((2 : ℝ) ^ P m d)⁻¹)
    (hF : pur (lift (Ecut m R j)ᶜ) (psiV m d ls x) ≤ ((2 : ℝ) ^ P m d)⁻¹) :
    ∃ κ : ℝ, 0 < κ ∧
      (scrooge 4 (test (Ecut m R j)) (background (branchOf ls x))).im = 0 ∧
      0 ≤ (scrooge 4 (test (Ecut m R j)) (background (branchOf ls x))).re ∧
      2 * (scrooge 4 (test (Ecut m R j)) (background (branchOf ls x))).re ≤ κ ∧
      ∀ ls' : List (Layer (Comb.L m)), Valid d ls' → Resample ls ls' (A m ∪ B m) →
        (ensembleMoment 4 (test (Ecut m R j)) (branchOf ls' x)).im = 0 ∧
        κ ≤ (ensembleMoment 4 (test (Ecut m R j)) (branchOf ls' x)).re := by
  classical
  have hd : ls.length ≤ d := hls.1.le
  set y : Word (Point m) := extend (B m) x with hy
  set c := cut m R j with hc
  set ω := omegaT m d ls with hω
  -- the projected state factors through the two cones
  have hψ0 := proj_ne_zero_of_weight hw
  have hevo := proj_evolve (d := d) hd (disjoint_AB m) y
  have hz0 : proj (B m) y (fV m d ls) * ω ≠ 0 := by
    intro h
    apply hψ0
    rw [hevo, h, run_zero]
  have hω0 : ω ≠ 0 := ne_zero_right hz0
  have hDfω : Discrete (fV m d ls * ω) := by
    rw [hω, ← runT_mul, ← runV_vacuum]
    exact (discrete_vacuum.run fun g hg => clifford_of_mem hls hg).run
      fun g hg => clifford_of_mem hls hg
  have hDz : Discrete (proj (B m) y (fV m d ls) * ω) := by
    rw [← proj_mul]
    exact hDfω.proj _ _
  have hDψ : Discrete (proj (B m) y (evolve ls vacuum)) := (discrete_evolve hls).proj _ _
  -- the factor of the upper cone
  set τ := pur ((A m ∩ left m c) ∩ Hi m d) ω with hτ
  have hτ0 : 0 < τ := pur_pos hω0 _
  have hτF : pur ((A m \ left m c) ∩ Hi m d) ω = τ := (tau_eq hls hω0 c).symm
  -- the rest crosses the cut at most d^2 times
  have hcross : ∀ X : Finset (Point m), (∀ g : Gate (Point m), g.u ∈ A m → g.v ∈ A m →
      g.crosses X = g.crosses (left m c)) →
      ((gatesRest m d ls).filter (Gate.crosses X)).length ≤ d ^ 2 := by
    intro X hX
    have heq : (gatesRest m d ls).filter (Gate.crosses X) =
        (gatesRest m d ls).filter (Gate.crosses (left m c)) := by
      apply List.filter_congr
      intro g hg
      obtain ⟨hu, hv⟩ := Rest_sites hd hg
      exact hX g hu hv
    rw [heq]
    exact Rest_cross hd c
  have hcE := hcross (A m ∩ left m c) fun g hu hv => crosses_inter hu hv _
  have hcF := hcross (A m \ left m c) fun g hu hv => crosses_sdiff hu hv _
  -- upper bound on the purities of the actual state
  have hup : ∀ X : Finset (Point m), ((gatesRest m d ls).filter (Gate.crosses X)).length ≤ d ^ 2 →
      pur X (proj (B m) y (evolve ls vacuum)) ≤
        (4 : ℝ) ^ (d ^ 2) * pur X (proj (B m) y (fV m d ls) * ω) := by
    intro X hX
    have h1 := rank_run_ge X (gs := gatesRest m d ls)
      (fun g hg => unitary_of_clifford (clifford_of_mem hls hg)) (proj (B m) y (fV m d ls) * ω)
    rw [← hevo] at h1
    have h2 : (reshape X (proj (B m) y (fV m d ls) * ω)).rank ≤
        4 ^ (d ^ 2) * (reshape X (proj (B m) y (evolve ls vacuum))).rank :=
      h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hX))
    have h3 := pur_le_of_rank hDψ hψ0 hDz hz0 h2
    push_cast at h3
    exact h3
  -- the Scrooge score
  have hρpsd := background_psd (branchOf ls x)
  have hρtr := background_trace (branchOf ls x) hw
  have hρd : DiscreteM (background (branchOf ls x)) := by
    unfold background
    apply DiscreteM.smul_real
    unfold branchOf
    apply discreteM_gram (disjoint_AC m)
    rw [compl_AC]
    exact hDψ
  have hpurM : ∀ E : Finset ↥(A m),
      purM E (background (branchOf ls x)) = pur (lift E) (proj (B m) y (evolve ls vacuum)) := by
    intro E
    unfold background
    rw [purM_smul_real _ _ (inv_ne_zero hw.ne'), branchOf, purM_gram (disjoint_AC m), compl_AC]
  obtain ⟨hDim, hDnn, hDle⟩ := scrooge_test hρpsd hρtr hρd (Ecut m R j)
  set χD := scrooge 4 (test (Ecut m R j)) (background (branchOf ls x)) with hχD
  have hEz : pur (lift (Ecut m R j)) (proj (B m) y (fV m d ls) * ω) =
      pur (lift (Ecut m R j)) (psiV m d ls x) * τ := by
    rw [pur_factor x hz0, lift_Ecut]
  have hFz : pur (lift (Ecut m R j)ᶜ) (proj (B m) y (fV m d ls) * ω) =
      pur (lift (Ecut m R j)ᶜ) (psiV m d ls x) * τ := by
    rw [pur_factor x hz0, lift_Ecut_compl, hτF]
  have hDbound : χD.re ≤ 2 * (4 : ℝ) ^ (d ^ 2) * ((2 : ℝ) ^ P m d)⁻¹ * τ := by
    have h1 := hup (lift (Ecut m R j)) (by rw [lift_Ecut]; exact hcE)
    have h2 := hup (lift (Ecut m R j)ᶜ) (by rw [lift_Ecut_compl]; exact hcF)
    rw [hEz] at h1
    rw [hFz] at h2
    rw [hpurM, hpurM] at hDle
    have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ (d ^ 2) := by positivity
    calc χD.re ≤ _ := hDle
      _ ≤ (4 : ℝ) ^ (d ^ 2) * (pur (lift (Ecut m R j)) (psiV m d ls x) * τ) +
          (4 : ℝ) ^ (d ^ 2) * (pur (lift (Ecut m R j)ᶜ) (psiV m d ls x) * τ) := add_le_add h1 h2
      _ ≤ (4 : ℝ) ^ (d ^ 2) * (((2 : ℝ) ^ P m d)⁻¹ * τ) +
          (4 : ℝ) ^ (d ^ 2) * (((2 : ℝ) ^ P m d)⁻¹ * τ) := by
        gcongr
      _ = _ := by ring
  -- the common lower bound for every state of the ensemble
  refine ⟨((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ, by positivity, hDim, hDnn, ?_, ?_⟩
  · calc 2 * χD.re ≤ 2 * (2 * (4 : ℝ) ^ (d ^ 2) * ((2 : ℝ) ^ P m d)⁻¹ * τ) := by linarith
      _ = ((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ := by
        rw [pow_P]
        have h4 : (4 : ℝ) ^ (d ^ 2) ≠ 0 := by positivity
        have h2 : (2 : ℝ) ^ Q m d ≠ 0 := by positivity
        field_simp
        ring
  intro ls' hls' hr
  have hd' : ls'.length ≤ d := hls'.1.le
  have hT' : gatesT m d ls' = gatesT m d ls := resample_T hd hr
  have hRest' : gatesRest m d ls' = gatesRest m d ls := resample_Rest hd hr
  have hw' : 0 < weight (branchOf ls' x) := by
    rw [weight_resample hls hls' hr]
    exact hw
  have hω' : omegaT m d ls' = ω := by
    rw [hω]
    unfold omegaT
    rw [hT']
  -- one column of positive probability
  have hcol : ∀ jC : ↥(C m) → Bool, 0 < Born.prob (branchOf ls' x) jC →
      (moment 4 (test (Ecut m R j)) (background (Born.column (branchOf ls' x) jC))).im = 0 ∧
      ((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ ≤
        (moment 4 (test (Ecut m R j)) (background (Born.column (branchOf ls' x) jC))).re := by
    intro jC hp
    set yj := pin (C m) jC y with hyj
    have hwc : 0 < weight (Born.column (branchOf ls' x) jC) := by
      have := hp
      unfold Born.prob at this
      exact (div_pos_iff_of_pos_right hw').mp this
    have hAe : (A m ∪ ∅)ᶜ = (A m)ᶜ := by rw [Finset.union_empty]
    set φj := proj (A m)ᶜ yj (evolve ls' vacuum) with hφj
    have hwφ : 0 < (norm2 φj).re := by
      have h := hwc
      rw [branchOf, weight_column, weight_branch (Finset.disjoint_empty_right _), hAe] at h
      exact h
    have hφ0 : φj ≠ 0 := by
      intro h
      rw [h] at hwφ
      simp [norm2] at hwφ
    have hDφ : Discrete φj := (discrete_evolve hls').proj _ _
    have hevo' : φj = run (gatesRest m d ls) (proj (A m)ᶜ yj (fV m d ls') * ω) := by
      rw [hφj, proj_evolve (d := d) hd' disjoint_compl_right yj, hRest', hω']
    set h := proj (A m)ᶜ yj (fV m d ls') with hh
    have hz'0 : h * ω ≠ 0 := by
      intro hz
      apply hφ0
      rw [hevo', hz, run_zero]
    have hh0 : h ≠ 0 := ne_zero_left hz'0
    have hDh : Discrete h := (discrete_fV hls').proj _ _
    have hDz' : Discrete (h * ω) := by
      have h1 : Discrete (fV m d ls' * omegaT m d ls') := by
        rw [← runT_mul, ← runV_vacuum]
        exact (discrete_vacuum.run fun g hg => clifford_of_mem hls' hg).run
          fun g hg => clifford_of_mem hls' hg
      rw [hω'] at h1
      rw [hh, ← proj_mul]
      exact h1.proj _ _
    set X := lift (Ecut m R j) with hX
    -- the rest costs at most 4^{d^2}
    have hlow1 : pur X (h * ω) ≤ (4 : ℝ) ^ (d ^ 2) * pur X φj := by
      have h1 := rank_run_le X (gatesRest m d ls) (h * ω)
      rw [← hevo'] at h1
      have h2 : (reshape X φj).rank ≤ 4 ^ (d ^ 2) * (reshape X (h * ω)).rank :=
        h1.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num)
          (by rw [hX, lift_Ecut]; exact hcE)))
      have h3 := pur_le_of_rank hDz' hz'0 hDφ hφ0 h2
      push_cast at h3
      exact h3
    -- the product over the rows below and above 2m + d
    have hdh : Depends h (Lo m d) := depends_projfV ls' (compl_A_sub_Lo m d) yj
    have hprod : pur X (h * ω) = pur (X ∩ Lo m d) h * τ := by
      rw [show τ = pur (X ∩ (Lo m d)ᶜ) ω by rw [hX, lift_Ecut]; rfl]
      exact pur_mul hdh (depends_omegaT ls) hh0 hω0 X
    -- the frozen bits of B and C enlarge the region to a half plane
    have hfrozen : pur (X ∩ Lo m d) h = pur (left m c ∩ Lo m d) h := by
      have hfz : Frozen h (left m c ∩ (A m)ᶜ) yj :=
        (frozen_proj _ _ _).mono Finset.inter_subset_right
      have hdis : Disjoint (X ∩ Lo m d) (left m c ∩ (A m)ᶜ) := by
        rw [Finset.disjoint_left]
        intro p hp hq
        rw [hX, lift_Ecut] at hp
        exact (Finset.mem_compl.mp (Finset.mem_inter.mp hq).2) (Finset.mem_inter.mp
          (Finset.mem_inter.mp hp).1).1
      rw [← pur_frozen hDh hh0 hfz hdis]
      congr 1
      ext p
      rw [hX, lift_Ecut]
      simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_compl]
      constructor
      · rintro (⟨⟨_, hl⟩, hlo⟩ | ⟨hl, hA⟩)
        · exact ⟨hl, hlo⟩
        · exact ⟨hl, compl_A_sub_Lo m d (Finset.mem_compl.mpr hA)⟩
      · rintro ⟨hl, hlo⟩
        by_cases hA : p ∈ A m
        · exact Or.inl ⟨⟨hA, hl⟩, hlo⟩
        · exact Or.inr ⟨hl, hA⟩
    -- the lower cone costs at most 2^Q
    have hQ : ((2 : ℝ) ^ Q m d)⁻¹ ≤ pur (left m c ∩ Lo m d) h := by
      have hV : ((gatesV m d ls').filter (Gate.crosses (left m c ∩ Lo m d))).length ≤
          d * (2 * m + d) := by
        have heq : (gatesV m d ls').filter (Gate.crosses (left m c ∩ Lo m d)) =
            (gatesV m d ls').filter (Gate.crosses (left m c)) := by
          apply List.filter_congr
          intro g hg
          obtain ⟨hu, hv⟩ := V_sites hg
          rw [Finset.inter_comm]
          exact crosses_inter hu hv _
        rw [heq]
        exact V_cross hd' c
      have h1 := rank_proj_le (left m c ∩ Lo m d) (A m)ᶜ yj (fV m d ls')
      have h2 := rank_run_le (left m c ∩ Lo m d) (gatesV m d ls') (zeroOn (Lo m d))
      rw [rank_reshape_zeroOn, mul_one] at h2
      have h3 : (reshape (left m c ∩ Lo m d) h).rank ≤ 4 ^ (d * (2 * m + d)) :=
        h1.trans (h2.trans (Nat.pow_le_pow_right (by norm_num) hV))
      have h4 := pur_mul_rank hDh hh0 (left m c ∩ Lo m d)
      have hr0 : (0 : ℝ) < (reshape (left m c ∩ Lo m d) h).rank := by
        rcases Nat.eq_zero_or_pos (reshape (left m c ∩ Lo m d) h).rank with h0 | h0
        · rw [h0] at h4
          simp at h4
        · exact_mod_cast h0
      have h5 : pur (left m c ∩ Lo m d) h = ((reshape (left m c ∩ Lo m d) h).rank : ℝ)⁻¹ :=
        eq_inv_of_mul_eq_one_left h4
      have h6 : ((reshape (left m c ∩ Lo m d) h).rank : ℝ) ≤ (2 : ℝ) ^ Q m d := by
        have : ((reshape (left m c ∩ Lo m d) h).rank : ℝ) ≤ ((4 ^ (d * (2 * m + d)) : ℕ) : ℝ) := by
          exact_mod_cast h3
        calc _ ≤ ((4 ^ (d * (2 * m + d)) : ℕ) : ℝ) := this
          _ = (2 : ℝ) ^ Q m d := by
            push_cast
            rw [Q, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul]
            ring_nf
      rw [h5]
      exact inv_anti₀ hr0 h6
    -- the moment of this column
    have hgram := column_gram (A m) (C m) (evolve ls' vacuum) y jC
    have hDσ : DiscreteM (background (Born.column (branchOf ls' x) jC)) := by
      unfold background
      apply DiscreteM.smul_real
      rw [branchOf, hgram]
      apply discreteM_gram (Finset.disjoint_empty_right _)
      rw [hAe]
      exact hDφ
    have htr := background_trace _ hwc
    have hmom := moment_test_eq hDσ htr (Ecut m R j)
    have hpσ : purM (Ecut m R j) (background (Born.column (branchOf ls' x) jC)) = pur X φj := by
      unfold background
      rw [purM_smul_real _ _ (inv_ne_zero hwc.ne'), branchOf, hgram,
        purM_gram (Finset.disjoint_empty_right _), hAe]
    rw [hmom, hpσ]
    refine ⟨Complex.ofReal_im _, ?_⟩
    rw [Complex.ofReal_re]
    have h4 : (0 : ℝ) < (4 : ℝ) ^ (d ^ 2) := by positivity
    calc ((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ
        ≤ ((4 : ℝ) ^ (d ^ 2))⁻¹ * (pur (left m c ∩ Lo m d) h * τ) := by
          rw [mul_assoc]
          gcongr
      _ = ((4 : ℝ) ^ (d ^ 2))⁻¹ * pur X (h * ω) := by rw [hprod, hfrozen]
      _ ≤ ((4 : ℝ) ^ (d ^ 2))⁻¹ * ((4 : ℝ) ^ (d ^ 2) * pur X φj) := by gcongr
      _ = pur X φj := by field_simp
  -- average over the columns
  have hprob := Born.prob_sum (branchOf ls' x) hw'
  unfold ensembleMoment
  constructor
  · rw [Complex.im_sum]
    apply Finset.sum_eq_zero
    intro jC _
    rcases (Born.prob_nonneg (branchOf ls' x) jC).eq_or_lt with h0 | h0
    · rw [← h0]
      simp
    · rw [Complex.mul_im, (hcol jC h0).1]
      simp
  · rw [Complex.re_sum]
    calc ((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ
        = ∑ jC, Born.prob (branchOf ls' x) jC *
            (((4 : ℝ) ^ (d ^ 2))⁻¹ * ((2 : ℝ) ^ Q m d)⁻¹ * τ) := by
          rw [← Finset.sum_mul, hprob, one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro jC _
        rcases (Born.prob_nonneg (branchOf ls' x) jC).eq_or_lt with h0 | h0
        · rw [← h0]
          simp
        · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
          exact mul_le_mul_of_nonneg_left (hcol jC h0).2 h0.le

/-! ### The sweep -/

theorem entropy_le {ls : List (Layer (Comb.L m))} (hls : Valid d ls) {x : ↥(B m) → Bool}
    (hw : 0 < weight (branchOf ls x)) :
    minEntropy (background (branchOf ls x)) ≤ -Real.logb 2 (pur (A m) (psiV m d ls x)) := by
  have hd : ls.length ≤ d := hls.1.le
  set y : Word (Point m) := extend (B m) x with hy
  have hψ0 := proj_ne_zero_of_weight hw
  have hevo := proj_evolve (d := d) hd (disjoint_AB m) y
  set z := proj (B m) y (fV m d ls) * omegaT m d ls with hz
  have hz0 : z ≠ 0 := by
    intro h
    apply hψ0
    rw [hevo, h, run_zero]
  have hω0 : omegaT m d ls ≠ 0 := ne_zero_right hz0
  have hDz : Discrete z := by
    rw [hz, ← proj_mul, ← runT_mul, ← runV_vacuum]
    exact ((discrete_vacuum.run fun g hg => clifford_of_mem hls hg).run
      fun g hg => clifford_of_mem hls hg).proj _ _
  have h2 : (branchOf ls x).rank ≤ (reshape (A m) (proj (B m) y (evolve ls vacuum))).rank := by
    have := rank_branch_le (disjoint_AC m) (evolve ls vacuum) y
    rwa [compl_AC] at this
  have h3 : (reshape (A m) (proj (B m) y (evolve ls vacuum))).rank ≤ (reshape (A m) z).rank := by
    rw [hevo]
    have h := rank_run_le (A m) (gatesRest m d ls) z
    have h0 : (gatesRest m d ls).filter (Gate.crosses (A m)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro g hg
      obtain ⟨hu, hv⟩ := Rest_sites hd hg
      simp [not_crosses hu hv]
    rw [h0] at h
    simpa using h
  have h4 := pur_mul_rank hDz hz0 (A m)
  have h5 : pur (A m) z = pur (A m) (psiV m d ls x) := by
    rw [hz, pur_factor x hz0, Finset.inter_eq_right.mpr (Hi_sub_A m d), pur_Hi_omega hls hω0,
      mul_one]
  rw [h5] at h4
  have hpos : 0 < pur (A m) (psiV m d ls x) := by
    rw [← h5]
    exact pur_pos hz0 _
  have h6 := entropy_le_log_of_rank (branchOf ls x) hw _ (h2.trans h3)
  have h7 : ((reshape (A m) z).rank : ℝ) = (pur (A m) (psiV m d ls x))⁻¹ :=
    eq_inv_of_mul_eq_one_right h4
  rw [h7, Real.logb_inv] at h6
  exact h6

/-- A sequence starting at one, losing at most a factor `2^w` per step, whose
products with a sequence ending at one stay below `2^{-(2P+w)}`, has an
internal index where both are at most `2^{-P}`. -/
theorem sweep_real (π σ : ℕ → ℝ) {R P w : ℕ} {Pm : ℝ} (hP : 1 ≤ P) (hπ0 : π 0 = 1)
    (hσR : σ R = 1) (hπpos : ∀ j, 0 < π j)
    (hstep : ∀ j < R, ((2 : ℝ) ^ w)⁻¹ * π j ≤ π (j + 1))
    (hsub : ∀ j ≤ R, π j * σ j ≤ Pm) (hPm : Pm ≤ ((2 : ℝ) ^ (2 * P + w))⁻¹) :
    ∃ j, 1 ≤ j ∧ j < R ∧ π j ≤ ((2 : ℝ) ^ P)⁻¹ ∧ σ j ≤ ((2 : ℝ) ^ P)⁻¹ := by
  classical
  set t : ℝ := ((2 : ℝ) ^ P)⁻¹ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by omega))
  have hsq : ((2 : ℝ) ^ (2 * P + w))⁻¹ = ((2 : ℝ) ^ w)⁻¹ * t * t := by
    rw [ht, show 2 * P + w = w + P + P by ring, pow_add, pow_add, mul_inv, mul_inv]
  have hex : ∃ j, j ≤ R ∧ π j ≤ t := by
    refine ⟨R, le_rfl, ?_⟩
    have h := hsub R le_rfl
    rw [hσR, mul_one] at h
    have hle : ((2 : ℝ) ^ (2 * P + w))⁻¹ ≤ t := by
      rw [hsq]
      have hw1 : ((2 : ℝ) ^ w)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))
      have hw0 : (0 : ℝ) ≤ ((2 : ℝ) ^ w)⁻¹ := by positivity
      have h1 : ((2 : ℝ) ^ w)⁻¹ * t ≤ 1 := by
        calc ((2 : ℝ) ^ w)⁻¹ * t ≤ 1 * 1 := mul_le_mul hw1 ht1.le ht0.le zero_le_one
          _ = 1 := one_mul 1
      calc ((2 : ℝ) ^ w)⁻¹ * t * t ≤ 1 * t := mul_le_mul_of_nonneg_right h1 ht0.le
        _ = t := one_mul t
    linarith
  set j := Nat.find hex with hj
  have hjs : j ≤ R ∧ π j ≤ t := Nat.find_spec hex
  have hj0 : j ≠ 0 := by
    intro h0
    have h := hjs.2
    rw [h0, hπ0] at h
    linarith
  have hprev : t < π (j - 1) := by
    by_contra hc
    push_neg at hc
    exact Nat.find_min hex (show j - 1 < j by omega) ⟨by omega, hc⟩
  have hstepj := hstep (j - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at hstepj
  have hπj : ((2 : ℝ) ^ w)⁻¹ * t < π j :=
    lt_of_lt_of_le (mul_lt_mul_of_pos_left hprev (by positivity)) hstepj
  have hσj : σ j ≤ t := by
    by_contra hc
    push_neg at hc
    have h1 : ((2 : ℝ) ^ w)⁻¹ * t * t < π j * σ j :=
      mul_lt_mul'' hπj hc (by positivity) ht0.le
    have h2 := hsub j hjs.1
    rw [← hsq] at h1
    linarith
  have hjR : j < R := by
    rcases lt_or_eq_of_le hjs.1 with h | h
    · exact h
    · exfalso
      rw [h, hσR] at hσj
      linarith
  exact ⟨j, by omega, hjR, hjs.2, hσj⟩

theorem Ecut_zero (m R : ℕ) : Ecut m R 0 = ∅ := by
  ext p
  simp [Ecut, cut]

theorem Ecut_last {m R : ℕ} (hR : 1 ≤ R) : Ecut m R R = Finset.univ := by
  have h : cut m R R = Comb.L m := by
    unfold cut
    rw [mul_comm, Nat.mul_div_cancel _ (by omega)]
  ext p
  simp only [Ecut, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, h]
  exact p.1.1.isLt

theorem cut_mono (m R j : ℕ) : cut m R j ≤ cut m R (j + 1) :=
  Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ j))

theorem cut_step (m R j : ℕ) : cut m R (j + 1) ≤ cut m R j + (Comb.L m / R + 1) := by
  unfold cut
  rw [Nat.succ_mul]
  rcases Nat.eq_zero_or_pos R with hR | hR
  · subst hR
    simp
  · rw [Nat.add_div hR]
    split_ifs <;> omega

/-- A block between two consecutive cuts has at most `d (L/R + 1)` sites
below row `2m + d`. -/
theorem block_card (m d R j : ℕ) :
    ((lift (Ecut m R (j + 1)) \ lift (Ecut m R j)) \ Hi m d).card ≤ d * (Comb.L m / R + 1) := by
  have hstep := cut_step m R j
  have hmono := cut_mono m R j
  calc _ ≤ (Finset.Ico (cut m R j) (cut m R (j + 1)) ×ˢ Finset.range d).card := by
        apply Finset.card_le_card_of_injOn (fun p : Point m => (p.1.val, p.2.val - 2 * m))
        · intro p hp
          rw [Finset.mem_coe, lift_Ecut, lift_Ecut] at hp
          simp only [Finset.mem_sdiff, Finset.mem_inter, A, left,
            Hi, Lo, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hp
          simp only [Finset.mem_coe, Finset.mem_product, Finset.mem_Ico, Finset.mem_range]
          omega
        · intro p hp q hq hpq
          rw [Finset.mem_coe, lift_Ecut, lift_Ecut] at hp hq
          simp only [Finset.mem_sdiff, Finset.mem_inter, A, left,
            Hi, Lo, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
          simp only [Prod.mk.injEq] at hpq
          ext <;> omega
    _ = (cut m R (j + 1) - cut m R j) * d := by simp
    _ ≤ (Comb.L m / R + 1) * d := Nat.mul_le_mul_right _ (by omega)
    _ = _ := mul_comm _ _

theorem frozen_psiV (ls : List (Layer (Comb.L m))) (x : ↥(B m) → Bool) :
    Frozen (psiV m d ls x) (Hi m d) (fun _ => false) := by
  intro s hs
  rw [psiV_eq, Pi.mul_apply, frozen_zeroOn _ s hs, mul_zero]

theorem sweep {R : ℕ} (hR : 1 ≤ R) {ls : List (Layer (Comb.L m))} (hls : Valid d ls)
    {x : ↥(B m) → Bool} (hw : 0 < weight (branchOf ls x)) {c : ℝ}
    (hent : c * (Comb.L m : ℝ) ≤ minEntropy (background (branchOf ls x)))
    (hbig : ((2 * P m d + d * (Comb.L m / R + 1) : ℕ) : ℝ) ≤ c * Comb.L m) :
    ∃ j, 1 ≤ j ∧ j < R ∧ pur (lift (Ecut m R j)) (psiV m d ls x) ≤ ((2 : ℝ) ^ P m d)⁻¹ ∧
      pur (lift (Ecut m R j)ᶜ) (psiV m d ls x) ≤ ((2 : ℝ) ^ P m d)⁻¹ := by
  have hd : ls.length ≤ d := hls.1.le
  set y : Word (Point m) := extend (B m) x with hy
  have hψ0 := proj_ne_zero_of_weight hw
  have hevo := proj_evolve (d := d) hd (disjoint_AB m) y
  have hz0 : proj (B m) y (fV m d ls) * omegaT m d ls ≠ 0 := by
    intro h
    apply hψ0
    rw [hevo, h, run_zero]
  have hV0 : psiV m d ls x ≠ 0 := by
    rw [psiV_eq]
    exact mul_ne_zero_of_depends (depends_projfV ls (B_sub_Lo m d) y) (depends_zeroOn _)
      (ne_zero_left hz0) (zeroOn_ne_zero _)
  have hDV : Discrete (psiV m d ls x) :=
    (discrete_vacuum.run fun g hg => clifford_of_mem hls hg).proj _ _
  set w := d * (Comb.L m / R + 1) with hwdef
  apply sweep_real (fun j => pur (lift (Ecut m R j)) (psiV m d ls x))
    (fun j => pur (lift (Ecut m R j)ᶜ) (psiV m d ls x)) (Pm := pur (A m) (psiV m d ls x)) (w := w)
  · unfold P
    omega
  · simp only [Ecut_zero, lift_empty]
    exact pur_empty hV0
  · simp only [Ecut_last hR, Finset.compl_univ, lift_empty]
    exact pur_empty hV0
  · exact fun j => pur_pos hV0 _
  · intro j _
    have hsub : lift (Ecut m R j) ⊆ lift (Ecut m R (j + 1)) := by
      rw [lift_Ecut, lift_Ecut]
      intro p hp
      simp only [Finset.mem_inter, left, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨hp.1, lt_of_lt_of_le hp.2 (cut_mono m R j)⟩
    have h := pur_add hDV hV0 (frozen_psiV ls x)
      (Finset.disjoint_sdiff : Disjoint (lift (Ecut m R j))
        (lift (Ecut m R (j + 1)) \ lift (Ecut m R j)))
    rw [Finset.union_sdiff_of_subset hsub] at h
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ (pur_nonneg _ _)
    exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (block_card m d R j))
  · intro j _
    have h := pur_union hDV hV0 (disjoint_lift_compl (Ecut m R j))
    rw [← lift_union, Finset.union_compl, lift_univ] at h
    exact h
  · have h1 := entropy_le hls hw
    have h2 : (((2 * P m d + w : ℕ)) : ℝ) ≤ -Real.logb 2 (pur (A m) (psiV m d ls x)) :=
      hbig.trans (hent.trans h1)
    have hpos := pur_pos hV0 (A m)
    have h3 : Real.logb 2 (pur (A m) (psiV m d ls x)) ≤ -((2 * P m d + w : ℕ) : ℝ) := by
      linarith
    rw [Real.logb_le_iff_le_rpow (by norm_num) hpos, Real.rpow_neg (by norm_num),
      Real.rpow_natCast] at h3
    exact h3

end A43.Strip
