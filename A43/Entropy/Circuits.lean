import A43.Entropy.Total
import A43.Entropy.Link

/-!
# Random Clifford circuits on a grid

A pattern fixes the edges of every layer. Every gate is a fixed two-qubit unitary
matrix followed by an independent uniform Clifford gate. The state of the circuit is the
one of `Random` with the layers numbered backwards.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

/-- The arrangement of the gates in the `d` layers of a circuit on the `L × L` grid:
layer `s < d` is applied at step `s`. Every layer is a matching, and every edge of
the grid carries a gate in any four consecutive layers. -/
structure Pattern (L d : ℕ) where
  layer : ℕ → List (Site L × Site L)
  mem : ∀ s, ∀ e ∈ layer s, e ∈ edges L
  apart : ∀ s, Apart (layer s)
  cover : ∀ s, s + 4 ≤ d → ∀ e ∈ edges L, ∃ r, s ≤ r ∧ r < s + 4 ∧ e ∈ layer r

theorem gridDist_edge {L : ℕ} {e : Site L × Site L} (h : e ∈ edges L) : gridDist e.1 e.2 = 1 := by
  have h1 := mem_edges.mp h
  unfold gridDist
  omega

variable {L d : ℕ} {ι : Type} [Fintype ι]

/-- A layer of the circuit in which the gate on edge `e` has the matrix `G e`. -/
def gates {l : List (Site L × Site L)} (h1 : ∀ e ∈ l, e ∈ edges L) (h2 : Apart l)
    (G : Site L × Site L → Matrix Pair Pair ℂ) : Layer L where
  gates := l.map fun e => fixed e (G e)
  adjacent := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    exact gridDist_edge (h1 e he)
  matching := by
    rw [List.pairwise_map]
    refine h2.imp fun {e f} hef v hv hw => ?_
    obtain ⟨a1, a2, a3, a4⟩ := hef
    rcases hv with rfl | rfl <;> rcases hw with h | h
    exacts [a1 h, a2 h, a3 h, a4 h]

/-- The circuit in which the gate of layer `s` on edge `e` has the matrix `G (s, e)`. -/
def Pattern.circuit (P : Pattern L d) (G : Op L d → Matrix Pair Pair ℂ) : List (Layer L) :=
  List.ofFn fun s : Fin d => gates (P.mem s) (P.apart s) fun e => G (s, e)

theorem Pattern.valid (P : Pattern L d) {G : Op L d → Matrix Pair Pair ℂ}
    (hG : ∀ o, CliffordMat (G o)) : Strip.Valid d (P.circuit G) := by
  refine ⟨List.length_ofFn, fun l hl g hg => ?_⟩
  obtain ⟨s, rfl⟩ := (List.mem_ofFn' _ _).mp hl
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hg
  exact ⟨edges_ne (P.mem s e he), hG _⟩

/-- The layers numbered backwards from the output. -/
def Pattern.back (P : Pattern L d) (s : ℕ) : List (Site L × Site L) := (P.layer (d - 1 - s)).reverse

theorem Pattern.sched (P : Pattern L d) : Sched P.back d where
  mem s e he := P.mem _ e (List.mem_reverse.mp he)
  apart s := by
    unfold Pattern.back Apart
    rw [List.pairwise_reverse]
    exact (P.apart _).imp fun h => ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩
  cover t ht e he := by
    obtain ⟨r, h1, h2, h3⟩ := P.cover (d - 4 - t) (by omega) e he
    refine ⟨d - 1 - r, by omega, by omega, List.mem_reverse.mpr ?_⟩
    rwa [show d - 1 - (d - 1 - r) = r by omega]

/-- Renumbering the layers. -/
def flip : Op L d ≃ Op L d := Fin.revPerm.prodCongr (Equiv.refl _)

theorem Pattern.evolve_eq (P : Pattern L d) (hd : 0 < d) (mat : ι → Matrix Pair Pair ℂ)
    (U : Op L d → Matrix Pair Pair ℂ) (ω : Op L d → ι) (φ : Wave (Site L)) :
    evolve (P.circuit fun o => mat (ω o) * U o) φ =
      final mat P.back hd (U ∘ flip) φ (ω ∘ flip) := by
  have h1 : (tagged P.back d).reverse =
      (List.finRange d).flatMap fun s => (P.layer s.val).map fun e => (d - 1 - s.val, e) := by
    have h2 : (List.range d).reverse = (List.finRange d).map fun s => d - 1 - s.val := by
      refine List.ext_getElem (by simp) fun i h1 h2 => ?_
      simp
    rw [tagged, List.reverse_flatMap, h2, List.flatMap_map]
    refine List.flatMap_congr fun s _ => ?_
    simp only [Function.comp, Pattern.back, ← List.map_reverse, List.reverse_reverse]
    rw [show d - 1 - (d - 1 - s.val) = s.val by have := s.isLt; omega]
  rw [final, ← List.map_reverse, h1, go, List.foldl_map, List.foldl_flatMap, evolve,
    Pattern.circuit, List.ofFn_eq_map, List.foldl_map]
  refine List.foldl_ext _ _ _ fun ψ s _ => ?_
  rw [run, gates, List.foldl_map, List.foldl_map]
  refine List.foldl_ext _ _ _ fun χ e _ => ?_
  have h3 : flip (toOp hd (d - 1 - s.val, e)) = (s, e) := by
    refine Prod.ext (Fin.ext ?_) rfl
    have := s.isLt
    show d - ((d - 1 - s.val) % d + 1) = s.val
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  show (fixed e (mat (ω (s, e)) * U (s, e))).act χ = (fixed e
    (mat (ω (flip (toOp hd (d - 1 - s.val, e)))) * U (flip (toOp hd (d - 1 - s.val, e))))).act χ
  rw [h3]

theorem mean_flip (F : (Op L d → ι) → ℝ) :
    mean (fun ω : Op L d → ι => F (ω ∘ flip)) = mean F := by
  unfold mean
  congr 1
  exact Equiv.sum_comp (Equiv.arrowCongr flip.symm (Equiv.refl ι)) F

open Classical in
/-- The probability, over the outcome on `B`, that the min-entropy of the state on
`A` is below `s` bits. -/
def lowMass {m : Thick.Shape} (s : ℝ) (ls : List (Layer m.L)) : ℝ :=
  ∑ x : ↥(Thick.B m) → Bool,
    if minEntropy (background (Thick.branchOf ls x)) < s then weight (Thick.branchOf ls x) else 0

/-- The sum over the outcomes on `B` of the Hilbert-Schmidt norm of the unnormalized
state on `A`. -/
def normSum {m : Thick.Shape} (ls : List (Layer m.L)) : ℝ :=
  ∑ x : ↥(Thick.B m) → Bool,
    √(((Thick.branchOf ls x * (Thick.branchOf ls x)ᴴ) *
      (Thick.branchOf ls x * (Thick.branchOf ls x)ᴴ)ᴴ).trace.re)

theorem normSum_eq {m : Thick.Shape} (ls : List (Layer m.L)) :
    normSum ls = N (Thick.A m) (Thick.B m) (fun _ => 1) (evolve ls vacuum) := by
  have h := norm_one (Thick.disjoint_AC m) (evolve ls vacuum)
  rw [Thick.compl_AC, ← sum_extend] at h
  exact h.symm

/-- The mean norm in terms of the number of tiles across the grid. -/
theorem mean_normSum {c : Scale} {v₀ v₁ v₂ : ℝ} (hc : Fine c ((1 / 1024) ^ 150) v₀ v₁ v₂)
    {mat : ι → Matrix Pair Pair ℂ} (hU : Uniform mat) {m : Thick.Shape}
    {U : Op m.L d → Matrix Pair Pair ℂ} (hF : ∀ o, (U o)ᴴ * U o = 1) (hT : c.T ≤ d)
    (hL : 4 * c.b ≤ m.L) (hC : c.b ≤ m.h) (hB : m.h + c.b ≤ m.H) (hA : m.H < m.L)
    (P : Pattern m.L d) :
    mean (fun ω : Op m.L d → ι => normSum (P.circuit fun o => mat (ω o) * U o)) ≤
      2 ^ 32 * (1 / 4) ^ (m.L / c.b) := by
  have hb : 32 ≤ c.b := by
    have h1 : c.b = 128 * c.n * 2 ^ c.q := rfl
    have h2 : 1 ≤ c.n * 2 ^ c.q := Nat.mul_pos c.hn (by positivity)
    rw [h1, mul_assoc]
    omega
  have hd : 0 < d := by have := c.T_ge; have := c.hn; omega
  let t : Tiling := ⟨m.L, m.h, m.H, c.b, hb, hL, hC, hB, hA⟩
  have h1 := mean_norm_le (t := t) (layer := P.back) hU (fun o => hF (flip o))
    P.sched hd hT rfl hc vacuum
  have h2 : (norm2 (vacuum : Wave (Site m.L))).re = 1 := by simp [norm2, vacuum, dotProduct]
  rw [h2, mul_one, ← mean_flip] at h1
  refine le_trans (mean_mono fun ω => ?_) h1
  rw [normSum_eq, P.evolve_eq hd mat U ω]
  exact le_rfl

/-- **Decay of the norm.** There are constants `b₀`, `d₀`, `L₀` and `γ > 0` such that
for every depth `d ≥ d₀`, all strips `B` and `C` with at least `b₀` rows on a grid of
side `L ≥ L₀`, every arrangement of the gates and all fixed unitary parts of the gates,
the mean of the norm above over the Clifford parts is at most `2^(-2γL)`. -/
theorem norm_decay : ∃ (b₀ d₀ L₀ : ℕ) (γ : ℝ), 0 < γ ∧ ∀ (d : ℕ), d₀ ≤ d →
    ∀ (m : Thick.Shape), L₀ ≤ m.L → b₀ ≤ m.h → m.h + b₀ ≤ m.H → m.H < m.L →
    ∀ (P : Pattern m.L d) {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}, Uniform mat →
    ∀ {U : Op m.L d → Matrix Pair Pair ℂ}, (∀ o, (U o)ᴴ * U o = 1) →
      mean (fun ω : Op m.L d → ι => normSum (P.circuit fun o => mat (ω o) * U o)) ≤
        2 ^ (-(2 * γ * m.L)) := by
  obtain ⟨c, v₀, v₁, v₂, hc⟩ := exists_fine (η := (1 / 1024) ^ 150) (by positivity)
  have hb : 0 < c.b := by
    have h1 : c.b = 128 * c.n * 2 ^ c.q := rfl
    have := c.hn
    rw [h1]
    positivity
  have hbR : (0 : ℝ) < c.b := by exact_mod_cast hb
  refine ⟨c.b, c.T, 68 * c.b, 1 / (2 * c.b), by positivity, ?_⟩
  intro d hd m hL hC hB hA P ι _ mat hU U hF
  have h1 : (m.L : ℝ) / c.b < ((m.L / c.b : ℕ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hbR]
    have := Nat.lt_div_mul_add (a := m.L) hb
    have h2 : m.L < (m.L / c.b + 1) * c.b := by
      rw [add_mul, one_mul]
      exact this
    exact_mod_cast h2
  have h2 : (68 : ℝ) ≤ m.L / c.b := by
    rw [le_div_iff₀ hbR]
    exact_mod_cast hL
  have h3 : ((1 : ℝ) / 4) ^ (m.L / c.b) = 2 ^ (-(2 * ((m.L / c.b : ℕ) : ℝ))) := by
    rw [Real.rpow_neg (by norm_num), Real.rpow_mul (by norm_num), Real.rpow_natCast, one_div,
      inv_pow]
    norm_num
  have h4 : ((2 : ℝ) ^ 32) = 2 ^ (32 : ℝ) := by
    rw [← Real.rpow_natCast]
    norm_num
  have h5 : 1 / (2 * (c.b : ℝ)) * m.L = m.L / c.b / 2 := by field_simp
  refine (mean_normSum hc hU hF hd (by omega) hC hB hA P).trans ?_
  rw [h3, h4, ← Real.rpow_add (by norm_num), mul_assoc 2, h5]
  refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
  linarith

/-- Markov's inequality for one circuit. -/
theorem lowMass_le {m : Thick.Shape} (s : ℝ) (ls : List (Layer m.L)) :
    lowMass s ls ≤ 2 ^ s * normSum ls := by
  rw [normSum_eq]
  exact low_entropy_le ls s

/-! ### A pattern -/

/-- The four matchings of the grid: horizontal and vertical edges starting at an
even or an odd coordinate. -/
def color {L : ℕ} (e : Site L × Site L) : ℕ :=
  if e.2.2.val = e.1.2.val then e.1.1.val % 2 else 2 + e.1.2.val % 2

/-- The usual arrangement: the four matchings in turn. -/
def brick (L d : ℕ) : Pattern L d where
  layer s := (edges L).toList.filter fun e => decide (color e = s % 4)
  mem s e he := mem_toList.mp (List.mem_filter.mp he).1
  apart s := by
    have h1 : ((edges L).toList.filter fun e => decide (color e = s % 4)).Nodup :=
      (nodup_toList _).filter _
    refine List.Pairwise.imp_of_mem (fun {e f} he hf hne => ?_) h1
    obtain ⟨he1, he2⟩ := List.mem_filter.mp he
    obtain ⟨hf1, hf2⟩ := List.mem_filter.mp hf
    have a1 := mem_edges.mp (mem_toList.mp he1)
    have a2 := mem_edges.mp (mem_toList.mp hf1)
    have a3 : color e = color f := (of_decide_eq_true he2).trans (of_decide_eq_true hf2).symm
    have a4 : ¬ (e.1.1.val = f.1.1.val ∧ e.1.2.val = f.1.2.val ∧ e.2.1.val = f.2.1.val ∧
        e.2.2.val = f.2.2.val) := fun h => hne (Prod.ext (Prod.ext (Fin.ext h.1) (Fin.ext h.2.1))
          (Prod.ext (Fin.ext h.2.2.1) (Fin.ext h.2.2.2)))
    unfold color at a3
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩ <;>
    · have b1 := congrArg Fin.val (congrArg Prod.fst h)
      have b2 := congrArg Fin.val (congrArg Prod.snd h)
      split_ifs at a3 <;> omega
  cover s _ e he := by
    have h1 : color e < 4 := by
      unfold color
      split_ifs <;> omega
    refine ⟨s + (color e + 4 - s % 4) % 4, by omega, by omega,
      List.mem_filter.mpr ⟨mem_toList.mpr he, decide_eq_true ?_⟩⟩
    omega

end A43.Entropy
