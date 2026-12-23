import A43.Entropy.Term
import A43.Clifford.Reorder

/-!
# Averages over a random circuit

Every operation of the last `d` layers has its own fixed unitary matrix, followed by
its own uniform two-qubit Clifford gate.
The operations of the patches can be carried out last, and they are independent of
the state on which they act.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ}
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

/-- Operations: the number of the backward layer and the edge. -/
abbrev Op (L d : ℕ) := Fin d × (Site L × Site L)

/-- The operation with a given number and edge. -/
def toOp {d : ℕ} (hd : 0 < d) (x : ℕ × (Site L × Site L)) : Op L d :=
  (⟨x.1 % d, Nat.mod_lt _ hd⟩, x.2)

theorem toOp_inj {d : ℕ} (hd : 0 < d) {x y : ℕ × (Site L × Site L)} (hx : x.1 < d) (hy : y.1 < d)
    (h : toOp hd x = toOp hd y) : x = y := by
  have h1 := congrArg (fun o => o.1.val) h
  have h2 := congrArg Prod.snd h
  simp only [toOp, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h1 h2
  exact Prod.ext h1 h2

/-- An operation on the lattice, with its fixed matrix. -/
abbrev opAct (mat : ι → Matrix Pair Pair ℂ) {d : ℕ} (U : Op L d → Matrix Pair Pair ℂ) :
    Op L d → ι → Wave (Site L) → Wave (Site L) := act mat Prod.snd U

/-- The state after the last `d` layers. -/
def final (mat : ι → Matrix Pair Pair ℂ) (layer : ℕ → List (Site L × Site L)) {d : ℕ} (hd : 0 < d)
    (U : Op L d → Matrix Pair Pair ℂ) (φ : Wave (Site L)) (ω : Op L d → ι) : Wave (Site L) :=
  go (fun x φ => opAct mat U (toOp hd x) (ω (toOp hd x)) φ)
    ((tagged layer d).map fun x => ((), x)).reverse φ

theorem tagged_nodup (h : Sched layer T) (t : ℕ) : (tagged layer t).Nodup := by
  refine (h.tagged_pairwise t).imp fun {x y} hxy he => ?_
  subst he
  rcases hxy with h1 | ⟨-, h1⟩
  · exact lt_irrefl _ h1
  · exact h1.1 rfl

theorem go_congr {τ E S : Type} {op op' : E → S → S} {xs : List (τ × E)}
    (h : ∀ x ∈ xs, ∀ a, op x.2 a = op' x.2 a) (a : S) : go op xs a = go op' xs a := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    show go op xs (op x.2 a) = go op' xs (op' x.2 a)
    rw [h x List.mem_cons_self, ih fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem go_norm {τ E : Type} {op : E → Wave (Site L) → Wave (Site L)} {xs : List (τ × E)}
    (h : ∀ x ∈ xs, ∀ φ, norm2 (op x.2 φ) = norm2 φ) (φ : Wave (Site L)) :
    norm2 (go op xs φ) = norm2 φ := by
  induction xs generalizing φ with
  | nil => rfl
  | cons x xs ih =>
    exact (ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) _).trans (h x List.mem_cons_self φ)

theorem avg_map {S E E' : Type} {act : E → ι → S → S} (f : E' → E) (l : List E') (F : S → ℝ)
    (φ : S) : avg act (l.map f) F φ = avg (fun x => act (f x)) l F φ := by
  induction l generalizing φ with
  | nil => rfl
  | cons x l ih => exact congrArg mean (funext fun i => ih _)

/-- A bound for the average over the kept operations holds for the whole circuit. -/
theorem mean_final_le (hU : Uniform mat) (h : Sched layer T) {d : ℕ} (hd : 0 < d)
    {U : Op L d → Matrix Pair Pair ℂ} (hF' : ∀ o, (U o)ᴴ * U o = 1)
    {keep : ℕ × (Site L × Site L) → Prop} [DecidablePred keep]
    (hk : Front Free keep (tagged layer d)) {F : Wave (Site L) → ℝ} {K : ℝ}
    (hF : ∀ ψ, avg (act mat Prod.snd fun x => U (toOp hd x))
      ((tagged layer d).filter fun x => decide (keep x)).reverse F ψ ≤
        K * (norm2 ψ).re) (φ : Wave (Site L)) :
    mean (fun ω : Op L d → ι => F (final mat layer hd U φ ω)) ≤ K * (norm2 φ).re := by
  classical
  have := hU.nonempty
  set ys := (tagged layer d).filter fun x => decide (keep x) with hys
  set zs := (tagged layer d).filter fun x => !decide (keep x) with hzs
  set Φ : (Op L d → ι) → Wave (Site L) := fun ω =>
    go (fun x φ => opAct mat U (toOp hd x) (ω (toOp hd x)) φ)
      (zs.map fun x => ((), x)).reverse φ with hΦ
  set os : List (Op L d) := (ys.map (toOp hd)).reverse with hos
  have hsplit : ∀ ω : Op L d → ι, final mat layer hd U φ ω =
      os.foldl (fun φ o => opAct mat U o (ω o) φ) (Φ ω) := by
    intro ω
    have hfront : Front (fun x y : ℕ × (Site L × Site L) => Free x.2 y.2)
        (fun x : Unit × (ℕ × (Site L × Site L)) => keep x.2)
        ((tagged layer d).map fun x => ((), x)) := by
      unfold Front at hk ⊢
      rw [List.pairwise_map]
      exact hk
    have h1 := go_back (op := fun (x : ℕ × (Site L × Site L)) φ =>
        opAct mat U (toOp hd x) (ω (toOp hd x)) φ)
      (R := fun x y => Free x.2 y.2)
      (fun x y hxy ψ => Circuit.act_comm
        (g := gate (fun i => mat i * U (toOp hd y)) y.2 (ω (toOp hd y)))
        (h := gate (fun i => mat i * U (toOp hd x)) x.2 (ω (toOp hd x))) hxy.symm ψ)
      (fun x y hxy => hxy.symm) (fun x : Unit × (ℕ × (Site L × Site L)) => keep x.2) hfront φ
    have h2 : os = ys.reverse.map (toOp hd) := List.map_reverse.symm
    rw [final, h1, List.filter_map, List.filter_map, ← List.map_reverse, go, List.foldl_map, h2,
      List.foldl_map]
    rfl
  have hlt : ∀ {x}, x ∈ tagged layer d → x.1 < d := fun hx => (mem_tagged.mp hx).1
  have hyt : ∀ {x}, x ∈ ys → x ∈ tagged layer d ∧ keep x := fun hx =>
    ⟨(List.mem_filter.mp hx).1, of_decide_eq_true (List.mem_filter.mp hx).2⟩
  have hzt : ∀ {x}, x ∈ zs → x ∈ tagged layer d ∧ ¬ keep x := fun hx =>
    ⟨(List.mem_filter.mp hx).1, by simpa using (List.mem_filter.mp hx).2⟩
  have hn : os.Nodup := by
    rw [hos, List.nodup_reverse]
    refine List.Nodup.map_on (fun x hx y hy hxy => ?_) ((tagged_nodup h d).filter _)
    exact toOp_inj hd (hlt (hyt hx).1) (hlt (hyt hy).1) hxy
  have hindep : ∀ o ∈ os, ∀ ω g, Φ (Function.update ω o g) = Φ ω := by
    intro o ho ω g
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp ho)
    refine go_congr (fun z hz ψ => ?_) φ
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hz)
    have hne : toOp hd w ≠ toOp hd x := by
      intro he
      have := toOp_inj hd (hlt (hzt hw).1) (hlt (hyt hx).1) he
      exact (hzt hw).2 (this ▸ (hyt hx).2)
    show opAct mat U (toOp hd w) (Function.update ω (toOp hd x) g (toOp hd w)) ψ =
      opAct mat U (toOp hd w) (ω (toOp hd w)) ψ
    rw [Function.update_of_ne hne]
  have hmap : ∀ ψ, avg (opAct mat U) (os.map id) F ψ =
      avg (act mat Prod.snd fun x => U (toOp hd x)) ys.reverse F ψ := by
    intro ψ
    rw [List.map_id, hos, ← List.map_reverse, avg_map]
    rfl
  simp only [hsplit]
  have hrun := mean_run (act := opAct mat U) os hn id F Φ hindep
  simp only [id_eq, hmap] at hrun
  rw [hrun]
  have hΦd : ∀ ω, norm2 (Φ ω) = norm2 φ := by
    intro ω
    refine go_norm (fun x hx ψ => ?_) φ
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hx)
    exact norm2_act_op hU hF' (x := toOp hd w)
      (edges_ne (h.mem _ _ (mem_tagged.mp (hzt hw).1).2)) _ ψ
  calc _ ≤ mean fun _ : Op L d → ι => K * (norm2 φ).re :=
        mean_mono fun ω => (hF _).trans (by rw [hΦd ω])
    _ = _ := mean_const _

end A43.Entropy
