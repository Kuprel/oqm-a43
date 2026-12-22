import A43.Cut

/-!
# Reordering a circuit

Gates on disjoint pairs of sites commute. If a set of gate occurrences
contains every earlier gate sharing a site with one of its members, it can
be run first, followed by the remaining gates in their original order.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Circuit

variable {V : Type} [DecidableEq V]

/-- Two gates act on disjoint pairs of sites. -/
def Gate.apart (g h : Gate V) : Prop := g.u ≠ h.u ∧ g.u ≠ h.v ∧ g.v ≠ h.u ∧ g.v ≠ h.v

theorem Gate.apart_comm {g h : Gate V} (hgh : g.apart h) : h.apart g := by
  obtain ⟨a, b, c, d⟩ := hgh
  exact ⟨Ne.symm a, Ne.symm c, Ne.symm b, Ne.symm d⟩

theorem act_comm {g h : Gate V} (hgh : g.apart h) (ψ : Wave V) :
    g.act (h.act ψ) = h.act (g.act ψ) := by
  obtain ⟨h1, h2, h3, h4⟩ := hgh
  have key : ∀ (s : Word V) (a b : Bool),
      (put (put s g.u a) g.v b) h.u = s h.u ∧ (put (put s g.u a) g.v b) h.v = s h.v := by
    intro s a b
    simp only [put]
    simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4]
  have key' : ∀ (s : Word V) (a b : Bool),
      (put (put s h.u a) h.v b) g.u = s g.u ∧ (put (put s h.u a) h.v b) g.v = s g.v := by
    intro s a b
    simp only [put]
    simp [h1, h2, h3, h4]
  have hw : ∀ (s : Word V) (a b c e : Bool),
      put (put (put (put s g.u a) g.v b) h.u c) h.v e =
        put (put (put (put s h.u c) h.v e) g.u a) g.v b := by
    intro s a b c e
    funext t
    simp only [put]
    by_cases t1 : t = g.u <;> by_cases t2 : t = g.v <;> by_cases t3 : t = h.u <;>
      by_cases t4 : t = h.v <;> simp_all
  funext s
  simp only [Gate.act, Finset.mul_sum, key, key', hw]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun z _ => ?_
  ring

/-- Every earlier gate sharing a site with a kept gate is kept. -/
def Closed {ι : Type} (xs : List (ι × Gate V)) (keep : ι × Gate V → Prop) : Prop :=
  xs.Pairwise fun x y => keep y → ¬ x.2.apart y.2 → keep x

theorem Closed.sublist {ι : Type} {xs ys : List (ι × Gate V)} {keep : ι × Gate V → Prop}
    (h : Closed xs keep) (hs : ys.Sublist xs) : Closed ys keep :=
  List.Pairwise.sublist hs h

theorem run_append (gs hs : List (Gate V)) (ψ : Wave V) :
    run (gs ++ hs) ψ = run hs (run gs ψ) := by
  simp [run, List.foldl_append]

private theorem run_cons (g : Gate V) (gs : List (Gate V)) (ψ : Wave V) :
    run (g :: gs) ψ = run gs (g.act ψ) := rfl

/-- A gate apart from every gate of a list commutes with running the list. -/
private theorem run_act_comm {g : Gate V} :
    ∀ (gs : List (Gate V)), (∀ h ∈ gs, g.apart h) → ∀ ψ : Wave V,
      run gs (g.act ψ) = g.act (run gs ψ)
  | [], _, _ => rfl
  | h :: gs, hall, ψ => by
    have hh : g.apart h := hall h List.mem_cons_self
    have ih := run_act_comm gs (fun k hk => hall k (List.mem_cons_of_mem _ hk))
    rw [run_cons, run_cons, ← act_comm hh, ih]

/-- Run the closed part first. -/
theorem run_filter {ι : Type} (xs : List (ι × Gate V)) (keep : ι × Gate V → Prop)
    [DecidablePred keep] (h : Closed xs keep) (ψ : Wave V) :
    run (xs.map Prod.snd) ψ =
      run ((xs.filter fun x => !decide (keep x)).map Prod.snd)
        (run ((xs.filter fun x => decide (keep x)).map Prod.snd) ψ) := by
  induction xs generalizing ψ with
  | nil => rfl
  | cons x xs ih =>
    rw [Closed, List.pairwise_cons] at h
    obtain ⟨hx, hxs⟩ := h
    by_cases hk : keep x
    · simp only [List.filter_cons, hk, decide_true, Bool.not_true, List.map_cons, run_cons,
        if_true, Bool.false_eq_true, if_false]
      exact ih hxs (x.2.act ψ)
    · simp only [List.filter_cons, hk, decide_false, Bool.not_false, List.map_cons, run_cons,
        if_true, Bool.false_eq_true, if_false]
      rw [ih hxs]
      congr 1
      apply run_act_comm
      intro g hg
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hg
      rw [List.mem_filter] at hy
      by_contra hna
      exact hk (hx y hy.1 (of_decide_eq_true hy.2) hna)

variable {L : ℕ}

/-- The gates of a circuit, each with the index of its layer, in the order of application. -/
def flat (ls : List (Layer L)) : List (ℕ × Gate (Site L)) :=
  ls.zipIdx.flatMap fun p => p.1.gates.map fun g => (p.2, g)

private theorem flat_map_snd_aux (ls : List (Layer L)) (n : ℕ) :
    ((ls.zipIdx n).flatMap fun p => p.1.gates.map fun g => (p.2, g)).map Prod.snd =
      ls.flatMap Layer.gates := by
  induction ls generalizing n with
  | nil => rfl
  | cons l ls ih => simp [List.zipIdx_cons, List.flatMap_cons, List.map_append, ih]

theorem evolve_eq_run (ls : List (Layer L)) (ψ : Wave (Site L)) :
    evolve ls ψ = run ((flat ls).map Prod.snd) ψ := by
  rw [flat, flat_map_snd_aux]
  induction ls generalizing ψ with
  | nil => rfl
  | cons l ls ih =>
    rw [List.flatMap_cons, run_append, ← ih]
    rfl

theorem mem_flat {ls : List (Layer L)} {x : ℕ × Gate (Site L)} :
    x ∈ flat ls ↔ ∃ h : x.1 < ls.length, x.2 ∈ (ls[x.1]'h).gates := by
  simp only [flat, List.mem_flatMap, List.mem_map]
  constructor
  · rintro ⟨⟨l, i⟩, hp, g, hg, rfl⟩
    obtain ⟨hi, hl⟩ := List.mem_zipIdx' hp
    exact ⟨hi, hl ▸ hg⟩
  · rintro ⟨h, hg⟩
    exact ⟨(ls[x.1], x.1), List.mk_mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem h),
      x.2, hg, rfl⟩

theorem flat_adjacent {ls : List (Layer L)} {x : ℕ × Gate (Site L)} (hx : x ∈ flat ls) :
    gridDist x.2.u x.2.v = 1 := by
  obtain ⟨h, hg⟩ := mem_flat.mp hx
  exact (ls[x.1]'h).adjacent _ hg

private theorem zipIdx_pairwise_lt {α : Type} (l : List α) (n : ℕ) :
    (l.zipIdx n).Pairwise fun a b => a.2 < b.2 := by
  induction l generalizing n with
  | nil => exact List.Pairwise.nil
  | cons x l ih =>
    rw [List.zipIdx_cons, List.pairwise_cons]
    refine ⟨fun b hb => ?_, ih (n+1)⟩
    have := List.le_snd_of_mem_zipIdx hb
    show n < b.2
    omega

private theorem apart_of_matching {g h : Gate (Site L)}
    (hm : ∀ v, g.touches v → h.touches v → False) : g.apart h :=
  ⟨fun e => hm _ (Or.inl rfl) (Or.inl e), fun e => hm _ (Or.inl rfl) (Or.inr e),
    fun e => hm _ (Or.inr rfl) (Or.inl e), fun e => hm _ (Or.inr rfl) (Or.inr e)⟩

/-- Layer indices never decrease, and gates of one layer act on disjoint sites. -/
theorem flat_pairwise (ls : List (Layer L)) :
    (flat ls).Pairwise fun x y => x.1 ≤ y.1 ∧ (x.1 = y.1 → x.2.apart y.2) := by
  rw [flat, List.pairwise_flatMap]
  refine ⟨fun p _ => ?_, (zipIdx_pairwise_lt ls 0).imp fun hlt x hx y hy => ?_⟩
  · rw [List.pairwise_map]
    exact p.1.matching.imp fun hm => ⟨le_rfl, fun _ => apart_of_matching hm⟩
  · obtain ⟨g, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨g', _, rfl⟩ := List.mem_map.mp hy
    exact ⟨hlt.le, fun e => absurd e hlt.ne⟩

end A43.Circuit
