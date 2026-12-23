import A43.Entropy.Contact
import A43.Entropy.Product

/-!
# The operations of several disjoint patches

The operations of all patches, in backward order, act in the averages like the
concatenation of the lists of the separate patches, and they are closed under
taking operations nearer to the output.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Clifford

variable {L : ℕ} {layer : ℕ → List (Site L × Site L)} {T : ℕ}

theorem tagged_filter_lt {t T : ℕ} (h : t ≤ T) :
    (tagged layer T).filter (fun x => decide (x.1 < t)) = tagged layer t := by
  induction T with
  | zero =>
    obtain rfl : t = 0 := by omega
    simp [tagged]
  | succ T ih =>
    rcases Nat.lt_or_ge t (T + 1) with h1 | h1
    · rw [tagged_succ, List.filter_append, ih (by omega)]
      have : ((layer T).map fun e => (T, e)).filter (fun x => decide (x.1 < t)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨e, -, rfl⟩ := List.mem_map.mp hx
        simp only [decide_eq_true_eq]
        omega
      rw [this, List.append_nil]
    · obtain rfl : t = T + 1 := by omega
      refine List.filter_eq_self.mpr fun x hx => ?_
      exact decide_eq_true (mem_tagged.mp hx).1

theorem cone_eq {b : Box} {N t T : ℕ} (h : t ≤ T) : cone b layer N t =
    ((tagged layer T).filter fun x => decide (Inside b N x ∧ x.1 < t)).map Prod.snd := by
  rw [cone, ← tagged_filter_lt h, List.filter_filter]
  congr 1
  refine List.filter_congr fun x _ => ?_
  rw [Bool.decide_and]

/-- A patch: a box, a size and a depth. -/
structure Region where
  b : Box
  N : ℕ
  t : ℕ

/-- The operation belongs to the patch. -/
def Region.Has (R : Region) (x : ℕ × (Site L × Site L)) : Prop := Inside R.b R.N x ∧ x.1 < R.t

instance (R : Region) : DecidablePred (Region.Has (L := L) R) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

theorem Sched.front_region (h : Sched layer T) (R : Region) (t' : ℕ) :
    Front Free (Region.Has R) (tagged layer t') := by
  refine (h.tagged_pairwise t').imp_of_mem ?_
  intro x y hx hy hxy hk hnf
  have hx := mem_tagged.mp hx
  have hy := mem_tagged.mp hy
  rcases hxy with hlt | ⟨-, hf⟩
  · refine ⟨?_, hlt.trans hk.2⟩
    have hin := hk.1
    unfold Inside at hin ⊢
    have := share_rad R.b (h.mem _ _ hx.2) (h.mem _ _ hy.2) hnf (m := R.N - (y.1 + 1)) (by omega)
    omega
  · exact absurd hf hnf

variable {J : Type}

/-- The operations of the patches of a list. -/
def kept (layer : ℕ → List (Site L × Site L)) (T : ℕ) (R : J → Region) (js : List J) :
    List (ℕ × (Site L × Site L)) :=
  (tagged layer T).filter fun x => decide (∃ j ∈ js, (R j).Has x)

theorem Sched.front_kept (h : Sched layer T) (R : J → Region) (js : List J) (t' : ℕ) :
    Front Free (fun x : ℕ × (Site L × Site L) => ∃ j ∈ js, (R j).Has x) (tagged layer t') := by
  have h1 : ∀ j ∈ js, Front Free (Region.Has (R j)) (tagged layer t') := fun j _ =>
    h.front_region (R j) t'
  unfold Front at h1 ⊢
  rw [List.pairwise_iff_forall_sublist]
  rintro x y hs ⟨j, hj, hy⟩ hn
  exact ⟨j, hj, (List.pairwise_iff_forall_sublist.mp (h1 j hj)) hs hy hn⟩

theorem mem_kept {R : J → Region} {js : List J} {e : Site L × Site L} (ht : ∀ j ∈ js, (R j).t ≤ T) :
    e ∈ (kept layer T R js).map Prod.snd ↔ ∃ j ∈ js, e ∈ cone (R j).b layer (R j).N (R j).t := by
  simp only [kept, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨x, ⟨hx, j, hj, hx'⟩, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [cone_eq (ht j hj)]
    exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true hx'⟩, rfl⟩
  · rintro ⟨j, hj, he⟩
    rw [cone_eq (ht j hj)] at he
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp he
    obtain ⟨h1, h2⟩ := List.mem_filter.mp hx
    exact ⟨x, ⟨h1, j, hj, of_decide_eq_true h2⟩, rfl⟩

theorem twirl_comm {V : Type} [Fintype V] [DecidableEq V] {e f : V × V} (h : Free e f)
    (c : Label V → ℝ) : twirl f (twirl e c) = twirl e (twirl f c) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : ∀ x p, cell (put2 x e p) f.1 = cell x f.1 := fun x p =>
    cell_put2_of_ne h1.symm h3.symm x p
  have k2 : ∀ x p, cell (put2 x e p) f.2 = cell x f.2 := fun x p =>
    cell_put2_of_ne h2.symm h4.symm x p
  have k3 : ∀ x p, cell (put2 x f p) e.1 = cell x e.1 := fun x p => cell_put2_of_ne h1 h2 x p
  have k4 : ∀ x p, cell (put2 x f p) e.2 = cell x e.2 := fun x p => cell_put2_of_ne h3 h4 x p
  have k5 : ∀ x p q, put2 (put2 x e p) f q = put2 (put2 x f q) e p := by
    intro x p q
    refine Prod.ext (funext fun v => ?_) (funext fun v => ?_) <;>
    · unfold put2
      by_cases a1 : v = e.1
      · subst a1; simp [h1, h2]
      · by_cases a2 : v = e.2
        · subst a2; simp [h3, h4]
        · simp [a1, a2]
  funext x
  unfold twirl
  simp only [k1, k2, k3, k4, k5]
  split_ifs
  · rfl
  · rfl
  · rfl
  · rw [mul_sum, mul_sum]
    simp only [mul_sum]
    rw [sum_comm]

theorem twirls_eq_go {V : Type} [Fintype V] [DecidableEq V] {τ : Type} (xs : List (τ × (V × V)))
    (c : Label V → ℝ) : twirls (xs.map Prod.snd) c = go twirl xs c := by
  simp [twirls, go, List.foldl_map]

/-- Disjoint patches may be averaged one after the other. -/
theorem Sched.twirls_kept [DecidableEq J] (h : Sched layer T) {R : J → Region}
    (hW : ∀ i j, i ≠ j → Disjoint (ball L (R i).b (R i).N) (ball L (R j).b (R j).N))
    {js : List J} (hn : js.Nodup) (ht : ∀ j ∈ js, (R j).t ≤ T) (c : Label (Site L) → ℝ) :
    twirls ((kept layer T R js).map Prod.snd) c =
      twirls (js.flatMap fun j => cone (R j).b layer (R j).N (R j).t) c := by
  induction js generalizing c with
  | nil => simp [kept]
  | cons j js ih =>
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, twirls_append,
      ← ih hn.2 fun i hi => ht i (List.mem_cons_of_mem _ hi)]
    have hf : Front Free (Region.Has (R j)) (kept layer T R (j :: js)) :=
      (h.front_region (R j) T).filter _
    rw [twirls_eq_go, go_front (op := twirl) (fun e f hef c => twirl_comm hef c) _ hf,
      cone_eq (ht j List.mem_cons_self), twirls_eq_go, twirls_eq_go]
    have hdis : ∀ i ∈ js, ∀ x ∈ tagged layer T, (R i).Has x → ¬ (R j).Has x := by
      intro i hi x hx h1 h2
      have hij : j ≠ i := fun h => hn.1 (h ▸ hi)
      have hxe := h.mem _ _ (mem_tagged.mp hx).2
      have m1 : x.2 ∈ cone (R i).b layer (R i).N (R i).t := by
        rw [cone_eq (ht i (List.mem_cons_of_mem _ hi))]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true h1⟩, rfl⟩
      have m2 : x.2 ∈ cone (R j).b layer (R j).N (R j).t := by
        rw [cone_eq (ht j List.mem_cons_self)]
        exact List.mem_map.mpr ⟨x, List.mem_filter.mpr ⟨hx, decide_eq_true h2⟩, rfl⟩
      exact disjoint_left.mp (hW j i hij) (mem_filter.mpr ⟨mem_univ _, (h.cone_rad m2).1⟩)
        (mem_filter.mpr ⟨mem_univ _, (h.cone_rad m1).1⟩)
    congr 1
    · unfold kept
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases h1 : (R j).Has x
      · have h2 : ¬ ∃ i ∈ js, (R i).Has x := fun ⟨i, hi, h3⟩ => hdis i hi x hx h3 h1
        simp [h1, h2]
      · simp [h1]
    · congr 1
      unfold kept
      rw [List.filter_filter]
      refine List.filter_congr fun x hx => ?_
      by_cases h1 : (R j).Has x
      · simp only [List.mem_cons, exists_eq_or_imp, h1, true_or, decide_true, Bool.and_self]
        exact (decide_eq_true h1).symm
      · simp only [h1, decide_false, Bool.false_and]
        exact (decide_eq_false h1).symm

end A43.Entropy
