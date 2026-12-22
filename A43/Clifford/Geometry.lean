import A43.Clifford.Reorder
import A43.Clifford.GateRank
import A43.Comb

/-!
# Three strips and the light cones of a shallow circuit

Rows are the second coordinate. `A` is the top strip, `B` the middle strip
of height `m` and `C` the bottom strip of height `m`. For a circuit of depth
`d`, the gate occurrences split into three classes:

* `V`: some site satisfies `row + layer + 1 < 2m + d`. These gates act on
  the rows below `2m + d`, and every earlier gate sharing a site with one of
  them is again in `V`.
* `T`: both sites satisfy `row ≥ 2m + d + layer`. These gates act on the
  rows from `2m + d` on, and the class is again closed under earlier
  neighbours.
* the rest, which act inside `A` and cross a vertical line at most `d^2`
  times in total.

So the circuit is `V`, then `T`, then the rest. The backward light cone of
`A ∪ B` (Liu et al.) is computed layer by layer; the remaining gates act
inside `C`.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Strip

open Circuit Clifford

abbrev Point (m : ℕ) := Comb.Point m

/-- Rows from `2m` on. -/
def A (m : ℕ) : Finset (Point m) := Finset.univ.filter fun p => 2 * m ≤ p.2.val
/-- Rows from `m` to `2m - 1`. -/
def B (m : ℕ) : Finset (Point m) := Finset.univ.filter fun p => m ≤ p.2.val ∧ p.2.val < 2 * m
/-- Rows below `m`. -/
def C (m : ℕ) : Finset (Point m) := Finset.univ.filter fun p => p.2.val < m

/-- The rows below `2m + d`. -/
def Lo (m d : ℕ) : Finset (Point m) := Finset.univ.filter fun p => p.2.val < 2 * m + d
/-- The rows from `2m + d` on. -/
def Hi (m d : ℕ) : Finset (Point m) := (Lo m d)ᶜ
/-- The columns left of `c`. -/
def left (m c : ℕ) : Finset (Point m) := Finset.univ.filter fun p => p.1.val < c

/-- The strip tripartition with its distances and boundary size. -/
theorem strips {m : ℕ} (hm : 3 ≤ m) :
    Disjoint (A m) (B m) ∧ Disjoint (B m) (C m) ∧ Disjoint (A m) (C m) ∧
    A m ∪ B m ∪ C m = Finset.univ ∧ square (Comb.L m) 0 m ⊆ C m ∧
    (∀ u ∈ A m, ∀ v ∈ C m, m + 1 ≤ gridDist u v) ∧
    (boundary (A m)).card = Comb.L m := by
  have hl : 2 * m < Comb.L m := (Comb.gap hm).trans_le (by unfold Comb.L; omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    intros; omega
  · apply Finset.disjoint_left.mpr
    simp only [B, C, Finset.mem_filter, Finset.mem_univ, true_and]
    intros; omega
  · apply Finset.disjoint_left.mpr
    simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and]
    intros; omega
  · ext p
    simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    omega
  · intro p hp
    simp [C, square] at hp ⊢
    exact hp.2
  · simp only [A, C, Finset.mem_filter, Finset.mem_univ, true_and, gridDist]
    intros; omega
  · let row : Fin (Comb.L m) → Point m := fun x => (x, ⟨2 * m, hl⟩)
    have hr : boundary (A m) = Finset.univ.image row := by
      ext p
      simp only [boundary, A, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨hp, q, hq, hd⟩
        unfold gridDist at hd
        exact ⟨p.1, Prod.ext rfl (Fin.ext (show 2 * m = p.2.val by omega))⟩
      · rintro ⟨x, rfl⟩
        refine ⟨le_rfl, (x, ⟨2 * m - 1, by omega⟩), ?_, ?_⟩ <;> dsimp [row, gridDist] <;> omega
    rw [hr, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]

theorem compl_A (m : ℕ) : (A m)ᶜ = B m ∪ C m := by
  ext p
  simp only [A, B, C, Finset.mem_compl, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  omega

theorem B_sub_Lo (m d : ℕ) : B m ⊆ Lo m d := by
  intro p hp
  simp only [B, Lo, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem C_sub_Lo (m d : ℕ) : C m ⊆ Lo m d := by
  intro p hp
  simp only [C, Lo, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
  omega

theorem compl_A_sub_Lo (m d : ℕ) : (A m)ᶜ ⊆ Lo m d := by
  rw [compl_A]
  exact Finset.union_subset (B_sub_Lo m d) (C_sub_Lo m d)

theorem Hi_sub_A (m d : ℕ) : Hi m d ⊆ A m := by
  intro p hp
  simp only [Hi, Lo, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
    A] at hp ⊢
  omega

/-! ## The three classes of gate occurrences -/

/-- The lower cone. -/
def inV (m d : ℕ) (x : ℕ × Gate (Point m)) : Bool :=
  decide (x.2.u.2.val + x.1 + 1 < 2 * m + d ∨ x.2.v.2.val + x.1 + 1 < 2 * m + d)

/-- The upper cone. -/
def inT (m d : ℕ) (x : ℕ × Gate (Point m)) : Bool :=
  decide (2 * m + d + x.1 ≤ x.2.u.2.val ∧ 2 * m + d + x.1 ≤ x.2.v.2.val)

def inRest (m d : ℕ) (x : ℕ × Gate (Point m)) : Bool := !inV m d x && !inT m d x

variable {m d : ℕ}

def gatesV (m d : ℕ) (ls : List (Layer (Comb.L m))) : List (Gate (Point m)) :=
  ((flat ls).filter (inV m d)).map Prod.snd

def gatesT (m d : ℕ) (ls : List (Layer (Comb.L m))) : List (Gate (Point m)) :=
  ((flat ls).filter (inT m d)).map Prod.snd

def gatesRest (m d : ℕ) (ls : List (Layer (Comb.L m))) : List (Gate (Point m)) :=
  ((flat ls).filter (inRest m d)).map Prod.snd

/-! ### Helpers on adjacent sites and shared sites -/

private theorem adj_rows {L : ℕ} {u v : Site L} (h : gridDist u v = 1) :
    u.2.val ≤ v.2.val + 1 ∧ v.2.val ≤ u.2.val + 1 := by
  unfold gridDist at h
  omega

private theorem share_site {L : ℕ} {g h : Gate (Site L)} (hna : ¬ g.apart h) :
    ∃ w, g.touches w ∧ h.touches w := by
  by_contra hc
  exact hna ⟨fun e => hc ⟨_, Or.inl rfl, Or.inl e⟩, fun e => hc ⟨_, Or.inl rfl, Or.inr e⟩,
    fun e => hc ⟨_, Or.inr rfl, Or.inl e⟩, fun e => hc ⟨_, Or.inr rfl, Or.inr e⟩⟩

private theorem share_rows {L : ℕ} {g h : Gate (Site L)} (hna : ¬ g.apart h) :
    ∃ r, (r = g.u.2.val ∨ r = g.v.2.val) ∧ (r = h.u.2.val ∨ r = h.v.2.val) := by
  obtain ⟨w, hg, hh⟩ := share_site hna
  refine ⟨w.2.val, ?_, ?_⟩
  · rcases hg with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hh with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl

/-- The lower cone contains every earlier gate sharing a site with one of its gates. -/
private theorem closedV (ls : List (Layer (Comb.L m))) :
    Closed (flat ls) (fun x => inV m d x = true) := by
  unfold Closed
  refine (flat_pairwise ls).imp_of_mem fun {x y} _ hy hxy hvy hna => ?_
  have hlt : x.1 < y.1 := lt_of_le_of_ne hxy.1 (fun e => hna (hxy.2 e))
  obtain ⟨r, hr⟩ := share_rows hna
  have hadj := adj_rows (flat_adjacent hy)
  simp only [inV, decide_eq_true_eq] at hvy ⊢
  omega

/-- The upper cone contains every earlier gate sharing a site with one of its gates. -/
private theorem closedT (ls : List (Layer (Comb.L m))) :
    Closed (flat ls) (fun x => inT m d x = true) := by
  unfold Closed
  refine (flat_pairwise ls).imp_of_mem fun {x y} hx _ hxy hty hna => ?_
  have hlt : x.1 < y.1 := lt_of_le_of_ne hxy.1 (fun e => hna (hxy.2 e))
  obtain ⟨r, hr⟩ := share_rows hna
  have hadj := adj_rows (flat_adjacent hx)
  simp only [inT, decide_eq_true_eq] at hty ⊢
  omega

private theorem not_inV_inT (x : ℕ × Gate (Point m)) :
    ¬ (inV m d x = true ∧ inT m d x = true) := by
  simp only [inV, inT, decide_eq_true_eq]
  omega

/-- Run the lower cone, then the upper cone, then the rest. -/
theorem evolve_split (m d : ℕ) (ls : List (Layer (Comb.L m))) (φ : Wave (Point m)) :
    evolve ls φ = run (gatesRest m d ls) (run (gatesT m d ls) (run (gatesV m d ls) φ)) := by
  have hV := closedV (m := m) (d := d) ls
  have hT := closedT (m := m) (d := d) ls
  have hVT : Closed (flat ls) (fun x => (inV m d x || inT m d x) = true) := by
    unfold Closed at hV hT ⊢
    refine (hV.and hT).imp fun {x y} h hk hna => ?_
    simp only [Bool.or_eq_true] at hk ⊢
    rcases hk with hk | hk
    · exact Or.inl (h.1 hk hna)
    · exact Or.inr (h.2 hk hna)
  rw [evolve_eq_run, run_filter _ _ hVT]
  simp only [Bool.decide_eq_true]
  have hV' : Closed ((flat ls).filter fun x => inV m d x || inT m d x)
      (fun x => inV m d x = true) := hV.sublist List.filter_sublist
  rw [run_filter _ _ hV']
  simp only [Bool.decide_eq_true, List.filter_filter]
  have e1 : ((flat ls).filter fun x => !(inV m d x || inT m d x)) =
      (flat ls).filter (inRest m d) := by
    apply List.filter_congr
    intro x _
    simp [inRest]
  have e2 : ((flat ls).filter fun x => inV m d x && (inV m d x || inT m d x)) =
      (flat ls).filter (inV m d) := by
    apply List.filter_congr
    intro x _
    cases inV m d x <;> cases inT m d x <;> rfl
  have e3 : ((flat ls).filter fun x => !inV m d x && (inV m d x || inT m d x)) =
      (flat ls).filter (inT m d) := by
    apply List.filter_congr
    intro x _
    have := not_inV_inT (m := m) (d := d) x
    cases h1 : inV m d x <;> cases h2 : inT m d x <;> simp_all
  rw [e1, e2, e3]
  rfl

private theorem mem_gates {ls : List (Layer (Comb.L m))} {p : ℕ × Gate (Point m) → Bool}
    {g : Gate (Point m)} (hg : g ∈ ((flat ls).filter p).map Prod.snd) :
    ∃ x ∈ flat ls, p x = true ∧ x.2 = g := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hg
  exact ⟨x, (List.mem_filter.mp hx).1, (List.mem_filter.mp hx).2, rfl⟩

theorem mem_layers {ls : List (Layer (Comb.L m))} {p : ℕ × Gate (Point m) → Bool}
    {g : Gate (Point m)} (hg : g ∈ ((flat ls).filter p).map Prod.snd) :
    ∃ l ∈ ls, g ∈ l.gates := by
  obtain ⟨x, hx, _, rfl⟩ := mem_gates hg
  obtain ⟨h, hg⟩ := mem_flat.mp hx
  exact ⟨ls[x.1], List.getElem_mem h, hg⟩

theorem V_sites {ls : List (Layer (Comb.L m))} {g : Gate (Point m)} (hg : g ∈ gatesV m d ls) :
    g.u ∈ Lo m d ∧ g.v ∈ Lo m d := by
  obtain ⟨x, hx, hp, rfl⟩ := mem_gates hg
  have hadj := adj_rows (flat_adjacent hx)
  simp only [inV, decide_eq_true_eq] at hp
  simp only [Lo, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

theorem T_sites {ls : List (Layer (Comb.L m))} {g : Gate (Point m)} (hg : g ∈ gatesT m d ls) :
    g.u ∈ Hi m d ∧ g.v ∈ Hi m d := by
  obtain ⟨x, _, hp, rfl⟩ := mem_gates hg
  simp only [inT, decide_eq_true_eq] at hp
  simp only [Hi, Lo, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

private theorem rest_rows {x : ℕ × Gate (Point m)} (hp : inRest m d x = true) :
    2 * m + d ≤ x.2.u.2.val + x.1 + 1 ∧ 2 * m + d ≤ x.2.v.2.val + x.1 + 1 ∧
      (x.2.u.2.val < 2 * m + d + x.1 ∨ x.2.v.2.val < 2 * m + d + x.1) := by
  simp only [inRest, inV, inT, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
    at hp
  omega

theorem Rest_sites {ls : List (Layer (Comb.L m))} (hd : ls.length ≤ d) {g : Gate (Point m)}
    (hg : g ∈ gatesRest m d ls) : g.u ∈ A m ∧ g.v ∈ A m := by
  obtain ⟨x, hx, hp, rfl⟩ := mem_gates hg
  have hlen := (mem_flat.mp hx).1
  have := rest_rows hp
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
  omega

/-! ### Counting crossings layer by layer -/

/-- In one layer, the gates satisfying `P` number at most `|s|` if their labels `f` lie in `s`
and gates with equal labels share a site. -/
private theorem layer_count_le {L : ℕ} (l : Layer L) (P : Gate (Site L) → Bool)
    (f : Gate (Site L) → ℕ) (s : Finset ℕ)
    (hf : ∀ g ∈ l.gates, ∀ h ∈ l.gates, P g = true → P h = true → f g = f h →
      ∃ w, g.touches w ∧ h.touches w)
    (hs : ∀ g ∈ l.gates, P g = true → f g ∈ s) :
    (l.gates.filter P).length ≤ s.card := by
  have hn : ((l.gates.filter P).map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map, List.pairwise_filter]
    refine l.matching.imp_of_mem fun {g h} hg hh hm hPg hPh he => ?_
    obtain ⟨w, hgw, hhw⟩ := hf g hg h hh hPg hPh he
    exact hm w hgw hhw
  have hsub : ((l.gates.filter P).map f).toFinset ⊆ s := by
    intro y hy
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
    obtain ⟨hmem, hP⟩ := List.mem_filter.mp hg
    exact hs g hmem hP
  have := Finset.card_le_card hsub
  rwa [List.toFinset_card_of_nodup hn, List.length_map] at this

/-- Bounding the gate count of a filtered circuit layer by layer. -/
private theorem flat_filter_length_le {L : ℕ} (Q : ℕ × Gate (Site L) → Bool) (b : ℕ → ℕ) :
    ∀ (ls : List (Layer L)) (n : ℕ),
    (∀ (i : ℕ) (h : i < ls.length), ((ls[i]).gates.filter fun g => Q (n + i, g)).length ≤
      b (n + i)) →
    (((ls.zipIdx n).flatMap fun p => p.1.gates.map fun g => (p.2, g)).filter Q).length ≤
      ∑ i ∈ Finset.range ls.length, b (n + i)
  | [], n, _ => by simp
  | l :: ls, n, hb => by
    rw [List.zipIdx_cons, List.flatMap_cons, List.filter_append, List.length_append,
      List.length_cons, Finset.sum_range_succ']
    have h0 := hb 0 (by simp)
    simp only [Nat.add_zero, List.getElem_cons_zero] at h0
    have ih := flat_filter_length_le Q b ls (n + 1) (fun i h => by
      have := hb (i + 1) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using this)
    have e2 : ∑ i ∈ Finset.range ls.length, b (n + 1 + i) =
        ∑ i ∈ Finset.range ls.length, b (n + (i + 1)) :=
      Finset.sum_congr rfl fun i _ => by rw [Nat.add_assoc, Nat.add_comm 1 i]
    rw [e2] at ih
    have e : (l.gates.map fun g => (n, g)).filter Q =
        (l.gates.filter fun g => Q (n, g)).map fun g => (n, g) := by
      rw [List.filter_map]
      rfl
    rw [e, List.length_map]
    simp only [Nat.add_zero]
    omega

private theorem flat_filter_le {L : ℕ} (Q : ℕ × Gate (Site L) → Bool) (b : ℕ → ℕ)
    (ls : List (Layer L))
    (hb : ∀ (i : ℕ) (h : i < ls.length), ((ls[i]).gates.filter fun g => Q (i, g)).length ≤ b i) :
    ((flat ls).filter Q).length ≤ ∑ i ∈ Finset.range ls.length, b i := by
  have := flat_filter_length_le Q b ls 0 (fun i h => by simpa using hb i h)
  simp only [Nat.zero_add] at this
  exact this

/-- A gate crossing a vertical line is horizontal, with columns `c - 1` and `c`. -/
private theorem cross_facts {c : ℕ} {g : Gate (Point m)} (hadj : gridDist g.u g.v = 1)
    (hc : Gate.crosses (left m c) g = true) :
    g.u.2.val = g.v.2.val ∧
      ((g.u.1.val + 1 = c ∧ g.v.1.val = c) ∨ (g.v.1.val + 1 = c ∧ g.u.1.val = c)) := by
  simp only [Gate.crosses, left, Finset.mem_filter, Finset.mem_univ, true_and,
    decide_eq_true_eq] at hc
  unfold gridDist at hadj
  omega

/-- Two gates crossing a vertical line in the same row share a site. -/
private theorem cross_share {c : ℕ} {g h : Gate (Point m)} (hg : gridDist g.u g.v = 1)
    (hh : gridDist h.u h.v = 1) (hcg : Gate.crosses (left m c) g = true)
    (hch : Gate.crosses (left m c) h = true) (he : g.u.2.val = h.u.2.val) :
    ∃ w, g.touches w ∧ h.touches w := by
  obtain ⟨r1, c1⟩ := cross_facts hg hcg
  obtain ⟨r2, c2⟩ := cross_facts hh hch
  refine ⟨g.u, Or.inl rfl, ?_⟩
  have : g.u.1.val = h.u.1.val ∨ g.u.1.val = h.v.1.val := by omega
  rcases this with e | e
  · exact Or.inl (Prod.ext (Fin.ext e) (Fin.ext he))
  · exact Or.inr (Prod.ext (Fin.ext e) (Fin.ext (by omega)))

private theorem sum_odd (n : ℕ) : ∑ i ∈ Finset.range n, (2 * i + 1) = n ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- The rest crosses a vertical line at most `d^2` times. -/
theorem Rest_cross {ls : List (Layer (Comb.L m))} (hd : ls.length ≤ d) (c : ℕ) :
    ((gatesRest m d ls).filter (Gate.crosses (left m c))).length ≤ d ^ 2 := by
  unfold gatesRest
  rw [List.filter_map, List.length_map, List.filter_filter]
  refine (flat_filter_le _ (fun i => 2 * i + 1) ls ?_).trans ?_
  · intro i h
    refine (layer_count_le (ls[i]) _ (fun g => g.u.2.val)
      (Finset.Ico (2 * m + d - i - 1) (2 * m + d + i)) ?_ ?_).trans ?_
    · intro g hg h' hh hPg hPh he
      simp only [Bool.and_eq_true, Function.comp_apply] at hPg hPh
      exact cross_share ((ls[i]).adjacent g hg) ((ls[i]).adjacent h' hh) hPg.1 hPh.1 he
    · intro g hg hP
      simp only [Bool.and_eq_true, Function.comp_apply] at hP
      have hr := rest_rows hP.2
      have hcf := cross_facts ((ls[i]).adjacent g hg) hP.1
      simp only at hr
      rw [Finset.mem_Ico]
      omega
    · rw [Nat.card_Ico]
      omega
  · rw [sum_odd]
    exact Nat.pow_le_pow_left hd 2

/-- The lower cone crosses a vertical line at most `d (2m + d)` times. -/
theorem V_cross {ls : List (Layer (Comb.L m))} (hd : ls.length ≤ d) (c : ℕ) :
    ((gatesV m d ls).filter (Gate.crosses (left m c))).length ≤ d * (2 * m + d) := by
  unfold gatesV
  rw [List.filter_map, List.length_map, List.filter_filter]
  refine (flat_filter_le _ (fun _ => 2 * m + d) ls ?_).trans ?_
  · intro i h
    refine (layer_count_le (ls[i]) _ (fun g => g.u.2.val)
      (Finset.range (2 * m + d)) ?_ ?_).trans ?_
    · intro g hg h' hh hPg hPh he
      simp only [Bool.and_eq_true, Function.comp_apply] at hPg hPh
      exact cross_share ((ls[i]).adjacent g hg) ((ls[i]).adjacent h' hh) hPg.1 hPh.1 he
    · intro g hg hP
      simp only [Bool.and_eq_true, Function.comp_apply] at hP
      have hv := hP.2
      simp only [inV, decide_eq_true_eq] at hv
      have hcf := cross_facts ((ls[i]).adjacent g hg) hP.1
      rw [Finset.mem_range]
      omega
    · rw [Finset.card_range]
  · rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    exact Nat.mul_le_mul_right _ hd

/-! ## The backward light cone of `A ∪ B` -/

variable {L : ℕ}

open Classical in
/-- Sites at the input of `ls` from which a chain of gates reaches `S` at the output. -/
def past : List (Layer L) → Finset (Site L) → Finset (Site L)
  | [], S => S
  | l :: ls, S => past ls S ∪ Finset.univ.filter fun w =>
      ∃ g ∈ l.gates, g.touches w ∧ (g.u ∈ past ls S ∨ g.v ∈ past ls S)

open Classical in
/-- A gate occurrence in the backward light cone of `S`: it touches a site
that reaches `S` through the later layers. -/
def inCone (ls : List (Layer L)) (S : Finset (Site L)) (x : ℕ × Gate (Site L)) : Bool :=
  decide (x.2.u ∈ past (ls.drop (x.1 + 1)) S ∨ x.2.v ∈ past (ls.drop (x.1 + 1)) S)

/-- `ls'` keeps every gate of the backward light cone of `S` in `ls`, in place,
and may change every other gate. This is the resampling of `U_C` in Liu et
al., Eq. (1), where the gates outside the light cone of `A ∪ B` are redrawn. -/
def Resample (ls ls' : List (Layer L)) (S : Finset (Site L)) : Prop :=
  ls'.length = ls.length ∧ ∀ (ℓ : ℕ) (h : ℓ < ls.length) (h' : ℓ < ls'.length),
    (ls'[ℓ]).gates.filter (fun g => inCone ls S (ℓ, g)) =
      (ls[ℓ]).gates.filter (fun g => inCone ls S (ℓ, g))

theorem resample_refl (ls : List (Layer L)) (S : Finset (Site L)) : Resample ls ls S :=
  ⟨rfl, fun _ _ _ => rfl⟩

theorem subset_past (ls : List (Layer L)) (S : Finset (Site L)) : S ⊆ past ls S := by
  induction ls with
  | nil => exact Finset.Subset.refl S
  | cons l ls ih => exact ih.trans Finset.subset_union_left

/-- Gates outside the light cone of `A ∪ B` act inside `C`. -/
theorem noncone_sites {ls : List (Layer (Comb.L m))} {x : ℕ × Gate (Point m)}
    (hx : inCone ls (A m ∪ B m) x = false) : x.2.u ∈ C m ∧ x.2.v ∈ C m := by
  simp only [inCone, decide_eq_false_iff_not, not_or] at hx
  have h1 : x.2.u ∉ A m ∪ B m := fun h => hx.1 (subset_past _ _ h)
  have h2 : x.2.v ∉ A m ∪ B m := fun h => hx.2 (subset_past _ _ h)
  simp only [A, B, C, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2 ⊢
  omega

private theorem past_drop_succ (ls : List (Layer L)) (S : Finset (Site L)) (j : ℕ) :
    past (ls.drop (j + 1)) S ⊆ past (ls.drop j) S := by
  rw [← List.tail_drop]
  cases ls.drop j with
  | nil => exact Finset.Subset.refl _
  | cons l rest => exact Finset.subset_union_left

private theorem past_drop_mono (ls : List (Layer L)) (S : Finset (Site L)) {j k : ℕ}
    (hjk : j ≤ k) : past (ls.drop k) S ⊆ past (ls.drop j) S := by
  induction k, hjk using Nat.le_induction with
  | base => exact Finset.Subset.refl _
  | succ k _ ih => exact (past_drop_succ ls S k).trans ih

private theorem mem_past_drop {ls : List (Layer L)} {S : Finset (Site L)} {i : ℕ}
    (hi : i < ls.length) {g : Gate (Site L)} (hg : g ∈ (ls[i]).gates)
    (hc : g.u ∈ past (ls.drop (i + 1)) S ∨ g.v ∈ past (ls.drop (i + 1)) S) {w : Site L}
    (hw : g.touches w) : w ∈ past (ls.drop i) S := by
  rw [List.drop_eq_getElem_cons hi, past]
  refine Finset.mem_union_right _ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨g, hg, hw, hc⟩

/-- The light cone is closed under earlier neighbours, also in the resampled circuit. -/
private theorem closedCone {ls ls' : List (Layer L)} {S : Finset (Site L)}
    (hr : Resample ls ls' S) : Closed (flat ls') (fun x => inCone ls S x = true) := by
  unfold Closed
  refine (flat_pairwise ls').imp_of_mem fun {x y} _ hy hxy hcy hna => ?_
  have hlt : x.1 < y.1 := lt_of_le_of_ne hxy.1 (fun e => hna (hxy.2 e))
  obtain ⟨hyl', hyg'⟩ := mem_flat.mp hy
  have hyl : y.1 < ls.length := hr.1 ▸ hyl'
  have hyg : y.2 ∈ (ls[y.1]).gates := by
    have hmem : y.2 ∈ (ls'[y.1]).gates.filter (fun g => inCone ls S (y.1, g)) :=
      List.mem_filter.mpr ⟨hyg', hcy⟩
    rw [hr.2 y.1 hyl hyl'] at hmem
    exact (List.mem_filter.mp hmem).1
  have hc : y.2.u ∈ past (ls.drop (y.1 + 1)) S ∨ y.2.v ∈ past (ls.drop (y.1 + 1)) S := by
    simpa [inCone] using hcy
  obtain ⟨w, hwx, hwy⟩ := share_site hna
  have hw := past_drop_mono ls S (show x.1 + 1 ≤ y.1 from hlt) (mem_past_drop hyl hyg hc hwy)
  simp only [inCone, decide_eq_true_eq]
  rcases hwx with rfl | rfl
  · exact Or.inl hw
  · exact Or.inr hw

/-- The filtered gates of a circuit depend only on the filtered gates of each layer. -/
private theorem filter_flat_eq (Q : ℕ × Gate (Site L) → Bool) {ls ls' : List (Layer L)}
    (hlen : ls'.length = ls.length)
    (h : ∀ (ℓ : ℕ) (h : ℓ < ls.length) (h' : ℓ < ls'.length),
      (ls'[ℓ]).gates.filter (fun g => Q (ℓ, g)) = (ls[ℓ]).gates.filter (fun g => Q (ℓ, g))) :
    (flat ls').filter Q = (flat ls).filter Q := by
  have key : ∀ (ks : List (Layer L)), (flat ks).filter Q =
      ((ks.zipIdx.map fun p => (p.1.gates.filter fun g => Q (p.2, g), p.2)).flatMap
        fun q => q.1.map fun g => (q.2, g)) := by
    intro ks
    rw [Circuit.flat, List.filter_flatMap, List.flatMap_map]
    congr 1
    funext p
    rw [List.filter_map]
    rfl
  rw [key, key]
  congr 1
  apply List.ext_getElem
  · simp [hlen]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
    rw [h i (by simpa using h2) (by simpa using h1)]

private theorem filter_cone_eq {ls ls' : List (Layer L)} {S : Finset (Site L)}
    (hr : Resample ls ls' S) : (flat ls').filter (inCone ls S) = (flat ls).filter (inCone ls S) :=
  filter_flat_eq _ hr.1 hr.2

/-- The light cone runs first, then the gates outside it. -/
theorem evolve_cone {ls ls' : List (Layer L)} {S : Finset (Site L)} (hr : Resample ls ls' S)
    (φ : Wave (Site L)) :
    evolve ls' φ = run (((flat ls').filter fun x => !inCone ls S x).map Prod.snd)
      (run (((flat ls).filter (inCone ls S)).map Prod.snd) φ) := by
  rw [evolve_eq_run, run_filter _ _ (closedCone hr)]
  simp only [Bool.decide_eq_true]
  rw [filter_cone_eq hr]

/-- Resampling outside the light cone of `A ∪ B` keeps the upper cone. -/
theorem resample_T {ls ls' : List (Layer (Comb.L m))} (hd : ls.length ≤ d)
    (hr : Resample ls ls' (A m ∪ B m)) : gatesT m d ls' = gatesT m d ls := by
  have hT : ∀ x : ℕ × Gate (Point m), inT m d x = true → inCone ls (A m ∪ B m) x = true := by
    intro x hx
    simp only [inT, decide_eq_true_eq] at hx
    simp only [inCone, decide_eq_true_eq]
    left
    apply subset_past
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have e : ∀ ks : List (Layer (Comb.L m)), (flat ks).filter (inT m d) =
      ((flat ks).filter (inCone ls (A m ∪ B m))).filter (inT m d) := by
    intro ks
    rw [List.filter_filter]
    apply List.filter_congr
    intro x _
    cases h : inT m d x
    · rfl
    · simp [hT x h]
  unfold gatesT
  rw [e ls', e ls, filter_cone_eq hr]

/-- Resampling outside the light cone of `A ∪ B` keeps the rest. -/
theorem resample_Rest {ls ls' : List (Layer (Comb.L m))} (hd : ls.length ≤ d)
    (hr : Resample ls ls' (A m ∪ B m)) : gatesRest m d ls' = gatesRest m d ls := by
  have hR : ∀ x : ℕ × Gate (Point m), x.1 < d → inRest m d x = true →
      inCone ls (A m ∪ B m) x = true := by
    intro x hlt hx
    have := rest_rows hx
    simp only [inCone, decide_eq_true_eq]
    left
    apply subset_past
    simp only [A, B, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have e : ∀ ks : List (Layer (Comb.L m)), ks.length ≤ d → (flat ks).filter (inRest m d) =
      ((flat ks).filter (inCone ls (A m ∪ B m))).filter (inRest m d) := by
    intro ks hks
    rw [List.filter_filter]
    apply List.filter_congr
    intro x hx
    have hlt : x.1 < d := lt_of_lt_of_le (mem_flat.mp hx).1 hks
    cases h : inRest m d x
    · rfl
    · simp [hR x hlt h]
  unfold gatesRest
  rw [e ls' (hr.1.trans_le hd), e ls hd, filter_cone_eq hr]

end A43.Strip
