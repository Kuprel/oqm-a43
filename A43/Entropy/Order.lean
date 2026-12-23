import A43.Entropy.Twirl

/-!
# Moving a closed set of operations to the front

Operations on disjoint pairs commute. If a set of operations contains every
earlier operation sharing a site with one of its members, it can be carried out
first, and the rest afterwards in the original order.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

/-- Two edges share no site. -/
def Free {V : Type} (e f : V × V) : Prop :=
  e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2

theorem Free.symm {V : Type} {e f : V × V} (h : Free e f) : Free f e :=
  ⟨h.1.symm, h.2.2.1.symm, h.2.1.symm, h.2.2.2.symm⟩

section generic
variable {τ E S : Type} {op : E → S → S} {R : E → E → Prop}

/-- Every earlier operation that does not commute with a kept one is kept. -/
def Front (R : E → E → Prop) (keep : τ × E → Prop) (xs : List (τ × E)) : Prop :=
  xs.Pairwise fun x y => keep y → ¬ R x.2 y.2 → keep x

/-- Carry out a list of tagged operations in order. -/
def go (op : E → S → S) (xs : List (τ × E)) (a : S) : S := xs.foldl (fun a x => op x.2 a) a

theorem go_append (xs ys : List (τ × E)) (a : S) : go op (xs ++ ys) a = go op ys (go op xs a) := by
  simp [go, List.foldl_append]

theorem go_comm (hR : ∀ e f, R e f → ∀ a, op f (op e a) = op e (op f a)) {x : τ × E} :
    ∀ (ys : List (τ × E)), (∀ y ∈ ys, R x.2 y.2) → ∀ a, go op ys (op x.2 a) = op x.2 (go op ys a)
  | [], _, _ => rfl
  | y :: ys, h, a => by
    have hy := h y List.mem_cons_self
    show go op ys (op y.2 (op x.2 a)) = op x.2 (go op ys (op y.2 a))
    rw [hR _ _ hy, go_comm hR ys fun z hz => h z (List.mem_cons_of_mem _ hz)]

theorem go_front (hR : ∀ e f, R e f → ∀ a, op f (op e a) = op e (op f a))
    (keep : τ × E → Prop) [DecidablePred keep] {xs : List (τ × E)} (h : Front R keep xs) (a : S) :
    go op xs a = go op (xs.filter fun x => !decide (keep x))
      (go op (xs.filter fun x => decide (keep x)) a) := by
  induction xs generalizing a with
  | nil => rfl
  | cons x xs ih =>
    rw [Front, List.pairwise_cons] at h
    obtain ⟨hx, hxs⟩ := h
    by_cases hk : keep x
    · simp only [List.filter_cons, hk, decide_true, Bool.not_true, if_true, Bool.false_eq_true,
        if_false]
      exact ih hxs (op x.2 a)
    · simp only [List.filter_cons, hk, decide_false, Bool.not_false, if_true, Bool.false_eq_true,
        if_false]
      show go op xs (op x.2 a) = go op _ (op x.2 (go op _ a))
      rw [ih hxs]
      congr 1
      refine go_comm hR _ (fun y hy => ?_) a
      obtain ⟨hy1, hy2⟩ := List.mem_filter.mp hy
      by_contra hna
      exact hk (hx y hy1 (of_decide_eq_true hy2) hna)

/-- The same for the reversed list: the kept operations come last. -/
theorem go_back (hR : ∀ e f, R e f → ∀ a, op f (op e a) = op e (op f a))
    (hs : ∀ e f, R e f → R f e)
    (keep : τ × E → Prop) [DecidablePred keep] {xs : List (τ × E)} (h : Front R keep xs) (a : S) :
    go op xs.reverse a = go op (xs.filter fun x => decide (keep x)).reverse
      (go op (xs.filter fun x => !decide (keep x)).reverse a) := by
  have h' : Front R (fun x => ¬ keep x) xs.reverse := by
    rw [Front, List.pairwise_reverse]
    exact h.imp fun {x y} hxy hx hR' hy => hx (hxy hy fun h'' => hR' (hs _ _ h''))
  rw [go_front hR (fun x => ¬ keep x) h' a, List.filter_reverse, List.filter_reverse]
  congr 3
  · funext x
    by_cases hk : keep x <;> simp [hk]
  · exact List.filter_congr fun x _ => by by_cases hk : keep x <;> simp [hk]

end generic

/-! ### Averaged gates on disjoint pairs commute -/

variable {V : Type} [Fintype V] [DecidableEq V]

theorem level_comm {e f : V × V} (h : Free e f) (b c : Bool) (S : Spins V) :
    level e b (level f c S) = level f c (level e b S) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  funext w
  unfold level
  by_cases p : w = e.1 ∨ w = e.2
  · have q : ¬ (w = f.1 ∨ w = f.2) := by
      rintro (q | q) <;> rcases p with p | p
      exacts [h1 (p ▸ q), h3 (p ▸ q), h2 (p ▸ q), h4 (p ▸ q)]
    rw [if_pos p, if_neg q, if_pos p]
  · rw [if_neg p]
    by_cases q : w = f.1 ∨ w = f.2
    · rw [if_pos q, if_pos q]
    · rw [if_neg q, if_neg q, if_neg p]

theorem level_free {e f : V × V} (h : Free e f) (b : Bool) (S : Spins V) :
    level e b S f.1 = S f.1 ∧ level e b S f.2 = S f.2 := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  constructor
  · rw [level, if_neg]
    rintro (p | p)
    exacts [h1 p.symm, h3 p.symm]
  · rw [level, if_neg]
    rintro (p | p)
    exacts [h2 p.symm, h4 p.symm]

theorem pull_comm {e f : V × V} (h : Free e f) (g : Spins V → ℝ) :
    pull e (pull f g) = pull f (pull e g) := by
  funext S
  have h1 := level_free h
  have h2 := level_free h.symm
  unfold pull
  simp only [(h1 _ _).1, (h1 _ _).2, (h2 _ _).1, (h2 _ _).2, level_comm h]
  split_ifs <;> ring

theorem push_comm {e f : V × V} (h : Free e f) (a : Spins V → ℝ) :
    push e (push f a) = push f (push e a) := by
  funext T
  show ∑ S, push f a S * pull e _ S = ∑ S, push e a S * pull f _ S
  rw [sum_push, sum_push, pull_comm h]

end A43.Entropy
