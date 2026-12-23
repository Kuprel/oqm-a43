import A43.Frontier
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi

/-!
# Weights on swap words

A swap word assigns a bit to every site, `true` where the two copies are
swapped. An averaged two-qubit gate leaves a word alone if its two sites
agree and otherwise replaces it by `2/5` times the sum of the two words that
agree there. `push` moves weights on words and `pull` moves functions of a
word; they are dual. The file proves

* the pairing bound, so that no word ever has weight above one,
* the gain and loss inequalities for disagreeing edges, with base
  `θ = (5/4)^(1/4)`,
* one relaxation step for the total weight.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset

variable {V : Type} [Fintype V] [DecidableEq V]

abbrev Spins (V : Type) := V → Bool

/-- Give both ends of an edge the bit `b`. -/
def level (e : V × V) (b : Bool) (S : Spins V) : Spins V :=
  fun w => if w = e.1 ∨ w = e.2 then b else S w

/-- Action of an averaged gate on functions of a word. -/
def pull (e : V × V) (f : Spins V → ℝ) (S : Spins V) : ℝ :=
  if S e.1 = S e.2 then f S else 2 / 5 * (f (level e false S) + f (level e true S))

/-- Action of an averaged gate on weights. -/
def push (e : V × V) (a : Spins V → ℝ) (T : Spins V) : ℝ :=
  ∑ S, a S * pull e (fun S' => if S' = T then 1 else 0) S

def pulls (l : List (V × V)) (f : Spins V → ℝ) : Spins V → ℝ := l.foldr pull f
def pushes (l : List (V × V)) (a : Spins V → ℝ) : Spins V → ℝ := l.foldl (fun a e => push e a) a

@[simp] theorem pulls_nil (f : Spins V → ℝ) : pulls [] f = f := rfl
@[simp] theorem pulls_cons (e : V × V) (l) (f : Spins V → ℝ) :
    pulls (e :: l) f = pull e (pulls l f) := rfl
@[simp] theorem pushes_nil (a : Spins V → ℝ) : pushes [] a = a := rfl
@[simp] theorem pushes_cons (e : V × V) (l) (a : Spins V → ℝ) :
    pushes (e :: l) a = pushes l (push e a) := rfl
theorem pushes_append (l l' : List (V × V)) (a : Spins V → ℝ) :
    pushes (l ++ l') a = pushes l' (pushes l a) := by
  simp [pushes, List.foldl_append]

theorem pull_mono {e : V × V} {f g : Spins V → ℝ} (h : ∀ S, f S ≤ g S) (S) :
    pull e f S ≤ pull e g S := by
  unfold pull
  split_ifs
  · exact h S
  · linarith [h (level e false S), h (level e true S)]

theorem pull_nonneg {e : V × V} {f : Spins V → ℝ} (h : ∀ S, 0 ≤ f S) (S) : 0 ≤ pull e f S := by
  unfold pull
  split_ifs
  · exact h S
  · linarith [h (level e false S), h (level e true S)]

theorem pull_sum {ι : Type} (s : Finset ι) (e : V × V) (c : ι → ℝ) (f : ι → Spins V → ℝ) (S) :
    pull e (fun S => ∑ i ∈ s, c i * f i S) S = ∑ i ∈ s, c i * pull e (f i) S := by
  unfold pull
  split_ifs
  · rfl
  · rw [← sum_add_distrib, mul_sum]
    exact sum_congr rfl fun i _ => by ring

/-- Duality of `push` and `pull`. -/
theorem sum_push (e : V × V) (a f : Spins V → ℝ) :
    ∑ T, push e a T * f T = ∑ S, a S * pull e f S := by
  have h : ∀ S, pull e f S =
      ∑ T, f T * pull e (fun S' => if S' = T then (1 : ℝ) else 0) S := by
    intro S
    rw [← pull_sum]
    congr 1
    funext S'
    simp
  simp only [push, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  rw [h, mul_sum]
  exact sum_congr rfl fun T _ => by ring

theorem sum_pushes (l : List (V × V)) (a f : Spins V → ℝ) :
    ∑ T, pushes l a T * f T = ∑ S, a S * pulls l f S := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih => rw [pushes_cons, ih, sum_push, pulls_cons]

theorem push_nonneg {e : V × V} {a : Spins V → ℝ} (h : ∀ S, 0 ≤ a S) (T) : 0 ≤ push e a T :=
  sum_nonneg fun S _ => mul_nonneg (h S) (pull_nonneg (fun _ => by split_ifs <;> norm_num) S)

theorem pushes_nonneg {l : List (V × V)} {a : Spins V → ℝ} (h : ∀ S, 0 ≤ a S) (T) :
    0 ≤ pushes l a T := by
  induction l generalizing a with
  | nil => exact h T
  | cons e l ih => exact ih (push_nonneg h)

/-! ### The pairing bound -/

/-- A product over the sites, with the two sites of an edge taken out. -/
theorem prod_pair {e : V × V} (he : e.1 ≠ e.2) (F : V → ℝ) :
    ∏ w, F w = F e.1 * F e.2 * ∏ w ∈ univ \ {e.1, e.2}, F w := by
  rw [← Finset.prod_pair he, mul_comm]
  exact (prod_sdiff (subset_univ _)).symm

theorem prod_level {e : V × V} (S : Spins V) (b : Bool) (F : V → Bool → ℝ) :
    ∏ w ∈ univ \ {e.1, e.2}, F w (level e b S w) = ∏ w ∈ univ \ {e.1, e.2}, F w (S w) := by
  refine prod_congr rfl fun w hw => ?_
  simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_singleton] at hw
  rw [level, if_neg hw]

@[simp] theorem level_fst (e : V × V) (b) (S : Spins V) : level e b S e.1 = b := by simp [level]
@[simp] theorem level_snd (e : V × V) (b) (S : Spins V) : level e b S e.2 = b := by simp [level]

/-- The overlap `2^-|S Δ T|` of two swap words. -/
def kap (S T : Spins V) : ℝ := ∏ v, if S v = T v then 1 else 1 / 2

theorem kap_nonneg (S T : Spins V) : 0 ≤ kap S T :=
  prod_nonneg fun v _ => by split_ifs <;> norm_num

theorem kap_self (S : Spins V) : kap S S = 1 := by simp [kap]

/-- The averaged gate is self-adjoint for the overlap. -/
theorem pull_kap {e : V × V} (he : e.1 ≠ e.2) (S T : Spins V) :
    pull e (kap S) T = pull e (fun S' => kap S' T) S := by
  have h : ∀ S' T' : Spins V, kap S' T' = (if S' e.1 = T' e.1 then 1 else 1 / 2) *
      (if S' e.2 = T' e.2 then 1 else 1 / 2) *
      ∏ w ∈ univ \ {e.1, e.2}, if S' w = T' w then (1 : ℝ) else 1 / 2 := fun S' T' =>
    Entropy.prod_pair he _
  have h1 : ∀ b, ∏ w ∈ univ \ {e.1, e.2}, (if S w = level e b T w then (1 : ℝ) else 1 / 2) =
      ∏ w ∈ univ \ {e.1, e.2}, if S w = T w then (1 : ℝ) else 1 / 2 := fun b =>
    prod_level T b fun w c => if S w = c then 1 else 1 / 2
  have h2 : ∀ b, ∏ w ∈ univ \ {e.1, e.2}, (if level e b S w = T w then (1 : ℝ) else 1 / 2) =
      ∏ w ∈ univ \ {e.1, e.2}, if S w = T w then (1 : ℝ) else 1 / 2 := fun b =>
    prod_level S b fun w c => if c = T w then 1 else 1 / 2
  unfold pull
  simp only [h, h1, h2, level_fst, level_snd]
  generalize ∏ w ∈ univ \ {e.1, e.2}, (if S w = T w then (1 : ℝ) else 1 / 2) = r
  cases S e.1 <;> cases S e.2 <;> cases T e.1 <;> cases T e.2 <;> simp <;> ring

theorem pull_const_le {e : V × V} {c : ℝ} (hc : 0 ≤ c) (S : Spins V) :
    pull e (fun _ => c) S ≤ c := by
  unfold pull
  split_ifs <;> linarith

/-- Every overlap with the weighted sum is at most one. -/
def Paired (a : Spins V → ℝ) : Prop := ∀ S, ∑ T, a T * kap S T ≤ 1

theorem Paired.push {e : V × V} (he : e.1 ≠ e.2) {a : Spins V → ℝ} (h : Paired a) :
    Paired (push e a) := by
  intro S
  rw [sum_push]
  have h1 : ∑ T, a T * pull e (kap S) T = pull e (fun S' => ∑ T, a T * kap S' T) S := by
    rw [pull_sum univ e a (fun T S' => kap S' T) S]
    exact sum_congr rfl fun T _ => by rw [pull_kap he]
  rw [h1]
  exact (pull_mono h S).trans (pull_const_le zero_le_one S)

theorem Paired.pushes {l : List (V × V)} (hl : ∀ e ∈ l, e.1 ≠ e.2) {a : Spins V → ℝ}
    (h : Paired a) : Paired (pushes l a) := by
  induction l generalizing a with
  | nil => exact h
  | cons e l ih =>
    exact ih (fun e he => hl e (List.mem_cons_of_mem _ he)) (h.push (hl e List.mem_cons_self))

theorem Paired.le_one {a : Spins V → ℝ} (h : Paired a) (ha : ∀ S, 0 ≤ a S) (S) : a S ≤ 1 :=
  calc a S = a S * kap S S := by rw [kap_self, mul_one]
    _ ≤ ∑ T, a T * kap S T :=
      single_le_sum (f := fun T => a T * kap S T)
        (fun T _ => mul_nonneg (ha T) (kap_nonneg S T)) (mem_univ S)
    _ ≤ 1 := h S

/-! ### Disagreeing edges -/

/-- `(5/4)^(1/4)`. -/
def θ : ℝ := (5 / 4 : ℝ) ^ (1 / 4 : ℝ)

theorem θ_pow : θ ^ 4 = 5 / 4 := by
  rw [θ, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  norm_num

theorem one_lt_θ : 1 < θ := Real.one_lt_rpow (by norm_num) (by norm_num)
theorem θ_pos : 0 < θ := zero_lt_one.trans one_lt_θ
theorem log_θ_pos : 0 < Real.log θ := Real.log_pos one_lt_θ
/-- Number of edges of `H` on which a word disagrees. -/
def dis (H : Finset (V × V)) (S : Spins V) : ℕ := (H.filter fun e => S e.1 ≠ S e.2).card

/-- At most four edges of the graph at each site. -/
def Deg4 (G : Finset (V × V)) : Prop :=
  ∀ w, (G.filter fun e => e.1 = w ∨ e.2 = w).card ≤ 4

theorem dis_erase {H : Finset (V × V)} {e : V × V} {S : Spins V} (h : S e.1 = S e.2) :
    dis (H.erase e) S = dis H S := by
  unfold dis
  congr 1
  ext e'
  simp only [mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨_, h1⟩, h2⟩
    exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨⟨fun he => h2 (he ▸ h), h1⟩, h2⟩

theorem dis_le_erase (H : Finset (V × V)) (e : V × V) (S : Spins V) :
    dis H S ≤ dis (H.erase e) S + 1 := by
  unfold dis
  rw [filter_erase]
  have := pred_card_le_card_erase (s := H.filter fun e => S e.1 ≠ S e.2) (a := e)
  omega

/-- Changing one end of `e` changes the state of at most three other edges. -/
theorem dis_flip {G H : Finset (V × V)} (hG : Deg4 G) (hH : H ⊆ G) {e : V × V} (he : e ∈ G)
    {S T : Spins V} {w : V} (hw : e.1 = w ∨ e.2 = w) (hST : ∀ v, v ≠ w → S v = T v) :
    dis (H.erase e) S ≤ dis (H.erase e) T + 3 := by
  unfold dis
  have hsub : ((H.erase e).filter fun e => S e.1 ≠ S e.2) ⊆
      ((H.erase e).filter fun e => T e.1 ≠ T e.2) ∪
        (G.filter fun e => e.1 = w ∨ e.2 = w).erase e := by
    intro f hf
    simp only [mem_filter, mem_erase, mem_union] at hf ⊢
    by_cases h : f.1 = w ∨ f.2 = w
    · exact Or.inr ⟨hf.1.1, hH hf.1.2, h⟩
    · push Not at h
      exact Or.inl ⟨hf.1, by rw [← hST _ h.1, ← hST _ h.2]; exact hf.2⟩
  have hc := (card_le_card hsub).trans (card_union_le _ _)
  have h3 : ((G.filter fun e => e.1 = w ∨ e.2 = w).erase e).card ≤ 3 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨he, hw⟩)]
    have := hG w
    omega
  omega

theorem level_flip {e : V × V} {S : Spins V} (h : S e.1 ≠ S e.2) (b : Bool) :
    ∃ w, (e.1 = w ∨ e.2 = w) ∧ ∀ v, v ≠ w → level e b S v = S v := by
  by_cases hb : S e.1 = b
  · refine ⟨e.2, Or.inr rfl, fun v hv => ?_⟩
    unfold level
    split_ifs with h1
    · rcases h1 with h1 | h1
      · rw [h1, hb]
      · exact absurd h1 hv
    · rfl
  · refine ⟨e.1, Or.inl rfl, fun v hv => ?_⟩
    unfold level
    split_ifs with h1
    · rcases h1 with h1 | h1
      · exact absurd h1 hv
      · rw [h1]
        revert h hb
        cases S e.1 <;> cases S e.2 <;> cases b <;> simp
    · rfl

/-- Gain of one gate. -/
theorem pull_gain {G H : Finset (V × V)} (hG : Deg4 G) (hH : H ⊆ G) {e : V × V} (he : e ∈ G)
    (S : Spins V) : pull e (fun S => θ ^ dis H S) S ≤ θ ^ dis (H.erase e) S := by
  unfold pull
  split_ifs with h
  · rw [dis_erase h]
  · have key : ∀ b, θ ^ dis H (level e b S) ≤ θ ^ 3 * θ ^ dis (H.erase e) S := by
      intro b
      obtain ⟨w, hw, hwS⟩ := level_flip h b
      rw [← dis_erase (H := H) (e := e) (S := level e b S) (by simp), ← pow_add, add_comm]
      exact pow_le_pow_right₀ one_lt_θ.le (dis_flip hG hH he hw hwS)
    have h3 : θ ^ 3 ≤ 5 / 4 := by
      rw [← θ_pow]
      exact pow_le_pow_right₀ one_lt_θ.le (by norm_num)
    have hp : 0 < θ ^ dis (H.erase e) S := pow_pos θ_pos _
    nlinarith [key false, key true]

theorem pulls_gain {G H : Finset (V × V)} (hG : Deg4 G) (hH : H ⊆ G) {l : List (V × V)}
    (hl : ∀ e ∈ l, e ∈ G) (S : Spins V) :
    pulls l (fun S => θ ^ dis H S) S ≤ θ ^ dis (H \ l.toFinset) S := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih =>
    rw [pulls_cons]
    refine (pull_mono (ih fun e he => hl e (List.mem_cons_of_mem _ he)) S).trans ?_
    refine (pull_gain hG (sdiff_subset.trans hH) (hl e List.mem_cons_self) S).trans (le_of_eq ?_)
    congr 2
    ext f
    simp only [mem_erase, mem_sdiff, List.mem_toFinset, List.mem_cons]
    tauto

/-- If every edge of `H` is visited, the final disagreements on `H` are paid
for by lost weight. -/
theorem sum_gain {G H : Finset (V × V)} (hG : Deg4 G) (hH : H ⊆ G) {l : List (V × V)}
    (hl : ∀ e ∈ l, e ∈ G) (hHl : ∀ e ∈ H, e ∈ l) {a : Spins V → ℝ} (ha : ∀ S, 0 ≤ a S) :
    ∑ S, pushes l a S * θ ^ dis H S ≤ ∑ S, a S := by
  rw [sum_pushes]
  refine sum_le_sum fun S _ => mul_le_of_le_one_right (ha S) ?_
  refine (pulls_gain hG hH hl S).trans (le_of_eq ?_)
  have : H \ l.toFinset = ∅ := by
    rw [sdiff_eq_empty_iff_subset]
    exact fun e he => List.mem_toFinset.mpr (hHl e he)
  rw [this]
  simp [dis]

/-- Loss: every disagreeing edge that is visited costs a factor `θ`. -/
theorem pulls_loss {G : Finset (V × V)} (hG : Deg4 G) {l : List (V × V)}
    (hl : ∀ e ∈ l, e ∈ G) {H : Finset (V × V)} (hH : H ⊆ G) (hHl : ∀ e ∈ H, e ∈ l)
    (S : Spins V) : pulls l (fun _ => 1) S ≤ (θ ^ dis H S)⁻¹ := by
  induction l generalizing S H with
  | nil =>
    have : H = ∅ := eq_empty_of_forall_notMem fun e he => by simpa using hHl e he
    simp [this, dis]
  | cons e l ih =>
    have hG' := hl e List.mem_cons_self
    have hsub : H.erase e ⊆ G := (erase_subset _ _).trans hH
    have hvis : ∀ f ∈ H.erase e, f ∈ l := fun f hf => by
      have := hHl f (mem_of_mem_erase hf)
      rcases List.mem_cons.mp this with h | h
      · exact absurd h (ne_of_mem_erase hf)
      · exact h
    rw [pulls_cons]
    refine (pull_mono (ih (fun e he => hl e (List.mem_cons_of_mem _ he)) hsub hvis) S).trans ?_
    unfold pull
    split_ifs with h
    · exact le_of_eq (by simp only [dis_erase h])
    · have key : ∀ b, (θ ^ dis (H.erase e) (level e b S))⁻¹ ≤ 5 / 4 * (θ ^ dis H S)⁻¹ := by
        intro b
        obtain ⟨w, hw, hwS⟩ := level_flip h b
        have h1 := dis_flip hG hH hG' (S := S) (T := level e b S) hw (fun v hv => (hwS v hv).symm)
        have h2 := dis_le_erase H e S
        have h3 : θ ^ dis H S ≤ 5 / 4 * θ ^ dis (H.erase e) (level e b S) := by
          rw [← θ_pow, ← pow_add]
          exact pow_le_pow_right₀ one_lt_θ.le (by omega)
        rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (pow_pos θ_pos _) (pow_pos θ_pos _)]
        linarith
      linarith [key false, key true]

/-- If every word with weight disagrees on at least `m` visited edges, the
total weight drops by `θ^m`. -/
theorem sum_loss {G : Finset (V × V)} (hG : Deg4 G) {l : List (V × V)}
    (hl : ∀ e ∈ l, e ∈ G) {H : Finset (V × V)} (hH : H ⊆ G) (hHl : ∀ e ∈ H, e ∈ l)
    {a : Spins V → ℝ} (ha : ∀ S, 0 ≤ a S) {m : ℕ} (hm : ∀ S, a S ≠ 0 → m ≤ dis H S) :
    ∑ S, pushes l a S ≤ (θ ^ m)⁻¹ * ∑ S, a S := by
  have h := sum_pushes l a (fun _ => 1)
  simp only [mul_one] at h
  rw [h, mul_sum]
  refine sum_le_sum fun S _ => ?_
  rw [mul_comm]
  by_cases h0 : a S = 0
  · simp [h0]
  · refine mul_le_mul_of_nonneg_right ((pulls_loss hG hl hH hHl S).trans ?_) (ha S)
    exact inv_anti₀ (pow_pos θ_pos _) (pow_le_pow_right₀ one_lt_θ.le (hm S h0))

theorem pulls_one_le (l : List (V × V)) (S : Spins V) : pulls l (fun _ => 1) S ≤ 1 := by
  induction l generalizing S with
  | nil => simp
  | cons e l ih => exact (pull_mono ih S).trans (pull_const_le zero_le_one S)

/-! ### One relaxation step -/

/-- Mean number of disagreements against lost weight. -/
theorem mean_dis {a' : Spins V → ℝ} (ha' : ∀ S, 0 ≤ a' S) (hz : 0 < ∑ S, a' S) {H : Finset (V × V)}
    {Z : ℝ} (hZ : 0 < Z) (h : ∑ S, a' S * θ ^ dis H S ≤ Z) {v : ℝ} (hv : 0 ≤ v) :
    v * (∑ S, a' S * dis H S) / ∑ S, a' S ≤
      v / Real.log θ * (Real.log Z - Real.log (∑ S, a' S)) := by
  have h1 := Frontier.mean_energy a' (fun S => Real.log θ * dis H S)
    (Real.log Z - Real.log (∑ S, a' S)) ha' (by
      rw [Real.exp_sub, Real.exp_log hZ, Real.exp_log hz, mul_div_cancel₀ _ hz.ne']
      refine le_trans (le_of_eq (sum_congr rfl fun S _ => ?_)) h
      rw [mul_comm (Real.log θ), Real.exp_nat_mul, Real.exp_log θ_pos])
  have h2 : ∑ S, a' S * (Real.log θ * dis H S) = Real.log θ * ∑ S, a' S * dis H S := by
    rw [mul_sum]
    exact sum_congr rfl fun S _ => by ring
  rw [h2] at h1
  have hlog := log_θ_pos
  rw [mul_div_assoc, div_mul_eq_mul_div, mul_div_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hv
  rw [div_le_div_iff₀ hz hlog]
  linarith

/-- One step of relaxation. The words with weight are determined by the bit at `root` and by
their disagreements on `E`. The weights `Z₁` and `Z₂` before the step pay for the disagreements
on `H₁` and on `H₂`. With `W = log Z - log 2` and `τᵢ = vᵢ / log θ` the conclusion reads
`(1 + τ₁ + τ₂) W' ≤ |E \ H₁| + |E \ H₂| e^-v₁ + |E| e^-v₂ + τ₁ W₁ + τ₂ W₂`. -/
theorem relax {E H₁ H₂ : Finset (V × V)} {a' : Spins V → ℝ}
    (ha' : ∀ S, 0 ≤ a' S) (h1 : ∀ S, a' S ≤ 1) (hz : 0 < ∑ S, a' S) (P : Spins V → Prop)
    (hP : ∀ S, a' S ≠ 0 → P S) (root : V)
    (hcode : ∀ S T, P S → P T → S root = T root →
      (∀ e ∈ E, S e.1 = S e.2 ↔ T e.1 = T e.2) → S = T)
    {Z₁ Z₂ : ℝ} (hZ₁ : 0 < Z₁) (hg₁ : ∑ S, a' S * θ ^ dis H₁ S ≤ Z₁)
    (hZ₂ : 0 < Z₂) (hg₂ : ∑ S, a' S * θ ^ dis H₂ S ≤ Z₂)
    {v₁ v₂ : ℝ} (hv₁ : 0 ≤ v₁) (hv₂ : 0 ≤ v₂) :
    (1 + (v₁ / Real.log θ + v₂ / Real.log θ)) * (Real.log (∑ S, a' S) - Real.log 2) ≤
      (E \ H₁).card + (E \ H₂).card * Real.exp (-v₁) + E.card * Real.exp (-v₂) +
        v₁ / Real.log θ * (Real.log Z₁ - Real.log 2) +
        v₂ / Real.log θ * (Real.log Z₂ - Real.log 2) := by
  classical
  let X := {S : Spins V // P S}
  let code : X → Bool × Finset ↥E := fun S =>
    (S.1 root, univ.filter fun e => S.1 e.1.1 ≠ S.1 e.1.2)
  have hinj : Function.Injective code := by
    intro S T h
    apply Subtype.ext
    refine hcode S.1 T.1 S.2 T.2 (congrArg Prod.fst h) fun e he => ?_
    have h2 := congrArg (fun z => (⟨e, he⟩ : ↥E) ∈ z.2) h
    simp only [code, mem_filter, mem_univ, true_and, eq_iff_iff] at h2
    exact not_iff_not.mp h2
  let u : V × V → ℝ := fun e => if e ∈ H₂ then v₂ else if e ∈ H₁ then v₁ else 0
  let w : ↥E → ℝ := fun e => u e.1
  have hsumX : ∀ f : Spins V → ℝ, ∑ S : X, a' S.1 * f S.1 = ∑ S, a' S * f S := by
    intro f
    rw [← sum_subtype (univ.filter P) (by simp) (fun S => a' S * f S)]
    refine sum_subset (filter_subset _ _) fun S _ hS => ?_
    have : a' S = 0 := by
      by_contra h0
      exact hS (mem_filter.mpr ⟨mem_univ S, hP S h0⟩)
    rw [this, zero_mul]
  have hZX : ∑ S : X, a' S.1 = ∑ S, a' S := by simpa using hsumX fun _ => 1
  have hent := Frontier.log_weight (fun S : X => a' S.1) (fun S => ∑ e ∈ (code S).2, w e)
    (Real.log 2 + ∑ e, Real.exp (-w e)) (fun S => ha' _) (fun S => h1 _) (hZX ▸ hz)
    (Frontier.code_weight code w hinj)
  have x1 := Real.exp_pos (-v₁)
  have x2 := Real.exp_pos (-v₂)
  have hwE : ∑ e, Real.exp (-w e) ≤
      (E \ H₁).card + (E \ H₂).card * Real.exp (-v₁) + E.card * Real.exp (-v₂) := by
    have h2 : ∑ e, Real.exp (-w e) = ∑ e ∈ E, Real.exp (-u e) :=
      sum_coe_sort E fun e => Real.exp (-u e)
    have h3 : ∀ e ∈ E, Real.exp (-u e) ≤ (if e ∉ H₁ then 1 else 0) +
        (if e ∉ H₂ then Real.exp (-v₁) else 0) + Real.exp (-v₂) := by
      intro e _
      by_cases c2 : e ∈ H₂ <;> by_cases c1 : e ∈ H₁ <;> simp [u, c2, c1] <;> linarith
    refine (h2.le.trans (sum_le_sum h3)).trans (le_of_eq ?_)
    rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, filter_notMem_eq_sdiff,
      filter_notMem_eq_sdiff]
    simp only [sum_const, nsmul_eq_mul, mul_one]
  have hwdis : ∀ S : X, ∑ e ∈ (code S).2, w e ≤ v₁ * dis H₁ S.1 + v₂ * dis H₂ S.1 := by
    intro S
    have h2 : ∑ e ∈ (code S).2, w e = ∑ e ∈ E.filter (fun e => S.1 e.1 ≠ S.1 e.2), u e := by
      show ∑ e ∈ univ.filter (fun e : ↥E => S.1 e.1.1 ≠ S.1 e.1.2), u e.1 = _
      rw [sum_filter, sum_filter]
      exact sum_coe_sort E fun e => if S.1 e.1 ≠ S.1 e.2 then u e else 0
    have h3 : ∀ e, u e ≤ (if e ∈ H₁ then v₁ else 0) + (if e ∈ H₂ then v₂ else 0) := by
      intro e
      by_cases c2 : e ∈ H₂ <;> by_cases c1 : e ∈ H₁ <;> simp [u, c2, c1, hv₁]
    have h4 : ∀ (F : Finset (V × V)) (c : ℝ), 0 ≤ c →
        ∑ e ∈ E.filter (fun e => S.1 e.1 ≠ S.1 e.2), (if e ∈ F then c else 0) ≤ c * dis F S.1 := by
      intro F c hc
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
      refine mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card fun e he => ?_)) hc
      obtain ⟨h5, h6⟩ := mem_filter.mp he
      exact mem_filter.mpr ⟨h6, (mem_filter.mp h5).2⟩
    rw [h2]
    refine (sum_le_sum fun e _ => h3 e).trans ?_
    rw [sum_add_distrib]
    exact add_le_add (h4 H₁ v₁ hv₁) (h4 H₂ v₂ hv₂)
  have hE : (∑ S : X, a' S.1 * ∑ e ∈ (code S).2, w e) / ∑ S : X, a' S.1 ≤
      v₁ * (∑ S, a' S * dis H₁ S) / (∑ S, a' S) + v₂ * (∑ S, a' S * dis H₂ S) / ∑ S, a' S := by
    rw [hZX, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hz.le
    calc _ ≤ ∑ S : X, a' S.1 * (v₁ * dis H₁ S.1 + v₂ * dis H₂ S.1) :=
          sum_le_sum fun S _ => mul_le_mul_of_nonneg_left (hwdis S) (ha' _)
      _ = ∑ S, a' S * (v₁ * dis H₁ S + v₂ * dis H₂ S) :=
          hsumX fun S => v₁ * dis H₁ S + v₂ * dis H₂ S
      _ = _ := by
          rw [mul_sum, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl fun S _ => by ring
  have m1 := mean_dis ha' hz hZ₁ hg₁ hv₁
  have m2 := mean_dis ha' hz hZ₂ hg₂ hv₂
  rw [hZX] at hent hE
  nlinarith

end A43.Entropy
