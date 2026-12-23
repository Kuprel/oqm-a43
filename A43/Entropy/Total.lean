import A43.Entropy.Fine
import A43.Entropy.Random

/-!
# The mean norm decays exponentially in the width

The filters of the interfaces add up to one. Each interface contributes a small
factor for every selected pair of tiles, and this beats the number of interfaces.
-/
set_option linter.unusedSectionVars false

noncomputable section
namespace A43.Entropy

open Finset Matrix Circuit Clifford

variable {t : Tiling} {c : Scale} {η v₀ v₁ v₂ : ℝ}
variable {layer : ℕ → List (Site t.L × Site t.L)} {d : ℕ}
variable {ι : Type} [Fintype ι] {mat : ι → Matrix Pair Pair ℂ}

theorem disjoint_AB (t : Tiling) : Disjoint (keptA t) (measB t) := by
  refine disjoint_left.mpr fun x h1 h2 => ?_
  have h3 := (mem_filter.mp h1).2
  have h4 := (mem_filter.mp h2).2.2
  omega

/-- The mean norm of one term. -/
theorem mean_term (hU : Uniform mat) {U : Op t.L d → Matrix Pair Pair ℂ}
    (hF' : ∀ o, (U o)ᴴ * U o = 1) (h : Sched layer d) (hd : 0 < d) (hT : c.T ≤ d)
    (hb : t.b = c.b) (hc : Fine c η v₀ v₁ v₂) {Q : Finset (Interface.Pt × Interface.Pt)}
    (hQ : ∀ q ∈ Q, Pair' t q.1 q.2)
    (hfar : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 5 ≤ |q.1.1 - q'.1.1| ∨ 5 ≤ |q.1.2 - q'.1.2|)
    {F : Finset Interface.Pt} (hF : F ⊆ Interface.tiles t.w t.k)
    (hvF : ∀ q ∈ Q, q.2.2 ≠ 0 → q.2 ∈ F) {κ : ↥Q → ℕ} (hκ : ∀ j, κ j ∈ opts t c j.1.1)
    (φ : Wave (Site t.L)) :
    mean (fun ω : Op t.L d → ι => N (keptA t) (measB t)
      (ind (univ.biUnion fun j : ↥Q => hits t c j.1.1 (κ j))
        (goneAll t c (fun j : ↥Q => j.1.1) F κ)) (final mat layer hd U φ ω)) ≤
      (∏ j : ↥Q, √(cost t c v₁ v₂ j.1.1 (κ j))) * (norm2 φ).re := by
  classical
  have hsq : √(∏ j : ↥Q, cost t c v₁ v₂ j.1.1 (κ j)) =
      ∏ j : ↥Q, √(cost t c v₁ v₂ j.1.1 (κ j)) :=
    Real.sqrt_prod _ fun j _ => cost_nonneg t c v₁ v₂ _ _
  rw [← hsq]
  have hκ' : ∀ j, κ j ≤ 2 ^ c.q := fun j => opts_le t c (hκ j)
  have hclose : ∀ i j : ↥Q, |i.1.1.1 - j.1.1.1| ≤ 4 → |i.1.1.2 - j.1.1.2| ≤ 4 → i = j := by
    intro i j h1 h2
    by_contra hne
    rcases hfar i.1 i.2 j.1 j.2 fun h => hne (Subtype.ext h) with h3 | h3 <;> omega
  set R : ↥Q → Region := fun j => region t c j.1.1 j.1.2 (κ j) with hR
  refine mean_final_le hU h hd hF' (h.front_kept R univ.toList d) (fun ψ => ?_) φ
  refine term_bound (T := d) (R := R) (H := fun j : ↥Q => hits t c j.1.1 (κ j)) hU
    (fun x => hF' (toOp hd x)) h
    (by have := t.hL; have := t.hb; omega) (disjoint_AB t) (fun i j hij => ?_)
    (fun j => (region_size hb _ _ _).1) (fun j => (region_size hb _ _ _).2.1.trans hT)
    (fun j U hU' v hv => hits_near (hQ j.1 j.2) (hκ' j) hU' hv)
    (fun j => cost_nonneg t c v₁ v₂ _ _) (fun j k hk hk1 hk2 hk3 => ?_) ψ
  · refine disjoint_left.mpr fun x h1 h2 => hij (hclose i j ?_ ?_)
    all_goals
      have h3 := region_near hb (hQ i.1 i.2) (mem_filter.mp h1).2
      have h4 := region_near hb (hQ j.1 j.2) (mem_filter.mp h2).2
      simp only [abs_le] at h3 h4 ⊢
      omega
  · refine region_small h hT hb hc.h0 hc.h1 hc.h2 hc.s1 hc.s2 (hQ j.1 j.2) (hκ' j)
      (fun hv x hx => ?_) (fun x hx => ?_) (fun hu x hx hr hxM => ?_) hk hk1 hk2 hk3
    · exact mem_union_left _ (mem_biUnion.mpr ⟨_, hvF j.1 j.2 hv, hx⟩)
    · exact mem_union_right _ (mem_biUnion.mpr ⟨j, mem_univ j, hx⟩)
    · have h1 := (t.tc_row x).2.mpr hr
      rcases mem_union.mp hxM with h2 | h2
      · obtain ⟨p, hp, hxp⟩ := mem_biUnion.mp h2
        have h3 := (mem_Icc.mp (mem_product.mp (hF hp)).2).2
        have h4 : t.tc x = p := (mem_filter.mp hxp).2
        rw [← h4] at h3
        omega
      · obtain ⟨i, -, hxi⟩ := mem_biUnion.mp h2
        unfold gone at hxi
        split_ifs at hxi with hi hκi
        · exact absurd hxi (notMem_empty _)
        · have h3 := band_near hb ((hQ i.1 i.2).tile hi) hκi hxi
          have h4 : rad (region t c j.1.1 j.1.2 (κ j)).b x ≤ (region t c j.1.1 j.1.2 (κ j)).N := by
            simpa only [region, hu, if_true] using hx
          have h5 := region_near hb (hQ j.1 j.2) h4
          have h6 : i = j := by
            refine hclose i j ?_ ?_ <;>
            · simp only [abs_le] at h3 h5 ⊢
              omega
          exact hi (h6 ▸ hu)
        · exact absurd hxi (notMem_empty _)

/-- The mean norm of the filter of one interface. -/
theorem mean_trace (hU : Uniform mat) {U : Op t.L d → Matrix Pair Pair ℂ}
    (hF' : ∀ o, (U o)ᴴ * U o = 1) (h : Sched layer d) (hd : 0 < d) (hT : c.T ≤ d)
    (hb : t.b = c.b) (hc : Fine c η v₀ v₁ v₂) {tr : Interface.Trace}
    (hneg : tr.neg ⊆ Interface.tiles t.w t.k) (hpos : tr.pos ⊆ Interface.tiles t.w t.k)
    {Q : Finset (Interface.Pt × Interface.Pt)} (hQ : ∀ q ∈ Q, Pair' t q.1 q.2)
    (hQn : ∀ q ∈ Q, q.1.2 ≠ t.k + 1 → q.1 ∈ tr.neg) (hQp : ∀ q ∈ Q, q.2.2 ≠ 0 → q.2 ∈ tr.pos)
    (hfar : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → 5 ≤ |q.1.1 - q'.1.1| ∨ 5 ≤ |q.1.2 - q'.1.2|)
    (φ : Wave (Site t.L)) :
    mean (fun ω : Op t.L d → ι => N (keptA t) (measB t) (trace t tr) (final mat layer hd U φ ω)) ≤
      2 ^ tr.neg.card * η ^ Q.card * (norm2 φ).re := by
  classical
  have hn : 0 ≤ (norm2 φ).re := by rw [norm2_re]; positivity
  have hrow : ∀ p ∈ tr.neg, p.2 ≠ t.k + 1 := by
    intro p hp h1
    have := (mem_Icc.mp (mem_product.mp (hneg hp)).2).2
    omega
  refine (mean_mono fun ω => N_trace_le t c (keptA t) (measB t) tr (fun j : ↥Q => j.1.1)
    (fun j hj => hQn j.1 j.2 hj) hrow (final mat layer hd U φ ω)).trans ?_
  rw [mean_sum]
  have hX : ∀ X ∈ (tr.neg \ univ.image fun j : ↥Q => j.1.1).powerset,
      mean (fun ω : Op t.L d → ι => ∑ κ ∈ Fintype.piFinset fun j : ↥Q => opts t c j.1.1,
        N (keptA t) (measB t) (ind (univ.biUnion fun j : ↥Q => hits t c j.1.1 (κ j))
          (goneAll t c (fun j : ↥Q => j.1.1) (tr.pos ∪ X) κ)) (final mat layer hd U φ ω)) ≤
        η ^ Q.card * (norm2 φ).re := by
    intro X hX
    rw [mean_sum]
    have hXn : X ⊆ tr.neg := (mem_powerset.mp hX).trans sdiff_subset
    calc _ ≤ ∑ κ ∈ Fintype.piFinset fun j : ↥Q => opts t c j.1.1,
          (∏ j : ↥Q, √(cost t c v₁ v₂ j.1.1 (κ j))) * (norm2 φ).re :=
          sum_le_sum fun κ hκ => mean_term hU hF' h hd hT hb hc hQ hfar
            (union_subset hpos (hXn.trans hneg)) (fun q hq hv => mem_union_left _ (hQp q hq hv))
            (Fintype.mem_piFinset.mp hκ) φ
      _ = (∏ j : ↥Q, ∑ κ ∈ opts t c j.1.1, √(cost t c v₁ v₂ j.1.1 κ)) * (norm2 φ).re := by
          rw [← sum_mul, prod_univ_sum]
      _ ≤ (∏ _j : ↥Q, η) * (norm2 φ).re := by
          refine mul_le_mul_of_nonneg_right (prod_le_prod
            (fun j _ => sum_nonneg fun _ _ => Real.sqrt_nonneg _) fun j _ => hc.sum t _) hn
      _ = _ := by rw [prod_const, card_univ, Fintype.card_coe]
  refine (sum_le_sum hX).trans ?_
  rw [sum_const, card_powerset, nsmul_eq_mul, mul_assoc]
  have h0 : 0 ≤ η ^ Q.card * (norm2 φ).re := by
    refine mul_nonneg (pow_nonneg ?_ _) hn
    exact (sum_nonneg fun _ _ => Real.sqrt_nonneg _).trans (hc.sum t (0, 0))
  refine mul_le_mul_of_nonneg_right ?_ h0
  push_cast
  exact pow_le_pow_right₀ (by norm_num) (card_le_card sdiff_subset)

/-- The mean norm on a strip of `t.w` tiles in width. -/
theorem mean_norm_le (hU : Uniform mat) {U : Op t.L d → Matrix Pair Pair ℂ}
    (hF' : ∀ o, (U o)ᴴ * U o = 1) (h : Sched layer d) (hd : 0 < d) (hT : c.T ≤ d)
    (hb : t.b = c.b) (hc : Fine c ((1 / 1024) ^ 150) v₀ v₁ v₂)
    (φ : Wave (Site t.L)) :
    mean (fun ω : Op t.L d → ι => N (keptA t) (measB t) (fun _ => 1) (final mat layer hd U φ ω)) ≤
      2 ^ 32 * (1 / 4) ^ t.w * (norm2 φ).re := by
  classical
  have hn : 0 ≤ (norm2 φ).re := by rw [norm2_re]; positivity
  obtain ⟨Γ, tr, h1, h2⟩ := Interface.exists_traces t.w t.k t.w_pos
  -- the filters of the interfaces add up to one
  have hone : ∀ y : Label (Site t.L), ∑ γ ∈ Γ, 1 * trace t (tr γ) y = 1 := by
    intro y
    let σ : Interface.Pt → Bool := fun p =>
      if p ∈ Interface.tiles t.w t.k then decide (Hit (tileSet t p) y)
      else decide (1 ≤ p.1 ∧ p.1 ≤ t.w ∧ (t.k : ℤ) + 1 ≤ p.2)
    have hσ : Interface.Bdry t.w t.k σ := by
      refine ⟨fun p a1 a2 a3 => ?_, fun p a1 => ?_⟩
      · have : p ∉ Interface.tiles t.w t.k := fun h => by
          have := (mem_Icc.mp (mem_product.mp h).2).2
          omega
        simp only [σ, this, if_false]
        exact decide_eq_true ⟨a1, a2, a3⟩
      · have : p ∉ Interface.tiles t.w t.k := fun h => by
          have := mem_Icc.mp (mem_product.mp h).1
          have := mem_Icc.mp (mem_product.mp h).2
          omega
        simp only [σ, this, if_false]
        exact decide_eq_false (by omega)
    have hσt : ∀ p ∈ Interface.tiles t.w t.k, σ p = decide (Hit (tileSet t p) y) := fun p hp => by
      simp only [σ, hp, if_true]
    have htr : ∀ γ ∈ Γ, trace t (tr γ) y = if (∀ p ∈ (tr γ).neg, σ p = true) ∧
        (∀ p ∈ (tr γ).pos, σ p = false) then 1 else 0 := by
      intro γ hγ
      obtain ⟨b1, b2, -⟩ := h2 γ hγ
      unfold trace
      refine if_congr (and_congr (forall₂_congr fun p hp => ?_) (forall₂_congr fun p hp => ?_))
        rfl rfl
      · rw [hσt p (b1 hp), decide_eq_true_eq]
      · rw [hσt p (b2 hp), decide_eq_false_iff_not]
    obtain ⟨γ₀, ⟨g1, g2⟩, g3⟩ := h1 σ hσ
    simp only [one_mul]
    rw [sum_eq_single γ₀]
    · rw [htr γ₀ g1, if_pos g2]
    · intro γ hγ hne
      rw [htr γ hγ, if_neg]
      exact fun h => hne (g3 γ ⟨hγ, h⟩)
    · exact fun h => absurd g1 h
  have hN : ∀ ψ : Wave (Site t.L), N (keptA t) (measB t) (fun _ => 1) ψ ≤
      ∑ γ ∈ Γ, N (keptA t) (measB t) (trace t (tr γ)) ψ := by
    intro ψ
    have h3 := N_sum Γ (keptA t) (measB t) (fun _ => 1) (fun γ => trace t (tr γ)) ψ
    simp only [hone, abs_one] at h3
    simpa using h3
  refine (mean_mono fun ω => hN (final mat layer hd U φ ω)).trans ?_
  rw [mean_sum]
  have hterm : ∀ γ ∈ Γ, mean (fun ω : Op t.L d → ι =>
      N (keptA t) (measB t) (trace t (tr γ)) (final mat layer hd U φ ω)) ≤
        (1 / 4) ^ γ.length * (2 ^ 31 * (1 / 4) ^ t.w * (norm2 φ).re) := by
    intro γ hγ
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2 γ hγ
    obtain ⟨Q, q1, q2, q3⟩ := Interface.exists_sparse (tr γ).pairs (fun q hq => (b4 q hq).1) 5
      (by norm_num)
    have hQ : ∀ q ∈ Q, Pair' t q.1 q.2 := by
      intro q hq
      obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := b4 q (q1 hq)
      exact ⟨c1, c6.imp (fun h => b1 h) id, c7.imp (fun h => b2 h) fun h => ⟨c4, c5, h⟩⟩
    refine (mean_trace hU hF' h hd hT hb hc b1 b2 hQ
      (fun q hq hu => (b4 q (q1 hq)).2.2.2.2.2.1.resolve_right hu)
      (fun q hq hv => (b4 q (q1 hq)).2.2.2.2.2.2.resolve_right hv)
      (fun q hq q' hq' hne => q3 q hq q' hq' hne) φ).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (weigh (by omega) q2 b5 b6 t.k_le_w) hn
  refine (sum_le_sum hterm).trans ?_
  rw [← sum_mul]
  calc _ ≤ 2 * (2 ^ 31 * (1 / 4) ^ t.w * (norm2 φ).re) :=
        mul_le_mul_of_nonneg_right (sum_quarter Γ) (by positivity)
    _ = _ := by ring

end A43.Entropy
