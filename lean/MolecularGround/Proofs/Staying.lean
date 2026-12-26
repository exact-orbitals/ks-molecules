module

public import MolecularGround.Proofs.Contacts

/-!
# The other electrons stay

Let `J` be a maximal set of electrons that move together in a contact `ω` of the largest ball about
zero, with radius `D`. Let `e` be a unit vector in which only one electron outside `J` moves. Then
the closure of the exponent domain `U` contains `D ω + s e` for all small `s`, uniformly on compact
sets of such contacts `ω` (`exists_staying`).

The proof follows the distance to the complement of `U` along `c(s) = (1 - δ) D ω + s e`. It is at
most `δ D`. As long as it equals `δ D`, the ball about `c(s)` gives the claim. From there on the
largest ball touches in the radial direction and `|c(s)| + dist(c(s), ∂U)` is constant. This
constant is larger than `D`, since no contact moves more electrons than `J`.
-/

open Filter Topology
open scoped InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {n : ℕ} {U : Set (Config n)}

namespace IsExponentDomain

variable (h : IsExponentDomain U)

include h

/-- The claim for one contact and one direction, with explicit constants. -/
lemma staying_of_gap {ω e : Config n} {j : Fin n} (hω : Touches U 0 ω) (he : ‖e‖ = 1)
    (hj : pos ω j = 0) (hej : ∀ i, i ≠ j → pos e i = 0) {η δ s₀ κ : ℝ} (hη : 0 < η)
    (hη' : ∀ i, pos ω i ≠ 0 → η ≤ ‖pos ω i‖) (hδ : 0 < δ) (hδ1 : 16 * δ ≤ η ^ 2) (hδ2 : 16 * δ ≤ 1)
    (hs₀ : 0 < s₀) (hs₁ : 2 * s₀ ≤ δ * bdist U 0)
    (hκ : Touches U (((1 - δ) * bdist U 0) • ω + s₀ • e)
        (‖((1 - δ) * bdist U 0) • ω + s₀ • e‖⁻¹ • (((1 - δ) * bdist U 0) • ω + s₀ • e)) →
      bdist U 0 + κ ≤ ‖((1 - δ) * bdist U 0) • ω + s₀ • e‖ +
        bdist U (((1 - δ) * bdist U 0) • ω + s₀ • e)) :
    ∀ s, 0 ≤ s → s ≤ κ → s ≤ s₀ → bdist U 0 • ω + s • e ∈ closure U := by
  set D := bdist U 0 with hDdef
  have hD : 0 < D := h.bdist_pos h.zero_mem
  set r := (1 - δ) * D with hr
  have hr0 : 0 < r := mul_pos (by linarith) hD
  set c : ℝ → Config n := fun s => r • ω + s • e with hc
  have hcc : Continuous c := by fun_prop
  have hcn : ∀ s, 0 ≤ s → ‖c s‖ ≤ r + s := by
    intro s hs
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_smul, norm_smul, hω.1, he, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hs,
      mul_one, mul_one]
  have hcl : ∀ s, 0 ≤ s → r - s ≤ ‖c s‖ := by
    intro s hs
    have h1 : ‖r • ω‖ ≤ ‖c s‖ + ‖s • e‖ := by
      have := norm_sub_le (c s) (s • e)
      rwa [show c s - s • e = r • ω by simp [hc]] at this
    rw [norm_smul, norm_smul, hω.1, he, Real.norm_of_nonneg hr0.le, Real.norm_of_nonneg hs,
      mul_one, mul_one] at h1
    linarith
  have hcU : ∀ s ∈ Set.Icc 0 s₀, c s ∈ U := fun s hs => mem_of_norm_lt <| by
    have h1 := hcn s hs.1
    have h2 := hs.2
    have h3 : r = D - δ * D := by rw [hr]; ring
    have h4 : 0 < δ * D := mul_pos hδ hD
    rw [← hDdef]
    linarith
  have hball : Metric.ball 0 D ⊆ U := ball_bdist_subset 0
  -- The distance at the start.
  have hc0 : c 0 = r • ω := by simp [hc]
  have hb0 : bdist U (c 0) = δ * D := by
    rw [hc0]
    refine le_antisymm ?_ (h.le_bdist ((Metric.ball_subset_ball' ?_).trans hball))
    · refine (bdist_le (by simpa using hω.2)).trans_eq ?_
      rw [← hDdef, ← sub_smul, norm_smul, hω.1, mul_one, hr, Real.norm_of_nonneg (by nlinarith)]
      ring
    · rw [dist_zero_right, norm_smul, hω.1, mul_one, Real.norm_of_nonneg hr0.le, hr]
      linarith
  have ht0 : Touches U (c 0) ω := by
    refine ⟨hω.1, ?_⟩
    rw [hb0, hc0, ← add_smul, hr, show (1 - δ) * D + δ * D = D by ring]
    simpa using hω.2
  have hinner : ∀ ν : Config n, pos ν j = 0 → ⟪e, ν⟫_ℝ = 0 := by
    intro ν hν
    rw [inner_eq_sum_pos]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hi : i = j
    · rw [hi, hν, inner_zero_right]
    · rw [hej i hi, inner_zero_left]
  have hle : ∀ s ∈ Set.Icc 0 s₀, bdist U (c s) ≤ δ * D := by
    intro s hs
    have h1 := h.bdist_add_le (hcU 0 ⟨le_rfl, hs₀.le⟩) ht0 (hcU s hs)
    rw [hb0, hc0] at h1
    simp only [hc, inner_add_left, real_inner_smul_left, hinner ω hj] at h1
    linarith
  have hge : ∀ s ∈ Set.Icc 0 s₀, ∀ ν, Touches U (c s) ν → pos ν j = 0 →
      bdist U (c s) = δ * D := by
    intro s hs ν hν hνj
    refine le_antisymm (hle s hs) ?_
    have h1 := h.bdist_add_le (hcU s hs) hν (hcU 0 ⟨le_rfl, hs₀.le⟩)
    rw [hb0, hc0] at h1
    simp only [hc, inner_add_left, real_inner_smul_left, hinner ν hνj] at h1
    linarith
  have hrad : ∀ s ∈ Set.Icc 0 s₀, bdist U (c s) ≠ δ * D → Touches U (c s) (‖c s‖⁻¹ • c s) := by
    intro s hs h1
    have h2 : ‖D • ω - c s‖ ≤ 3 / 2 * δ * D := by
      have h3 : D • ω - c s = (δ * D) • ω - s • e := by rw [hc, hr]; module
      rw [h3]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, norm_smul, hω.1, he, mul_one, mul_one, Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg hs.1]
      linarith [hs.2]
    refine (h.radial_or_of_near hω (hcU s hs) hη hη' ?_ ?_).resolve_right ?_
    · rw [← hDdef]
      have h3 : 0 < δ * D := mul_pos hδ hD
      have h4 := mul_le_mul_of_nonneg_right hδ1 hD.le
      linarith
    · rw [← hDdef]
      have h3 := mul_le_mul_of_nonneg_right hδ2 hD.le
      linarith
    · rintro ⟨ν, hν, i, h3, h4, h5⟩
      by_cases hi : i = j
      · exact h1 (hge s hs ν hν (hi ▸ h5))
      · refine h3 ?_
        rw [hc, pos_add, pos_smul, pos_smul, h4, hej i hi, smul_zero, smul_zero, add_zero]
  -- The last time at which the distance is `δ D`.
  obtain ⟨s₁, ⟨hs, hs'⟩, hmax⟩ := (isCompact_Icc.inter_right (isClosed_eq
    (continuous_bdist.comp hcc) (continuous_const (y := δ * D)))).exists_isGreatest
      (s := Set.Icc 0 s₀ ∩ _) ⟨0, ⟨le_rfl, hs₀.le⟩, hb0⟩
  have hs' : bdist U (c s₁) = δ * D := hs'
  have h1 : ∀ s ∈ Set.Ioc s₁ s₀, Touches U (c s) (‖c s‖⁻¹ • c s) := by
    intro s h1
    have h2 : s ∈ Set.Icc 0 s₀ := ⟨hs.1.trans h1.1.le, h1.2⟩
    exact hrad s h2 fun h3 => (hmax ⟨h2, h3⟩).not_gt h1.1
  have h2 : s₀ ≤ s₁ ∨ κ ≤ s₁ := by
    refine or_iff_not_imp_left.2 fun h2 => ?_
    push Not at h2
    have h3 : ∀ s ∈ Set.Ioc s₁ s₀, ‖c s₀‖ + bdist U (c s₀) = ‖c s‖ + bdist U (c s) := by
      intro s h3
      refine h.eq_of_radial_segment (m := r / 2) h3.2 (half_pos hr0) fun s' h4 => ?_
      have h5 : s' ∈ Set.Ioc s₁ s₀ := ⟨h3.1.trans_le h4.1, h4.2⟩
      have h6 : s' ∈ Set.Icc 0 s₀ := ⟨hs.1.trans h5.1.le, h5.2⟩
      refine ⟨hcU s' h6, ?_, h1 s' h5⟩
      refine le_trans ?_ (hcl s' h6.1)
      have h7 := mul_le_mul_of_nonneg_right hδ2 hD.le
      have h8 : r = D - δ * D := by rw [hr]; ring
      linarith [h6.2]
    have h4 : ‖c s₀‖ + bdist U (c s₀) = ‖c s₁‖ + bdist U (c s₁) := by
      have h5 : IsClosed {s | ‖c s₀‖ + bdist U (c s₀) = ‖c s‖ + bdist U (c s)} :=
        isClosed_eq continuous_const (hcc.norm.add (continuous_bdist.comp hcc))
      have h6 := h5.closure_subset_iff.2 h3
      rw [closure_Ioc h2.ne] at h6
      exact h6 ⟨le_rfl, h2.le⟩
    have h5 := hκ (h1 s₀ ⟨h2, le_rfl⟩)
    have h6 : D + κ ≤ ‖c s₀‖ + bdist U (c s₀) := h5
    have h7 := hcn s₁ hs.1
    have h8 : r = D - δ * D := by rw [hr]; ring
    rw [h4, hs'] at h6
    linarith
  -- The closed balls about `0` and `c s₁`.
  have h3 : D • ω ∈ closure U := by
    refine closure_mono hball ?_
    rw [closure_ball _ hD.ne', mem_closedBall_zero_iff, norm_smul, hω.1, mul_one,
      Real.norm_of_nonneg hD.le]
  have h4 : D • ω + s₁ • e ∈ closure U := by
    have h5 : 0 < δ * D := mul_pos hδ hD
    refine closure_mono (ball_bdist_subset (U := U) (c s₁)) ?_
    rw [hs', closure_ball _ h5.ne', mem_closedBall_iff_norm]
    have h6 : D • ω + s₁ • e - c s₁ = (δ * D) • ω := by rw [hc, hr]; module
    rw [h6, norm_smul, hω.1, mul_one, Real.norm_of_nonneg h5.le]
  intro s h5 h6 h7
  have h8 : s ≤ s₁ := h2.elim (fun h8 => h7.trans h8) fun h8 => h6.trans h8
  rcases h5.eq_or_lt with rfl | h9
  · simpa using h3
  · have h10 : 0 < s₁ := h9.trans_le h8
    have h11 := h.convex.closure h3 h4 (a := 1 - s / s₁) (b := s / s₁)
      (sub_nonneg.2 ((div_le_one h10).2 h8)) (by positivity) (by ring)
    have h12 : (1 - s / s₁) • D • ω + (s / s₁) • (D • ω + s₁ • e) = D • ω + s • e := by
      rw [smul_add, smul_smul (s / s₁) s₁, div_mul_cancel₀ _ h10.ne']
      module
    rwa [h12] at h11

/-- The claim near one contact `ω₀` with a maximal set of moving electrons and one direction `e₀`.
-/
lemma eventually_staying {ω₀ e₀ : Config n} {j : Fin n} (hω₀ : Touches U 0 ω₀) (he₀ : ‖e₀‖ = 1)
    (hj : pos ω₀ j = 0) (hej : ∀ i, i ≠ j → pos e₀ i = 0)
    (hmax : ∀ ω, Touches U 0 ω → (∀ i, pos ω₀ i ≠ 0 → pos ω i ≠ 0) → pos ω j = 0) :
    ∀ᶠ p : ℝ × Config n × Config n in 𝓝 (0, ω₀, e₀), 0 < p.1 → Touches U 0 p.2.1 →
      (∀ i, pos ω₀ i = 0 → pos p.2.1 i = 0) → ‖p.2.2‖ = 1 → (∀ i, i ≠ j → pos p.2.2 i = 0) →
      bdist U 0 • p.2.1 + p.1 • p.2.2 ∈ closure U := by
  obtain ⟨η, hη, hη'⟩ := exists_le_norm_pos ω₀
  set D := bdist U 0 with hDdef
  have hD : 0 < D := h.bdist_pos h.zero_mem
  have hη1 : η ≤ 1 := by
    obtain ⟨i, hi⟩ := exists_pos_ne_zero (x := ω₀) (by rintro rfl; simpa using hω₀.1)
    exact (hη' i hi).trans ((norm_pos_le ω₀ i).trans hω₀.1.le)
  set δ := (η / 2) ^ 2 / 16 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : 16 * δ ≤ (η / 2) ^ 2 := by rw [hδ]; linarith
  have hδ2 : 16 * δ ≤ 1 := by rw [hδ]; nlinarith
  set s₀ := δ * D / 2 with hs₀
  have hs0 : 0 < s₀ := by positivity
  set c : Config n × Config n → Config n := fun p => ((1 - δ) * D) • p.1 + s₀ • p.2 with hc
  have hcc : Continuous c := by fun_prop
  have hc0 : c (ω₀, e₀) ≠ 0 := by
    intro h1
    obtain ⟨i, hi⟩ := exists_pos_ne_zero (x := ω₀) (by rintro rfl; simpa using hω₀.1)
    have h2 : pos (c (ω₀, e₀)) i = 0 := by rw [h1]; rfl
    rw [hc, pos_add, pos_smul, pos_smul, hej i (by rintro rfl; exact hi hj), smul_zero, add_zero,
      smul_eq_zero] at h2
    exact h2.elim (mul_pos (by linarith) hD).ne' hi
  -- One `κ` serves near `(ω₀, e₀)`.
  have h1 : ∃ κ > 0, ∀ᶠ p in 𝓝 (ω₀, e₀), Touches U (c p) (‖c p‖⁻¹ • c p) →
      D + κ ≤ ‖c p‖ + bdist U (c p) := by
    by_cases h1 : Touches U (c (ω₀, e₀)) (‖c (ω₀, e₀)‖⁻¹ • c (ω₀, e₀))
    · have h2 : D < ‖c (ω₀, e₀)‖ + bdist U (c (ω₀, e₀)) := by
        by_contra h2
        push Not at h2
        have h3 := hmax _ (contact_of_radial hc0 h1 h2) fun i hi => by
          rw [hc, pos_smul, pos_add, pos_smul, pos_smul, hej i (by rintro rfl; exact hi hj),
            smul_zero, add_zero]
          exact smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 hc0))
            (smul_ne_zero (mul_pos (by linarith) hD).ne' hi)
        rw [hc, pos_smul, pos_add, pos_smul, pos_smul, hj, smul_zero, zero_add, smul_eq_zero,
          smul_eq_zero] at h3
        rcases h3 with h3 | h3 | h3
        · exact inv_ne_zero (norm_ne_zero_iff.2 hc0) h3
        · exact hs0.ne' h3
        · obtain ⟨i, hi⟩ := exists_pos_ne_zero (x := e₀) (by rintro rfl; simp at he₀)
          by_cases hij : i = j
          · exact hi (hij ▸ h3)
          · exact hi (hej i hij)
      obtain ⟨D', h3, h4⟩ := exists_between h2
      refine ⟨D' - D, sub_pos.2 h3, ?_⟩
      have h5 : Continuous fun p => ‖c p‖ + bdist U (c p) :=
        hcc.norm.add (continuous_bdist.comp hcc)
      filter_upwards [h5.continuousAt.eventually (lt_mem_nhds h4)] with p hp _
      linarith
    · refine ⟨1, one_pos, ?_⟩
      have h2 : c (ω₀, e₀) + bdist U (c (ω₀, e₀)) • ‖c (ω₀, e₀)‖⁻¹ • c (ω₀, e₀) ∈ U := by
        by_contra h2
        exact h1 ⟨by rw [norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (norm_ne_zero_iff.2 hc0)], h2⟩
      have h3 : ContinuousAt (fun p => c p + bdist U (c p) • ‖c p‖⁻¹ • c p) (ω₀, e₀) :=
        hcc.continuousAt.add ((continuous_bdist.comp hcc).continuousAt.smul
          ((hcc.norm.continuousAt.inv₀ (norm_ne_zero_iff.2 hc0)).smul hcc.continuousAt))
      filter_upwards [h3.eventually (h.isOpen.mem_nhds h2)] with p hp h4
      exact absurd hp h4.2
  obtain ⟨κ, hκ, h1⟩ := h1
  have h2 : ∀ᶠ ω in 𝓝 ω₀, ∀ i, pos ω₀ i ≠ 0 → η / 2 ≤ ‖pos ω i‖ := by
    refine eventually_all.2 fun i => ?_
    by_cases hi : pos ω₀ i = 0
    · exact .of_forall fun ω h => absurd hi h
    · have h3 : η / 2 < ‖pos ω₀ i‖ := by linarith [hη' i hi]
      filter_upwards [(continuous_pos i).norm.continuousAt.eventually (lt_mem_nhds h3)] with ω h4 _
        using h4.le
  rw [nhds_prod_eq, nhds_prod_eq]
  rw [nhds_prod_eq] at h1
  filter_upwards [(gt_mem_nhds (lt_min hκ hs0)).prod_mk (h1.and (h2.prod_inl _))] with p hp h3 h4 h5
    h6 h7
  obtain ⟨hp1, hp2, hp3⟩ := hp
  refine h.staying_of_gap h4 h6 (h5 j hj) h7 (η := η / 2) (δ := δ) (s₀ := s₀) (κ := κ)
    (by positivity) (fun i hi => hp3 i fun h8 => hi (h5 i h8)) hδ0 hδ1 hδ2 hs0
    (by rw [hs₀]; linarith) hp2 p.1 h3.le (hp1.le.trans (min_le_left _ _))
    (hp1.le.trans (min_le_right _ _))

/-- **The other electrons stay.** Let `J` be a maximal set of electrons that move together in a
contact, and let `K` be a compact set of contacts in which exactly the electrons of `J` move. For
one `s > 0` the closure of `U` contains all `D ω + v`, where `ω` is in `K` and only one electron
outside `J` moves in `v`, by at most `s`. -/
lemma exists_staying {J : Finset (Fin n)}
    (hJ : ∀ ω, Touches U 0 ω → (∀ i ∈ J, pos ω i ≠ 0) → ∀ i ∉ J, pos ω i = 0)
    {K : Set (Config n)} (hK : IsCompact K)
    (hKJ : ∀ ω ∈ K, Touches U 0 ω ∧ ∀ i, pos ω i ≠ 0 ↔ i ∈ J) :
    ∃ s > 0, ∀ ω ∈ K, ∀ v : Config n, ‖v‖ ≤ s → (∃ j ∉ J, ∀ i, i ≠ j → pos v i = 0) →
      bdist U 0 • ω + v ∈ closure U := by
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, ∀ j, j ∉ J → ∀ p ∈ K ×ˢ (Metric.sphere (0 : Config n) 1 ∩
      {e | ∀ i, i ≠ j → pos e i = 0}), 0 < s → bdist U 0 • p.1 + s • p.2 ∈ closure U := by
    refine eventually_all.2 fun j => ?_
    by_cases hj : j ∈ J
    · exact .of_forall fun s h => absurd hj h
    have hc : IsCompact (K ×ˢ (Metric.sphere (0 : Config n) 1 ∩
        {e | ∀ i, i ≠ j → pos e i = 0})) := by
      refine hK.prod ((isCompact_sphere _ _).inter_right ?_)
      simp only [Set.ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (continuous_pos i) continuous_const
    have h2 := hc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun s p => p ∈ K ×ˢ (Metric.sphere (0 : Config n) 1 ∩
        {e | ∀ i, i ≠ j → pos e i = 0}) → 0 < s → bdist U 0 • p.1 + s • p.2 ∈ closure U) (by
      rintro ⟨ω₀, e₀⟩ ⟨h3, h4, h5⟩
      obtain ⟨h6, h7⟩ := hKJ ω₀ h3
      have h8 : pos ω₀ j = 0 := by
        by_contra h8
        exact hj ((h7 j).1 h8)
      filter_upwards [h.eventually_staying h6 (by simpa using h4) h8 h5 fun ω h9 h10 =>
        hJ ω h9 (fun i hi => h10 i ((h7 i).2 hi)) j hj] with p hp h9 h10
      obtain ⟨h11, h12, h13⟩ := h9
      refine hp h10 (hKJ _ h11).1 (fun i hi => ?_) (by simpa using h12) h13
      by_contra h14
      exact (h7 i).2 (((hKJ _ h11).2 i).1 h14) hi)
    filter_upwards [h2] with s hs _ p hp hs0 using hs p hp hp hs0
  obtain ⟨s, hs0, hs⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨s / 2, half_pos hs0, fun ω hω v hv ⟨j, hj, hvj⟩ => ?_⟩
  rcases eq_or_ne v 0 with rfl | hv0
  · have h2 := (hKJ ω hω).1
    have h3 := h.bdist_pos h.zero_mem
    refine closure_mono (ball_bdist_subset (U := U) 0) ?_
    rw [closure_ball _ h3.ne', add_zero, mem_closedBall_zero_iff, norm_smul, h2.1, mul_one,
      Real.norm_of_nonneg h3.le]
  · have hv1 : 0 < ‖v‖ := norm_pos_iff.2 hv0
    have h2 := hs (y := ‖v‖) (by rw [dist_zero_right, norm_norm]; linarith) j hj (ω, ‖v‖⁻¹ • v)
      ⟨hω, by simp [norm_smul, inv_mul_cancel₀ hv1.ne'], fun i hi => by
        rw [pos_smul, hvj i hi, smul_zero]⟩ hv1
    rwa [smul_inv_smul₀ hv1.ne'] at h2

end IsExponentDomain

end MolecularGround
