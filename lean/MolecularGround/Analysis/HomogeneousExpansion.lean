module

public import MolecularGround.Analysis.NucleusLift

/-!
# The expansion of an eigenfunction at the origin in homogeneous functions

A function `u` in a level has near the origin an expansion `u = ∑ₙ gₙ` in continuous functions `gₙ`
that are homogeneous of the degree `n`, also when there is a nucleus at the origin. The `gₙ` are
the parts of even degree in the power series of `u ∘ Φ`, where `Φ` is the quadratic map from `ℝ⁴`.
-/

open MeasureTheory Filter Topology Set Metric Asymptotics

@[expose] public noncomputable section

namespace MolecularGround

lemma liftMap_smul (s : ℝ) (a : R4) : liftMap (s • a) = s ^ 2 • liftMap a := by
  ext i
  fin_cases i <;> simp [liftMap] <;> ring

lemma continuous_liftMap : Continuous liftMap := contDiff_liftMap.continuous

lemma isQuotientMap_liftMap : IsQuotientMap liftMap := by
  refine IsClosedMap.isQuotientMap ?_ continuous_liftMap exists_liftMap
  refine (isProperMap_iff_tendsto_cocompact.2 ⟨continuous_liftMap, ?_⟩).isClosedMap
  rw [← cobounded_eq_cocompact, ← cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
  simp only [norm_liftMap]
  exact (tendsto_pow_atTop two_ne_zero).comp tendsto_norm_cobounded_atTop

/-- The coefficients of a power series on the line through `a` are fixed by the function. -/
private lemma coeff_eq {F : EuclideanSpace ℂ (Fin 4) → ℂ}
    {p : FormalMultilinearSeries ℂ (EuclideanSpace ℂ (Fin 4)) ℂ} (hp : HasFPowerSeriesAt F p 0)
    {a a' : R4} (h : ∀ᶠ s : ℝ in 𝓝 0, F (realEmbed (s • a)) = F (realEmbed (s • a'))) (n : ℕ) :
    (p n fun _ => realEmbed a) = p n fun _ => realEmbed a' := by
  have h1 : ∀ a : R4, HasFPowerSeriesAt (fun s : ℝ => F (realEmbed (s • a)))
      ((p.restrictScalars ℝ).compContinuousLinearMap
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (realEmbed a))) 0 := fun a => by
    have h2 : HasFPowerSeriesAt F (p.restrictScalars ℝ)
        (((ContinuousLinearMap.id ℝ ℝ).smulRight (realEmbed a)) 0) := by
      simpa using hp.restrictScalars (𝕜 := ℝ)
    have h3 := h2.compContinuousLinearMap
    refine h3.congr (Eventually.of_forall fun s => ?_)
    simp
  have h2 := (h1 a).eq_formalMultilinearSeries_of_eventually (h1 a') h
  have h3 := congrArg (fun q : FormalMultilinearSeries ℝ ℝ ℂ => q n fun _ => 1) h2
  have h4 : ∀ a : R4, (p.restrictScalars ℝ).compContinuousLinearMap
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (realEmbed a)) n (fun _ => 1) =
        p n fun _ => realEmbed a := fun a => by
    rw [FormalMultilinearSeries.compContinuousLinearMap_apply]
    change (p n) _ = _
    refine congrArg _ (funext fun _ => ?_)
    simp
  rwa [h4, h4] at h3

/-- **The expansion of an eigenfunction at the origin.** -/
theorem IsInLevel.exists_homogeneous_expansion {mol : Molecule} {b : ℝ} {u : R3 → ℂ}
    (hu : IsInLevel mol b u) : ∃ g : ℕ → R3 → ℂ, (∀ n, Continuous (g n)) ∧
      (∀ n (s : ℝ) y, 0 ≤ s → g n (s • y) = s ^ n * g n y) ∧
      (∀ r M, ∃ C, ∀ y, ‖y‖ ≤ r → ‖u y - ∑ n ∈ Finset.range M, g n y‖ ≤ C * ‖y‖ ^ M) ∧
      ((∀ n, g n = 0) → u = 0) := by
  obtain ⟨F, ⟨p, hp⟩, hF⟩ := hu.exists_analytic_lift
  have hline : ∀ a : R4, ∀ᶠ s : ℝ in 𝓝 0, u (liftMap (s • a)) = F (realEmbed (s • a)) := fun a =>
    ((by fun_prop : Continuous fun s : ℝ => s • a).tendsto' 0 0 (zero_smul ℝ a)).eventually hF
  have h1 : ∀ {a a' : R4}, liftMap a = liftMap a' → ∀ n,
      (p n fun _ => realEmbed a) = p n fun _ => realEmbed a' := fun {a a'} h =>
    coeff_eq hp <| by
      filter_upwards [hline a, hline a'] with s h2 h3
      rw [← h2, ← h3, liftMap_smul, liftMap_smul, h]
  have hsmul : ∀ n (s : ℝ) (a : R4), (p n fun _ => realEmbed (s • a)) =
      s ^ n * p n fun _ => realEmbed a := fun n s a => by
    have := (p n).map_smul_univ (fun _ => (s : ℂ)) (fun _ => realEmbed a)
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at this
    rw [← this]
    refine congrArg _ (funext fun _ => ?_)
    rw [map_smul]
    rfl
  have hodd : ∀ n (a : R4), (p (2 * n + 1) fun _ => realEmbed a) = 0 := fun n a => by
    have h2 := h1 (a := (-1 : ℝ) • a) (a' := a) (by rw [liftMap_smul]; simp) (2 * n + 1)
    rw [hsmul] at h2
    have h3 : ((-1 : ℝ) : ℂ) ^ (2 * n + 1) = -1 := by push_cast; exact Odd.neg_one_pow ⟨n, rfl⟩
    rw [h3] at h2
    linear_combination (-1 / 2 : ℂ) * h2
  choose σ hσ using exists_liftMap
  set g : ℕ → R3 → ℂ := fun n y => p (2 * n) fun _ => realEmbed (σ y)
  have hg : ∀ n a, g n (liftMap a) = p (2 * n) fun _ => realEmbed a := fun n a =>
    h1 (hσ _) _
  have hsum : ∀ M (a : R4), p.partialSum (2 * M) (realEmbed a) =
      ∑ n ∈ Finset.range M, g n (liftMap a) := fun M a => by
    induction M with
    | zero => simp [FormalMultilinearSeries.partialSum]
    | succ M ih =>
      rw [FormalMultilinearSeries.partialSum] at ih ⊢
      rw [mul_add, mul_one, Finset.sum_range_succ, Finset.sum_range_succ, ih,
        Finset.sum_range_succ, hodd, hg, add_zero]
  have hcont : ∀ n, Continuous (g n) := fun n => by
    refine isQuotientMap_liftMap.continuous_iff.2 ?_
    exact (((p (2 * n)).cont.comp (continuous_pi fun _ => realEmbed.continuous) :
      Continuous fun a : R4 => p (2 * n) fun _ => realEmbed a)).congr fun a => (hg n a).symm
  refine ⟨g, hcont, fun n s y hs => ?_, fun r M => ?_, fun h => ?_⟩
  · obtain ⟨a, rfl⟩ := exists_liftMap y
    rw [show s • liftMap a = liftMap (√s • a) by rw [liftMap_smul, Real.sq_sqrt hs], hg, hg, hsmul,
      pow_mul, ← Complex.ofReal_pow, Real.sq_sqrt hs]
  · have h2 : (fun a : R4 => F (realEmbed a) - p.partialSum (2 * M) (realEmbed a)) =O[𝓝 0]
        fun a => ‖a‖ ^ (2 * M) := by
      have h3 := (hp.isBigO_sub_partialSum_pow (2 * M)).comp_tendsto
        (realEmbed.continuous.tendsto' (0 : R4) 0 (map_zero _))
      simpa [Function.comp_def, LinearIsometry.norm_map] using h3
    obtain ⟨C, h3⟩ := h2.bound
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h3.and hF)
    have hc : Continuous fun y => u y - ∑ n ∈ Finset.range M, g n y :=
      hu.continuous.sub (continuous_finsetSum _ fun n _ => hcont n)
    obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : R3) r).exists_bound_of_continuousOn hc.continuousOn
    refine ⟨max C 0 + max B 0 / (δ ^ 2) ^ M, fun y hy => ?_⟩
    obtain ⟨a, rfl⟩ := exists_liftMap y
    have h5 : 0 ≤ max C 0 * ‖liftMap a‖ ^ M := by positivity
    have h6 : 0 ≤ max B 0 / (δ ^ 2) ^ M * ‖liftMap a‖ ^ M := by positivity
    rw [add_mul]
    rcases lt_or_ge ‖a‖ δ with h7 | h7
    · obtain ⟨h8, h9⟩ := h4 a (mem_ball_zero_iff.2 h7)
      rw [h9, ← hsum]
      refine h8.trans (le_trans ?_ (le_add_of_nonneg_right h6))
      rw [norm_liftMap, ← pow_mul, norm_pow, norm_norm]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
    · refine ((hB _ (by simpa using hy)).trans ?_).trans (le_add_of_nonneg_left h5)
      rw [norm_liftMap, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      refine mul_le_mul (le_max_left _ _) ?_ (by positivity) (le_max_right _ _)
      gcongr
  · obtain ⟨ρ, hρ⟩ := hp
    have h2 : ∀ᶠ a : R4 in 𝓝 0, F (realEmbed a) = 0 := by
      have h3 := (realEmbed.continuous.tendsto' (0 : R4) 0 (map_zero _)).eventually
        hρ.eventually_hasSum
      filter_upwards [h3] with a ha
      rw [zero_add] at ha
      refine ha.unique ?_
      convert hasSum_zero with n
      rcases n.even_or_odd' with ⟨k, rfl | rfl⟩
      · rw [← hg, h]; rfl
      · exact hodd k a
    obtain ⟨δ, hδ, h4⟩ := Metric.eventually_nhds_iff_ball.1 (h2.and hF)
    refine hu.eq_zero (z := 0) ?_
    filter_upwards [ball_mem_nhds 0 (by positivity : 0 < δ ^ 2)] with y hy
    obtain ⟨a, rfl⟩ := exists_liftMap y
    rw [mem_ball_zero_iff, norm_liftMap] at hy
    obtain ⟨h5, h6⟩ := h4 a (mem_ball_zero_iff.2 (lt_of_pow_lt_pow_left₀ 2 hδ.le hy))
    rw [h6, h5]

end MolecularGround
