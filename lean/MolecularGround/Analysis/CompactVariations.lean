module

public import MolecularGround.Analysis.Attraction
public import MolecularGround.Analysis.VariationProducts
public import MolecularGround.Statements.Density

/-!
# Variations with compact support

A variation with compact support is in `H¹` (`IsRelativeVariation.hasH1Gradient`). If `ρ = |U|²`
with `U` in `H¹` and the weak Laplacian of `ρ` is locally in `L²`, then
`∫ ∇u·⟪∇U, U⟫ = - ½ ∫ u Δρ` for every `u` in `H¹` with compact support
(`IsWeakLaplacian.integral_gradient_eq`). The Laplacian of a regular density is locally in `L²`,
because the attraction of the nuclei is (`IsWeakLaplacian.memLp_indicator`).
-/

open MeasureTheory Filter Topology
open scoped InnerProductSpace ENNReal ContDiff Laplacian

public section

namespace MolecularGround

variable {ρ u l : R3 → ℝ} {du : Fin 3 → R3 → ℝ}

/-- A variation with compact support is in `H¹`. -/
lemma IsRelativeVariation.hasH1Gradient (h : IsRelativeVariation ρ u du) (hρ : Continuous ρ)
    (hρ0 : ∀ x, 0 < ρ x) (hc : HasCompactSupport u) : HasH1Gradient u du := by
  have hoff : ∀ x ∉ tsupport u, u x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport hx
  have hfin : volume (tsupport u) ≠ ⊤ := hc.isCompact.measure_lt_top.ne
  refine ⟨?_, fun a => ?_, h.weak⟩
  · exact h.bounded.mono_exponent_of_measure_support_ne_top hoff hfin le_top
  · -- the gradient is zero off the support
    have h0 : ∀ᵐ x, x ∉ tsupport u → du a x = 0 :=
      ae_eq_zero_of_weak_partialDeriv (isClosed_tsupport u) (h.locallyIntegrable a)
        (fun η hη => h.weak η hη a) hoff
    obtain ⟨C, hC⟩ := hc.isCompact.exists_bound_of_continuousOn
      (hρ.inv₀ fun x => (hρ0 x).ne').continuousOn
    have hm := (h.locallyIntegrable a).aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq hm).2 (((h.integrable a).const_mul |C|).mono' (hm.pow 2) ?_)
    filter_upwards [h0] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hx' : x ∈ tsupport u
    · have h1 := (hC x hx').trans (le_abs_self C)
      rw [Pi.inv_apply, Real.norm_of_nonneg (inv_nonneg.2 (hρ0 x).le)] at h1
      calc du a x ^ 2 = (ρ x)⁻¹ * (ρ x * du a x ^ 2) := by
            rw [inv_mul_cancel_left₀ (hρ0 x).ne']
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 (mul_nonneg (hρ0 x).le (sq_nonneg _))
    · rw [hx hx']
      simp

/-- The attraction of the nuclei is locally in `L²`. -/
lemma Molecule.memLp_indicator_potential (mol : Molecule) {K : Set R3} (hK : IsCompact K) :
    MemLp (K.indicator mol.potential) 2 volume := by
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : R3)
  let b : ContDiffBump (0 : R3) := ⟨|R| + 1, |R| + 2, by positivity, by linarith⟩
  have hb1 : ∀ x ∈ K, b x = 1 := fun x hx => b.one_of_mem_closedBall
    (Metric.closedBall_subset_closedBall ((le_abs_self R).trans (lt_add_one _).le) (hR hx))
  have hH := (IsTest.mk b.contDiff b.hasCompactSupport : IsTest b).hasH1Gradient
  have h1 := memLp_finsetSum Finset.univ fun a _ => (hH.hardy (ℓ := .id ℝ R3) (σ := id)
    (fun _ => rfl) (mol.position a)).1.const_mul (mol.charge a)
  refine (h1.indicator hK.measurableSet.nullMeasurableSet).ae_eq (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ K
  · simp [Set.indicator_of_mem hx, Molecule.potential, hb1 x hx, dist_eq_norm, div_eq_mul_inv]
  · simp [Set.indicator_of_notMem hx]

/-- The Laplacian of a regular density is locally in `L²`. -/
lemma IsWeakLaplacian.memLp_indicator (hl : IsWeakLaplacian ρ l) (hρ : Continuous ρ)
    {mol : Molecule} (hb : IsLocallyBounded fun x => l x + 4 * mol.potential x * ρ x) {K : Set R3}
    (hK : IsCompact K) : MemLp (K.indicator l) 2 volume := by
  obtain ⟨C, hC⟩ := hb K hK
  obtain ⟨C', hC'⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have h1 : MemLp (K.indicator fun _ => C) 2 volume :=
    memLp_indicator_const 2 hK.measurableSet.nullMeasurableSet C (Or.inr hK.measure_lt_top.ne)
  refine (h1.norm.add ((mol.memLp_indicator_potential hK).norm.const_mul (4 * C'))).mono'
    (hl.locallyIntegrable.aestronglyMeasurable.indicator hK.measurableSet) ?_
  filter_upwards [hC] with x hx
  by_cases hxK : x ∈ K
  · simp only [Set.indicator_of_mem hxK, Pi.add_apply, Real.norm_eq_abs]
    have h2 := hC' x hxK
    rw [Real.norm_eq_abs] at h2
    calc |l x| = |(l x + 4 * mol.potential x * ρ x) - 4 * mol.potential x * ρ x| := by ring_nf
      _ ≤ |l x + 4 * mol.potential x * ρ x| + |4 * mol.potential x * ρ x| := abs_sub _ _
      _ ≤ |C| + 4 * C' * |mol.potential x| := by
        refine add_le_add ((hx hxK).trans (le_abs_self C)) ?_
        rw [abs_mul, abs_mul, abs_of_pos (four_pos : (0 : ℝ) < 4)]
        nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (mol.potential x))]
  · simp [Set.indicator_of_notMem hxK]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {U : R3 → H}
  {G : Fin 3 → R3 → H}

/-- **Integration by parts against the gradient of a density.** -/
theorem IsWeakLaplacian.integral_gradient_eq (hl : IsWeakLaplacian ρ l) (hρ : Continuous ρ)
    (hl2 : ∀ K, IsCompact K → MemLp (K.indicator l) 2 volume) (hU : HasH1Gradient U G)
    (hUρ : ∀ᵐ x, ‖U x‖ ^ 2 = ρ x) (hu : HasH1Gradient u du) (hc : HasCompactSupport u) :
    ∑ a, ∫ x, du a x * ⟪G a x, U x⟫_ℝ = -(1 / 2 * ∫ x, u x * l x) := by
  obtain ⟨K, hK, w, hw, h0, h1, -⟩ := hu.exists_smoothing_compact hc
  -- the identity for test functions
  have key : ∀ k, ∑ a, ∫ x, partialDeriv a (w k) x * ⟪G a x, U x⟫_ℝ =
      -(1 / 2 * ∫ x, w k x * l x) := fun k => by
    have hd := fun a => (hw k).partialDeriv a
    have hd' := fun a => (hd a).partialDeriv a
    have h2 : ∀ a, ∫ x, partialDeriv a (w k) x * ⟪G a x, U x⟫_ℝ =
        -(1 / 2 * ∫ x, partialDeriv a (partialDeriv a (w k)) x * ρ x) := fun a => by
      obtain ⟨C, hC⟩ := (hd a).compact.exists_bound_of_continuous (hd a).smooth.continuous
      obtain ⟨C', hC'⟩ := (hd' a).compact.exists_bound_of_continuous (hd' a).smooth.continuous
      have h3 := hU.integral_partialDeriv_mul_sq (hd a).smooth a (C := max C C')
        fun x _ => ⟨(hC x).trans (le_max_left _ _), (hC' x).trans (le_max_right _ _)⟩
      rw [integral_congr_ae (hUρ.mono fun x hx => by simp only [hx] :
        (fun x => partialDeriv a (partialDeriv a (w k)) x * ‖U x‖ ^ 2) =ᵐ[volume]
          fun x => partialDeriv a (partialDeriv a (w k)) x * ρ x)] at h3
      linarith
    have i1 : ∀ a, Integrable fun x => partialDeriv a (partialDeriv a (w k)) x * ρ x := fun a =>
      ((hd' a).smooth.continuous.mul hρ).integrable_of_hasCompactSupport (hd' a).compact.mul_right
    simp only [h2]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← integral_finsetSum _ fun a _ => i1 a]
    have h3 := hl.weak _ (hw k)
    simp only [laplacian_eq_sum_partialDeriv (hw k).smooth, Finset.mul_sum] at h3
    simp only [mul_comm _ (ρ _), mul_comm _ (l _), h3]
  -- the limit
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have m1 : ∀ a, MemLp (K.indicator fun x => ⟪G a x, U x⟫_ℝ) 2 volume := fun a => by
    refine ((hU.memLp_gradient a).norm.const_mul √C).of_le
      ((hU.memLp_gradient a).aestronglyMeasurable.inner
        hU.memLp.aestronglyMeasurable |>.indicator hK.measurableSet) ?_
    filter_upwards [hUρ] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, norm_mul, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have h2 : ‖U x‖ ≤ √C := Real.le_sqrt_of_sq_le (hx.trans_le ((le_abs_self _).trans (hC x hxK)))
      calc ‖⟪G a x, U x⟫_ℝ‖ ≤ ‖G a x‖ * ‖U x‖ := norm_inner_le_norm _ _
        _ ≤ √C * ‖G a x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
    · rw [Set.indicator_of_notMem hxK, norm_zero]
      exact norm_nonneg _
  have e : ∀ {f v : R3 → ℝ}, (∀ᵐ x, x ∉ K → v x = 0) →
      ∫ x, K.indicator f x • v x = ∫ x, v x * f x := fun hv => by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    by_cases hxK : x ∈ K
    · simp only [Set.indicator_of_mem hxK, smul_eq_mul, mul_comm]
    · simp [hx hxK]
  have t1 := tendsto_finsetSum Finset.univ fun a _ =>
    (h1 a).mono_univ.tendsto_integral_smul (m1 a)
  have t2 := ((h0.mono_univ.tendsto_integral_smul (hl2 K hK)).const_mul (1 / 2)).neg
  simp only [e ((h1 _).limit_eq_zero), e h0.limit_eq_zero,
    e (ae_of_all _ (h0.eq_zero _)), e (ae_of_all _ ((h1 _).eq_zero _)), key] at t1 t2
  exact tendsto_nhds_unique t1 t2

end MolecularGround
