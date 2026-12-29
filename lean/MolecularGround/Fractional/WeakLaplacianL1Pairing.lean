module

public import MolecularGround.Analysis.FormDensity
public import MolecularGround.Analysis.HardyBounded
public import MolecularGround.Statements.Density

/-!
# Pairing a locally integrable weak Laplacian

Compact bounded Sobolev tests have smooth approximants with a common compact
support and uniform bound. Their gradients converge in `L²`, while their
products with the weak Laplacian converge by dominated convergence.
-/

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal InnerProductSpace Laplacian

public section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {ρ l u : R3 → ℝ} {du : Fin 3 → R3 → ℝ} {U : R3 → H} {G : Fin 3 → R3 → H}

/-- Integration by parts for a locally `L¹` Laplacian and a bounded, compactly
supported `H¹` test. -/
theorem IsWeakLaplacian.integral_gradient_eq_of_bounded
    (hl : IsWeakLaplacian ρ l) (hρ : Continuous ρ) (hU : HasH1Gradient U G)
    (hUρ : ∀ᵐ x, ‖U x‖ ^ 2 = ρ x) (hu : HasH1Gradient u du)
    (hb : MemLp u ∞ volume) (hc : HasCompactSupport u) :
    ∑ a, ∫ x, du a x * ⟪G a x, U x⟫_ℝ = -(1 / 2 * ∫ x, u x * l x) := by
  obtain ⟨w, hw, h0, h1, -, hM, -, hae⟩ := hu.exists_smoothing
  obtain ⟨M, -, hMu⟩ := exists_norm_le_of_memLp_top hb
  let K := Metric.cthickening 1 (tsupport u)
  have hK : IsCompact K := hc.isCompact.cthickening
  have ht (k : ℕ) : IsTest (w k) := ⟨hw k, HasCompactSupport.intro hK (h0.eq_zero k)⟩
  have key (k : ℕ) : ∑ a, ∫ x, partialDeriv a (w k) x * ⟪G a x, U x⟫_ℝ =
      -(1 / 2 * ∫ x, w k x * l x) := by
    let hd := fun a => (ht k).partialDeriv a
    let hd' := fun a => (hd a).partialDeriv a
    have he (a : Fin 3) : ∫ x, partialDeriv a (w k) x * ⟪G a x, U x⟫_ℝ =
        -(1 / 2 * ∫ x, partialDeriv a (partialDeriv a (w k)) x * ρ x) := by
      obtain ⟨C, hC⟩ := (hd a).compact.exists_bound_of_continuous (hd a).smooth.continuous
      obtain ⟨D, hD⟩ := (hd' a).compact.exists_bound_of_continuous (hd' a).smooth.continuous
      have hq := hU.integral_partialDeriv_mul_sq (hd a).smooth a (C := max C D)
        fun x _ => ⟨(hC x).trans (le_max_left _ _), (hD x).trans (le_max_right _ _)⟩
      rw [integral_congr_ae (hUρ.mono fun x hx => by simp only [hx] :
        (fun x => partialDeriv a (partialDeriv a (w k)) x * ‖U x‖ ^ 2) =ᵐ[volume]
          fun x => partialDeriv a (partialDeriv a (w k)) x * ρ x)] at hq
      linarith
    have hi (a : Fin 3) : Integrable (fun x => partialDeriv a (partialDeriv a (w k)) x * ρ x) :=
      ((hd' a).smooth.continuous.mul hρ).integrable_of_hasCompactSupport (hd' a).compact.mul_right
    simp only [he]
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← integral_finsetSum _ fun a _ => hi a]
    have hq := hl.weak _ (ht k)
    simp only [laplacian_eq_sum_partialDeriv (ht k).smooth, Finset.mul_sum] at hq
    simp only [mul_comm _ (ρ _), mul_comm _ (l _), hq]
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hρ.continuousOn
  have hinner (a : Fin 3) : MemLp (K.indicator fun x => ⟪G a x, U x⟫_ℝ) 2 volume := by
    refine ((hU.memLp_gradient a).norm.const_mul √C).of_le
      ((hU.memLp_gradient a).aestronglyMeasurable.inner
        hU.memLp.aestronglyMeasurable |>.indicator hK.measurableSet) ?_
    filter_upwards [hUρ] with x hx
    by_cases hxK : x ∈ K
    · rw [Set.indicator_of_mem hxK, norm_mul, norm_norm, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      have hbound : ‖U x‖ ≤ √C :=
        Real.le_sqrt_of_sq_le (hx.trans_le ((le_abs_self _).trans (hC x hxK)))
      calc ‖⟪G a x, U x⟫_ℝ‖ ≤ ‖G a x‖ * ‖U x‖ := norm_inner_le_norm _ _
        _ ≤ √C * ‖G a x‖ := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    · rw [Set.indicator_of_notMem hxK, norm_zero]
      exact norm_nonneg _
  have hremove {f v : R3 → ℝ} (hv : ∀ᵐ x, x ∉ K → v x = 0) :
      ∫ x, K.indicator f x • v x = ∫ x, v x * f x := by
    refine integral_congr_ae (hv.mono fun x hx => ?_)
    by_cases hxK : x ∈ K
    · simp only [Set.indicator_of_mem hxK, smul_eq_mul, mul_comm]
    · simp [hx hxK]
  have t₁ := tendsto_finsetSum Finset.univ fun a _ =>
    (h1 a).mono_univ.tendsto_integral_smul (hinner a)
  have t₂ := tendsto_integral_mul_of_bounded hl.locallyIntegrable hK (l := atTop)
    (w := w) (w₀ := u) (C := M) (fun k => (hw k).continuous)
    (fun k x => by simpa only [Real.norm_eq_abs] using hM M hMu k x)
    (h0.eq_zero) hae
  have t₂' := (t₂.const_mul (1 / 2)).neg
  simp only [hremove ((h1 _).limit_eq_zero), hremove (ae_of_all _ ((h1 _).eq_zero _)), key] at t₁
  exact tendsto_nhds_unique t₁ (by simpa only [mul_comm (l _)] using t₂')

end MolecularGround
