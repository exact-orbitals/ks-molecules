module

public import MolecularGround.Analysis.ContinuumAggregateTransform

/-! The nonnegative scalar Stieltjes transform is holomorphic on the
slit energy plane (including the full negative axis). The estimate is local and
uses only finiteness of the scalar measures, not any positive continuum claim. -/

open MeasureTheory Filter Topology Set Metric
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

def continuumEnergySlit : Set ℂ := {z | z.re < 0 ∨ z.im ≠ 0}

theorem continuumEnergySlit_isOpen : IsOpen continuumEnergySlit := by
  unfold continuumEnergySlit
  exact (isOpen_lt Complex.continuous_re continuous_const).union
    (isOpen_ne_fun Complex.continuous_im continuous_const)

/-- Uniform distance from each nearby complex parameter to all nonnegative energies. -/
theorem continuumEnergySlit_local_bound {z : ℂ} (hz : z ∈ continuumEnergySlit) :
    ∃ d > 0, ∀ w ∈ ball z d, ∀ x : ℝ, 0 ≤ x → d ≤ ‖(x:ℂ) - w‖ := by
  rcases hz with hr | hi
  · refine ⟨-z.re/2, by linarith, ?_⟩
    intro w hw x hx
    have hw' := Complex.abs_re_le_norm (w-z)
    rw [Complex.sub_re] at hw'
    have hwd : ‖w-z‖ < -z.re/2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hwr := (abs_le.mp (hw'.trans hwd.le)).2
    have h := Complex.abs_re_le_norm ((x:ℂ)-w)
    rw [Complex.sub_re, Complex.ofReal_re] at h
    exact le_trans (le_trans (by linarith) (le_abs_self (x-w.re))) h
  · refine ⟨|z.im|/2, by positivity, ?_⟩
    intro w hw x hx
    have hw' := Complex.abs_im_le_norm (w-z)
    rw [Complex.sub_im] at hw'
    have hwd : ‖w-z‖ < |z.im|/2 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have hab := abs_sub_abs_le_abs_sub z.im w.im
    rw [abs_sub_comm z.im w.im] at hab
    have h := Complex.abs_im_le_norm ((x:ℂ)-w)
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h
    exact le_trans (by linarith) h

/-- The original Stieltjes kernel on the nonnegative measure is complex differentiable
off the cut, with exact differentiated inverse-square kernel. -/
theorem continuum_nonnegative_transform_hasDerivAt (μ : Measure ℝ) [IsFiniteMeasure μ]
    {z : ℂ} (hz : z ∈ continuumEnergySlit) :
    HasDerivAt (fun w : ℂ => ∫ x in Ici (0:ℝ), continuumPhysicalKernel w x ∂μ)
      (∫ x in Ici (0:ℝ), (((x:ℂ)-z)^2)⁻¹ ∂μ) z := by
  obtain ⟨d,hd,hbound⟩ := continuumEnergySlit_local_bound hz
  let ν := μ.restrict (Ici (0:ℝ))
  have hae : ∀ᵐ x ∂ν, 0 ≤ x := ae_restrict_mem measurableSet_Ici
  have hnz : ∀ w ∈ ball z d, ∀ x : ℝ, 0 ≤ x → (x:ℂ)-w ≠ 0 := by
    intro w hw x hx hzero
    have h := hbound w hw x hx
    rw [hzero,norm_zero] at h
    linarith
  have hmeas (w : ℂ) : AEStronglyMeasurable (continuumPhysicalKernel w) ν :=
    (Complex.continuous_ofReal.sub continuous_const).measurable.inv.aestronglyMeasurable
  have hmeas' : AEStronglyMeasurable (fun x : ℝ => (((x:ℂ)-z)^2)⁻¹) ν :=
    ((Complex.continuous_ofReal.sub continuous_const).pow 2).measurable.inv.aestronglyMeasurable
  have hfi : Integrable (continuumPhysicalKernel z) ν := by
    apply Integrable.of_bound (hmeas z) d⁻¹
    filter_upwards [hae] with x hx
    have hh := hbound z (mem_ball_self hd) x hx
    rw [continuumPhysicalKernel,norm_inv]
    exact (inv_le_inv₀ (lt_of_lt_of_le hd hh) hd).2 hh
  have hb : ∀ᵐ (x : ℝ) ∂ν, ∀ w ∈ ball z d, ‖(((x:ℂ)-w)^2)⁻¹‖ ≤ (d^2)⁻¹ := by
    filter_upwards [hae] with x hx w hw
    have hh := hbound w hw x hx
    rw [norm_inv, norm_pow]
    exact (inv_le_inv₀ (pow_pos (lt_of_lt_of_le hd hh) 2) (pow_pos hd 2)).2 (by gcongr)
  have hdif : ∀ᵐ x ∂ν, ∀ w ∈ ball z d, HasDerivAt (fun w => continuumPhysicalKernel w x)
      ((((x:ℂ)-w)^2)⁻¹) w := by
    filter_upwards [hae] with x hx w hw
    have h := ((hasDerivAt_id w).const_sub (x:ℂ)).inv (hnz w hw x hx)
    convert h using 1
    · funext v
      simp [continuumPhysicalKernel]
    · simp [one_div]
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hd)
    (Eventually.of_forall hmeas) hfi hmeas' hb (integrable_const _) hdif).2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- This is the analytic continuation through the negative real energies of the
*aggregate* physical matrix-element resolvent. -/
def continuumAggregateStieltjes (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) {M : ℕ} (g f : Fin M → H) (z : ℂ) : ℂ :=
    ((∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i+f i)) -
        (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i-f i))) / 4 -
      Complex.I * ((∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i+Complex.I • f i)) -
        (∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g i-Complex.I • f i))) / 4

theorem continuumAggregateStieltjes_analytic (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) {M : ℕ} (g f : Fin M → H) :
    AnalyticOnNhd ℂ (continuumAggregateStieltjes B hB c g f) continuumEnergySlit := by
  apply DifferentiableOn.analyticOnNhd _ continuumEnergySlit_isOpen
  have hsum (u : Fin M → H) : DifferentiableOn ℂ
      (fun z => ∑ i, ∫ x in Ici 0, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (u i))
      continuumEnergySlit := by
    apply DifferentiableOn.fun_sum
    intro i hi z hz
    letI := continuumEnergyMeasure_finite B hB c (u i)
    exact (continuum_nonnegative_transform_hasDerivAt (continuumEnergyMeasure B hB c (u i)) hz).differentiableAt.differentiableWithinAt
  unfold continuumAggregateStieltjes
  have h₁ := (hsum (fun i => g i+f i)).fun_sub (hsum (fun i => g i-f i))
  have h₂ := (hsum (fun i => g i+Complex.I • f i)).fun_sub (hsum (fun i => g i-Complex.I • f i))
  exact (h₁.div_const 4).fun_sub ((h₂.const_mul Complex.I).div_const 4)

theorem continuumAggregateStieltjes_eq_resolvent (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hinj : Function.Injective B) (c : ℝ) {M : ℕ} (g f : Fin M → H)
    (hneg : (∑ i, continuumEnergyMeasure B hB c (g i + f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - f i)).restrict (Iio 0))
    (hnegi : (∑ i, continuumEnergyMeasure B hB c (g i + Complex.I • f i)).restrict (Iio 0) =
      (∑ i, continuumEnergyMeasure B hB c (g i - Complex.I • f i)).restrict (Iio 0))
    (z : ℂ) (hz : z.im ≠ 0) :
    continuumAggregateStieltjes B hB c g f z =
      continuumPairing g f (continuumBoundedResolvent B hB ((c:ℂ)+z) (by simpa using hz)) :=
  (continuum_aggregate_resolvent_on_nonnegative B hB hinj c g f z hz hneg hnegi).symm

end MolecularGround
