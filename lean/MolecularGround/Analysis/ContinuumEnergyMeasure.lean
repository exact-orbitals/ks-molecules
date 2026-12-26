module

public import MolecularGround.Analysis.ContinuumSpectralResolvent
public import MolecularGround.Analysis.ContinuumSpectralAtoms

/-! # Scalar Stieltjes representation in the physical energy variable

Push forward the finite scalar spectral measure of the injective bounded inverse B
by (r \mapsto r^{-1}-c). The spectral atom at r=0 is absent by the earlier
bounded rational-filter theorem. Hence the physical nonreal resolvent pairings
are precisely Stieltjes transforms of these finite measures, with no use of an
unbounded spectral theorem.
-/

open MeasureTheory Filter Topology Complex
open scoped CStarAlgebra InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The physical energy corresponding to a nonzero eigenvalue of the bounded inverse. -/
def continuumEnergyMap (c : ℝ) (x : ℝ) : ℝ := x⁻¹ - c

theorem continuumEnergyMap_measurable (c : ℝ) : Measurable (continuumEnergyMap c) :=
  measurable_id.inv.sub measurable_const

/-- The pushforward scalar energy measure. Injectivity of B will ensure the irrelevant
preimage point at r=0 has measure zero. -/
def continuumEnergyMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) (u : H) : Measure ℝ :=
  (continuumSpectralMeasure B hB u).map (fun x : ↑(spectrum ℝ B) => continuumEnergyMap c (x : ℝ))

theorem continuumEnergyMeasure_finite (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (c : ℝ) (u : H) : IsFiniteMeasure (continuumEnergyMeasure B hB c u) := by
  letI : IsFiniteMeasure (continuumSpectralMeasure B hB u) := continuumSpectralMeasure_finite B hB u
  exact Measure.isFiniteMeasure_map _ _

/-- The physical energy resolvent kernel. -/
def continuumPhysicalKernel (z : ℂ) (x : ℝ) : ℂ := ((x : ℂ)-z)⁻¹

private theorem continuumPhysicalKernel_den_ne_zero (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    (x : ℂ)-z ≠ 0 := by
  intro h
  have hh := congrArg Complex.im h
  simp [Complex.sub_im] at hh
  exact hz hh

theorem continuumPhysicalKernel_continuous (z : ℂ) (hz : z.im ≠ 0) :
    Continuous (continuumPhysicalKernel z) :=
  (Complex.continuous_ofReal.sub continuous_const).inv₀
    (continuumPhysicalKernel_den_ne_zero z hz)

theorem continuumPhysicalKernel_norm_le (z : ℂ) (hz : z.im ≠ 0) (x : ℝ) :
    ‖continuumPhysicalKernel z x‖ ≤ |z.im|⁻¹ := by
  have h := Complex.abs_im_le_norm ((x : ℂ)-z)
  rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg] at h
  rw [continuumPhysicalKernel, norm_inv]
  exact (inv_le_inv₀ (norm_pos_iff.mpr (continuumPhysicalKernel_den_ne_zero z hz x))
    (abs_pos.2 hz)).2 h

/-- The rational bounded multiplier and the physical kernel agree at every r ≠ 0. -/
theorem continuumRational_energy_relation (c : ℝ) (z : ℂ) (hz : z.im ≠ 0)
    {r : ℝ} (hr : r ≠ 0) :
    continuumRational ((c : ℂ)+z) (r : ℂ) =
      continuumPhysicalKernel z (continuumEnergyMap c r) := by
  have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr
  have hw : ((c : ℂ)+z).im ≠ 0 := by simpa using hz
  have hden := continuumRational_denominator_nonzero ((c : ℂ)+z) hw r
  have hden' := continuumPhysicalKernel_den_ne_zero z hz (continuumEnergyMap c r)
  unfold continuumRational continuumPhysicalKernel continuumEnergyMap
  push_cast at *
  field_simp [hr', hden, hden']
  ring

private theorem continuumEnergyMap_atom_ae_nonzero (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (hinj : Function.Injective B) (u : H) :
    ∀ᵐ x ∂continuumSpectralMeasure B hB u, ((x : ↑(spectrum ℝ B)) : ℝ) ≠ 0 := by
  have hi : Function.Injective (B - (0 : ℝ) • ContinuousLinearMap.id ℂ H) := by simpa using hinj
  rw [ae_iff]
  simpa using continuumSpectralMeasure_no_atom B hB 0 hi u

/-- The Riesz spectral integral for an arbitrary continuous real function on energy
before pushforward. Compact support is automatic after restriction to the bounded spectrum. -/
theorem continuumSpectralMeasure_continuous_integral (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (u : H) (f : ℝ → ℝ) (hf : Continuous f) :
    ∫ x, f (x : ℝ) ∂continuumSpectralMeasure B hB u =
      (inner ℂ u ((cfc f B) u)).re := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  let F : CompactlySupportedContinuousMap (↑(spectrum ℝ B)) ℝ :=
    ⟨⟨fun x => f x, hf.comp continuous_subtype_val⟩, HasCompactSupport.of_compactSpace _⟩
  rw [cfc_apply f B hB hf.continuousOn]
  exact continuumSpectralMeasure_integral B hB u F

/-- The physical complex kernel integral is the rational integral over
the bounded spectrum. The only exceptional point, r=0, has scalar measure zero. -/
theorem continuumEnergyMeasure_kernel_integral (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (hinj : Function.Injective B) (c : ℝ) (u : H)
    (z : ℂ) (hz : z.im ≠ 0) :
    ∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c u =
      ∫ x, continuumRational ((c : ℂ)+z) (x : ℝ) ∂continuumSpectralMeasure B hB u := by
  unfold continuumEnergyMeasure
  have hm : Measurable (fun x : ↑(spectrum ℝ B) => continuumEnergyMap c (x : ℝ)) :=
    (continuumEnergyMap_measurable c).comp continuous_subtype_val.measurable
  rw [integral_map_of_stronglyMeasurable hm
    (continuumPhysicalKernel_continuous z hz).stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [continuumEnergyMap_atom_ae_nonzero B hB hinj u] with x hx
  exact (continuumRational_energy_relation c z hz hx).symm

private theorem continuum_selfAdjoint_quadratic_im (A : H →L[ℂ] H) (hA : IsSelfAdjoint A)
    (u : H) : (inner ℂ u (A u)).im = 0 := by
  have hh := A.adjoint_inner_right u u
  rw [hA.adjoint_eq] at hh
  have hc := inner_conj_symm (𝕜 := ℂ) u (A u)
  rw [← hh] at hc
  have hi := congrArg Complex.im hc
  rw [Complex.conj_im] at hi
  linarith

private theorem continuum_cfc_real_selfAdjoint (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : ℝ → ℝ) (hf : Continuous f) : IsSelfAdjoint (cfc f B) := by
  rw [cfc_apply f B hB hf.continuousOn]
  exact continuum_cfcHom_selfAdjoint _ _ _

/-- The physical resolvent quadratic pairing equals a scalar Stieltjes transform
of the finite positive energy measure, constructed from B. -/
theorem continuumEnergyMeasure_resolvent_quadratic (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (hinj : Function.Injective B) (c : ℝ) (u : H)
    (z : ℂ) (hz : z.im ≠ 0) :
    inner ℂ u (continuumBoundedResolvent B hB ((c : ℂ)+z)
      (show ((c : ℂ)+z).im ≠ 0 by simpa using hz) u) =
      ∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c u := by
  let w := (c : ℂ)+z
  have hw : w.im ≠ 0 := by simpa [w] using hz
  have hcont : Continuous (fun x : ℝ => continuumRational w (x : ℂ)) := by
    unfold continuumRational
    exact Complex.continuous_ofReal.div
      (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
      (continuumRational_denominator_nonzero w hw)
  have hFr : Continuous (continuumRationalRe w) := Complex.continuous_re.comp hcont
  have hFi : Continuous (continuumRationalIm w) := Complex.continuous_im.comp hcont
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  letI : IsFiniteMeasure (continuumSpectralMeasure B hB u) := continuumSpectralMeasure_finite B hB u
  have hInt : Integrable (fun x : ↑(spectrum ℝ B) => continuumRational w (x : ℝ))
      (continuumSpectralMeasure B hB u) :=
    (hcont.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hQr := continuumSpectralMeasure_continuous_integral B hB u (continuumRationalRe w) hFr
  have hQi := continuumSpectralMeasure_continuous_integral B hB u (continuumRationalIm w) hFi
  have hRim := continuum_selfAdjoint_quadratic_im _ (continuum_cfc_real_selfAdjoint B hB _ hFr) u
  have hIim := continuum_selfAdjoint_quadratic_im _ (continuum_cfc_real_selfAdjoint B hB _ hFi) u
  rw [continuumEnergyMeasure_kernel_integral B hB hinj c u z hz]
  change inner ℂ u (continuumBoundedResolvent B hB w hw u) =
    ∫ x, continuumRational w (x : ℝ) ∂continuumSpectralMeasure B hB u
  rw [continuumBoundedResolvent_real_im_cfc B hB w hw]
  have hre := integral_re hInt
  have him := integral_im hInt
  change (∫ x, (continuumRational w (x : ℝ)).re ∂continuumSpectralMeasure B hB u) =
    (∫ x, continuumRational w (x : ℝ) ∂continuumSpectralMeasure B hB u).re at hre
  change (∫ x, (continuumRational w (x : ℝ)).im ∂continuumSpectralMeasure B hB u) =
    (∫ x, continuumRational w (x : ℝ) ∂continuumSpectralMeasure B hB u).im at him
  change (∫ x, (continuumRational w (x : ℝ)).re ∂continuumSpectralMeasure B hB u) = _ at hQr
  change (∫ x, (continuumRational w (x : ℝ)).im ∂continuumSpectralMeasure B hB u) = _ at hQi
  apply Complex.ext
  · rw [← hre, hQr]
    simp [Complex.mul_re, hIim]
  · rw [← him, hQi]
    simp [Complex.mul_im, hRim]

/-- Polarisation valid even for a non-self-adjoint bounded operator. -/
theorem continuum_complex_quadratic_polarization (A : H →L[ℂ] H) (g f : H) :
    inner ℂ g (A f) =
      (inner ℂ (g+f) (A (g+f)) - inner ℂ (g-f) (A (g-f))) / 4 -
      Complex.I * (inner ℂ (g+Complex.I • f) (A (g+Complex.I • f)) -
        inner ℂ (g-Complex.I • f) (A (g-Complex.I • f))) / 4 := by
  simp
  ring_nf
  rw [Complex.I_sq]
  ring

/-- The exact cross matrix element as the Stieltjes transforms of a finite combination
of positive scalar energy measures. This is the required scalar spectral representation,
and taking a finite sum of such cross pairings introduces no termwise cancellation. -/
theorem continuumEnergyMeasure_resolvent_cross (B : H →L[ℂ] H)
    (hB : IsSelfAdjoint B) (hinj : Function.Injective B) (c : ℝ) (g u : H)
    (z : ℂ) (hz : z.im ≠ 0) :
    inner ℂ g (continuumBoundedResolvent B hB ((c : ℂ)+z)
      (show ((c : ℂ)+z).im ≠ 0 by simpa using hz) u) =
      ((∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g+u)) -
        (∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g-u))) / 4 -
      Complex.I * ((∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g+Complex.I • u)) -
        (∫ x, continuumPhysicalKernel z x ∂continuumEnergyMeasure B hB c (g-Complex.I • u))) / 4 := by
  rw [continuum_complex_quadratic_polarization, continuumEnergyMeasure_resolvent_quadratic B hB hinj c _ z hz,
    continuumEnergyMeasure_resolvent_quadratic B hB hinj c _ z hz,
    continuumEnergyMeasure_resolvent_quadratic B hB hinj c _ z hz,
    continuumEnergyMeasure_resolvent_quadratic B hB hinj c _ z hz]

end MolecularGround
