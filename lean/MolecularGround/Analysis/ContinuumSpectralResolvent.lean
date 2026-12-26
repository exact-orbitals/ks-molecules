module

public import MolecularGround.Analysis.ContinuumBoundedResolvent
public import MolecularGround.Analysis.ContinuumScalarSpectral

/-! # The bounded resolvent is its scalar continuous functional calculus multiplier

For a bounded self-adjoint inverse B, the nonreal resolvent constructed directly in
`ContinuumBoundedResolvent` equals the rational functional calculus
(r/(1-wr)) on the real spectrum of B. Thus the scalar spectral measures of
`ContinuumScalarSpectral` are the measures of this bounded resolvent.
-/

open Complex MeasureTheory
open scoped CStarAlgebra InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The spectral rational multiplier for a nonreal resolvent. -/
def continuumRational (w z : ℂ) : ℂ := z / (1 - w*z)

theorem continuumRational_denominator_nonzero (w : ℂ) (hw : w.im ≠ 0) (x : ℝ) :
    1 - w * (x : ℂ) ≠ 0 := by
  intro h
  have hi := congrArg Complex.im h
  simp [Complex.sub_im, Complex.mul_im] at hi
  have hx : x = 0 := hi.resolve_left hw
  simp [hx] at h

private theorem continuum_spectrum_real (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (z : ℂ) (hz : z ∈ spectrum ℂ B) : (z.re : ℂ) = z := by
  simpa using hB.spectrumRestricts.rightInvOn hz

/-- The boundedly constructed nonreal resolvent is the CFC rational function. -/
theorem continuumBoundedResolvent_eq_cfc (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) :
    continuumBoundedResolvent B hB w hw = cfc (continuumRational w) B := by
  have hnormal := hB.isStarNormal
  have hden : ∀ z ∈ spectrum ℂ B, 1 - w*z ≠ 0 := by
    intro z hz
    rw [← continuum_spectrum_real B hB z hz]
    exact continuumRational_denominator_nonzero w hw z.re
  have hD : Continuous (fun z : ℂ => 1-w*z) :=
    continuous_const.sub (continuous_const.mul continuous_id)
  have hF : ContinuousOn (continuumRational w) (spectrum ℂ B) :=
    continuous_id.continuousOn.div hD.continuousOn hden
  have hDen : cfc (fun z : ℂ => 1-w*z) B = continuumDenominator B w := by
    rw [cfc_sub (fun _ : ℂ => 1) (fun z => w*z) B continuous_const.continuousOn
      (continuous_const.mul continuous_id).continuousOn, cfc_const 1 B hnormal]
    have hc : cfc (fun z : ℂ => w*z) B = w • B := by
      rw [show (fun z : ℂ => w*z) = fun z => w • id z from rfl,
        cfc_smul w (id : ℂ → ℂ) B continuous_id.continuousOn, cfc_id ℂ B hnormal]
    rw [hc, map_one, continuumDenominator]
    rfl
  have hprod : cfc (continuumRational w) B * continuumDenominator B w = B := by
    rw [← hDen, ← cfc_mul (continuumRational w) (fun z => 1-w*z) B hF hD.continuousOn]
    have h := cfc_congr (a := B)
      (f := fun z => continuumRational w z * (1-w*z)) (g := (id : ℂ → ℂ)) (fun z hz => by
        unfold continuumRational
        exact div_mul_cancel₀ _ (hden z hz))
    rw [h, cfc_id ℂ B hnormal]
  ext y
  obtain ⟨x,rfl⟩ := (continuumDenominator_bijective B hB w hw).2 y
  rw [continuumBoundedResolvent_on_denominator, ← ContinuousLinearMap.mul_apply, hprod]

/-- Real part of the rational spectral multiplier, on the real spectrum of B. -/
def continuumRationalRe (w : ℂ) (x : ℝ) : ℝ := (continuumRational w (x : ℂ)).re

/-- Imaginary part of the rational spectral multiplier, on the real spectrum of B. -/
def continuumRationalIm (w : ℂ) (x : ℝ) : ℝ := (continuumRational w (x : ℂ)).im

private theorem continuumRational_real_continuous (w : ℂ) (hw : w.im ≠ 0) :
    Continuous (fun x : ℝ => continuumRational w (x : ℂ)) := by
  unfold continuumRational
  exact Complex.continuous_ofReal.div
    (continuous_const.sub (continuous_const.mul Complex.continuous_ofReal))
    (continuumRational_denominator_nonzero w hw)

/-- Real and imaginary continuous functional calculi reconstruct exactly the bounded
nonreal resolvent. -/
theorem continuumBoundedResolvent_real_im_cfc (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (w : ℂ) (hw : w.im ≠ 0) :
    continuumBoundedResolvent B hB w hw = cfc (continuumRationalRe w) B +
      Complex.I • cfc (continuumRationalIm w) B := by
  have hFr : Continuous (continuumRationalRe w) :=
    Complex.continuous_re.comp (continuumRational_real_continuous w hw)
  have hFi : Continuous (continuumRationalIm w) :=
    Complex.continuous_im.comp (continuumRational_real_continuous w hw)
  have hr : Continuous (fun z : ℂ => (continuumRationalRe w z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hFr.comp Complex.continuous_re)
  have hi : Continuous (fun z : ℂ => (continuumRationalIm w z.re : ℂ)) :=
    Complex.continuous_ofReal.comp (hFi.comp Complex.continuous_re)
  rw [continuumBoundedResolvent_eq_cfc B hB w hw]
  have h := cfc_congr (a := B) (f := continuumRational w)
    (g := fun z : ℂ => (continuumRationalRe w z.re : ℂ) +
      Complex.I • (continuumRationalIm w z.re : ℂ)) (fun z hz => by
        change continuumRational w z = (↑(continuumRational w (z.re : ℂ)).re : ℂ) +
          Complex.I • (↑(continuumRational w (z.re : ℂ)).im : ℂ)
        rw [continuum_spectrum_real B hB z hz, smul_eq_mul, mul_comm Complex.I]
        exact (Complex.re_add_im _).symm)
  rw [h, cfc_add B (fun z : ℂ => (continuumRationalRe w z.re : ℂ))
    (fun z : ℂ => Complex.I • (continuumRationalIm w z.re : ℂ))
    hr.continuousOn (hi.const_smul Complex.I).continuousOn,
    cfc_smul Complex.I (fun z : ℂ => (continuumRationalIm w z.re : ℂ)) B hi.continuousOn,
    ← cfc_real_eq_complex _ hB, ← cfc_real_eq_complex _ hB]

end MolecularGround
