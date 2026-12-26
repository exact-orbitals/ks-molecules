module

public import Mathlib

/-! # Scalar spectral measures of a bounded self-adjoint operator

The continuous functional calculus and Riesz's theorem give a positive measure on the spectrum for
each vector. Pairings of two vectors follow by polarization. So the unbounded operator needs no
spectral theorem.
-/

open MeasureTheory
open scoped CStarAlgebra InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private theorem continuum_cfc_nonneg (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : C(↑(spectrum ℝ B), ℝ)) (hf : ∀ x, 0 ≤ f x) (u : H) :
    0 ≤ (inner ℂ u ((cfcHom hB f) u)).re := by
  let g : C(↑(spectrum ℝ B), ℝ) :=
    ⟨fun x => Real.sqrt (f x), Real.continuous_sqrt.comp f.continuous⟩
  have hgg : g * g = f := by
    ext x
    exact Real.mul_self_sqrt (hf x)
  let A := cfcHom hB g
  have hg : star g = g := by ext x; simp
  have hA : IsSelfAdjoint A := by
    change star (cfcHom hB g) = cfcHom hB g
    rw [← map_star, hg]
  rw [← hgg, map_mul]
  change 0 ≤ (inner ℂ u (A (A u))).re
  have hinner := A.adjoint_inner_right u (A u)
  rw [hA.adjoint_eq] at hinner
  rw [hinner]
  change 0 ≤ RCLike.re (inner ℂ (A u) (A u))
  rw [inner_self_eq_norm_sq]
  positivity

/-- The Riesz-positive linear functional for a single vector on the compact real spectrum. -/
def continuumSpectralFunctional (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (u : H) :
    CompactlySupportedContinuousMap (↑(spectrum ℝ B)) ℝ →ₚ[ℝ] ℝ where
  toLinearMap :=
    { toFun := fun f => (inner ℂ u ((cfcHom hB f.toContinuousMap) u)).re
      map_add' := by
        intro f g
        change (inner ℂ u ((cfcHom hB (f.toContinuousMap + g.toContinuousMap)) u)).re = _
        rw [map_add]
        simp
      map_smul' := by
        intro c f
        change (inner ℂ u ((cfcHom hB (c • f.toContinuousMap)) u)).re = _
        rw [map_smul]
        simp }
  monotone' := by
    intro f g hfg
    change (inner ℂ u ((cfcHom hB f.toContinuousMap) u)).re ≤
      (inner ℂ u ((cfcHom hB g.toContinuousMap) u)).re
    have h := continuum_cfc_nonneg B hB (g.toContinuousMap - f.toContinuousMap)
      (fun x => sub_nonneg.2 (hfg x)) u
    rw [map_sub] at h
    simpa using h

theorem continuumSpectralFunctional_apply (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (u : H)
    (f : CompactlySupportedContinuousMap (↑(spectrum ℝ B)) ℝ) :
    continuumSpectralFunctional B hB u f =
      (inner ℂ u ((cfcHom hB f.toContinuousMap) u)).re := rfl

/-- Positive scalar spectral measure, constructed only on the compact spectrum of the bounded
operator. -/
def continuumSpectralMeasure (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (u : H) :
    Measure (↑(spectrum ℝ B)) := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  exact RealRMK.rieszMeasure (continuumSpectralFunctional B hB u)

theorem continuumSpectralMeasure_finite (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (u : H) :
    IsFiniteMeasure (continuumSpectralMeasure B hB u) := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  unfold continuumSpectralMeasure
  infer_instance

theorem continuumSpectralMeasure_integral (B : H →L[ℂ] H) (hB : IsSelfAdjoint B) (u : H)
    (f : CompactlySupportedContinuousMap (↑(spectrum ℝ B)) ℝ) :
    ∫ x, f x ∂continuumSpectralMeasure B hB u =
      (inner ℂ u ((cfcHom hB f.toContinuousMap) u)).re := by
  letI : CompactSpace (↑(spectrum ℝ B)) := isCompact_iff_compactSpace.mp (spectrum.isCompact B)
  unfold continuumSpectralMeasure
  rw [RealRMK.integral_rieszMeasure, continuumSpectralFunctional_apply]

/-- Cross-vector polarisation for a self-adjoint operator; it uses four (real) quadratic
pairings with fixed coefficients. This supplies a finite linear combination of positive
scalar measures, without asserting any of those measures vanishes separately. -/
theorem continuum_quadratic_polarization (A : H →L[ℂ] H) (hA : IsSelfAdjoint A) (g f : H) :
    inner ℂ g (A f) =
      ⟨((inner ℂ (g + f) (A (g + f))).re - (inner ℂ (g - f) (A (g - f))).re) / 4,
        -((inner ℂ (g + Complex.I • f) (A (g + Complex.I • f))).re -
        (inner ℂ (g - Complex.I • f) (A (g - Complex.I • f))).re) / 4⟩ := by
  have hswap := A.adjoint_inner_right f g
  rw [hA.adjoint_eq] at hswap
  have hconj' : star (inner ℂ f (A g)) = inner ℂ g (A f) := by
    rw [hswap, Complex.star_def]
    exact inner_conj_symm (𝕜 := ℂ) g (A f)
  have hRe := congrArg Complex.re hconj'
  have hIm := congrArg Complex.im hconj'
  rw [Complex.star_def, Complex.conj_re] at hRe
  rw [Complex.star_def, Complex.conj_im] at hIm
  apply Complex.ext
  · simp [Complex.add_re, Complex.sub_re, hRe] <;> linarith
  · simp [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.sub_re, hRe, hIm] <;> linarith

/-- A real continuous functional-calculus multiplier is self-adjoint. -/
theorem continuum_cfcHom_selfAdjoint (B : H →L[ℂ] H) (hB : IsSelfAdjoint B)
    (f : C(↑(spectrum ℝ B), ℝ)) : IsSelfAdjoint (cfcHom hB f) := by
  change star (cfcHom hB f) = cfcHom hB f
  rw [← map_star]
  congr 1

end MolecularGround
