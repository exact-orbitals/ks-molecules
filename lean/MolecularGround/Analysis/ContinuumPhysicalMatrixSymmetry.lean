module

public import MolecularGround.Analysis.ContinuumPhysicalPositiveScale

/-!
# The pairing of the resolvent is symmetric

The operator `h - E` has a real potential, so the bilinear pairing `∫ f (h - E)⁻¹ g` is symmetric in
`f` and `g`. With a complex conjugate it is the inner product with the resolvent.
-/

open Filter MeasureTheory
open scoped InnerProductSpace

public section

namespace MolecularGround

/-- The complex conjugate of a function in `L²`. -/
@[expose] noncomputable def continuumLpConj (u : ContinuumL2) : ContinuumL2 :=
  (Lp.memLp u).star.toLp fun x => star (u x)

theorem continuumLpConj_ae (u : ContinuumL2) :
    (continuumLpConj u : R3 → ℂ) =ᵐ[volume] fun x => star (u x) :=
  (Lp.memLp u).star.coeFn_toLp

theorem continuumLpConj_compact {u : ContinuumL2} {R : ℝ} (hu : ∀ᵐ x : R3, R ≤ ‖x‖ → u x = 0) :
    ∀ᵐ x : R3, R ≤ ‖x‖ → continuumLpConj u x = 0 := by
  filter_upwards [hu, continuumLpConj_ae u] with x hx he hr
  rw [he, hx hr, star_zero]

theorem continuumLpConj_weighted {u : ContinuumL2} {κ : ℝ}
    (hu : MemLp (fun x : R3 => Real.exp (κ * ‖x‖) • u x) 2 volume) :
    MemLp (fun x : R3 => Real.exp (κ * ‖x‖) • continuumLpConj u x) 2 volume := by
  refine (memLp_congr_ae ?_).1 hu.star
  filter_upwards [continuumLpConj_ae u] with x hx
  rw [Pi.star_apply, star_smul, hx, star_trivial]

theorem continuumMatrixBilinear_conj_left (u v : ContinuumL2) :
    continuumMatrixBilinear (continuumLpConj u) v = inner ℂ u v := by
  rw [continuumMatrixBilinear_apply, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [continuumLpConj_ae u] with x hx
  rw [hx, continuumComplex_inner_eq_star]

/-- The form of `h - E` is symmetric as a bilinear form. Here `u'` and `v'` are the complex
conjugates of `u` and `v`. -/
theorem continuumRealCoulombForm_symm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2)
    (mol : Molecule) (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • J none v x) (E : ℂ)
    {u v u' v' : H} (hu : ∀ i, J i u' =ᵐ[volume] fun x => star (J i u x))
    (hv : ∀ i, J i v' =ᵐ[volume] fun x => star (J i v x)) :
    inner ℂ u' (continuumRealCoulombForm J W E v) =
      inner ℂ v' (continuumRealCoulombForm J W E u) := by
  have h (i) (a : R3 → ℝ) : ∫ x, inner ℂ (J i u' x) (a x • J i v x) =
      ∫ x, inner ℂ (J i v' x) (a x • J i u x) := by
    refine integral_congr_ae ?_
    filter_upwards [hu i, hv i] with x hx hy
    simp only [continuumComplex_inner_eq_star, hx, hy, star_star, Complex.real_smul]
    ring
  have h1 (i) := h i fun _ => 1
  simp only [one_smul] at h1
  simp only [continuumRealCoulombForm_pairing J W mol hW, h, h1]

theorem continuumPhysicalMatrix_symm (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x) {E : ℂ}
    (hE : E.im ≠ 0) (f g : ContinuumL2) :
    continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W E) f g =
      continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W E) g f := by
  have hA := continuumRealCoulombForm_nonreal_isUnit mol continuumPhysicalH1Jet W hW
    continuumPhysicalH1Gradient continuumPhysicalH1Representative continuumPhysicalH1_norm_identity
    E hE
  set A := continuumRealCoulombForm continuumPhysicalH1Jet W E with hAdef
  have hinv (y) : A (Ring.inverse A y) = y :=
    congrArg (fun L : ContinuumPhysicalH1 →L[ℂ] ContinuumPhysicalH1 => L y)
      (Ring.mul_inverse_cancel _ hA)
  have key (f g : ContinuumL2) {u' : ContinuumPhysicalH1}
      (hu : ∀ i, continuumPhysicalH1Jet i u' =ᵐ[volume] fun x => star (continuumPhysicalH1Jet i
        (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint f)) x)) :
      continuumMatrixResolvent A f g =
        inner ℂ u' (A (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint g))) := by
    refine Eq.trans ?_ (congrArg (inner ℂ u') (hinv _)).symm
    refine Eq.trans ?_ ((continuumPhysicalH1Jet none).adjoint_inner_right u' g).symm
    rw [L2.inner_def, continuumMatrixResolvent_apply]
    refine integral_congr_ae ?_
    filter_upwards [hu none] with x hx
    rw [continuumComplex_inner_eq_star, hx, star_star, mul_comm]
  obtain ⟨u', hu⟩ := continuumConjugateJet_exists continuumPhysicalH1Jet continuumPhysicalH1Gradient
    continuumPhysicalH1Representative
    (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint f))
  obtain ⟨v', hv⟩ := continuumConjugateJet_exists continuumPhysicalH1Jet continuumPhysicalH1Gradient
    continuumPhysicalH1Representative
    (Ring.inverse A ((continuumPhysicalH1Jet none).adjoint g))
  rw [key f g hu, key g f hv]
  exact continuumRealCoulombForm_symm _ W mol hW E hu hv

theorem continuumPhysicalMatrix_conj (mol : Molecule) (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2)
    (hW : ∀ v, W v =ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x)
    {c : ℝ} (hc : 1 + 2 * ‖W‖ ^ 2 ≤ c) {B : ContinuumL2 →L[ℂ] ContinuumL2}
    (hB : IsShiftedInverse mol c B) {E : ℂ} (hE : E.im ≠ 0) (g f : ContinuumL2) :
    continuumMatrixResolvent (continuumRealCoulombForm continuumPhysicalH1Jet W E) g
        (continuumLpConj f) =
      inner ℂ f (continuumBoundedResolvent B hB.isPositive.isSelfAdjoint (c + E)
        (continuum_shifted_nonreal c E hE) g) := by
  rw [continuumMatrixResolvent_solution, continuumPhysicalForm_resolvent_eq mol W hW c hc B hB E hE,
    continuumMatrixBilinear_conj_left]

end MolecularGround
