module

public import MolecularGround.Analysis.ContinuumPhysicalH1
public import MolecularGround.Analysis.Factors

open MeasureTheory Filter Set
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The physical conjugate first jet exists by real-linear conjugation
and uniqueness of the weak gradient, without choosing a pointwise H¹ rep. -/
theorem continuumConjugateJet_exists (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i => J (some i) u))
    (hV : ∀ (f : R3 → ℂ) (g : Fin 3 → R3 → ℂ),HasH1Gradient f g → ∃ u : H,J none u=ᵐ[volume] f)
    (v : H) : ∃ u : H,∀ i,J i u=ᵐ[volume] fun x => star (J i v x) := by
  have h := (hG v).clm Complex.conjCLE.toContinuousLinearMap
  obtain ⟨u,hu⟩ := hV _ _ h
  refine ⟨u,fun i=>?_⟩
  cases i with
  | none => exact hu
  | some i => exact (hG u).gradient_ae_eq h hu i

theorem Molecule.continuumReducedPhysicalDensity_symm (mol : Molecule) (R : ℝ) (θ τ : ℝ → ℝ)
    (E : ℂ) (x : R3) (v w : ContinuumJetIndex → ℂ) :
    mol.continuumReducedPhysicalDensity R θ τ E x v w=mol.continuumReducedPhysicalDensity R θ τ E x w v := by
  unfold Molecule.continuumReducedPhysicalDensity Molecule.continuumContourDensity continuumRadialJetPair
    continuumAngularJetPair continuumPhysicalRadialJetPair
  have h : (∑ i : Fin 3,v (some i)*w (some i))=∑ i : Fin 3,w (some i)*v (some i) := by
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [h]
  split <;> ring

/-- Exact energy shift in the reduced form, with q′ real-interior agreement. -/
theorem Molecule.continuumReducedPhysicalDensity_energy_diff (mol : Molecule) (R : ℝ) (θ τ : ℝ → ℝ)
    (hReal : ∀ r<R,θ r=0 ∧ τ r=0) (E F : ℂ) (x : R3) (v w : ContinuumJetIndex → ℂ) :
    mol.continuumReducedPhysicalDensity R θ τ E x v w-mol.continuumReducedPhysicalDensity R θ τ F x v w=
      (F-E)*continuumContourQP (θ ‖x‖) (τ ‖x‖)*v none*w none := by
  unfold Molecule.continuumReducedPhysicalDensity Molecule.continuumContourDensity
  split
  · ring
  · rename_i hx
    obtain ⟨hθ,hτ⟩ := hReal ‖x‖ (lt_of_not_ge hx)
    rw [hθ,hτ]
    simp [continuumContourQP]
    ring

/-- Bilinear contour symmetry on H¹, using conjugate vectors as
sesquilinear tests. -/
theorem continuumTotalContourForm_bilinear_symm
    (J : ContinuumJetIndex → H →L[ℂ] ContinuumL2) (W : H →L[ℂ] ContinuumL2) (mol : Molecule)
    (hW : ∀ v,W v=ᵐ[volume] fun x => mol.potential x • J none v x)
    (hG : ∀ u,HasH1Gradient (J none u) (fun i => J (some i) u))
    (θ τ : ℝ → ℝ) (hθ : Measurable θ) (hτm : Measurable τ) (E : ℂ)
    (R T : ℝ) (hR : 0<R) (hT : 0≤T) (hQ : ∀ a,4*‖mol.position a‖+1≤R) (hτ : ∀ r,|τ r|≤T)
    (u v uc vc : H) (hu : ∀ i,J i uc=ᵐ[volume] fun x => star (J i u x))
    (hv : ∀ i,J i vc=ᵐ[volume] fun x => star (J i v x)) :
    inner ℂ uc (continuumTotalContourForm J W E (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) v)=
    inner ℂ vc (continuumTotalContourForm J W E (mol.continuumPhysicalContourCoefficients θ τ hθ hτm E R T hR hT hQ hτ) u) := by
  rw [continuumTotalContourForm_exact_density J W mol hW hG, continuumTotalContourForm_exact_density J W mol hW hG]
  have hu' : ∀ᵐ x,∀ i,J i uc x=star (J i u x) := (ae_all_iff.2 hu)
  have hv' : ∀ᵐ x,∀ i,J i vc x=star (J i v x) := (ae_all_iff.2 hv)
  apply integral_congr_ae
  filter_upwards [hu',hv'] with x hx hy
  simp_rw [hx,hy,star_star]
  exact mol.continuumReducedPhysicalDensity_symm R θ τ E x _ _

end MolecularGround
