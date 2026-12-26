module
public import MolecularGround.Analysis.ContinuumRadialFluxPotential
open Set
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround

/-- All exact radial differential identities for the physical
sphere-integrated data, under only local smoothness and the PDE. -/
theorem continuumRadialFluxIdentities (u : R3 → ℂ) (V : R3 → ℝ)
    (U : Set R3) (hU : IsOpen U) (hu : ContDiffOn ℝ ∞ u U) (hV : ContDiffOn ℝ ∞ V U)
    (hEq : ∀ x∈U,Δ u x=V x • u x)
    (r d : ℝ) (hd : 0<d) (hR : 0<r-d)
    (hShell : ∀ t∈Icc (r-d) (r+d),∀ dir : ContinuumSphere,t • (dir:R3)∈U)
    (hSphere : ∀ x:R3,x≠0 → scalarSpherePoint r x∈U) :
    let w := continuumPhysicalRadialFluxData u V
    HasDerivAt w.A (2*w.D r) r ∧
    HasDerivAt w.B (deriv w.C r/r^2+deriv w.P r-w.Q r) r ∧
    DifferentiableAt ℝ w.C r ∧ DifferentiableAt ℝ w.P r ∧
    HasDerivAt w.D (w.B r+w.C r/r^2+w.P r) r := by
  intro w
  obtain ⟨hA,hB,hD⟩ := continuumRadialFlux_ABD_deriv u V U hU hu hV.continuousOn hEq r d hd hR hShell hSphere
  have hP := continuumRadialFluxP_deriv u V U hU hu hV r d hd hR hShell
  have hC := continuumRadialFluxC_deriv u V U hU hu r d hd hShell
  refine ⟨hA,?_,hC.differentiableAt,hP.differentiableAt,hD⟩
  have hp := hP.deriv
  change deriv w.P r = _ at hp
  rw [hp]
  exact hB.congr_deriv (by ring)

end MolecularGround
