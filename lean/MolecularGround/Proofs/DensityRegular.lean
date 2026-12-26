module

public import MolecularGround.Analysis.Mixture
public import MolecularGround.Analysis.SmoothDensity

/-!
# The density of a ground state is regular

The states of a mixture form one solution with values in a Hilbert space
(`IsGroundDensity.exists_solution`). Near the nuclei the estimates of its density are in
`MolecularGround/Analysis/DensityEquations.lean`, and off the nuclei it is smooth by
`MolecularGround/Analysis/SmoothDensity.lean`.
-/

open MeasureTheory

public section

namespace MolecularGround

/-- Every ground density has a regular representative. -/
theorem groundDensityRegular : GroundDensityRegular := by
  intro mol n _ ρ hρ
  obtain ⟨-, -, -, -, -, hρ1, -⟩ := id hρ
  obtain ⟨E, u, g, h, hu, hN⟩ := hρ.exists_solution
  obtain ⟨ρ', K, hae, hK, h0, hroot, hlap⟩ := h.exists_lipschitz_density
  have hae' : ρ' =ᵐ[volume] ρ := hae.trans hu.symm
  exact ⟨ρ', hae', h0, hρ1.congr hae'.symm, (integral_congr_ae hae').trans hN,
    hK.locallyLipschitz, hroot, hlap, h.contDiffOn_density hK.continuous hae⟩

end MolecularGround
