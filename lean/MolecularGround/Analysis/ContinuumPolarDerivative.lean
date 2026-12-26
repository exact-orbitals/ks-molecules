module

public import MolecularGround.Analysis.ContinuumPolarMeasure

/-! First derivative of the reduced radial wavefunction. This is an exact
Cartesian-to-radial chain rule for the physical R3 field, not a formal
independent radial derivative. -/

@[expose] public noncomputable section

namespace MolecularGround

/-- Differentiating the reduced field once more gives r u''+2u'. -/
theorem continuumReducedRadial_second_hasDerivAt (u du : ℝ → ℂ) (r : ℝ) (ddu : ℂ)
    (hdu : HasDerivAt u (du r) r) (hddu : HasDerivAt du ddu r) :
    HasDerivAt (fun s : ℝ => u s+s • du s) (2 • du r+r • ddu) r := by
  have h := hdu.add ((hasDerivAt_id r).smul hddu)
  convert h using 1
  · rfl
  · simp <;> ring

end MolecularGround
