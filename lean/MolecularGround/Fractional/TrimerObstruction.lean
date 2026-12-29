module

public import MolecularGround.Fractional.TrimerPhysicalInnerRatio

/-! Uniform obstruction for the physical equilateral trimer at fractional occupation.
The terminal argument uses logarithmic cutoffs on the signed crossing strip. -/

namespace MolecularGround.Fractional

/-- A fixed pair at each sufficiently separated equilateral trimer supplies ground
Fock mixtures throughout a common interval. Every scalar representing potential
fails the infinitesimal form bound, the global Kato condition, and the Lieb condition. -/
public theorem uniformTrimerObstruction : UniformTrimerObstruction :=
  ReciprocalCrossing.uniform_obstruction_of_ratio
    ReciprocalCrossing.physicalInnerRatio_of_mixedLower

end MolecularGround.Fractional
