module

public import MolecularGround.Analysis.ContinuumSobolevCoefficientForm
public import MolecularGround.Analysis.ShiftedInverse

/-! Multiplication by the potential of the nuclei as a bounded map from `H¹` to `L²`, by Hardy's
inequality. -/

open MeasureTheory Filter
open scoped ENNReal InnerProductSpace

@[expose] public noncomputable section

namespace MolecularGround

theorem continuumH1_normSq (u : ContinuumH1) :
    ‖u‖^2 = ‖continuumH1Jet none u‖^2 + ∑ i : Fin 3, ‖continuumH1Jet (some i) u‖^2 := by
  change ‖u.1‖^2=‖u.1.fst‖^2+∑ i : Fin 3,‖u.1.snd i‖^2
  rw [WithLp.prod_norm_sq_eq_of_L2,PiLp.norm_sq_eq_of_L2]

section Generic

variable (𝕜 : Type) [RCLike 𝕜]
variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]

end Generic

end MolecularGround
