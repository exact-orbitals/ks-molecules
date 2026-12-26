module

public import MolecularGround.Analysis.ContinuumPotentialMultiplier

/-! The Coulomb term of the inner region is at most a small multiple of the kinetic norm plus a
localized `L²` norm, by Hardy's inequality. -/

open MeasureTheory
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

private theorem continuumYoung {ε a b C : ℝ}
    (hε : 0<ε) (ha : 0≤a) (hb : 0≤b) (hC : 0≤C) :
    C*a*b ≤ ε*a^2+(C^2/(4*ε))*b^2 := by
  have h := sq_nonneg (2*ε*a-C*b)
  have he : 4*ε>0 := by positivity
  have h2 : (4*ε)*(C*a*b) ≤ (4*ε)*(ε*a^2)+(C^2)*b^2 := by nlinarith only [h]
  have h3 : (4*ε)*(ε*a^2+(C^2/(4*ε))*b^2) =
      (4*ε)*(ε*a^2)+(C^2)*b^2 := by field_simp
  exact le_of_mul_le_mul_left (by rw [h3]; exact h2) he

/-- Local loss with a fixed bounded Coulomb multiplier and a local L² map.
Only the kinetic seminorm, not the total H¹ mass, enters the small term. -/
theorem continuumInteriorLoss_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (L W : H →L[ℂ] ContinuumL2) (K : H → ℝ)
    (C ε : ℝ) (hC : 0≤C) (hε : 0<ε) (hK : ∀ u,0≤K u)
    (hW : ∀ u, ‖W u‖≤C*K u) (u : H) :
    |(inner ℂ (L u) (W u)).re|≤ ε*(K u)^2+(C^2/(4*ε))*‖L u‖^2 := by
  calc
    _ ≤ ‖inner ℂ (L u) (W u)‖ := Complex.abs_re_le_norm _
    _ ≤ ‖L u‖*‖W u‖ := norm_inner_le_norm _ _
    _ ≤ ‖L u‖*(C*K u) := mul_le_mul_of_nonneg_left (hW u) (norm_nonneg _)
    _ = C*K u*‖L u‖ := by ring
    _ ≤ _ := continuumYoung hε (hK u) (norm_nonneg _) hC

end MolecularGround
