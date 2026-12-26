module
public import MolecularGround.Analysis.PairPhysicalPhase
open Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- The outer-only term introduced by pole subtraction. -/
def pairOuterPhaseConstant {m : ℕ} (D : ℝ) (X : Config m) : ℝ :=
  (∑ ν : Fin m,1/‖pos (pairUnit X) ν‖)/D

/-- The phase of the double series is the phase in the definition of a single solution. -/
theorem pairPhaseResidue_eq_outerPhase {m : ℕ} {D d : ℝ} (hD : 0<D)
    (a : Config m × Config 1) :
    pairPhaseResidue D d a=outerPhase D d a.1 a.2-pairOuterPhaseConstant D a.1 := by
  unfold pairPhaseResidue pairOuterPhaseConstant pairCrossNormalizedJoint pairCrossJoint
    pairCrossCoulomb outerPhase
  simp only [zero_smul,sub_zero,sub_div,Finset.sum_div]
  congr 1
  apply Finset.sum_congr rfl
  intro ν hν
  have he : (D/‖a.1‖)•pos a.1 ν-(d/‖a.2‖)•pos a.2 0 =
      D • (pos (pairUnit a.1) ν-(d/D)•pos (pairUnit a.2) 0) := by
    simp only [pairUnit,pos_smul,smul_sub,smul_smul]
    congr 1
    congr 1
    field_simp [hD.ne']
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos hD]
  ring

end MolecularGround
