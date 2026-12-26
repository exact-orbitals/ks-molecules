module
public import MolecularGround.Analysis.PairShiftedTransport
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Projection of the shifted recurrence: the scalar amplitude
cancels, and the level component of the radial transport plus its
lower-order forcing is zero. -/
theorem SecondExpansion.shiftedTransport_projected (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    (i n : ℕ) (l₀ l : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1)))
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ) :
    ∫ y,inner ℂ (φ y)
      (E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y))=0 := by
  have hzero := E.bidegreeSource_projected_zero hC hm levels inverse (slow.index+n)
    (slow.index+i+1) l l₀ hX' hU' hφ
  have he := oneConfig.measurePreserving.quasiMeasurePreserving.ae
    (E.shiftedTransport_eq_source hD hC hm i n l₀ l hX hU hX' hU')
  have hEq : ∫ y, inner ℂ (φ y) (-E.bidegreeSource (slow.index+n) (slow.index+i+1) l l₀ X U (oneConfig y)) =
      E.unitAmplitude l l₀ X U • ∫ y,inner ℂ (φ y)
        (E.shiftedTransport i n l₀ l X U (oneConfig y)+E.shiftedLower i n l₀ l X U (oneConfig y)) := by
    rw [←integral_smul]
    apply integral_congr_ae
    filter_upwards [he] with y hy
    rw [hy]
    simp [Complex.real_smul,inner_smul_right]
    ring
  have hz : ∫ y,inner ℂ (φ y) (-E.bidegreeSource (slow.index+n) (slow.index+i+1) l l₀ X U (oneConfig y))=0 := by
    simp_rw [inner_neg_right,integral_neg,hzero,neg_zero]
  rw [hz] at hEq
  exact (smul_eq_zero.1 hEq.symm).resolve_left (E.unitAmplitude_pos l l₀ X U).ne'

end PairConeInitial
end MolecularGround
