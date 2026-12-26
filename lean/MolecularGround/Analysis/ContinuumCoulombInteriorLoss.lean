module

public import MolecularGround.Analysis.ContinuumPotential
public import MolecularGround.Analysis.ContinuumInteriorLoss
public import MolecularGround.Analysis.ContinuumCompactCorrection

/-! Coulomb loss on a ball controlled by arbitrarily small kinetic
energy plus compact localized mass. -/

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace ENNReal

@[expose] public noncomputable section
namespace MolecularGround

theorem continuumLocalCoulomb_pairing (mol : Molecule) (R : ℝ) (f w : ContinuumL2)
    (hw : w =ᵐ[volume] (fun x => mol.potential x • f x)) :
    (inner ℂ (continuumBallMultiplier R f) w).re =
      ∫ x in ball (0:R3) R,mol.potential x*‖f x‖^2 := by
  have hr := integral_re (L2.integrable_inner (𝕜:=ℂ) (continuumBallMultiplier R f) w)
  change (∫ x,(inner ℂ (continuumBallMultiplier R f x) (w x)).re) =
    (∫ x,inner ℂ (continuumBallMultiplier R f x) (w x)).re at hr
  rw [L2.inner_def,← hr,← integral_indicator measurableSet_ball]
  apply integral_congr_ae
  filter_upwards [continuumBoundedMultiplier_ae (continuumBallIndicator R) 1 (by norm_num)
    (continuumBallIndicator_measurable R) (continuumBallIndicator_bound R) f,hw] with x hx hy
  change (continuumBallMultiplier R f) x=continuumBallIndicator R x*f x at hx
  rw [hx,hy]
  by_cases h : x∈ball (0:R3) R
  · simp only [continuumBallIndicator,h,if_true,one_mul,Set.indicator_of_mem]
    rw [Complex.real_smul]
    change (inner ℂ (f x) ((mol.potential x:ℂ) • f x)).re = _
    rw [inner_smul_right,inner_self_eq_norm_sq_to_K]
    simp [Complex.mul_re,← Complex.ofReal_pow]
  · simp [continuumBallIndicator,h]

end MolecularGround
