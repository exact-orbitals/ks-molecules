module
public import MolecularGround.Analysis.PairProjectedLogSmooth
public import MolecularGround.Analysis.PairDifferentiatedRecurrence
public import MolecularGround.Analysis.PairUnitKernelSmooth
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma normalizedCrossCoeff_smooth (hC : IsDirectionCone C) (hm : 1 ≤ m) (n : ℕ) :
    ContDiffOn ℝ ∞ (fun a : Config m×Config 1=>(normalizedCrossCoeff a.1 a.2 n:ℂ))
      (C ×ˢ ({0}ᶜ:Set (Config 1))) := by
  intro a ha
  have hx := (hC.isOpenCone hm).ne_zero _ ha.1
  have hu : a.2≠0 := ha.2
  have hXu : pairUnit a.1∈C := hC.smul_mem _
    (inv_pos.2 (norm_pos_iff.2 hx)) _ ha.1
  have h := normalizedCrossCoeff_analyticAt a.1 a.2 hx hu ((hC.separated _ hXu).1) n
  exact ((Complex.ofRealCLM.contDiff.contDiffAt).comp a h.contDiffAt).contDiffWithinAt

end PairConeInitial
end MolecularGround
