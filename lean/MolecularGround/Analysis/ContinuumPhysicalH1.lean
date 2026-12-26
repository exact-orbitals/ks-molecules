module

public import MolecularGround.Analysis.ContinuumBasicEstimateBounded
public import MolecularGround.Analysis.ContinuumPotential

open MeasureTheory Filter Set Metric
open scoped ContDiff InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Definitional wrapper of the Sobolev graph, keeping typeclass
resolution from unfolding the large concrete subtype at every occurrence. -/
def ContinuumPhysicalH1 : Type := ContinuumH1

noncomputable instance : NormedAddCommGroup ContinuumPhysicalH1 := by
  unfold ContinuumPhysicalH1
  infer_instance

noncomputable instance : InnerProductSpace ℂ ContinuumPhysicalH1 := by
  unfold ContinuumPhysicalH1
  infer_instance

instance : CompleteSpace ContinuumPhysicalH1 := by
  unfold ContinuumPhysicalH1
  infer_instance

def continuumPhysicalH1Jet : ContinuumJetIndex → (ContinuumPhysicalH1 →L[ℂ] ContinuumL2) := by
  unfold ContinuumPhysicalH1
  exact continuumH1Jet

theorem continuumPhysicalH1Gradient (u : ContinuumPhysicalH1) :
    HasH1Gradient (continuumPhysicalH1Jet none u) (fun i => continuumPhysicalH1Jet (some i) u) := by
  unfold continuumPhysicalH1Jet
  exact hasH1Gradient_sobolevSpace u

theorem continuumPhysicalH1Representative (f : R3→ℂ) (g : Fin 3→R3→ℂ) (hg : HasH1Gradient f g) :
    ∃ u : ContinuumPhysicalH1, continuumPhysicalH1Jet none u =ᵐ[volume] f := by
  refine ⟨hg.toSobolev,?_⟩
  unfold continuumPhysicalH1Jet
  exact hg.memLp.coeFn_toLp

theorem continuumPhysicalH1Potential (mol : Molecule) :
    ∃ (W : ContinuumPhysicalH1 →L[ℂ] ContinuumL2) (Cpot : ℝ), 0≤Cpot ∧
      (∀ v, W v=ᵐ[volume] fun x => mol.potential x • continuumPhysicalH1Jet none v x) ∧
      (∀ u,‖W u‖^2≤Cpot*∑ i : Fin 3,‖continuumPhysicalH1Jet (some i) u‖^2) := by
  unfold continuumPhysicalH1Jet ContinuumPhysicalH1
  exact continuumPotentialMultiplier mol

end MolecularGround
