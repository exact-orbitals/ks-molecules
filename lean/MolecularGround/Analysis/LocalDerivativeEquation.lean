module

public import MolecularGround.Analysis.LocalWeakRecovery

/-!
# Differentiating local equations

The local distributional Laplacian commutes with weak coordinate differentiation. This statement
does not require a classical representative or a globally valid equation.
-/

open MeasureTheory Filter Topology
open scoped ContDiff InnerProductSpace ENNReal Laplacian

@[expose] public noncomputable section

namespace MolecularGround

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup F]
  [InnerProductSpace ℝ F] [CompleteSpace F]
  {u l : EuclideanSpace ℝ ι → F} {g dl : ι → EuclideanSpace ℝ ι → F}
  {Ω : Set (EuclideanSpace ℝ ι)}

/-- Weakly differentiate the equation on the same region. -/
lemma HasWeakLaplacianIn.weak_gradient (h : HasWeakLaplacianIn Ω u l)
    (hu : HasH1Gradient u g) (hl : HasH1Gradient l dl) (a : ι) :
    HasWeakLaplacianIn Ω (g a) (dl a) := by
  intro η hη hs
  have hh := hu.weak _ hη.laplacian a
  rw [partialDeriv_laplacian hη.smooth a, h _ (hη.partialDeriv a)
    ((tsupport_partialDeriv η a).trans hs), hl.weak η hη a, neg_inj] at hh
  exact hh.symm

end MolecularGround
