module
public import MolecularGround.Analysis.PairReconstructedEquation
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- A single coefficient of the outer-tag equation acting on the second
expansion at the aligned order, with the common outer amplitude restored. -/
def SecondExpansion.outerSourceTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) (i : A.RelationIndex j) : ℂ :=
  (mol.pairMultipoleDegree (j-i.1.val-1) i.2.2.val X U y •
      A.termCoordinate i.1 l X i.2.1 X +
    if i.2.2.val=0 then tagDifferential D (j-i.1.val) (A.termCoordinate i.1 l X i.2.1) X else 0) *
      E.alignedTerm j J l₀ U y i

/-- Undo the normalization used to define the forced second-removal system.
This is the exact decomposition of the outer physical operator into its
homogeneous polynomial orders in the second escaping coordinate. -/
lemma SecondExpansion.outerSource_eq (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X≠0) (U y : Config 1) :
    A.amplitude j l X • E.alignedSource j J l l₀ X U y =
      -(∑ i : A.RelationIndex j, E.outerSourceTerm j J l l₀ X U y i) := by
  unfold alignedSource outerSourceTerm
  rw [Finset.smul_sum,←Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  unfold sourceDegree
  rw [←smul_mul_assoc,smul_smul]
  rw [show A.amplitude j l X * (-(A.amplitude j l X)⁻¹)=(-1:ℝ) by
    have h := (A.amplitude_pos j l hX).ne'; field_simp,neg_one_smul,neg_mul]

/-- The true tested double equation with the first amplitude restored and the
physical outer operator written explicitly. This still has the two separate
integer indices j and J, before the analytic total-degree grouping. -/
theorem SecondExpansion.outerInnerEquation (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ y, ((mol.hamiltonian η y-(L+1/2*slow.rate^2)*η y) •
      (A.amplitude j l X • E.reconstructedTerm j J l l₀ X y U) +
      η y • ((∑ s∈Finset.range J, A.amplitude j l X •
        mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
        ∑ i : A.RelationIndex j, E.outerSourceTerm j J l l₀ X U y i))=0 := by
  have h := E.reconstructed_equation hC hm j J l l₀ hX hU hη
  have hx0 := (hC.isOpenCone hm).ne_zero X hX
  calc
    _ = A.amplitude j l X • ∫ y, ((mol.hamiltonian η y-(L+1/2*slow.rate^2)*η y) •
      E.reconstructedTerm j J l l₀ X y U + η y •
      ((∑ s∈Finset.range J, mol.tagOperator slow.rate (J-s) (pos y)
        (E.reconstructedTerm j s l l₀ X y) U) - E.alignedSource j J l l₀ X U y)) := by
      rw [←integral_smul]
      apply integral_congr_ae
      filter_upwards with y
      rw [←Finset.smul_sum]
      have hsrc := E.outerSource_eq j J l l₀ hx0 U y
      have hsrc' : (∑ i : A.RelationIndex j, E.outerSourceTerm j J l l₀ X U y i) =
          -(A.amplitude j l X • E.alignedSource j J l l₀ X U y) := by rw [hsrc,neg_neg]
      rw [hsrc']
      module

    _ = _ := by rw [h,smul_zero]

end PairConeInitial
end MolecularGround
