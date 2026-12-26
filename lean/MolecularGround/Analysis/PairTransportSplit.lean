module
public import MolecularGround.Analysis.PairKernelProjection
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The positive source expression separates precisely into the two
first-order radial transports, higher cross multipoles at the current
total order, and operators of higher total degree. -/
lemma SecondExpansion.bidegreeSource_transportSplit (E : SecondExpansion B W slow)
    (j J : ℕ) (hJ : 0<J) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    -E.bidegreeSource j J l l₀ X U y =
      A.amplitude j l X • mol.tagOperator slow.rate 1 (pos y)
        (E.reconstructedTerm j (J-1) l l₀ X y) U +
      (if 0<j then
        mol.tagOperator D 1 (pos (pairDivision.join U y))
          (E.doubleOuterFunction (j-1) (J-1) l l₀ X U y) X
        else 0) +
      (∑ i∈Finset.range (j-1), (∑ ν : Fin m,multipole (j-i-1) (pos X ν) (pos U 0)) •
        E.doubleTerm i (J-1) l l₀ X U y) +
      ((∑ s∈Finset.range (J-1), A.amplitude j l X •
        mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
       ∑ i∈Finset.range (j-1),if j-i≤J then
        mol.tagOperator D (j-i) (pos y) (E.doubleOuterFunction i (J-(j-i)) l l₀ X U y) X else 0) := by
  unfold bidegreeSource
  rw [neg_neg]
  have hJsum (f : ℕ→ℂ) : ∑ s∈Finset.range J,f s = (∑ s∈Finset.range (J-1),f s)+f (J-1) := by
    conv_lhs => rw [show J=J-1+1 by omega,Finset.sum_range_succ]
  rw [hJsum]
  simp only [show J-(J-1)=1 by omega,if_pos hJ]
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ=> (∑ ν : Fin m,multipole (j-i-1) (pos X ν) (pos U 0)) •
    E.doubleTerm i (J-1) l l₀ X U y),
    Fin.sum_univ_eq_sum_range (fun i : ℕ=> if j-i≤J then
      mol.tagOperator D (j-i) (pos y) (E.doubleOuterFunction i (J-(j-i)) l l₀ X U y) X else 0)]
  by_cases hj : 0<j
  · have hjs : j=(j-1)+1 := by omega
    have hjsum (f : ℕ→ℂ) : ∑ i∈Finset.range j,f i=(∑ i∈Finset.range (j-1),f i)+f (j-1) := by
      conv_lhs => rw [hjs,Finset.sum_range_succ]
    rw [hjsum,hjsum]
    simp only [show j-(j-1)=1 by omega,show j-(j-1)-1=0 by omega,
      if_pos hj,if_pos (show (1:ℕ)≤J by omega)]
    have h := tagOperator_one_plus_cross mol D X U y (E.doubleOuterFunction (j-1) (J-1) l l₀ X U y)
    have he : E.doubleOuterFunction (j-1) (J-1) l l₀ X U y X =
        E.doubleTerm (j-1) (J-1) l l₀ X U y := rfl
    rw [he] at h
    rw [←h]
    abel
  · have hj0 : j=0 := by omega
    subst j
    simp [add_comm]

end PairConeInitial
end MolecularGround
