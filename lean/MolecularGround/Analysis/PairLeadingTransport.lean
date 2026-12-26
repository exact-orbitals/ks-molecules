module
public import MolecularGround.Analysis.PairProjectedLogDeriv
public import MolecularGround.Analysis.PairLogConvergence
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- At total order zero there is no lower-order forcing, by
pre-index zeros of the coefficients. -/
lemma SecondExpansion.shiftedLower_zero (E : SecondExpansion B W slow)
    (n : ℕ) (l₀ l : ℝ) (X : Config m) {U : Config 1} (hU : U∈({0}ᶜ:Set (Config 1))) :
    E.shiftedLower 0 n l₀ l X U =ᵐ[volume] 0 := by
  let j := slow.index+n
  let J := slow.index+1
  have hi := ae_all_iff.2 (fun s : Fin slow.index=>E.innerOperator_zero j s (J-s)
    (Or.inr s.isLt) l l₀ X hU)
  have ho (k : Fin (j-1)) : ∀ᵐ y : Config 1, (if j-k.val≤J then
      mol.tagOperator D (j-k.val) (pos y) (E.doubleOuterFunction k.val (J-(j-k.val)) l l₀ X U y) X else 0)=0 := by
    by_cases hk : j-k.val≤J
    · have hs : J-(j-k.val)<slow.index := by dsimp [J]; have := k.isLt; omega
      simpa only [if_pos hk] using E.outerOperator_zero k.val (J-(j-k.val)) (j-k.val)
        (Or.inr hs) l l₀ X hU
    · simp [hk]
  filter_upwards [hi,ae_all_iff.2 ho] with y hy hz
  unfold shiftedLower
  simp only [Nat.add_zero,Nat.add_sub_cancel]
  have h₁ : (∑ s∈Finset.range slow.index, A.amplitude j l X •
      mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U)=0 :=
    Finset.sum_eq_zero fun s hs=>by rw [hy ⟨s,Finset.mem_range.1 hs⟩,smul_zero]
  have h₂ : (∑ k∈Finset.range (j-1),if j-k≤J then
      mol.tagOperator D (j-k) (pos y) (E.doubleOuterFunction k (J-(j-k)) l l₀ X U y) X else 0)=0 :=
    Finset.sum_eq_zero fun k hk=>hz ⟨k,Finset.mem_range.1 hk⟩
  change (E.unitAmplitude l l₀ X U)⁻¹ • (_+_)=0
  rw [h₁,h₂,add_zero,smul_zero]

end PairConeInitial
end MolecularGround
