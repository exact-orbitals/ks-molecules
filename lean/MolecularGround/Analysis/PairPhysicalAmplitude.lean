module
public import MolecularGround.Analysis.PairBidegreeEquation
open MeasureTheory Filter Topology
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The common, logarithm-free scalar amplitude associated with a raw
second coefficient. -/
def SecondExpansion.innerAmplitude (E : SecondExpansion B W slow)
    (j J : ℕ) (l₀ : ℝ) (U : Config 1) : ℝ :=
  Real.exp (-(l₀*tagExponent mol 1 slow.rate U)) *
    ‖U‖^((((j:ℤ)-(J:ℤ):ℤ):ℝ) - tagExponent mol 1 slow.rate U)

lemma SecondExpansion.innerTerm_at (E : SecondExpansion B W slow)
    (i : A.FullIndex) (J : ℕ) (l₀ : ℝ) (U y : Config 1) :
    E.innerTerm i J l₀ y U =
      E.innerAmplitude i.1 J l₀ U • (E.F i J).value (l₀+Real.log ‖U‖) U y := by
  simp [innerTerm,innerAmplitude,seriesTerm]

lemma SecondExpansion.doubleCoeff_outer_homogeneous (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) {X : Config m} (hX : X∈C) (U y : Config 1)
    {ρ : ℝ} (hρ : 0<ρ) :
    E.doubleCoeff i n l₀ l (ρ • X) U y = E.doubleCoeff i n l₀ l X U y := by
  unfold doubleCoeff
  apply Finset.sum_congr rfl
  intro a ha
  unfold LogCoefficient.factor
  simp only [(A.regular (slow.index+n)).homogeneous a _ ρ hρ X hX]

lemma SecondExpansion.doubleCoeff_inner_homogeneous (E : SecondExpansion B W slow)
    (i n : ℕ) (l₀ l : ℝ) (X : Config m) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) {r : ℝ} (hr : 0<r) :
    E.doubleCoeff i n l₀ l X (r • U) y = E.doubleCoeff i n l₀ l X U y := by
  unfold doubleCoeff
  apply Finset.sum_congr rfl
  intro a ha
  rw [(E.regular ⟨slow.index+n,a⟩ (slow.index+i)).value_smul hr _ hU]

end PairConeInitial
end MolecularGround
