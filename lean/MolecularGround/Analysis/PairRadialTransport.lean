module
public import MolecularGround.Analysis.PairTransportSplit
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Coefficient logarithmic derivatives, with both logarithms
remaining independent symbols. -/
def SecondExpansion.innerLogDeriv (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  ∑ a : Fin (A.F j).size, (A.F j).factor l X a *
    (E.F ⟨j,a⟩ J).derivValue l₀ U y

def SecondExpansion.outerLogDeriv (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  ∑ a : Fin (A.F j).size, (A.F j).derivFactor l X a *
    (E.F ⟨j,a⟩ J).value l₀ U y

def SecondExpansion.rawCoeff (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) : ℂ :=
  ∑ a : Fin (A.F j).size, (A.F j).factor l X a *
    (E.F ⟨j,a⟩ J).value l₀ U y

lemma SecondExpansion.rawCoeff_doubleCoeff (E : SecondExpansion B W slow)
    (i n : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    E.rawCoeff (slow.index+n) (slow.index+i) l l₀ X U y =
      E.doubleCoeff i n l₀ l X U y := rfl

lemma SecondExpansion.rawCoeff_hasDerivAt_outer (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (U y : Config 1) :
    HasDerivAt (fun L=>E.rawCoeff j J L l₀ X U y) (E.outerLogDeriv j J l l₀ X U y) l := by
  unfold rawCoeff outerLogDeriv
  exact HasDerivAt.fun_sum fun a _=>((A.F j).hasDerivAt_factor l X a).mul_const _

/-- Exact inner first-order radial term from the physical double series:
no derivative of the staying electron occurs. -/
lemma SecondExpansion.innerRadialTransport (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    A.amplitude j l X • mol.tagOperator slow.rate 1 (pos y)
      (E.reconstructedTerm j J l l₀ X y) U =
      (A.amplitude j l X * (slow.rate/‖U‖*E.innerAmplitude j J l₀ U)) •
        ((j-(J:ℝ)) • E.rawCoeff j J l (l₀+Real.log ‖U‖) X U y+
          E.innerLogDeriv j J l (l₀+Real.log ‖U‖) X U y) := by
  rw [E.reconstructed_tagOperator j J 1 l l₀ X y hU]
  unfold rawCoeff innerLogDeriv
  simp_rw [E.innerTerm_firstOrder _ _ _ hU]
  push_cast
  simp only [smul_add,Finset.smul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

/-- Exact outer first-order radial term with both inner electrons counted. -/
lemma SecondExpansion.outerRadialTransport (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) (U y : Config 1) :
    mol.tagOperator D 1 (pos (pairDivision.join U y))
      (E.doubleOuterFunction j J l l₀ X U y) X =
      (D/‖X‖*A.amplitude j l X*E.innerAmplitude j J l₀ U) •
        ((-(j:ℝ)) • E.rawCoeff j J l (l₀+Real.log ‖U‖) X U y+
          E.outerLogDeriv j J l (l₀+Real.log ‖U‖) X U y) := by
  have he : mol.tagOperator D 1 (pos (pairDivision.join U y))
      (E.doubleOuterFunction j J l l₀ X U y) X =
      ∑ a : Fin (A.F j).size, mol.tagOperator D 1 (pos (pairDivision.join U y))
        (A.termCoordinate j l X a) X * E.innerTerm ⟨j,a⟩ J l₀ y U := by
    unfold doubleOuterFunction
    simp_rw [tagOperator_eq_differential]
    rw [tagDifferential_sum_mul D 1 _ hC.isOpen hX (fun a _=>A.termCoordinate_smooth hC hm j l X a),
      Finset.smul_sum,←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    simp [Complex.real_smul]
    ring
  rw [he]
  simp_rw [A.firstOrder_termCoordinate hD hC hm j l hX,E.innerTerm_at]
  unfold rawCoeff outerLogDeriv
  simp only [smul_add,Finset.smul_sum]
  rw [←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

end PairConeInitial
end MolecularGround
