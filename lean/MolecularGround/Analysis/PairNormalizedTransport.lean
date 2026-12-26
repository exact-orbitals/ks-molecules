module
public import MolecularGround.Analysis.PairRadialTransport
open MeasureTheory Filter Topology
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- At unit directions the scalar amplitude is independent of both
indices, hence can be removed before the projection on the level. -/
def SecondExpansion.unitAmplitude (E : SecondExpansion B W slow)
    (l l₀ : ℝ) (X : Config m) (U : Config 1) : ℝ :=
  Real.exp (-(l*tagExponent mol 2 D X)) * Real.exp (-(l₀*tagExponent mol 1 slow.rate U))

lemma SecondExpansion.unitAmplitude_pos (E : SecondExpansion B W slow)
    (l l₀ : ℝ) (X : Config m) (U : Config 1) : 0<E.unitAmplitude l l₀ X U :=
  mul_pos (Real.exp_pos _) (Real.exp_pos _)

lemma SecondExpansion.amplitude_mul_eq_unit (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) :
    A.amplitude j l X*E.innerAmplitude j J l₀ U = E.unitAmplitude l l₀ X U := by
  simp [amplitude,innerAmplitude,unitAmplitude,hX,hU]

lemma SecondExpansion.doubleTerm_unit (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (y : Config 1) :
    E.doubleTerm j J l l₀ X U y = E.unitAmplitude l l₀ X U • E.rawCoeff j J l l₀ X U y := by
  rw [E.doubleTerm_eq]
  unfold reconstructedTerm rawCoeff
  simp_rw [E.innerTerm_at,hU,Real.log_one,add_zero]
  rw [←E.amplitude_mul_eq_unit j J l l₀ hX hU,←smul_smul]
  simp only [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring <;> simp

lemma SecondExpansion.innerRadialTransport_unit (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hU' : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    A.amplitude j l X • mol.tagOperator slow.rate 1 (pos y)
      (E.reconstructedTerm j J l l₀ X y) U =
      E.unitAmplitude l l₀ X U • (slow.rate •
        ((j-(J:ℝ)) • E.rawCoeff j J l l₀ X U y+E.innerLogDeriv j J l l₀ X U y)) := by
  rw [E.innerRadialTransport j J l l₀ X hU' y,hU,Real.log_one,add_zero,div_one,smul_smul,
    show A.amplitude j l X*(slow.rate*E.innerAmplitude j J l₀ U)=
      (A.amplitude j l X*E.innerAmplitude j J l₀ U)*slow.rate by ring,
    E.amplitude_mul_eq_unit j J l l₀ hX hU]

lemma SecondExpansion.outerRadialTransport_unit (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} {U : Config 1}
    (hX' : X∈C) (hX : ‖X‖=1) (hU : ‖U‖=1) (y : Config 1) :
    mol.tagOperator D 1 (pos (pairDivision.join U y))
      (E.doubleOuterFunction j J l l₀ X U y) X =
      E.unitAmplitude l l₀ X U • (D •
        ((-(j:ℝ)) • E.rawCoeff j J l l₀ X U y+E.outerLogDeriv j J l l₀ X U y)) := by
  rw [E.outerRadialTransport hD hC hm j J l l₀ hX' U y,hX,hU,Real.log_one,add_zero,div_one,smul_smul,
    show D*A.amplitude j l X*E.innerAmplitude j J l₀ U=
      (A.amplitude j l X*E.innerAmplitude j J l₀ U)*D by ring,
    E.amplitude_mul_eq_unit j J l l₀ hX hU]

/-- Exact normalized same-total-order recurrence with higher-order forcing
explicitly separated. Every term in the last line has smaller second order;
the cross convolution at the current order contains no staying coordinate. -/
lemma SecondExpansion.bidegreeSource_unitTransport (E : SecondExpansion B W slow)
    (hD : D≠0) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (hJ : 0<J) (l l₀ : ℝ) {X : Config m} {U : Config 1}
    (hX : ‖X‖=1) (hU : ‖U‖=1) (hX' : X∈C) (hU' : U∈({0}ᶜ:Set (Config 1))) (y : Config 1) :
    -E.bidegreeSource j J l l₀ X U y =
      E.unitAmplitude l l₀ X U •
      (slow.rate • ((j-((J-1:ℕ):ℝ)) • E.rawCoeff j (J-1) l l₀ X U y+
        E.innerLogDeriv j (J-1) l l₀ X U y) +
      (if 0<j then D • ((-((j-1:ℕ):ℝ)) • E.rawCoeff (j-1) (J-1) l l₀ X U y+
        E.outerLogDeriv (j-1) (J-1) l l₀ X U y) else 0) +
      ∑ i∈Finset.range (j-1), (∑ ν : Fin m,multipole (j-i-1) (pos X ν) (pos U 0)) •
        E.rawCoeff i (J-1) l l₀ X U y) +
      ((∑ s∈Finset.range (J-1), A.amplitude j l X •
        mol.tagOperator slow.rate (J-s) (pos y) (E.reconstructedTerm j s l l₀ X y) U) +
       ∑ i∈Finset.range (j-1),if j-i≤J then
        mol.tagOperator D (j-i) (pos y) (E.doubleOuterFunction i (J-(j-i)) l l₀ X U y) X else 0) := by
  rw [E.bidegreeSource_transportSplit j J hJ l l₀ X U y,
    E.innerRadialTransport_unit j (J-1) l l₀ hX hU hU' y]
  simp_rw [E.outerRadialTransport_unit hD hC hm _ _ l l₀ hX' hX hU y,
    E.doubleTerm_unit _ _ l l₀ hX hU y]
  simp only [smul_add,Finset.smul_sum]
  congr 1
  congr 1
  · split_ifs <;> simp
  · apply Finset.sum_congr rfl
    intro i hi
    rw [smul_comm]

end PairConeInitial
end MolecularGround
