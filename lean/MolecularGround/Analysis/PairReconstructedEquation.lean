module
public import MolecularGround.Analysis.PairInnerIntegrals
open MeasureTheory Filter Topology
open scoped ContDiff Laplacian
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

def SecondExpansion.reconstructedTerm (E : SecondExpansion B W slow)
    (j J : ℕ) (l l₀ : ℝ) (X : Config m) (y : Config 1) : Config 1 → ℂ :=
  fun U=>∑ a : Fin (A.F j).size, E.innerTerm ⟨j,a⟩ J l₀ y U * (A.F j).factor l X a

lemma SecondExpansion.reconstructed_tagOperator (E : SecondExpansion B W slow)
    (j J p : ℕ) (l l₀ : ℝ) (X : Config m) (y : Config 1) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) :
    mol.tagOperator slow.rate p (pos y) (E.reconstructedTerm j J l l₀ X y) U =
      ∑ a : Fin (A.F j).size, mol.tagOperator slow.rate p (pos y) (E.innerTerm ⟨j,a⟩ J l₀ y) U *
        (A.F j).factor l X a := by
  have hd := tagDifferential_sum_mul slow.rate p (I:=Finset.univ) (f:=fun a : Fin (A.F j).size=>E.innerTerm ⟨j,a⟩ J l₀ y) (fun a : Fin (A.F j).size=>(A.F j).factor l X a)
    isClosed_singleton.isOpen_compl hU
    (fun a _=>(E.regular ⟨j,a⟩ J).contDiffOn_seriesTerm
      (isConeExponent_tagExponent mol 1 slow.rate isDirectionCone_single (by decide)) ((j:ℤ)-(J:ℤ)) l₀ y)
  simp_rw [tagOperator_eq_differential]
  rw [show E.reconstructedTerm j J l l₀ X y=(fun Y=>∑ a : Fin (A.F j).size, E.innerTerm ⟨j,a⟩ J l₀ y Y * (A.F j).factor l X a) from rfl,hd,Finset.smul_sum,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  simp [Complex.real_smul]
  ring

def SecondExpansion.basisEquationIntegrand (E : SecondExpansion B W slow)
    (j J : ℕ) (a : Fin (A.F j).size) (l₀ : ℝ) (U : Config 1) (η : Config 1 → ℝ)
    (y : Config 1) : ℂ :=
  (mol.hamiltonian η y-(L+1/2*slow.rate^2)*η y) • E.innerTerm ⟨j,a⟩ J l₀ y U +
    η y • (∑ s∈Finset.range J, mol.tagOperator slow.rate (J-s) (pos y)
      (E.innerTerm ⟨j,a⟩ s l₀ y) U -
      E.alignedSource j J (B.logarithm j a) l₀ (B.direction j a) U y)

lemma SecondExpansion.basisEquation_integral_zero (E : SecondExpansion B W slow)
    (j J : ℕ) (a : Fin (A.F j).size) (l₀ : ℝ) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ y,E.basisEquationIntegrand j J a l₀ U η y=0 := by
  have h := E.equation ⟨j,a⟩ J l₀ η hη U hU
  unfold basisEquationIntegrand
  simp_rw [E.alignedSource_basis_eq]
  exact h

lemma SecondExpansion.basisEquation_integrable (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C)
    (j J : ℕ) (a : Fin (A.F j).size) (l₀ : ℝ) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    Integrable (E.basisEquationIntegrand j J a l₀ U η) := by
  unfold basisEquationIntegrand
  simp only [smul_sub,Finset.smul_sum]
  apply Integrable.add
  · exact L2Limit.integrable_smul (memLp_hamiltonian hη) (E.innerTerm_memLp ⟨j,a⟩ J l₀ U)
  · apply Integrable.sub
    · exact integrable_finsetSum _ fun s _=>E.tagOperator_integrable ⟨j,a⟩ s (J-s) l₀ hU hη
    · unfold alignedSource
      simp_rw [Finset.smul_sum]
      apply integrable_finsetSum
      intro i hi
      unfold alignedTerm
      split_ifs with h
      · exact E.sourceFactor_integrable ⟨i.1.val,i.2.1⟩ (i.1.val+J+i.2.2.val-j) l₀ hU
          (A.sourceDegree_isFactor hC j i.1 (B.logarithm j a) (B.mem j a) i.2.1 i.2.2) hη
      · simp

/-- The reconstructed equation with arbitrary outer evaluation,
using the aligned source compatibility rather than assuming linearity of
arbitrary formal expansion choices. -/
theorem SecondExpansion.reconstructed_equation (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (j J : ℕ) (l l₀ : ℝ) {X : Config m} (hX : X∈C) {U : Config 1}
    (hU : U∈({0}ᶜ:Set (Config 1))) {η : Config 1 → ℝ} (hη : IsTest η) :
    ∫ y, ((mol.hamiltonian η y-(L+1/2*slow.rate^2)*η y) • E.reconstructedTerm j J l l₀ X y U +
      η y • (∑ s∈Finset.range J, mol.tagOperator slow.rate (J-s) (pos y)
        (E.reconstructedTerm j s l l₀ X y) U - E.alignedSource j J l l₀ X U y))=0 := by
  classical
  have hsum : ∫ y, ∑ a : Fin (A.F j).size, E.basisEquationIntegrand j J a l₀ U η y *
      (A.F j).factor l X a=0 := by
    rw [integral_finsetSum]
    · simp_rw [integral_mul_const,E.basisEquation_integral_zero j J _ l₀ hU hη,zero_mul]
      simp
    · intro a ha
      exact (E.basisEquation_integrable hC j J a l₀ hU hη).mul_const _
  refine (integral_congr_ae ?_).trans hsum
  filter_upwards [E.alignedSource_eq hC hm j J l l₀ hX hU] with y hy
  simp_rw [E.reconstructed_tagOperator j _ _ l l₀ X y hU]
  rw [hy,Finset.sum_comm]
  unfold reconstructedTerm basisEquationIntegrand
  simp_rw [add_mul,smul_mul_assoc,smul_sub,Finset.smul_sum,←Finset.sum_sub_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  rw [←Finset.smul_sum,←Finset.sum_mul]
  simp [Complex.real_smul]
  ring

end PairConeInitial
end MolecularGround
