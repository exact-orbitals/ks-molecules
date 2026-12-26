module
public import MolecularGround.Analysis.PairCharacteristicFiniteCombination
public import MolecularGround.Analysis.PairAdmissibleLinearMap
open Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- A finite linear combination of admissible continuations. At each direction the radius is the
least radius of the summands. -/
theorem admissibleFiniteCombination {m : ℕ} {ι : Type*} [Fintype ι]
    (D d : ℝ) {V : Set (Config m×Config 1)}
    (c : ι→ℕ → Config m×Config 1→PairLogPolynomial) (z : ι→ℂ)
    (F : ι→(Config m×Config 1)×ℝ→ℝ→ℂ)
    (hF : ∀ j,IsPairAdmissiblePolynomial V (d/D) (F j) 0)
    (hc : ∀ j,∀ a∈V,∃ K : ℕ,(∀ n,(c j n a).totalDegree≤K) ∧ PairGeometric (fun n=>c j n a))
    (he : ∀ j,∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • F j (a,t) τ =
        pairCharacteristicSum D d τ (fun n=>c j n a) t) :
    let G := fun p τ=>∑ j,z j*F j p τ
    IsPairAdmissiblePolynomial V (d/D) G 0 ∧
    ∀ a∈V,∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      Real.exp (pairPhaseResidue D d a*Real.log (1-D*t/d)) • G (a,t) τ =
        pairCharacteristicSum D d τ (fun n=>∑ j,MvPolynomial.C (z j)*c j n a) t := by
  refine ⟨IsPairAdmissiblePolynomial.sum (fun j=>(hF j).const_mul (z j)),fun a ha=>?_⟩
  choose r hr hre using fun j=>he j a ha
  obtain ⟨R,hR,hRr⟩ := JointLaurentSection.finite_common_radius r hr
  obtain ⟨S,hS,hs⟩ := exists_characteristicFiniteCombination D d (fun j n=>c j n a) z (fun j=>hc j a ha)
  refine ⟨min R S,lt_min hR hS,fun t ht ht' τ=>?_⟩
  dsimp only
  rw [hs t ht (ht'.trans_le (min_le_right _ _)) τ,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [←hre j t ht (ht'.trans_le ((min_le_left _ _).trans (hRr j))) τ]
  simp only [Complex.real_smul]
  ring
end MolecularGround
