module
public import MolecularGround.Analysis.PairCharacteristicSumLinear
public import MolecularGround.Analysis.JointLaurentSection
open Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- Finite linear combination of geometric characteristic
germs, on one radius independent of τ. -/
theorem exists_characteristicFiniteCombination {ι : Type*} [Fintype ι]
    (D d : ℝ) (c : ι→ℕ→PairLogPolynomial) (z : ι→ℂ)
    (h : ∀ j,∃ K : ℕ,(∀ n,(c j n).totalDegree≤K) ∧ PairGeometric (c j)) :
    ∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,
      pairCharacteristicSum D d τ (fun n=>∑ j,MvPolynomial.C (z j)*c j n) t =
        ∑ j,z j*pairCharacteristicSum D d τ (c j) t := by
  choose K hK hG using h
  choose r hr hsum using fun j=>pairCharacteristicSum_summable_radius D d (c j) (K j) (hK j) (hG j)
  obtain ⟨R,hR,hRr⟩ := JointLaurentSection.finite_common_radius r hr
  refine ⟨R,hR,fun t ht htR τ=>?_⟩
  have hS (j : ι) : Summable (fun n=>pairCharacteristicTerm D d τ (fun n=>MvPolynomial.C (z j)*c j n) n t) := by
    have hh := (hsum j t ht (htR.trans_le (hRr j)) τ).mul_left (z j)
    convert hh using 1
    funext n
    simp only [pairCharacteristicTerm,pairLogEval,map_mul,MvPolynomial.eval_C]
    ring
  rw [pairCharacteristicSum_finset D d τ t Finset.univ _ (fun j _=>hS j)]
  apply Finset.sum_congr rfl
  intro j _
  exact pairCharacteristicSum_const_mul D d τ t (z j) (c j)
end MolecularGround
