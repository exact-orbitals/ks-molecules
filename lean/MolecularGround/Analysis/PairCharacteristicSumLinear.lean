module
public import MolecularGround.Analysis.PairCharacteristicConvergence
public import MolecularGround.Analysis.PairJetGrowth
public import MolecularGround.Analysis.LaurentLogEvaluation
open Filter Topology MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

lemma pairCharacteristicSum_summable_radius (D d : ℝ) (c : ℕ→PairLogPolynomial)
    (K : ℕ) (hK : ∀ n,(c n).totalDegree≤K) (hG : PairGeometric c) :
    ∃ R>0,∀ t,0<t → t<R → ∀ τ : ℝ,Summable (fun n=>pairCharacteristicTerm D d τ c n t) := by
  obtain ⟨A,hA,B,hB,h⟩ := hG
  refine ⟨1/(2*B),by positivity,fun t ht htR τ=>?_⟩
  have hBt : B*t<1 := by
    have hh := (lt_div_iff₀ (by positivity : 0<2*B)).1 htR
    nlinarith [mul_pos hB ht]
  exact pairCharacteristicTerm_summable D d τ c hK hA.le hB ht hBt h

lemma pairCharacteristicSum_const_mul (D d τ t : ℝ) (z : ℂ) (c : ℕ→PairLogPolynomial) :
    pairCharacteristicSum D d τ (fun n=>MvPolynomial.C z*c n) t =
      z*pairCharacteristicSum D d τ c t := by
  unfold pairCharacteristicSum
  rw [←tsum_mul_left]
  congr 1
  funext n
  simp only [pairCharacteristicTerm,pairLogEval,map_mul,MvPolynomial.eval_C]
  ring

lemma pairCharacteristicSum_finset (D d τ t : ℝ) {ι : Type*} (s : Finset ι)
    (c : ι→ℕ→PairLogPolynomial)
    (h : ∀ j∈s,Summable (fun n=>pairCharacteristicTerm D d τ (c j) n t)) :
    pairCharacteristicSum D d τ (fun n=>∑ j∈s,c j n) t =
      ∑ j∈s,pairCharacteristicSum D d τ (c j) t := by
  unfold pairCharacteristicSum
  have hh := LaurentLogSeries.hasSum_finset s
    (fun j n=>pairCharacteristicTerm D d τ (c j) n t)
    (fun j=>∑' n,pairCharacteristicTerm D d τ (c j) n t)
    (fun j hj=>(h j hj).hasSum)
  convert hh.tsum_eq using 1
  congr 1
  funext n
  simp only [pairCharacteristicTerm,pairLogEval,map_sum,Finset.mul_sum]

end MolecularGround
