module
public import MolecularGround.Analysis.PairLogEvaluation
open MeasureTheory Filter Topology MvPolynomial
open scoped ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The two partial derivations on the projected logarithmic
polynomial agree exactly with projection of the two physical derivatives. -/
lemma SecondExpansion.projectedLogPoly_innerDeriv (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (j J : ℕ) (l₀ l : ℝ)
    (X : Config m) (U : Config 1) :
    pairLogEval l₀ l (pderiv 0 (E.projectedLogPoly φ j J X U)) =
      ∫ y,inner ℂ (φ y) (E.innerLogDeriv j J l l₀ X U (oneConfig y)) := by
  unfold projectedLogPoly innerLogDeriv pairLogEval
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,pderiv_C,mul_zero,zero_add,add_zero,map_mul,map_add,MvPolynomial.eval_C]
  simp_rw [show ∀ a : Fin (A.F j).size, MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] ((A.F j).logPoly 1 X a)=(A.F j).factor l X a from
    fun a=>by simpa [pairLogEval] using (A.F j).eval_logPoly 1 l₀ l X a]
  simp_rw [show ∀ a : Fin (A.F j).size, MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (pderiv 0 ((A.F j).logPoly 1 X a))=0 from
    fun a=>by exact (A.F j).eval_logPoly_deriv_other (by decide : (1:Fin 2)≠0) l₀ l X a]
  simp_rw [show ∀ a : Fin (A.F j).size,∀ b : Fin (E.F ⟨j,a⟩ J).size,
    MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (pderiv 0 ((E.F ⟨j,a⟩ J).logPoly 0 U b))=(E.F ⟨j,a⟩ J).derivFactor l₀ U b from
    fun a b=>by simpa [pairLogEval] using (E.F ⟨j,a⟩ J).eval_logPoly_deriv_same 0 l₀ l U b]
  simp only [mul_zero,zero_mul,add_zero]
  have hinner (a : Fin (A.F j).size) : MemLp (fun y=>(E.F ⟨j,a⟩ J).derivValue l₀ U (oneConfig y)) 2 volume := by
    unfold LogCoefficient.derivValue
    exact memLp_finsetSum _ fun b _=>((E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving
      oneConfig.measurePreserving).const_mul _
  rw [integral_complex_inner_sum Finset.univ φ hφ _ (fun a _=>hinner a)]
  apply Finset.sum_congr rfl
  intro a ha
  congr 1
  unfold LogCoefficient.derivValue LogCoefficient.derivFactor
  symm
  simpa only [Function.comp_apply,mul_comm] using
    integral_complex_inner_sum Finset.univ φ hφ
      (fun b : Fin (E.F ⟨j,a⟩ J).size => (E.F ⟨j,a⟩ J).space b ∘ oneConfig)
      (fun b _=>(E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving oneConfig.measurePreserving)
      (fun b=>∑ p : Fin ((E.F ⟨j,a⟩ J).logDegree+1),
        ((p:ℝ)*l₀^((p:ℕ)-1)) • (E.F ⟨j,a⟩ J).coeff b p U)

lemma SecondExpansion.projectedLogPoly_outerDeriv (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (hφ : MemLp φ 2 volume) (j J : ℕ) (l₀ l : ℝ)
    (X : Config m) (U : Config 1) :
    pairLogEval l₀ l (pderiv 1 (E.projectedLogPoly φ j J X U)) =
      ∫ y,inner ℂ (φ y) (E.outerLogDeriv j J l l₀ X U (oneConfig y)) := by
  unfold projectedLogPoly outerLogDeriv pairLogEval
  simp only [map_sum,Derivation.leibniz,smul_eq_mul,pderiv_C,mul_zero,zero_add,add_zero,map_mul,map_add,MvPolynomial.eval_C]
  simp_rw [show ∀ a : Fin (A.F j).size, MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (pderiv 1 ((A.F j).logPoly 1 X a))=(A.F j).derivFactor l X a from
    fun a=>by simpa [pairLogEval] using (A.F j).eval_logPoly_deriv_same 1 l₀ l X a]
  simp_rw [show ∀ a : Fin (A.F j).size,∀ b : Fin (E.F ⟨j,a⟩ J).size,
    MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] (pderiv 1 ((E.F ⟨j,a⟩ J).logPoly 0 U b))=0 from
    fun a b=> (E.F ⟨j,a⟩ J).eval_logPoly_deriv_other (by decide : (0:Fin 2)≠1) l₀ l U b]
  simp_rw [show ∀ a : Fin (A.F j).size,∀ b : Fin (E.F ⟨j,a⟩ J).size,
    MvPolynomial.eval ![(l₀:ℂ),(l:ℂ)] ((E.F ⟨j,a⟩ J).logPoly 0 U b)=(E.F ⟨j,a⟩ J).factor l₀ U b from
    fun a b=>by simpa [pairLogEval] using (E.F ⟨j,a⟩ J).eval_logPoly 0 l₀ l U b]
  simp only [zero_mul,mul_zero,Finset.sum_const_zero,add_zero,zero_add]
  have hinner (a : Fin (A.F j).size) : MemLp (fun y=>(E.F ⟨j,a⟩ J).value l₀ U (oneConfig y)) 2 volume := by
    simp_rw [LogCoefficient.value_eq]
    exact memLp_finsetSum _ fun b _=>((E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving
      oneConfig.measurePreserving).const_mul _
  rw [integral_complex_inner_sum Finset.univ φ hφ _ (fun a _=>hinner a)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [mul_comm]
  congr 1
  simp_rw [LogCoefficient.value_eq]
  symm
  exact integral_complex_inner_sum Finset.univ φ hφ _
    (fun b _=>(E.space_memLp ⟨j,a⟩ J b).comp_measurePreserving oneConfig.measurePreserving) _

end PairConeInitial
end MolecularGround
