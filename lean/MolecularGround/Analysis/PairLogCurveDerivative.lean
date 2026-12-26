module
public import MolecularGround.Analysis.PairLogEvaluation
public import Mathlib.Analysis.Calculus.Deriv.Mul
open MvPolynomial Filter Topology
@[expose] public noncomputable section
namespace MolecularGround

/-- Logarithmic-polynomial differentiation along independent
real log curves, exactly given by the two formal partial derivatives. -/
lemma pairLogEval_curve_hasDerivAt (p : PairLogPolynomial) {a b : ℝ→ℝ}
    {t a' b' : ℝ} (ha : HasDerivAt a a' t) (hb : HasDerivAt b b' t) :
    HasDerivAt (fun s=>pairLogEval (a s) (b s) p)
      (a' • pairLogEval (a t) (b t) (pderiv 0 p)+
       b' • pairLogEval (a t) (b t) (pderiv 1 p)) t := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    simpa only [pairLogEval,eval_C,pderiv_C,map_zero,smul_zero,add_zero] using
      (hasDerivAt_const t c)
  | add p q hp hq =>
    convert hp.add hq using 1
    · funext s
      simp [pairLogEval]
    · simp only [pairLogEval,map_add,smul_add]
      abel
  | mul_X p i hp =>
    have hac := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ha
    have hbc := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hb
    have hi : i=0 ∨ i=1 := by fin_cases i <;> simp
    rcases hi with rfl|rfl
    · convert hp.mul hac using 1
      · funext s
        simp [pairLogEval]
      · simp only [Derivation.leibniz,pderiv_X_self,pderiv_X_of_ne (by decide : (0:Fin 2)≠1),
          smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,pairLogEval,map_add,map_mul,map_one,map_zero,
          eval_X,Matrix.cons_val_zero,Complex.real_smul,Complex.ofRealCLM_apply,Function.comp_apply]
        simp
        ring
    · convert hp.mul hbc using 1
      · funext s
        simp [pairLogEval]
      · simp only [Derivation.leibniz,pderiv_X_self,pderiv_X_of_ne (by decide : (1:Fin 2)≠0),
          smul_eq_mul,mul_one,mul_zero,zero_add,add_zero,pairLogEval,map_add,map_mul,map_one,map_zero,
          eval_X,Matrix.cons_val_succ,Matrix.cons_val_zero,Complex.real_smul,Complex.ofRealCLM_apply,Function.comp_apply]
        simp
        ring

end MolecularGround
