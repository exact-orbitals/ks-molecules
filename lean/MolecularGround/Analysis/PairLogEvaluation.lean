module
public import MolecularGround.Analysis.PairProjectedLogPolynomial
public import Mathlib.Algebra.MvPolynomial.Funext
open MvPolynomial
@[expose] public noncomputable section
namespace MolecularGround

/-- Equality on real logarithm values suffices for exact equality of
the two-variable complex polynomials. -/
lemma pairLogEval_injective {p q : PairLogPolynomial}
    (h : ∀ l₀ l₁,pairLogEval l₀ l₁ p=pairLogEval l₀ l₁ q) : p=q := by
  apply MvPolynomial.funext_set (fun _=>Set.range Complex.ofReal)
    (fun _=>Set.infinite_range_of_injective Complex.ofReal_injective)
  intro x hx
  have hx' (i : Fin 2) : x i∈Set.range Complex.ofReal := hx i (Set.mem_univ _)
  obtain ⟨a,ha⟩ := hx' 0
  obtain ⟨b,hb⟩ := hx' 1
  have he : x = ![(a:ℂ),(b:ℂ)] := by
    funext i
    fin_cases i
    · exact ha.symm
    · exact hb.symm
  rw [he]
  exact h a b

lemma LogCoefficient.eval_logPoly_deriv_same {m q : ℕ} (F : LogCoefficient m q)
    (k : Fin 2) (l₀ l₁ : ℝ) (X : Config m) (a : Fin F.size) :
    pairLogEval l₀ l₁ (pderiv k (F.logPoly k X a))=
      F.derivFactor (if k=0 then l₀ else l₁) X a := by
  unfold LogCoefficient.logPoly LogCoefficient.derivFactor pairLogEval
  simp only [map_sum,pderiv_C_mul,Derivation.leibniz_pow,pderiv_X_self,smul_eq_mul,mul_one,map_mul,map_natCast, map_pow,
    MvPolynomial.eval_C,MvPolynomial.eval_X]
  fin_cases k <;> simp [Complex.real_smul, mul_assoc,mul_left_comm,mul_comm]

lemma LogCoefficient.eval_logPoly_deriv_other {m q : ℕ} (F : LogCoefficient m q)
    {k j : Fin 2} (h : j≠k) (l₀ l₁ : ℝ) (X : Config m) (a : Fin F.size) :
    pairLogEval l₀ l₁ (pderiv k (F.logPoly j X a))=0 := by
  unfold LogCoefficient.logPoly pairLogEval
  simp [map_sum,pderiv_C_mul,Derivation.leibniz_pow,pderiv_X_of_ne h]

end MolecularGround
