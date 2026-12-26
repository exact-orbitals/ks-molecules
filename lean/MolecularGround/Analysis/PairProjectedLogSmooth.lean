module
public import MolecularGround.Analysis.PairPolynomialJetRules
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround

lemma LogCoefficient.logPoly_smooth {m q : ℕ} (F : LogCoefficient m q)
    {C : Set (Config m)} (hF : F.IsRegular C) (k : Fin 2) (a : Fin F.size) :
    PairLogSmooth C (fun X=>F.logPoly k X a) := by
  unfold LogCoefficient.logPoly
  refine PairLogSmooth.sum Finset.univ _ fun j _=>?_
  apply PairLogSmooth.mul
  · have he : (fun X=>(MvPolynomial.C (F.coeff a j X):PairLogPolynomial)) =
        fun X=>monomial 0 (F.coeff a j X) := by
      funext X
      simp
    rw [he]
    exact PairLogSmooth.monomial 0 (hF.smooth a j)
  · exact PairLogSmooth.const _

lemma LogCoefficient.logPoly_degree {m q : ℕ} (F : LogCoefficient m q)
    (k : Fin 2) (X : Config m) (a : Fin F.size) :
    (F.logPoly k X a).totalDegree≤F.logDegree := by
  unfold LogCoefficient.logPoly
  apply totalDegree_finsetSum_le
  intro j hj
  refine (totalDegree_mul _ _).trans ?_
  calc
    _ ≤ 0+(j:ℕ) := add_le_add (by simp) (by
      exact (totalDegree_pow _ _).trans (by simp))
    _ ≤ F.logDegree := by have := j.isLt; omega

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

def SecondExpansion.projectedLogDegreeBound (E : SecondExpansion B W slow) (j J : ℕ) : ℕ :=
  (A.F j).logDegree+Finset.univ.sup fun a : Fin (A.F j).size=>(E.F ⟨j,a⟩ J).logDegree

lemma SecondExpansion.projectedLogPoly_degree (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (j J : ℕ) (X : Config m) (U : Config 1) :
    (E.projectedLogPoly φ j J X U).totalDegree≤E.projectedLogDegreeBound j J := by
  unfold projectedLogPoly projectedLogDegreeBound
  apply totalDegree_finsetSum_le
  intro a ha
  refine (totalDegree_mul _ _).trans (add_le_add ((A.F j).logPoly_degree 1 X a) ?_)
  apply totalDegree_finsetSum_le
  intro b hb
  refine (totalDegree_mul _ _).trans ?_
  have h := (E.F ⟨j,a⟩ J).logPoly_degree 0 U b
  exact (add_le_add h (show (MvPolynomial.C (∫ y, inner ℂ (φ y) ((E.F ⟨j,a⟩ J).space b (oneConfig y)))).totalDegree≤0 by simp)).trans
    (by simpa only [add_zero] using (Finset.le_sup (f:=fun a : Fin (A.F j).size=>(E.F ⟨j,a⟩ J).logDegree) ha))

/-- Projected log-polynomial coefficients are smooth on the open
product of the outer cone and the nonzero inner tag space. -/
lemma SecondExpansion.projectedLogPoly_smooth (E : SecondExpansion B W slow)
    (φ : R3→ℂ) (j J : ℕ) :
    PairLogSmooth (C ×ˢ ({0}ᶜ:Set (Config 1)))
      (fun a : Config m×Config 1=>E.projectedLogPoly φ j J a.1 a.2) := by
  unfold projectedLogPoly
  apply PairLogSmooth.sum Finset.univ
  intro a ha
  apply PairLogSmooth.mul
  · intro mon
    exact ((A.F j).logPoly_smooth (A.regular j) 1 a mon).comp contDiff_fst.contDiffOn
      (fun x hx=>hx.1)
  · apply PairLogSmooth.sum Finset.univ
    intro b hb
    apply PairLogSmooth.mul
    · intro mon
      exact ((E.F ⟨j,a⟩ J).logPoly_smooth (E.regular ⟨j,a⟩ J) 0 b mon).comp contDiff_snd.contDiffOn
        (fun x hx=>hx.2)
    · exact PairLogSmooth.const _

end PairConeInitial
end MolecularGround
