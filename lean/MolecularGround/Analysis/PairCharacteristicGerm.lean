module
public import MolecularGround.Analysis.PairAllOrderGrowth
public import MolecularGround.Analysis.PairLogGrid
public import MolecularGround.Analysis.LaurentLogEvaluation
open MvPolynomial Filter Topology MeasureTheory Metric
@[expose] public noncomputable section
namespace MolecularGround

/-- Keep both logarithms as independent polynomial variables and sum only
the radial power series. Coefficient analytic functions are independent
of the logarithmic values. -/
def pairGermCoeff (c : ℕ→PairLogPolynomial) (a b : ℕ) (t : ℝ) : ℂ :=
  ∑' n,t^n • (c n).coeff (pairLogMonomial a b)

lemma pairGerm_hasSum (c : ℕ→PairLogPolynomial) {K : ℕ}
    (hK : ∀ n,(c n).totalDegree≤K) {A B t : ℝ}
    (hA : 0≤A) (hB : 0<B) (hg : ∀ n,pairLogNorm (c n)≤A*B^n)
    (ht : 0≤t) (hBt : B*t<1) (z w : ℝ) :
    HasSum (fun n=>t^n • pairLogEval z w (c n))
      (∑ a∈Finset.range (K+1),∑ b∈Finset.range (K+1),
        (z^a*w^b) • pairGermCoeff c a b t) := by
  have hs (a b : ℕ) : HasSum (fun n=>t^n • (c n).coeff (pairLogMonomial a b))
      (pairGermCoeff c a b t) :=
    (LaurentLogSeries.summable_geom_smul _ hA hB ht hBt
      (fun n=>(pairLogNorm_coeff_le _ _).trans (hg n))).hasSum
  have hsum := LaurentLogSeries.hasSum_finset (Finset.range (K+1))
    (fun a n=>∑ b∈Finset.range (K+1),(z^a*w^b) • (t^n • (c n).coeff (pairLogMonomial a b)))
    (fun a=>∑ b∈Finset.range (K+1),(z^a*w^b) • pairGermCoeff c a b t)
    (fun a _=>LaurentLogSeries.hasSum_finset _ _ _ (fun b _=>(hs a b).const_smul _))
  convert hsum using 1
  funext n
  rw [pairLogEval_grid _ (hK n),Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  simp only [Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
  ring

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

end PairConeInitial
end MolecularGround
