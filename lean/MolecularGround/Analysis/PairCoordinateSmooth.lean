module
public import MolecularGround.Analysis.PairCoordinateTest
public import MolecularGround.Analysis.PairJetEval
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff
@[expose] public noncomputable section
namespace MolecularGround
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma pairLogEval_smooth_parameters {S : Set F} (K : ℕ)
    (p : F → PairLogPolynomial) (hp : PairLogSmooth S p)
    (hK : ∀ x∈S,(p x).totalDegree ≤ K)
    (l₀ l : F → ℝ) (h₀ : ContDiffOn ℝ ∞ l₀ S) (h₁ : ContDiffOn ℝ ∞ l S) :
    ContDiffOn ℝ ∞ (fun x=>pairLogEval (l₀ x) (l x) (p x)) S := by
  have h₀' : ContDiffOn ℝ ∞ (fun x=>(l₀ x:ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h₀
  have h₁' : ContDiffOn ℝ ∞ (fun x=>(l x:ℂ)) S :=
    Complex.ofRealCLM.contDiff.comp_contDiffOn h₁
  refine (ContDiffOn.sum (s:=Finset.range (K+1)) fun a _=>ContDiffOn.sum (s:=Finset.range (K+1)) fun b _=>
    ((hp (pairLogMonomial a b)).mul (h₀'.pow a)).mul (h₁'.pow b)).congr ?_
  intro x hx
  exact pairLogEval_grid _ (hK x hx) (l₀ x) (l x)

namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

lemma SecondExpansion.projectedLogPoly_inner_smooth (E : SecondExpansion B W slow)
    (φ : R3 → ℂ) (j J : ℕ) (X : Config m) :
    PairLogSmooth ({0}ᶜ:Set (Config 1)) (fun U=>E.projectedLogPoly φ j J X U) := by
  unfold projectedLogPoly
  apply PairLogSmooth.sum Finset.univ
  intro a ha
  apply PairLogSmooth.mul
  · exact PairLogSmooth.const _
  · apply PairLogSmooth.sum Finset.univ
    intro b hb
    apply PairLogSmooth.mul
    · exact (E.F ⟨j,a⟩ J).logPoly_smooth (E.regular ⟨j,a⟩ J) 0 b
    · exact PairLogSmooth.const _

lemma SecondExpansion.projectedLogPoly_outer_smooth (E : SecondExpansion B W slow)
    (φ : R3 → ℂ) (j J : ℕ) (U : Config 1) :
    PairLogSmooth C (fun X=>E.projectedLogPoly φ j J X U) := by
  unfold projectedLogPoly
  apply PairLogSmooth.sum Finset.univ
  intro a ha
  apply PairLogSmooth.mul
  · exact (A.F j).logPoly_smooth (A.regular j) 1 a
  · exact PairLogSmooth.const _

lemma SecondExpansion.shiftedLogPoly_inner_logShift_smooth (E : SecondExpansion B W slow)
    (φ : R3 → ℂ) (i n : ℕ) (X : Config m) (l₀ l : ℝ) :
    ContDiffOn ℝ ∞ (fun V : Config 1=>pairLogEval (l₀+Real.log ‖V‖) l (E.shiftedLogPoly φ i n X V))
      ({0}ᶜ:Set (Config 1)) := by
  exact pairLogEval_smooth_parameters (E.projectedLogDegreeBound (slow.index+n) (slow.index+i))
    (fun V=>E.projectedLogPoly φ (slow.index+n) (slow.index+i) X V)
    (E.projectedLogPoly_inner_smooth φ _ _ X)
    (fun V _=>E.projectedLogPoly_degree φ _ _ X V)
    (fun V=>l₀+Real.log ‖V‖) (fun _=>l)
    (contDiffOn_const.add (isDirectionCone_single.isOpenCone (by decide)).contDiffOn_log_norm)
    contDiffOn_const

lemma SecondExpansion.shiftedLogPoly_outer_logShift_smooth (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (φ : R3 → ℂ) (i n : ℕ) (U : Config 1) (l₀ l : ℝ) :
    ContDiffOn ℝ ∞ (fun X : Config m=>pairLogEval l₀ (l+Real.log ‖X‖) (E.shiftedLogPoly φ i n X U)) C := by
  exact pairLogEval_smooth_parameters (E.projectedLogDegreeBound (slow.index+n) (slow.index+i))
    (fun X=>E.projectedLogPoly φ (slow.index+n) (slow.index+i) X U)
    (E.projectedLogPoly_outer_smooth φ _ _ U)
    (fun X _=>E.projectedLogPoly_degree φ _ _ X U)
    (fun _=>l₀) (fun X=>l+Real.log ‖X‖) contDiffOn_const
    (contDiffOn_const.add (hC.isOpenCone hm).contDiffOn_log_norm)

end PairConeInitial
end MolecularGround
