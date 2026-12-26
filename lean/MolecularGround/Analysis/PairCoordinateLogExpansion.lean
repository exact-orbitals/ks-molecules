module
public import MolecularGround.Analysis.PairCoordinates
public import MolecularGround.Analysis.PairProjectedLogSmooth
public import MolecularGround.Analysis.PairProjectedRecurrence
open MeasureTheory Filter Topology MvPolynomial
open scoped ContDiff ENNReal
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- Each entire second-order family has fixed weighted spectator vectors.
Its scalar coordinates are the existing smooth log polynomials,
at every first index and both independent logarithms. -/
theorem SecondExpansion.exists_coordinateLogExpansion (E : SecondExpansion B W slow)
    (hC : IsDirectionCone C) (hm : 1 ≤ m) (levels : OneElectronLevels) (inverse : ReducedInverse) :
    ∃ t>0, ∀ i : ℕ, ∃ K : ℕ, ∃ w : Fin K→R3→ℂ,
      (∀ a,HasWeight t (w a)) ∧
      ∀ n l₀ l X U, U∈({0}ᶜ:Set (Config 1)) →
        (E.doubleCoeff i n l₀ l X U ∘ oneConfig)=ᵐ[volume]
          fun y=>∑ a,pairLogEval l₀ l (E.shiftedLogPoly (w a) i n X U) • w a y := by
  obtain ⟨t,ht,h⟩ := E.exists_commonWeightedSpan hC hm levels inverse
  refine ⟨t,ht,fun i=>?_⟩
  obtain ⟨N,v,hv,hspan⟩ := h (slow.index+i)
  obtain ⟨K,w,hw,_,hcoord⟩ := exists_weightedCoordinates v ht.le hv
  refine ⟨K,w,hw,fun n l₀ l X U hU=>?_⟩
  let u := E.doubleCoeff i n l₀ l X U ∘ oneConfig
  have hu : u∈aeSpan (Submodule.span ℂ (Set.range v)) := by
    have he : u=∑ a : Fin (A.F (slow.index+n)).size,
      (A.F (slow.index+n)).factor l X a •
        ((E.F ⟨slow.index+n,a⟩ (slow.index+i)).value l₀ U ∘ oneConfig) := by
      funext y
      simp [u,doubleCoeff,rawCoeff]
    rw [he]
    exact (aeSpan _).sum_mem fun a _=>(aeSpan _).smul_mem _ (hspan _ l₀ U hU)
  refine (hcoord u hu).trans (ae_of_all _ fun y=>?_ )
  apply Finset.sum_congr rfl
  intro a _
  rw [shiftedLogPoly,E.projectedLogPoly_eval (w a) ((hw a).memLp ht.le)]
  rfl

end PairConeInitial
end MolecularGround
