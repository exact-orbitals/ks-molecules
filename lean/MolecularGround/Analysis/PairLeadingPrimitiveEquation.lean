module
public import MolecularGround.Analysis.PairPrimitiveEquation
open MvPolynomial MeasureTheory Filter Topology
@[expose] public noncomputable section
namespace MolecularGround
namespace PairConeInitial
variable {m : ℕ} {mol : Molecule} {D L : ℝ} {C : Set (Config m)}
variable {A : PairConeInitial mol D L C} {B : EvaluationBasis A}
variable {W : ∀ j, LogCoefficient.WeakestRate (A.F j) C} {slow : Slowest A W}

/-- The first coefficient has a homogeneous characteristic
primitive, because the strictly lower source really vanishes. -/
theorem SecondExpansion.exists_leadingPrimitiveEquation (E : SecondExpansion B W slow)
    (hD : 0<D) (hC : IsDirectionCone C) (hm : 1 ≤ m)
    (levels : OneElectronLevels) (inverse : ReducedInverse)
    {φ : R3→ℂ} (hφ : IsBoundState mol (L+1/2*slow.rate^2) φ)
    {X : Config m} {U : Config 1}
    (hX : X∈C) (ha : (X,U)∈pairNonparallel m) :
    ∃ R>0, ∀ τ t,0<t → t<R →
        let c := fun n=>E.shiftedLogPoly φ 0 n X U
        let d := slow.rate
        let F := pairPhysicalFactor D d slow.index 0 (X,U)
        HasDerivAt (fun s=>pairCharacteristicSum D d τ c s/(F s:ℂ)) 0 t := by
  obtain ⟨g,hg,R,hR,hpr⟩ := E.exists_primitiveEquation hD hC hm levels inverse hφ 0 hX ha
  have hU : pairUnit U∈({0}ᶜ:Set (Config 1)) := by
    change pairUnit U≠0
    intro h
    have hh := pairUnit_norm U ha.2.1
    rw [h,norm_zero] at hh
    norm_num at hh
  have hg0 (n : ℕ) : g n=0 := by
    apply pairLogEval_injective
    intro l₀ l
    rw [hg]
    have hz := oneConfig.measurePreserving.quasiMeasurePreserving.ae
      (E.shiftedLower_zero n l₀ l (pairUnit X) hU)
    change ∀ᵐ y : R3,E.shiftedLower 0 n l₀ l (pairUnit X) (pairUnit U) (oneConfig y)=0 at hz
    have he : (∫ y,inner ℂ (φ y) (E.shiftedLower 0 n l₀ l (pairUnit X) (pairUnit U) (oneConfig y)))=0 := by
      rw [←integral_zero]
      apply integral_congr_ae
      filter_upwards [hz] with y hy
      rw [hy,inner_zero_right]
    rw [he]
    simp [pairLogEval]
  refine ⟨R,hR,fun τ t ht htR=>?_⟩
  have hh := hpr τ t ht htR
  have hzero : pairCharacteristicSum D slow.rate τ g t=0 := by
    unfold pairCharacteristicSum pairCharacteristicTerm
    simp [hg0,pairLogEval]
  simpa only [hzero,zero_div] using hh

end PairConeInitial
end MolecularGround
