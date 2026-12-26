module
public import MolecularGround.Analysis.ContinuumMatrixTestFamily
open MeasureTheory Set Filter Metric
open scoped Topology ContDiff
@[expose] public noncomputable section
namespace MolecularGround

inductive ContinuumTestIndex (R : ℝ) where
  | inner (f : ContinuumL2) (hf : ∀ᵐ x ∂volume,R<‖x‖ → f x=0)
  | tail (m : ℕ) (hm : 0 < m) (S : Set ContinuumSphere) (hS : MeasurableSet S)

def continuumTestSource (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0<R) (hB : 0≤B) (hT : 0≤T)
    (hθ : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤T)
    (hflat : ∀ r≤R,θ r=0) (j : ContinuumTestIndex R) : ContinuumAnalyticSource θ :=
  match j with
  | .inner f hf => continuumAnalyticInnerSource θ hθs B T R hR hB hT hθ hτ hflat f hf
  | .tail m hm S hS => continuumAnalyticTailSource θ hθs B T R hR hB hT hθ hτ hflat m hm S hS

def continuumTestPhysical (R : ℝ) (hR : 0<R) (j : ContinuumTestIndex R) : ContinuumL2 :=
  match j with
  | .inner f _ => f
  | .tail m hm S hS => (continuumMomentPhysicalTail_memLp (fun _=>0) continuous_const m hm R hR S hS).toLp _

theorem continuumTestSource_physical (θ : ℝ→ℝ) (hθs : ContDiff ℝ ∞ θ)
    (B T R : ℝ) (hR : 0<R) (hB : 0≤B) (hT : 0≤T)
    (hθ : ∀ r,|θ r|≤B) (hτ : ∀ r,|r*deriv θ r|≤T)
    (hflat : ∀ r≤R,θ r=0) (j : ContinuumTestIndex R) :
    (continuumTestSource θ hθs B T R hR hB hT hθ hτ hflat j).physical=continuumTestPhysical R hR j := by
  cases j <;> rfl

end MolecularGround
