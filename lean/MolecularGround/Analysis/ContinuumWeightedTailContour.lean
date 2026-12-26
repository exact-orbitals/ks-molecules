module
public import MolecularGround.Analysis.ContinuumWeightedTailReal
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

theorem continuumDistortionSourceFactor_tail (m : ℕ) (θ : ℝ→ℝ) (t : ℝ)
    (R : ℝ) (S : Set ContinuumSphere) :
    (fun x=>continuumDistortionSourceFactor m θ (t:ℂ) x*
      continuumMomentPhysicalTail (fun _=>0) m R S x)=ᵐ[volume]
      continuumMomentPhysicalTail (fun r=>t*θ r) m R S := by
  have hEq : ∀ p : ContinuumPolar,
      continuumDistortionSourceFactor m θ (t:ℂ) (continuumPolarPoint p)*
        continuumMomentPhysicalTail (fun _=>0) m R S (continuumPolarPoint p)=
      continuumMomentPhysicalTail (fun r=>t*θ r) m R S (continuumPolarPoint p) := by
    intro p
    let r := (p.2:ℝ)
    rw [continuumMomentPhysicalTail_apply,continuumMomentPhysicalTail_apply]
    unfold continuumMomentReducedTail continuumDistortionSourceFactor
    rw [continuumPolarPoint_norm]
    by_cases hp : (p.1,r) ∈ S×ˢIoi R
    · rw [indicator_of_mem hp,indicator_of_mem hp]
      unfold continuumMomentRay
      simp only [Complex.ofReal_zero,zero_mul,Complex.exp_zero,mul_one,Complex.ofReal_mul,mul_pow,mul_inv]
      rw [←Complex.exp_nat_mul,←Complex.exp_neg]
      have he : -(m:ℂ)*Complex.I*(t:ℂ)*(θ r:ℂ)= -((m:ℂ)*(t:ℂ)*Complex.I*(θ r:ℂ)) := by ring
      simp only [r]
      ring
    · rw [indicator_of_notMem hp,indicator_of_notMem hp]
      simp
  have hFinal := (continuumPolarPoint_measurableEmbedding.ae_map_iff
      (μ:=continuumPolarMeasure)
      (p:=fun x=>continuumDistortionSourceFactor m θ (t:ℂ) x*
      continuumMomentPhysicalTail (fun _=>0) m R S x=
      continuumMomentPhysicalTail (fun r=>t*θ r) m R S x)).mpr (Eventually.of_forall hEq)
  rwa [continuumPolarPoint_measurePreserving.map_eq] at hFinal

end MolecularGround
