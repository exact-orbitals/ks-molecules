module
public import MolecularGround.Analysis.ContinuumMomentPhysicalDensity
public import MolecularGround.Analysis.ContinuumThresholdPairing
public import MolecularGround.Analysis.ContinuumExteriorPolarIntegration
open MeasureTheory Set Filter Metric
open scoped Topology
@[expose] public noncomputable section
namespace MolecularGround

def continuumMomentWeightedNormalize (θ : ℝ → ℝ) (R : ℝ) (v : R3 → ℂ) (x : R3) : ℂ :=
  if ‖x‖ ≤ R then v x else v x/(continuumMomentRay θ ‖x‖)^2

theorem continuumMomentPhysicalTail_shift_two (θ : ℝ → ℝ) (m : ℕ) (R : ℝ) (S : Set ContinuumSphere) :
    continuumMomentPhysicalTail θ (m+2) R S =ᵐ[volume]
      fun x=>if ‖x‖ ≤ R then 0 else continuumMomentPhysicalTail θ m R S x/(continuumMomentRay θ ‖x‖)^2 := by
  have hP : ∀ p : ContinuumPolar, continuumMomentPhysicalTail θ (m+2) R S (continuumPolarPoint p)=
      (if ‖continuumPolarPoint p‖ ≤ R then 0 else
        continuumMomentPhysicalTail θ m R S (continuumPolarPoint p)/(continuumMomentRay θ ‖continuumPolarPoint p‖)^2) := by
    intro p
    rw [continuumPolarPoint_norm,continuumMomentPhysicalTail_apply,continuumMomentPhysicalTail_apply]
    by_cases hr : (p.2:ℝ) ≤ R
    · rw [if_pos hr]
      unfold continuumMomentReducedTail
      have hn : (p.1,(p.2:ℝ))∉S×ˢIoi R := fun h=>hr.not_gt h.2
      rw [indicator_of_notMem hn,zero_div]
    · rw [if_neg hr]
      by_cases hs : p.1∈S
      · have hm : (p.1,(p.2:ℝ))∈S×ˢIoi R := ⟨hs,lt_of_not_ge hr⟩
        unfold continuumMomentReducedTail
        rw [indicator_of_mem hm,indicator_of_mem hm,pow_add]
        rw [mul_inv_rev]
        simp [div_eq_mul_inv,mul_assoc,mul_left_comm,mul_comm]
      · have hn : (p.1,(p.2:ℝ))∉S×ˢIoi R := fun h=>hs h.1
        unfold continuumMomentReducedTail
        rw [indicator_of_notMem hn,indicator_of_notMem hn,zero_div,zero_div]
  have h := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure)
    (p:=fun x : R3=>continuumMomentPhysicalTail θ (m+2) R S x=
      (if ‖x‖ ≤ R then 0 else continuumMomentPhysicalTail θ m R S x/(continuumMomentRay θ ‖x‖)^2))).mpr
    (Eventually.of_forall hP)
  rw [continuumPolarPoint_measurePreserving.map_eq] at h
  exact h

theorem continuumMomentPhysicalTail_inner_zero_ae (θ : ℝ → ℝ) (m : ℕ) (R : ℝ) (S : Set ContinuumSphere) :
    ∀ᵐ x : R3, ‖x‖ ≤ R → continuumMomentPhysicalTail θ m R S x=0 := by
  have hP (p : ContinuumPolar) : ‖continuumPolarPoint p‖ ≤ R →
      continuumMomentPhysicalTail θ m R S (continuumPolarPoint p)=0 := by
    intro hp
    rw [continuumPolarPoint_norm] at hp
    rw [continuumMomentPhysicalTail_apply]
    unfold continuumMomentReducedTail
    have hn : (p.1,(p.2:ℝ))∉S×ˢIoi R := fun h=>hp.not_gt h.2
    rw [indicator_of_notMem hn,zero_div]
  have h := (continuumPolarPoint_measurableEmbedding.ae_map_iff (μ:=continuumPolarMeasure)
    (p:=fun x : R3=>‖x‖ ≤ R → continuumMomentPhysicalTail θ m R S x=0)).mpr (Eventually.of_forall hP)
  rw [continuumPolarPoint_measurePreserving.map_eq] at h
  exact h

end MolecularGround
