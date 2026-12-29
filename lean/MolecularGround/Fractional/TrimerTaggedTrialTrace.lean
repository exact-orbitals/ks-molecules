module

public import MolecularGround.Fractional.TrimerTaggedPhysicalContinuity
public import MolecularGround.Analysis.LocalElliptic

/-! The normalized finite-sphere graph error for an actual neutral and a smooth trial. -/

open MeasureTheory Set
open scoped ContDiff ENNReal InnerProductSpace Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- With full tagged spin retained and with the physical scaling (sqrt{3}),
a compact smooth trial has the same uniform tagged graph error at every finite
sphere. The bound retains the exact physical ground-state Laplacian. -/
theorem exists_neutralTaggedTrialTrace :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {mol : Molecule} {s : State mol 3}, s.IsGround →
      ∀ {ρ : R3 → ℝ}, ρ =ᵐ[volume] densityOf s.spinor → Continuous ρ →
      ∀ {v : Config 3 → EuclideanSpace ℂ (Spins 3)} (hv : IsTest v),
      ∃ F : R3 → Trimer.TaggedSpace 2, Continuous F ∧ F =ᵐ[volume] Trimer.taggedFiber s ∧
      ∀ x, ‖F x‖ = Real.sqrt (ρ x) ∧
        ‖F x - Real.sqrt (3 : ℝ) • smoothTaggedFiber (0 : Fin 3) hv x‖ ≤
          C * ((eLpNorm (s.spinor - v) 2 volume).toReal +
            (eLpNorm ((fun z => (2 * (mol.coulombEnergy z - s.energy)) • s.spinor z) -
              Δ v) 2 volume).toReal) := by
  obtain ⟨K, hK, hGraph⟩ := exists_tagged_difference_bound
  refine ⟨Real.sqrt (3 : ℝ) * K, by positivity, fun {mol s} hs {ρ} hρ hc {v} hv => ?_⟩
  obtain ⟨F, hF, hF', hNorm⟩ := neutralPhysicalTaggedFiber_continuous hs hρ hc
  let U := fun x => (Real.sqrt (3 : ℝ))⁻¹ • F x
  have hε : 0 < Real.sqrt (3 : ℝ) := Real.sqrt_pos_of_pos (by norm_num)
  have hU : Continuous U := by
    change Continuous ((Real.sqrt (3 : ℝ))⁻¹ • F)
    exact hF.const_smul _
  have hU' : U =ᵐ[volume] configurationTaggedFiber (0 : Fin 3) s.spinor := by
    filter_upwards [hF', Trimer.taggedSlice_mem s] with x hx hm
    have hm' : MemLp (fun z => s.spinor (putAt 0 x z)) 2 volume := hm
    change (Real.sqrt (3 : ℝ))⁻¹ • F x = _
    rw [hx, Trimer.taggedFiber, dite_eq_left hm, configurationTaggedFiber, dite_eq_left hm']
    change (Real.sqrt (3 : ℝ))⁻¹ • (Real.sqrt ((2 : ℝ) + 1) • hm'.toLp _) = hm'.toLp _
    rw [show (2 : ℝ) + 1 = 3 by norm_num, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have hTrial : smoothTaggedFiber (0 : Fin 3) hv =ᵐ[volume] configurationTaggedFiber 0 v :=
    Filter.Eventually.of_forall fun x => by
      rw [configurationTaggedFiber, dite_eq_left (taggedMemLp_test (0 : Fin 3) hv x)]
      rfl
  refine ⟨F, hF, hF', fun x => ⟨hNorm x, ?_⟩⟩
  have h := hGraph (0 : Fin 3) (neutralSpinor_groundH2 hs) hv.hasH2Laplacian_of_compact
    hU (smoothTaggedFiber_continuous (0 : Fin 3) hv) hU' hTrial x
  have hUeq : Real.sqrt (3 : ℝ) • U x = F x := by
    dsimp only [U]
    rw [smul_smul, mul_inv_cancel₀ hε.ne', one_smul]
  rw [← hUeq, ← smul_sub, norm_smul, Real.norm_of_nonneg hε.le, mul_assoc]
  exact mul_le_mul_of_nonneg_left h hε.le

end MolecularGround.Fractional.ReciprocalCrossing
