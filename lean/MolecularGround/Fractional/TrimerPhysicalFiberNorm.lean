module

public import MolecularGround.Fractional.TrimerTaggedFiber
public import MolecularGround.Fractional.TrimerNeutralPhysicalComparison

/-! Identity between the compared physical root density and the tagged norm. -/

open Filter MeasureTheory Set Topology

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

/-- The physical norm already includes the square root of the number of
electrons. It is the norm of the scaled tagged fiber, retaining all spins. -/
theorem physicalTaggedNorm_eq_ae {mol : Molecule} (s : State mol 3)
    {ρ : R3 → ℝ} (hρ : ρ =ᵐ[volume] densityOf s.spinor) :
    (fun x => Real.sqrt (ρ x)) =ᵐ[volume] fun x => ‖Trimer.taggedFiber s x‖ := by
  have hd : densityOf s.spinor = contactSectorVectorDensity s := by
    unfold densityOf contactSectorVectorDensity
    congr 1
    funext j x
    exact s.length_sq x
  filter_upwards [hρ, Trimer.taggedFiber_norm s] with x hx hf
  rw [hx, hd, ← hf, Real.sqrt_sq (norm_nonneg _)]

/-- For a continuous representative of the actual tagged fiber, the norm
identity holds at every point, including the normalization sphere. -/
theorem physicalTaggedNorm_eq_of_continuous {mol : Molecule} (s : State mol 3)
    {ρ : R3 → ℝ} (hρ : ρ =ᵐ[volume] densityOf s.spinor) (hc : Continuous ρ)
    {F : R3 → _} (hF : F =ᵐ[volume] Trimer.taggedFiber s) (hcF : Continuous F) :
    (fun x => Real.sqrt (ρ x)) = fun x => ‖F x‖ :=
  Measure.eq_of_ae_eq ((physicalTaggedNorm_eq_ae s hρ).trans (hF.symm.mono fun _ hr =>
    congrArg norm hr)) (Real.continuous_sqrt.comp hc) hcF.norm

end MolecularGround.Fractional.ReciprocalCrossing
