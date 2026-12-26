module

public import MolecularGround.Analysis.ContinuumCoulombInteriorLoss

open MeasureTheory Filter Set Metric
open scoped InnerProductSpace

@[expose] public noncomputable section
namespace MolecularGround

/-- Explicit local Hardy-loss constant, for uniformity with respect to the
energy, contour and exponential weight of the basic estimate. -/
theorem continuumInteriorLoss_physical_explicit {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (mol : Molecule) (J : ContinuumJetIndex → V →L[ℂ] ContinuumL2)
    (W : V →L[ℂ] ContinuumL2) (C R ε : ℝ) (hC : 0≤C) (hε : 0<ε)
    (hW : ∀ u, W u=ᵐ[volume] (fun x => mol.potential x • J none u x))
    (hWkin : ∀ u, ‖W u‖^2≤C*∑ i : Fin 3,‖J (some i) u‖^2) (u : V) :
    |∫ x in ball (0:R3) R,mol.potential x*‖J none u x‖^2|≤
      ε*(∑ i : Fin 3,‖J (some i) u‖^2)+
        (C/(4*ε))*‖continuumBallMultiplier R (J none u)‖^2 := by
  let K := fun u : V => Real.sqrt (∑ i : Fin 3,‖J (some i) u‖^2)
  let L := continuumBallMultiplier R ∘L J none
  have hK (u : V) : 0≤K u := Real.sqrt_nonneg _
  have hW' (u : V) : ‖W u‖≤Real.sqrt C*K u := by
    have h2 : ‖W u‖^2≤(Real.sqrt C*K u)^2 := by
      rw [mul_pow,Real.sq_sqrt hC]
      unfold K
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
      exact hWkin u
    exact le_of_sq_le_sq h2 (mul_nonneg (Real.sqrt_nonneg _) (hK u))
  have hh := continuumInteriorLoss_bound L W K
    (Real.sqrt C) ε (Real.sqrt_nonneg _) hε hK hW' u
  have he : (inner ℂ (L u) (W u)).re =
      ∫ x in ball (0:R3) R,mol.potential x*‖J none u x‖^2 :=
    continuumLocalCoulomb_pairing mol R _ _ (hW u)
  rw [he,Real.sq_sqrt hC] at hh
  unfold K at hh
  rwa [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)] at hh

end MolecularGround
