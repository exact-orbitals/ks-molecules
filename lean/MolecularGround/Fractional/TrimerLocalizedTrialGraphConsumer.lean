module

public import MolecularGround.Fractional.TrimerInnerTrial
public import MolecularGround.Fractional.TrimerTaggedTrialTrace

/-! The whole-configuration graph estimate supplies the exact log-shell
input to the tagged comparison. -/

open Filter MeasureTheory Set
open scoped InnerProductSpace ContDiff Laplacian

@[expose] public noncomputable section

namespace MolecularGround.Fractional.Trimer

open ReciprocalCrossing

/-- Uniform approximation in the actual configuration graph norm,
along with the pointwise atomic approximation for the same trial. -/
def LocalizedTrialGraphApproximation : Prop :=
  ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
    (∀ j, ‖g.position j‖ ≤ D) → ∀ P : PhysicalPair g,
      ∃ (R K : ℝ) (T : AtomicTrial R K) (v : Fin 3 × Bool → AtomicTrial.SpinAmplitude),
        2 * R ≤ D ∧ (∀ a, ‖v a‖ = 1) ∧
        (∀ y, |T.u y - Real.exp (-‖y‖) / Real.sqrt Real.pi| ≤ B / D ^ 2) ∧
        IsTest (T.localizedSpinor g v) ∧
        (eLpNorm (P.neutral.spinor - T.localizedSpinor g v) 2 volume).toReal +
          (eLpNorm ((fun z => (2 * (g.molecule.coulombEnergy z - P.neutral.energy)) •
            P.neutral.spinor z) - Δ (T.localizedSpinor g v)) 2 volume).toReal ≤ B / D ^ 2

/-- The exact finite-sphere graph transfer, applied with the same normalized
tagged spinor and the same atomic trial in the logarithmic-shell consumer. -/
theorem LocalizedTrialGraphApproximation.to_localizedTrialApproximation
    (h : LocalizedTrialGraphApproximation) : LocalizedTrialApproximation := by
  obtain ⟨B,hB,h⟩ := h
  obtain ⟨C,hC,hGraph⟩ := exists_neutralTaggedTrialTrace
  refine ⟨(C + 1) * B,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (0 : ℝ)] with D hD hD₀ g hg P
  obtain ⟨R,K,T,v,hsep,hv,hU,hT,hErr⟩ := hD g hg P
  have hGround : P.neutral.IsGround := P.hn.1
  obtain ⟨ρ,hρ,hc,_,_,_⟩ := neutralSmoothDensityData hGround
  obtain ⟨F,_,hF,hE⟩ := hGraph hGround hρ hc hT
  have hTrial (x : R3) : Real.sqrt (3 : ℝ) • smoothTaggedFiber (0 : Fin 3) hT x =
      T.localizedFiber g v hv x := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_smul (Real.sqrt (3 : ℝ)) (smoothTaggedFiber (0 : Fin 3) hT x),
      smoothTaggedFiber_coe (0 : Fin 3) hT x,T.localizedFiber_coe g v hv x] with z h₁ h₂ h₃
    rw [h₁, Pi.smul_apply,h₂,h₃]
  have hStep : B / D ^ 2 ≤ (C + 1) * B / D ^ 2 :=
    div_le_div_of_nonneg_right (by nlinarith [mul_nonneg hC hB]) (sq_nonneg _)
  refine ⟨R,K,T,v,hsep,hv,fun y => (hU y).trans hStep,?_⟩
  filter_upwards [hF, tagged_trial_error T g v hv P] with x hx htag
  intro _
  have h := (hE x).2
  rw [hx,hTrial] at h
  have hcB : C * (B / D ^ 2) ≤ (C + 1) * B / D ^ 2 := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg hC hB, hB]) (sq_nonneg _)
  have hNorm := (h.trans (mul_le_mul_of_nonneg_left hErr hC)).trans hcB
  rw [← htag]
  exact pow_le_pow_left₀ (norm_nonneg _) hNorm 2

end MolecularGround.Fractional.Trimer
