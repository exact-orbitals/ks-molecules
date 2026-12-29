module

public import MolecularGround.Fractional.TrimerIonicTaggedProjection
public import MolecularGround.Fractional.TrimerPhysicalFiberNorm
public import MolecularGround.Fractional.TrimerCarrierLaplacian
public import MolecularGround.Fractional.TrimerBridgeRate

/-! The odd density envelope at an exact signed channel zero. -/

open MeasureTheory Set Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

theorem oddCarrier_upper_at_tagged_zero {D t : ℝ} {g : EquilateralTrimer D}
    (P : PhysicalPair g) (ht : t ∈ Icc (0 : ℝ) 1)
    {F : R3 → TaggedSpace 2} (hF : Continuous F) (hFe : F =ᵐ[volume] taggedFiber P.neutral)
    {b : R3 → ℝ} (hb : Continuous b)
    (hbe : b =ᵐ[volume] (fun x => (projectedUpGround (oneLeaves (0 : Fin 3))
      P.neutral P.ion (oneConfig x)).re))
    {ρn ρi H : R3 → ℝ} (hρn : Continuous ρn)
    (hρne : ρn =ᵐ[volume] densityOf P.neutral.spinor) (hρi : ∀ x, 0 ≤ ρi x)
    {Ω : Set R3} (hΩ : IsOpen Ω) (hH : ContinuousOn H Ω) (hρic : Continuous ρi)
    {A Cn Ci : ℝ} (hA : 0 ≤ A)
    (hEnv : ∀ᵐ x, x ∈ Ω → H x ≤ A * √((1-t)*ρn x + t*ρi x)) :
    ∀ x ∈ Ω, b x = 0 →
      ‖ionicTaggedQ P.ion (F x)‖ ≤ Cn * (carrierWeight P.neutralRate
        (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) →
      √(ρi x) ≤ Ci * (carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) →
      H x ≤ A * (Cn+Ci) * (carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2) := by
  intro x hx hzero hQ hI
  let w := carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ / ‖x‖^2
  have hn := congrFun (physicalTaggedNorm_eq_of_continuous P.neutral hρne hρn hFe hF) x
  have hN : √(ρn x) ≤ Cn*w := by
    rw [hn, ← physicalTagged_Q_at_zero P hF hFe hb hbe hzero]
    exact hQ
  have hEnv' : H x ≤ A * √((1-t)*ρn x + t*ρi x) := by
    let f := fun y => A * √((1-t)*ρn y + t*ρi y)
    have hf : Continuous f := continuous_const.mul (continuous_sqrt.comp
      ((continuous_const.mul hρn).add (continuous_const.mul hρic)))
    have hAbs : ContinuousOn (fun y => |H y - f y|) Ω :=
      continuous_abs.comp_continuousOn (hH.sub hf.continuousOn)
    have hMin : ContinuousOn (fun y => min (H y) (f y)) Ω := by
      convert ((hH.add hf.continuousOn).sub hAbs).div_const 2 using 1
      funext y
      change min (H y) (f y) = (H y + f y - |H y - f y|) / 2
      rcases le_total (H y) (f y) with hy | hy
      · rw [min_eq_left hy,abs_of_nonpos (sub_nonpos.mpr hy)]
        ring
      · rw [min_eq_right hy,abs_of_nonneg (sub_nonneg.mpr hy)]
        ring
    exact min_eq_left_iff.1 (Measure.eqOn_open_of_ae_eq (μ := volume)
      ((ae_restrict_iff' hΩ.measurableSet).2 (hEnv.mono fun _ hy hy' => min_eq_left (hy hy')))
      hΩ hMin hH hx)
  have hMix : √((1-t)*ρn x + t*ρi x) ≤ √(ρn x)+√(ρi x) := by
    have hNcap : (1-t)*ρn x ≤ (√(ρn x))^2 := by
      rcases le_total 0 (ρn x) with h | h
      · rw [sq_sqrt h]
        exact mul_le_of_le_one_left h (by linarith [ht.1])
      · exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [ht.2]) h).trans (sq_nonneg _)
    have hIcap : t*ρi x ≤ (√(ρi x))^2 := by
      rw [sq_sqrt (hρi x)]
      exact mul_le_of_le_one_left (hρi x) ht.2
    apply Real.sqrt_le_iff.mpr
    have hCross := mul_nonneg (sqrt_nonneg (ρn x)) (sqrt_nonneg (ρi x))
    refine ⟨by positivity, ?_⟩
    nlinarith only [hNcap,hIcap,hCross]
  exact hEnv'.trans ((mul_le_mul_of_nonneg_left (hMix.trans
    (add_le_add hN hI)) hA).trans_eq (by change A * _ = A * (Cn+Ci) * w; ring))

end MolecularGround.Fractional.ReciprocalCrossing
