module

public import MolecularGround.Fractional.TrimerScalarEnvelope
public import MolecularGround.Fractional.TrimerLogBoundary

/-! The comparison sphere lies inside the open logarithmic matching band. -/

open MeasureTheory Filter Set Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

variable {D κ : ℝ} (g : EquilateralTrimer D)

lemma siteSum_eq_shifted (x : R3) : siteSum g κ x = ∑ i, shiftedSite g κ x i := by
  simp only [siteSum,shiftedSite,dist_eq_norm_sub]

lemma siteSum_continuousAt {x : R3} (hd : 0 < siteDistance g x) :
    ContinuousAt (siteSum g κ) x := by
  have h (i : Fin 3) : ContinuousAt (fun y => radialSiteWeight κ (κ⁻¹-1) ‖y-g.position i‖) x := by
    have hr : ContinuousAt (fun y => ‖y-g.position i‖) x :=
      (continuous_id.sub continuous_const).norm.continuousAt
    unfold radialSiteWeight
    exact (Real.continuous_exp.continuousAt.comp (continuousAt_const.mul hr)).mul (hr.rpow_const
      (Or.inl (hd.trans_le (siteDistance_le g x i)).ne'))
  unfold siteSum
  simp only [Fin.sum_univ_three]
  exact ((h 0).add (h 1)).add (h 2)


private lemma log_tagged_upper (hD : 1 ≤ D) (hl : 1 ≤ log D) (x : R3)
    (hx : log D < siteDistance g x) (hx' : siteDistance g x < log D+1) :
    taggedCorrection g κ x ≤ 4 * siteSum g κ x := by
  rw [siteSum_eq_shifted,taggedCorrection,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  have hr : 0 < dist x (g.position i) := by
    rw [dist_eq_norm_sub]
    linarith [siteDistance_le g x i]
  refine mul_le_mul_of_nonneg_right ?_ (radialSiteWeight_pos hr).le
  have h1 : 2/log D ≤ 2 := (div_le_iff₀ (by linarith : 0 < log D)).mpr (by linarith)
  have h2 : 1/D^2 * dist x (g.position i) ≤ 2 := by
    rw [dist_eq_norm_sub,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [siteDistance_upper g x i,log_le_sub_one_of_pos (by linarith : 0 < D)]
  unfold nearestCorrection
  linarith [show 0 ≤ 1/dist x (g.position i) by positivity]

theorem eventually_normBoundary (h : LocalizedTrialApproximation) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ D : ℝ in atTop, ∀ g : EquilateralTrimer D,
      (∀ i, ‖g.position i‖ ≤ D) → ∀ (P : PhysicalPair g) (ρ : R3 → ℝ),
      ρ =ᵐ[volume] contactSectorVectorDensity P.neutral → Continuous ρ →
      ∀ x, siteDistance g x = log D+1/2 →
        √(ρ x) ≤ K * siteSum g P.neutralRate x := by
  obtain ⟨C,hC,hb⟩ := h.log_boundary
  let K := 4*C+1/√π
  refine ⟨K,by unfold K;positivity,?_⟩
  filter_upwards [hb,eventually_ge_atTop 1,tendsto_log_atTop.eventually (eventually_ge_atTop 1)]
    with D hb hD hl g hg P ρ hρ hc
  obtain ⟨R,A,T,v,hv,hR,he⟩ := hb g hg P
  let U := {x | log D < siteDistance g x ∧ siteDistance g x < log D + 1}
  have ho : IsOpen U := (isOpen_lt continuous_const (siteDistance_continuous g)).inter
    (isOpen_lt (siteDistance_continuous g) continuous_const)
  let f := fun x => √(ρ x)
  let b := fun x => K * siteSum g P.neutralRate x
  have hf : Continuous f := continuous_sqrt.comp hc
  have hc' : ContinuousOn b U := fun x hx =>
    (continuousAt_const.mul (siteSum_continuousAt g
      (show 0 < siteDistance g x from (by linarith : 0 < log D).trans hx.1))).continuousWithinAt
  have ha : (fun y => min (f y) (b y)) =ᵐ[volume.restrict U] f := by
    apply (ae_restrict_iff' ho.measurableSet).mpr
    filter_upwards [he,taggedFiber_norm P.neutral,hρ] with x hx hm heρ hxU
    have hx₁ : log D < siteDistance g x := hxU.1
    have hx₂ : siteDistance g x < log D + 1 := hxU.2
    obtain ⟨j,hj⟩ := siteDistance_eq g x
    have hd (i) : log D ≤ dist x (g.position i) := by
      rw [dist_eq_norm_sub]; exact hx₁.le.trans (siteDistance_le g x i)
    specialize hx hd ⟨j,by rw [dist_eq_norm_sub,hj]; exact hx₂.le⟩
    apply min_eq_left
    change √(ρ x) ≤ _
    rw [heρ,← hm,Real.sqrt_sq (norm_nonneg _)]
    apply (norm_le_norm_sub_add _ _).trans
    apply (add_le_add (hx.trans (mul_le_mul_of_nonneg_left
      (log_tagged_upper g hD hl x hx₁ hx₂) hC)) (norm_sum_le _ _)).trans
    unfold b K
    rw [siteSum_eq_shifted,add_mul,show 4*C = C*4 by ring,mul_assoc C 4,
      Finset.mul_sum (a := 1/√π)]
    apply add_le_add le_rfl
    apply Finset.sum_le_sum
    intro i _
    have hs : 0 < shiftedSite g P.neutralRate x i :=
      radialSiteWeight_pos (by linarith [hd i])
    rw [norm_smul,(T.vacancyFiber_orthonormal g v hv hR).1 i,mul_one,
      Real.norm_of_nonneg (by positivity)]
    exact le_of_eq (by ring)
  intro x hx
  exact min_eq_left_iff.mp (Measure.eqOn_open_of_ae_eq ha ho
    (hf.continuousOn.inf hc') hf.continuousOn (show x ∈ U from ⟨by linarith,by linarith⟩))

end MolecularGround.Fractional.ReciprocalCrossing
