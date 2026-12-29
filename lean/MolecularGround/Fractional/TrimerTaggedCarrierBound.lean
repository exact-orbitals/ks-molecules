module

public import MolecularGround.Fractional.TrimerScalarPhysical
public import MolecularGround.Fractional.TrimerTaggedPhysicalContinuity
public import MolecularGround.Fractional.TrimerCarrierLaplacian

/-! At fixed geometry the site-sum envelope bounds the full neutral
vector by a constant times the common radial carrier. -/

open Filter MeasureTheory Set Topology Real

@[expose] public noncomputable section

namespace MolecularGround.Fractional.ReciprocalCrossing

open Trimer

/-- For fixed geometry all shifted site weights are bounded by the
same radial carrier beyond twice the nuclear radius. -/
theorem siteSum_le_fixedCarrier {D κ : ℝ} (g : EquilateralTrimer D)
    (hg : ∀ i, ‖g.position i‖ ≤ D) (hD : 1 ≤ D) (hκ : 0 ≤ κ)
    {x : R3} (hx : 2*D ≤ ‖x‖) {p : ℝ} (hp : p = κ⁻¹-1) (hp₀ : -1 ≤ p) (hp₁ : p ≤ 1) :
    siteSum g κ x ≤ (6 * exp (κ * D)) * carrierWeight κ p ‖x‖ := by
  let r := ‖x‖
  change 2*D ≤ r at hx
  have hr : 0 < r := by linarith
  rw [siteSum_eq_shifted]
  calc
    _ ≤ ∑ _i : Fin 3, (2*exp (κ*D))*carrierWeight κ p r := by
      refine Finset.sum_le_sum fun i _ => ?_
      let s := dist x (g.position i)
      have h1 : r - D ≤ s := by
        change ‖x‖ - D ≤ dist x (g.position i)
        rw [dist_eq_norm_sub]
        linarith only [norm_le_norm_sub_add x (g.position i), hg i]
      have h2 : s ≤ r + D := by
        change dist x (g.position i) ≤ ‖x‖ + D
        rw [dist_eq_norm_sub]
        linarith only [norm_sub_le x (g.position i), hg i]
      have hs : 0 < s := by linarith only [hr,hx,h1,hD]
      have ht : 0 < s/r := div_pos hs hr
      have ht₀ : 1/2 ≤ s/r := (le_div_iff₀ hr).mpr (by linarith only [hx,h1])
      have ht₁ : s/r ≤ 2 := (div_le_iff₀ hr).mpr (by linarith only [hx,h2,hD])
      have hpw : (s/r)^p ≤ 2 := by
        rcases le_total 1 (s/r) with h | h
        · exact (Real.rpow_le_rpow_of_exponent_le h hp₁).trans (by simpa only [Real.rpow_one] using ht₁)
        · refine (Real.rpow_le_rpow_of_exponent_ge ht h hp₀).trans ?_
          rw [Real.rpow_neg_one]
          exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) ht₀).trans_eq (by norm_num)
      have hpow : s^p ≤ 2*r^p := by
        rw [Real.div_rpow hs.le hr.le] at hpw
        exact (div_le_iff₀ (Real.rpow_pos_of_pos hr _)).mp hpw
      have hexp : exp (-κ*s) ≤ exp (κ*D)*exp (-κ*r) := by
        rw [← Real.exp_add]
        exact Real.exp_le_exp.mpr (by nlinarith only [mul_le_mul_of_nonneg_left h1 hκ])
      rw [shiftedSite,← hp,radialSiteWeight,← radialSiteWeight_eq_carrier hr,radialSiteWeight]
      exact (mul_le_mul hexp hpow (Real.rpow_nonneg hs.le _) (by positivity)).trans_eq (by ring)
    _ = _ := by simp [Finset.sum_const]; ring

/-- At fixed separation the actual full tagged neutral norm is bounded
by the radial carrier in every direction, outside a fixed sphere. -/
theorem eventually_neutralTagged_fixedCarrier :
    ∀ᶠ D : ℝ in atTop, ∀ (g : EquilateralTrimer D), (∀ i, ‖g.position i‖ ≤ D) →
      ∀ P : PhysicalPair g, ∀ F : R3 → TaggedSpace 2, Continuous F →
      F =ᵐ[volume] taggedFiber P.neutral → ∃ M R : ℝ, 0 ≤ M ∧ 1 ≤ R ∧
        ∀ x, R ≤ ‖x‖ →
          ‖F x‖ ≤ M * carrierWeight P.neutralRate (P.neutralRate⁻¹-1) ‖x‖ := by
  obtain ⟨K,hK,hS⟩ := eventually_neutralNorm_siteSum
  filter_upwards [hS,eventually_rates (ε := 1) (by norm_num),eventually_ge_atTop (1:ℝ)]
    with D hS hRates hD g hg P F hFc hF
  obtain ⟨κhalf,hRate,-⟩ := hRates g P
  let κ := P.neutralRate
  let p := κ⁻¹-1
  have hκ : 0 < κ := (by norm_num : (0:ℝ) < 1/2).trans_le κhalf
  have h₀ : -1 ≤ p := by dsimp [p]; linarith only [inv_nonneg.mpr hκ.le]
  have h₁ : p ≤ 1 := by
    dsimp [p]
    have h := (inv_anti₀ (by norm_num : (0:ℝ) < 1/2) κhalf)
    norm_num at h
    linarith
  obtain ⟨ρ, hρ, hρc, -, -, -, -⟩ := neutralSmoothDensityData P.hn.1
  have hFρ := physicalTaggedNorm_eq_of_continuous P.neutral hρ hρc hF hFc
  let R := max (2*D) (D+log D+1)
  refine ⟨K*(6*exp (κ*D)),R,by positivity, (by linarith : (1:ℝ) ≤ 2*D).trans (le_max_left _ _),
    fun x hx => ?_⟩
  have hxD : 2*D ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hd : log D + 1/2 ≤ siteDistance g x := by
    obtain ⟨j, hj⟩ := siteDistance_eq g x
    rw [← hj]
    have hj' := norm_le_norm_sub_add x (g.position j)
    have hR := (le_max_right (2*D) (D+log D+1)).trans hx
    linarith only [hR,hj', hg j]
  have h := hS g hg P ρ hρ hρc x hd
  rw [congrFun hFρ x] at h
  exact h.trans ((mul_le_mul_of_nonneg_left
    (siteSum_le_fixedCarrier g hg hD hκ.le hxD rfl h₀ h₁) hK.le).trans_eq (by ring))

end MolecularGround.Fractional.ReciprocalCrossing
